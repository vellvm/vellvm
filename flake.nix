{
  description = "Vellvm, a formal specification and interpreter for LLVM";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        rocq = rocqPkgs.rocq-core;
        rocqPkgs = pkgs.rocqPackages_9_3;
        llvmPkgs = pkgs.llvmPackages_20;
        libllvm = llvmPkgs.libllvm;
        clang = llvmPkgs.clang;
        version = "dev";

        # nixpkgs ships memprof-limits 0.2.1, marked broken on OCaml >= 5.
        memprof-limits = rocq.ocamlPackages.memprof-limits.overrideAttrs (old: {
          version = "0.3.0";
          src = pkgs.fetchFromGitLab {
            owner = "gadmm";
            repo = "memprof-limits";
            tag = "v0.3.0";
            hash = "sha256-k/uB1jDQtE/PkVPU8zg8cpOmlPttTWVpKerQ0HuWfuI=";
          };
          nativeBuildInputs = (old.nativeBuildInputs or [ ]) ++ [ rocq.ocamlPackages.cppo ];
          meta = old.meta // { broken = false; };
        });

        # VsRocq is only packaged up to Rocq 9.1, so we build it ourselves.
        vsrocq = rocq.ocamlPackages.buildDunePackage {
          pname = "vsrocq-language-server";
          version = "2.5.1";
          src = "${pkgs.fetchFromGitHub {
            owner = "rocq-prover";
            repo = "vsrocq";
            rev = "v2.5.1";
            hash = "sha256-4s0L0JHUR7u5wvhexIG7SduJlq4LKejjX2bkIipvNXw=";
          }}/language-server";
          nativeBuildInputs = [ rocq ];
          buildInputs = [ rocq ] ++ (with rocq.ocamlPackages; [
            findlib
            yojson
            jsonrpc
            lsp
            sel
            result
            sexplib
            memprof-limits # Version 0.3.0, built above
            ppx_blob
            ppx_sexp_conv
            ppx_deriving
            ppx_import
            ppx_optcomp
            ppx_yojson_conv
            ppx_inline_test
            ppx_assert
          ]);
          preBuild = ''
            make dune-files
          '';
          meta = with pkgs.lib; {
            description = "Language server for the VsRocq VS Code extension";
            homepage = "https://github.com/rocq-prover/vsrocq";
            license = licenses.mit;
            mainProgram = "vsrocqtop";
          };
        };

      in rec {
        packages = {
          default = (pkgs.callPackage ./release.nix ({ inherit rocq version rocqPkgs; })).vellvm;
        };

        checks = {
          vellvm-test-suite =
            pkgs.stdenv.mkDerivation {
              name = "vellvm-test-suite";
              src = pkgs.lib.fileset.toSource {
                root = ./.;
                # Only what `vellvm -test` reads.
                fileset = pkgs.lib.fileset.unions [ ./src/libll ./tests ];
              };
              meta = {
                description = "Run the simple suite of vellvm tests";
              };
              nativeBuildInputs = [ libllvm clang ];

              dontBuild = true;
              doCheck = true;
              installPhase = "touch $out";
              # vellvm exits 1 if any test fails, which fails the build.
              checkPhase = ''
                runHook preCheck
                cd src
                ${pkgs.lib.getExe packages.default} -L libll -test
                runHook postCheck
              '';
            };
        };

        devShells = rec {
          default = core;

          core = pkgs.mkShell {
            inputsFrom = [ packages.default ];
            packages = [
              # Essentials
              clang
              libllvm

              # Other useful tools
              llvmPkgs.lldb
              rocq.ocamlPackages.utop
              rocq.ocamlPackages.bisect_ppx
              rocq.ocamlPackages.ppxlib
              pkgs.util-linux
            ];
            # Should not be needed for recent Rocq setups
            shellHook = ''
              unset COQPATH
            '';
          };

          vscode = pkgs.mkShell {
            inputsFrom = [ core ];
            packages = [
              vsrocq
            ];
          };
        };
      });
}
