{ lib,
  version ? null,
  rocq,
  rocqPkgs,
  perl,
  ... }:

let
  # TODO: drop these once nixpkgs is updated

  # Needed by Roger's ITree, and out-of-date in nixpkgs
  Coinduction = rocqPkgs.mkRocqDerivation {
    pname = "coinduction";
    owner = "damien-pous";
    defaultVersion = "1.22";
    release."1.22".hash = "sha256-ndGFgtFtqlfVpddyQDT9zSem218uJTqlLqI1wP38LSg=";
    releaseRev = v: "v${v}";
    mlPlugin = true;
    propagatedBuildInputs = with rocqPkgs; [ stdlib rocq-elpi ];
    meta = {
      description = "Library for doing proofs by (enhanced) coinduction";
    };
  };

  # Use Roger's version of ITree. It is WIP, so we pin a specific commit.
  ITree = rocqPkgs.mkRocqDerivation {
    pname = "InteractionTrees";
    owner = "rogerburtonpatel";
    defaultVersion = "new-coinduction";
    release."new-coinduction".hash = "sha256-zP2jhuOWlLmr3Qj/HVqO64flAuskw7lnhPC7uQodnSY=";
    releaseRev = (v: "b248388e72f6b083dd3c1da543e8e675b17d2090");
    propagatedBuildInputs = with rocqPkgs; [
      stdlib
      ExtLib
      Coinduction
    ];
    # The checked-in Makefile/Makefile.conf was generated for Rocq 9.1.1.
    # Regenerate the Makefile. Also drop ITree.Extra (extra/), which Vellvm does
    # not use and which does not build under Rocq 9.3.
    preBuild = ''
      rm -f Makefile Makefile.conf
      sed -i -e '/pous-coinduction/d' -e '/^-Q extra /d' -e '/^extra\//d' _CoqProject
      rocq makefile -f _CoqProject -o Makefile
    '';
    meta = {
      description = "Library for Representing Recursive and Impure Programs in Coq";
    };
  };
in
{

  vellvm =
    rocqPkgs.mkRocqDerivation {
      pname = "vellvm";
      owner = "vellvm";

      inherit version;

      nativeBuildInputs =
        with rocq.ocamlPackages;
        [ dune_3
          perl
          ocaml
          findlib
          menhir
        ];

      # Linked statically into the vellvm and frontend executables.
      buildInputs = [ rocq.ocamlPackages.zarith ];

      propagatedBuildInputs =
        (with rocqPkgs; [
          stdlib
          ExtLib
          paco
          ITree
          flocq
          equations
        ]) ++
        # Needed for dependencies to find the Vellvm library
        [ rocq.ocamlPackages.findlib ];

      src =
        # Only the build inputs under src/, so that e.g. a README change
        # doesn't trigger a rebuild.
        lib.fileset.toSource {
          root = ./.;
          fileset = lib.fileset.difference ./src (lib.fileset.unions [
            ./src/cachix-push.sh
            (lib.fileset.fileFilter
              (f: f.name == "README" || lib.any f.hasExt [ "md" "org" "txt" "yml" "cff" ])
              ./src)
          ]);
        };

      makeFlags = [ "-C" "src" ];
      buildFlags = [ "all" "frontend" ];
      enableParallelBuilding = false;
      postInstall = ''
        install -Dm755 -t $out/bin src/vellvm src/frontend
      '';

      meta = {
        mainProgram = "vellvm";
        description = "Vellvm, a formal specification and interpreter for LLVM";
        license = lib.licenses.mit;
      };
    };
}
