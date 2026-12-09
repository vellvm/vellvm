#!/bin/sh
# For each .ll given (default: the programs listed in tests/codegen/corpus.txt and every tests/codegen/*.ll), compile with the verified code generator and
#  (a) run the printed assembly under qemu-riscv64: the exit status must equal VeLLVM's result mod 256;
#  (b) assemble it behind stub_image.S: the .text bytes must equal the compiler's img_bytes.
# Run from anywhere after `make -C src` and `make -C src -f Makefile.codegen BACKEND=risc-v`, or from
# the copy that `opam install` puts under share/rocq-vellvm/codegen.
. "$(dirname "$0")/env.sh"; cd "$root" || exit 2
need rocq perl bc riscv64-linux-gnu-gcc riscv64-linux-gnu-objcopy qemu-riscv64
here=tests/codegen
[ $# -gt 0 ] || set -- $(sed -e '/^#/d' -e 's/ .*//' $here/corpus.txt) $here/*.ll
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fails=0
fail() { echo "FAIL $n: $1"; fails=$((fails+1)); }
# Rocq prints a redirected string as ` = "<text>"\n : string` with quotes doubled.
unquote() { perl -0777 -ne 's/^\s*=\s*"//; s/"\s*:\s*string\s*$//; s/""/"/g; print' "$1"; }
for f in "$@"; do
  # vellvm writes <basename>.v.ast, or <basename>_1.v.ast if that exists; everything else is named
  # after the path, since basenames repeat and may contain `-`.
  b=$(basename "$f" .ll)
  n=$(echo "${f%.ll}" | sed 's#^tests/##' | tr -c 'A-Za-z0-9_\n' '_')
  rm -f "$tmp/$b.v.ast"
  "$VELLVM" -op "$tmp" -print-ast "$f" > /dev/null || { fail parse; continue; }
  v="$tmp/T_$n.v"
  {
    echo "From Vellvm Require Import Syntax.LLVMAst Syntax.CFG."
    echo "From Vellvm.Codegen Require Import Lib.Res Source.Conv Compiler RISCV.Compile RISCV.PrintAsm."
    echo "From Stdlib Require Import List String ZArith. Import ListNotations. Open Scope string_scope."
    echo "Definition ast : toplevel_entities typ (block typ * list (block typ)) :="
    cat "$tmp/$b.v.ast"; echo "."
    echo "Definition p := cv_mcfg (mcfg_of_tle ast)."
    echo "Redirect \"$tmp/$n.s\" Eval vm_compute in"
    echo "  match compile p (Name \"main\") with inr i => print_image (fun_names p) i | inl e => \"ERROR \" ++ e end."
    echo "Redirect \"$tmp/$n.hex\" Eval vm_compute in"
    echo "  match compile p (Name \"main\") with inr i => img_hex i | inl e => \"ERROR \" ++ e end."
  } > "$v"
  (cd "$tmp" && rocq compile $(rocqflags) "$v") > "$tmp/$n.log" 2>&1 || { fail rocq; cat "$tmp/$n.log"; continue; }
  unquote "$tmp/$n.s.out" > "$tmp/$n.s"; unquote "$tmp/$n.hex.out" > "$tmp/$n.hex"
  if grep -q '^ERROR' "$tmp/$n.s"; then fail "$(cat "$tmp/$n.s")"; continue; fi
  [ -n "$KEEP" ] && cp "$tmp/$n.s" "$KEEP/"
  # (a) execution
  riscv64-linux-gnu-gcc -nostdlib -static -o "$tmp/$n" $here/start.S "$tmp/$n.s" 2> "$tmp/$n.as" ||
    { fail assemble; cat "$tmp/$n.as"; continue; }
  qemu-riscv64 "$tmp/$n"; got=$?
  # Reference result: `; EXIT: n` in the file, else the second field in corpus.txt, else `vellvm -interpret`
  # (which passes main an i32 argc, outside the subset).
  ref=$(sed -n 's/^; EXIT: //p' "$f")
  [ -n "$ref" ] || ref=$(awk -v f="$f" '$1 == f { print $2 }' $here/corpus.txt)
  [ -n "$ref" ] || ref=$("$VELLVM" -interpret "$f" | sed -n 's/^Program terminated with: \(i[0-9]* \)\{0,1\}//p')
  case "$ref" in
    "") fail "no reference result"; continue ;;
    poison) exp=poison ;;
    # bc: results reach 2^64-1, beyond sh arithmetic.
    *) exp=$(echo "($ref % 256 + 256) % 256" | bc)
       [ "$got" = "$exp" ] || { fail "exit $got, expected $exp"; continue; } ;;
  esac
  # (b) encoding
  riscv64-linux-gnu-gcc -nostdlib -static -Wl,-Ttext=0x80000000 -o "$tmp/$n.img" $here/stub_image.S "$tmp/$n.s" &&
    riscv64-linux-gnu-objcopy -O binary -j .text "$tmp/$n.img" "$tmp/$n.bin" || { fail "image link"; continue; }
  if [ "$(od -An -v -tx1 "$tmp/$n.bin" | tr -d ' \n')" != "$(tr -d '\n' < "$tmp/$n.hex")" ]; then
    fail "img_bytes differ from the assembler's"; continue
  fi
  if [ "$exp" = poison ]; then res="exit $got for poison"; else res="exit $got"; fi
  echo "PASS $n ($res, $(($(wc -c < "$tmp/$n.bin") / 4)) instructions match)"
done
[ "$fails" = 0 ]
