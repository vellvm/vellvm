# Sourced by run.sh and bench.sh: where the tools and libraries are. In a checkout (after
# `make -C src` and `make -C src -f Makefile.codegen`) they are under src/; in the copy that
# `opam install` puts under share/rocq-vellvm/codegen they are the installed ones.
root=$(cd "$(dirname "$0")/../.." && pwd) || exit 2
if [ -x "$root/src/vellvm" ]; then
  VELLVM=$root/src/vellvm
  # rocqflags [<sail dir> <logical name>]: load path of Vellvm and, if given, of one Sail model
  rocqflags() { echo "-R $root/src/rocq Vellvm${1:+ -R $root/src/sail/$1 $2}"; }
else
  VELLVM=vellvm
  # Vellvm is a findlib package; Vellvm.Codegen and the Sail models are in user-contrib
  rocqflags() { echo "-package rocq-vellvm"; }
fi
need() { for t in "$@"; do command -v "$t" > /dev/null || { echo "$0: $t not found" >&2; exit 2; }; done; }
