#!/bin/sh
# usage: bench.sh risc-v|x86_64 [test names...]
# Compiles each function of bench/progs.c with gcc for the architecture, runs it in the Sail model
# (Rocq vm_compute) until `halt`, and prints result, instructions executed and wall time of
# `rocq compile`. `boot` is an image that is at `halt` at once (library load + model boot).
# The expected results come from the same functions compiled for the host.
. "$(dirname "$0")/env.sh"
B=$root/tests/codegen/bench
FUEL=${FUEL:-100000}
arch=$1; [ $# -gt 0 ] && shift
case $arch in
  risc-v)
    CC=riscv64-linux-gnu-gcc; LD=riscv64-linux-gnu-ld; OBJCOPY=riscv64-linux-gnu-objcopy; NM=riscv64-linux-gnu-nm
    CFLAGS="-O2 ${MARCH:--march=rv64gc} -mcmodel=medany"; BASE=0x80000000
    LDFLAGS="--no-relax --no-warn-rwx-segments"
    ROCQFLAGS="$(rocqflags riscv Riscv) -w none"
    start() { printf '.globl _start\n_start: li a0, %s\n call %s\n.globl halt\nhalt: j halt\n' "$1" "$2"; }
    boot() { printf '.globl _start\n_start:\n.globl halt\nhalt: j halt\n'; } ;;
  x86_64)
    CC=gcc; LD=ld; OBJCOPY=objcopy; NM=nm
    CFLAGS="-O2 ${MARCH:--march=x86-64-v2}"; BASE=0x400000
    LDFLAGS="--no-warn-rwx-segments"
    ROCQFLAGS="$(rocqflags x86 SailX86) -w none"
    start() { printf '.globl _start\n_start: movabs $%s, %%rdi\n call %s\n.globl halt\nhalt: jmp halt\n.section .note.GNU-stack,"",@progbits\n' "$1" "$2"; }
    boot() { printf '.globl _start\n_start:\n.globl halt\nhalt: jmp halt\n.section .note.GNU-stack,"",@progbits\n'; } ;;
  *) echo "usage: $0 risc-v|x86_64 [test names...]" >&2; exit 2 ;;
esac
need gcc $CC $LD $OBJCOPY $NM rocq bc od
case $arch in x86_64) case $(gcc -dumpmachine) in x86_64*) ;; *) echo "$0: x86_64 needs an x86-64 gcc" >&2; exit 2 ;; esac ;; esac
[ $arch = risc-v ] && LIBS=$($CC -print-libgcc-file-name)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
gcc -O2 -o $d/host $B/host.c $B/progs.c || exit 2
$CC $CFLAGS -fno-pic -fno-asynchronous-unwind-tables -ffreestanding -c $B/progs.c -o $d/progs.o || exit 2

one() { # name arg expected
  f=$1; a=$2; exp=$3
  if [ "$f" = boot ]; then boot > $d/start_$f.S; else start "$a" "$f" > $d/start_$f.S; fi
  $CC $CFLAGS -c $d/start_$f.S -o $d/start_$f.o &&
  $LD -static -nostdlib -N $LDFLAGS -Ttext=$BASE -e _start $d/start_$f.o $d/progs.o $LIBS -o $d/img_$f &&
  $OBJCOPY -O binary -R '.note*' -R .comment -R '.riscv.attributes' $d/img_$f $d/img_$f.bin || { echo "FAIL $f: build" > $d/res_$f; return; }
  halt=$($NM $d/img_$f | awk '$3 == "halt" { print "0x" $1 }')
  bytes=$(od -An -v -tu1 $d/img_$f.bin | tr -s ' \n' ' ' | sed 's/^ //; s/ $//; s/ /; /g')
  {
    echo 'From Stdlib Require Import ZArith List String. Import ListNotations. Open Scope Z_scope.'
    if [ $arch = risc-v ]; then cat <<EOV
From stdpp Require bitvector.definitions.
From Vellvm.Codegen Require Import Sail.Run RISCV.SailInst.
Module M := RV.
Definition mem (bs : list Z) : Z -> stdpp.bitvector.definitions.bv 8 :=
  fun a => stdpp.bitvector.definitions.Z_to_bv 8 (if a <? $BASE then 0 else nth (Z.to_nat (a - $BASE)) bs 0).
Definition init (bs : list Z) : M.sres unit :=
  M.sail_exec (Boot.boot $BASE 0x81000000 []) (M.mkS Riscv.rv64d_types.init_regstate (mem bs)).
Definition step := rv_step.
Definition obs (r : M.sres unit) : (Z * Z) + string :=
  match r with
  | M.SDone _ s => inl (stdpp.bitvector.definitions.bv_unsigned (Boot.get_a0 (M.s_regs s)), pc_of s)
  | M.SErr m => inr m
  end.
EOV
    else cat <<EOV
From Vellvm.Codegen Require Import X86.SailInst.
Module M := X86.
Definition init (bs : list Z) : M.sres unit := x86_init $BASE 0x800000 bs.
Definition step := x86_step.
Definition obs := rax_rip.
EOV
    fi
    cat <<EOV
Fixpoint run (fuel : nat) (stop : Z) (r : M.sres unit) : nat * ((Z * Z) + string) :=
  match fuel, obs r with
  | S f, inl (_, pc) => if pc =? stop then (fuel, obs r) else
      match r with M.SDone _ s => run f stop (M.sail_exec step s) | e => run f stop e end
  | _, res => (fuel, res)
  end.
Redirect "out_$f" Eval vm_compute in run $FUEL $((halt)) (init [$bytes]).
EOV
  } > $d/E_$f.v
  t0=$(date +%s.%N)
  (cd $d && rocq compile $ROCQFLAGS E_$f.v > log_$f 2>&1) || { echo "FAIL $f: rocq: $(tail -3 $d/log_$f | tr '\n' ' ')" > $d/res_$f; return; }
  t=$(echo "$(date +%s.%N) - $t0" | bc)
  res=$(tr -d '\n' < $d/out_$f.out)
  left=$(echo "$res" | sed -n 's/.*= (\([0-9]*\)%nat, inl (\([0-9]*\), \([0-9]*\))).*/\1/p')
  val=$(echo "$res" | sed -n 's/.*= ([0-9]*%nat, inl (\([0-9]*\), \([0-9]*\))).*/\1/p')
  pc=$(echo "$res" | sed -n 's/.*= ([0-9]*%nat, inl (\([0-9]*\), \([0-9]*\))).*/\2/p')
  if [ "$pc" = "$((halt))" ] && { [ "$f" = boot ] || [ "$val" = "$exp" ]; }; then
    printf 'PASS %s %s %s %s %.1f\n' "$arch" "$f" "$val" "$((FUEL - left))" "$t" > $d/res_$f
  else echo "FAIL $f: got $res, expected $exp at pc=$((halt))" > $d/res_$f; fi
}

{ echo "boot 0"; cat $B/tests.txt; } > $d/tests
[ $# -gt 0 ] && { for n in "$@"; do grep "^$n " $d/tests; done > $d/tests.sel; mv $d/tests.sel $d/tests; }
names=
while read f a; do
  names="$names $f"
  if [ $f = boot ]; then exp=; else exp=$($d/host $f $a); fi
  one $f $a "$exp" &
done < $d/tests
wait
echo "# status arch name result instructions seconds"
for f in $names; do cat $d/res_$f; done
! grep -q '^FAIL' $d/res_*
