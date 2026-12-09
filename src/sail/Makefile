# Generated Sail ISA models for the Codegen (Rocq logical names Riscv and SailX86), from the
# submodules sail-riscv and sail-x86. Needs the vellvm-codegen opam switch (sail 0.20.3,
# rocq-sail-stdpp). `riscv` also needs cmake and z3; `x86` needs neither.
# Build trees go to build/, generated .v/.vo files to riscv/ and x86/ (all gitignored).
#
# x86 is generated from a copy of sail-x86/model with x86-rocq.patch applied (fixes for the Rocq
# backend), with sail's SMT queries answered from x86-smt-cache. After changing the sail-x86
# commit, the patch or the sail version, run `make refresh-x86-smt-cache` (needs z3).

ROCQ ?= rocq
SAIL ?= sail

all: riscv x86
riscv: riscv/rv64d.vo
x86: x86/x86.vo

sail-riscv/CMakeLists.txt sail-x86/model/x86.sail_project:
	@echo "$@ is missing: run 'git submodule update --init'"; exit 1

RV_BUILD := build/riscv
RV_GEN := $(RV_BUILD)/rocq

# The C++ dependencies are only for the emulator; not downloading them lets this build offline
# (opam's sandbox has no network).
$(RV_GEN)/rv64d.v: sail-riscv/CMakeLists.txt
	cmake -S sail-riscv -B $(RV_BUILD) -DCMAKE_BUILD_TYPE=RelWithDebInfo -DDOWNLOAD_GMP=FALSE \
	  -DDOWNLOAD_CLI11=OFF -DDOWNLOAD_ASIO=OFF -DDOWNLOAD_JSONCONS=OFF
	cmake --build $(RV_BUILD) --target generated_rocq_rv64d

# --drocq-undef-axioms leaves model externs as Axioms, which block evaluation. Realise
# the ones on the executed path: integer division (Sail's round-toward-zero builtins) and
# the LR/SC reservation hook of [reset] (no reservation state, as in the C emulator's default).
REALISE := s/Axiom (quot(?:_positive)?_round_zero) :[^.]*\./Definition $$1 (n m : Z) : Z := Z.quot n m./g; \
  s/Axiom (rem(?:_positive)?_round_zero) :[^.]*\./Definition $$1 (n m : Z) : Z := Z.rem n m./g; \
  s/Axiom cancel_reservation :[^.]*\./Definition cancel_reservation (_ : unit) : M unit := returnM tt./

riscv/rv64d.v: $(RV_GEN)/rv64d.v
	mkdir -p riscv
	cp $(RV_GEN)/rv64d.v $(RV_GEN)/rv64d_types.v sail-riscv/handwritten_support/riscv_extras.v riscv/
	perl -0777 -pi -e '$(REALISE)' riscv/rv64d.v

riscv/rv64d.vo: riscv/rv64d.v
	cd riscv && $(ROCQ) c -R . Riscv riscv_extras.v
	cd riscv && $(ROCQ) c -R . Riscv rv64d_types.v
	cd riscv && $(ROCQ) c -R . Riscv rv64d.v

X86_BUILD := build/x86
X86_SAIL := $(SAIL) --require-version 0.20.3 --all-modules x86.sail_project --rocq-undef-axioms --rocq -o x86 --memo-z3

# The model in a scratch copy with the Rocq-backend fixes applied; the submodule stays clean.
$(X86_BUILD)/model/x86.sail_project: sail-x86/model/x86.sail_project x86-rocq.patch
	rm -rf $(X86_BUILD) && mkdir -p $(X86_BUILD)
	cp -r sail-x86/model $(X86_BUILD)/model
	patch -s -p1 -d $(X86_BUILD) < x86-rocq.patch
	touch $@

x86/x86.v: $(X86_BUILD)/model/x86.sail_project x86-smt-cache
	mkdir -p x86
	cp x86-smt-cache $(X86_BUILD)/smt_cache
	cd $(X86_BUILD)/model && $(X86_SAIL) --memo-z3-path ../smt_cache --rocq-output-dir $(CURDIR)/x86

x86/x86.vo: x86/x86.v
	cd x86 && $(ROCQ) c -R . SailX86 x86_types.v
	cd x86 && $(ROCQ) c -R . SailX86 x86.v

# Needs z3. Two passes: the second records queries the first resolved too late to store.
refresh-x86-smt-cache: $(X86_BUILD)/model/x86.sail_project
	rm -f $(X86_BUILD)/smt_cache && mkdir -p $(X86_BUILD)/out
	cd $(X86_BUILD)/model && $(X86_SAIL) --memo-z3-path ../smt_cache --rocq-output-dir ../out
	cd $(X86_BUILD)/model && $(X86_SAIL) --memo-z3-path ../smt_cache --rocq-output-dir ../out
	cp $(X86_BUILD)/smt_cache x86-smt-cache

# The models as the Rocq libraries Riscv and SailX86, in user-contrib like `rocq makefile`'s install.
USERCONTRIB = $(DESTDIR)$(shell $(ROCQ) c -where)/user-contrib
install-riscv: riscv/rv64d.vo
	install -d $(USERCONTRIB)/Riscv
	install -m 0644 riscv/*.v riscv/*.vo riscv/*.glob $(USERCONTRIB)/Riscv
install-x86: x86/x86.vo
	install -d $(USERCONTRIB)/SailX86
	install -m 0644 x86/*.v x86/*.vo x86/*.glob $(USERCONTRIB)/SailX86

clean:
	rm -rf riscv x86

distclean: clean
	rm -rf build

.PHONY: all riscv x86 install-riscv install-x86 clean distclean refresh-x86-smt-cache
