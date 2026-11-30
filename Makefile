# hol2pan Build & Verification Targets

TOOLCHAIN ?= /Users/mackianni/forge/.toolchain/experiments/refund-cakeml-20261104
export HOLDIR ?= $(TOOLCHAIN)/HOL
export CAKEMLDIR ?= $(TOOLCHAIN)/cakeml
export PATH := $(HOLDIR)/bin:$(TOOLCHAIN)/poly-install/bin:$(PATH)

HOLMAKE ?= $(HOLDIR)/bin/Holmake
HOL     ?= $(HOLDIR)/bin/hol
TIMEOUT ?= gtimeout

BASE_HEAP    = $(CAKEMLDIR)/cv_translator/cake_compile_heap
FACTORY_HEAP = $(CURDIR)/hol2pan_factory.heap

.PHONY: pancake-prereqs factory-heap core targets examples gate test-fast clean-heap

pancake-prereqs:
	cd $(CAKEMLDIR)/pancake && $(TIMEOUT) 1200 $(HOLMAKE) --qof -j 1 pan_to_targetTheory.uo
	cd $(CAKEMLDIR)/pancake/semantics && $(TIMEOUT) 1200 $(HOLMAKE) --qof -j 1 panSemTheory.uo panPropsTheory.uo
	cd $(CAKEMLDIR)/pancake/proofs && $(TIMEOUT) 2400 $(HOLMAKE) --qof -j 1 pan_to_targetProofTheory.uo

factory-heap: pancake-prereqs
	cd src && $(HOL) buildheap -b "$(BASE_HEAP)" -o "$(FACTORY_HEAP)" \
		panLangTheory panSemTheory panPropsTheory pan_to_targetTheory pan_to_targetProofTheory \
		backend_arm8_cvTheory arm8_configProofTheory blastLib wordsLib cv_transLib
	@ls -lh "$(FACTORY_HEAP)"

core:
	cd src && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs

targets: core
	cd targets/linux_arm64/hol4 && $(TIMEOUT) 1200 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd targets/baremetal_arm64/hol4 && $(TIMEOUT) 1200 $(HOLMAKE) --qof -j 1 --no_prereqs

examples: targets
	cd examples/01_clamp16/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/01_actuator_clamp/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/02_guardrail_cap/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/03_sha256_pow_tarpit/hol4 && $(TIMEOUT) 1200 $(HOLMAKE) --qof -j 1 --no_prereqs

test-fast:
	python3 scripts/tests/test_hol2pan_gate.py

clean-heap:
	rm -f "$(FACTORY_HEAP)"
