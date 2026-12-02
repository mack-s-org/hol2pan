# hol2pan Build & Verification Targets
#
# Required environment variables:
#   HOLDIR    - Path to unmodified upstream HOL4 installation
#   CAKEMLDIR - Path to unmodified upstream CakeML checkout

ifeq ($(origin HOLDIR),undefined)
$(error HOLDIR is not set; export HOLDIR=/path/to/HOL)
endif
ifeq ($(origin CAKEMLDIR),undefined)
$(error CAKEMLDIR is not set; export CAKEMLDIR=/path/to/cakeml)
endif

export HOLDIR
export CAKEMLDIR

HOLMAKE ?= $(HOLDIR)/bin/Holmake
HOL     ?= $(HOLDIR)/bin/hol
TIMEOUT ?= gtimeout

BASE_HEAP    = $(CAKEMLDIR)/cv_translator/cake_compile_heap
FACTORY_HEAP = $(CURDIR)/hol2pan_factory.heap

.PHONY: pancake-prereqs factory-heap core targets compiler examples examples-v2 gate gate-v2 gate-all test-fast test-v2 clean-heap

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
	cd targets/linux_arm64/hol4 && $(TIMEOUT) 1800 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd targets/baremetal_arm64/hol4 && $(TIMEOUT) 1800 $(HOLMAKE) --qof -j 1 --no_prereqs

compiler: targets
	cd compiler && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs

examples: targets
	cd examples/01_clamp16/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/01_actuator_clamp/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/01_actuator_clamp/baremetal/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/02_guardrail_cap/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/03_sha256_pow_tarpit/hol4 && $(TIMEOUT) 1200 $(HOLMAKE) --qof -j 1 --no_prereqs

examples-v2: compiler
	cd examples/04_auto_clamp_guardrail/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/04_auto_clamp_guardrail/baremetal/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/05_bounded_tx_arena/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs
	cd examples/06_auth_frame_cell/hol4 && $(TIMEOUT) 900 $(HOLMAKE) --qof -j 1 --no_prereqs

gate:
	python3 scripts/iron_law.py --manifest examples/01_clamp16/GATE.manifest
	python3 scripts/iron_law.py --manifest examples/01_actuator_clamp/GATE.manifest
	python3 scripts/iron_law.py --manifest examples/01_actuator_clamp/baremetal/GATE.manifest
	python3 scripts/iron_law.py --manifest examples/02_guardrail_cap/GATE.manifest
	python3 scripts/iron_law.py --manifest examples/03_sha256_pow_tarpit/GATE.manifest

gate-v2:
	python3 scripts/iron_law.py --manifest examples/04_auto_clamp_guardrail/GATE.manifest
	python3 scripts/iron_law.py --manifest examples/04_auto_clamp_guardrail/baremetal/GATE.manifest
	python3 scripts/iron_law.py --manifest examples/05_bounded_tx_arena/GATE.manifest
	python3 scripts/iron_law.py --manifest examples/06_auth_frame_cell/GATE.manifest

gate-all: gate gate-v2

test-fast:
	python3 scripts/tests/test_hol2pan_gate.py

test-v2:
	python3 scripts/tests/test_hol2pan_v2.py

clean-heap:
	rm -f "$(FACTORY_HEAP)"
