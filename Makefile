# Machine-checked proofs about six small languages.  make check runs all the tests here.

# where the code of the two books is, for make compare
STACK ?= $(CURDIR)/../GitHub/stack
GROW  ?= $(CURDIR)/../GitHub/grow
export STACK GROW

TESTS := While Grow Enkel Basal Lark Lcore/Check Lcore/Prove Lcore/hott Lcore/Cubical

build:
	lake build

check: $(TESTS)
	@echo "all: ok"

# make While runs the tests of While, and so on
$(TESTS): build
	@./$@/run.sh

compare: compare-grow compare-threads compare-enkel compare-basal compare-lark probes
	@echo "all: ok"

compare-grow: build
	@./Grow/run.sh grow
compare-threads: build
	@./Grow/run.sh threads
compare-enkel: build
	@./Enkel/run.sh grow
compare-basal: build
	@./Basal/run.sh grow
compare-lark: build
	@./Lark/run.sh stack
probes: build
	@./Lark/probes/run.sh
	@./Lcore/probes/run.sh

spec: build
	@./spec/run.sh

view:
	@python3 tools/proofview.py --no-open

.PHONY: build check $(TESTS) compare compare-grow compare-threads compare-enkel compare-basal compare-lark probes spec view
