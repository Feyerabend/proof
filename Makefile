# Machine-checked proofs about seven small languages.  make check runs all the tests here.

# where the code of the two books is, for make compare
STACK ?= $(CURDIR)/../GitHub/stack
GROW  ?= $(CURDIR)/../GitHub/grow
export STACK GROW

TESTS := While Grow Enkel Basal Lambda Lark Lcore/Check Lcore/Prove Lcore/hott Lcore/Cubical

build:
	lake build

check: $(TESTS)
	@echo "all: ok"

# make While runs the tests of While, and so on
$(TESTS): build
	@./$@/run.sh

compare: compare-grow compare-threads compare-enkel compare-basal compare-lambda compare-lark probes
	@echo "all: ok"

compare-grow: build
	@./Grow/run.sh grow
compare-threads: build
	@./Grow/run.sh threads
compare-enkel: build
	@./Enkel/run.sh grow
compare-basal: build
	@./Basal/run.sh grow
compare-lambda: build
	@./Lambda/run.sh grow
compare-lark: build
	@./Lark/run.sh stack
probes: build
	@./Lark/probes/run.sh
	@./Lcore/probes/run.sh

# the proofs once more, with two other checkers
recheck: build
	@./tools/recheck.sh

spec: build
	@./spec/run.sh

book: build
	@./Book/run.sh

view:
	@python3 tools/proofview.py --no-open

.PHONY: build check $(TESTS) compare compare-grow compare-threads compare-enkel compare-basal compare-lambda compare-lark probes recheck spec book view
