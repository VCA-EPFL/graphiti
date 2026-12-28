.PHONY: help
help:
	@echo "make setup: setup mathlib 4 cache."
	@echo "make build: build the default Graphiti library."
	@echo "make ci: build all Core proofs and Projects."
	@echo "make build-exe: build graphiti, graphiti-cfg, and the oracle.  This requires cargo to be installed."
	@echo "make lake-test: run the Lake #guard_msgs test suite."
	@echo "make test: run the lake tests and the dynamatic benchmarks (requires make build-exe)."
	@echo "make test-bsv: simulate the dynamatic benchmarks as Bluespec circuits, see benchmarks/dynamatic/bsv."

.PHONY: ci
ci:
	lake build GraphitiCore
	lake build GraphitiProjects

.PHONY: setup
setup:
	lake exe cache get

.PHONY: build
build:
	lake build

.PHONY: build-exe
build-exe: bin/graphiti_oracle
	lake build graphiti graphiti-cfg

bin/graphiti_oracle:
	@mkdir -p bin
	cargo install --git https://github.com/VCA-EPFL/OracleGraphiti --locked --root .

.PHONY: lake-test
lake-test:
	lake test

.PHONY: test
test: lake-test
	$(MAKE) -B -C benchmarks/dynamatic

# Not part of `test`, because it needs bsc and a checkout of bsv-elastic-circuits.
.PHONY: test-bsv
test-bsv:
	$(MAKE) -C benchmarks/dynamatic/bsv
