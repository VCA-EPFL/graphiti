# From the DOT files to simulated results with Bluespec, see README.md.

GRAPHITI_REPO := $(abspath ../../..)
export GRAPHITI_REPO

GRAPHITI ?= $(GRAPHITI_REPO)/.lake/build/bin/graphiti
# Further flags, for example --oracle FILE.
GRAPHITI_FLAGS ?=
# Runs the Python scripts of graphiti; has to accept `--project DIR`.
GRAPHITI_PYTHON ?= uv run
# Checkout of bsv-elastic-circuits.
BSV_COMPONENTS ?= $(GRAPHITI_REPO)/../bsv-elastic-circuits
BSC ?= bsc
BSC_FLAGS ?=
# For gen.py and check.py, which only need the standard library.
PYTHON ?= python3
CFLAGS := -O1 -ffp-contract=off -Wall -Wextra
# Words of a memory, and seconds after which a simulation is killed.
MEM_SIZE ?= 1024
SIM_SECONDS ?= 1800

BENCHMARKS := gsum_single gsum_many matvec gemm mvt
EXTRA := gsum_single_sum
VARIANTS := ooo inorder
DATASETS := mixed uneven special wide

B := build
circuits = $(BENCHMARKS) $(EXTRA)

# The table is also printed when some of the runs could not be made, which then fail.
.PHONY: all
all:
	@$(MAKE) --no-print-directory -k runs; made=$$?; \
	$(PYTHON) check.py $(B) --benchmarks $(BENCHMARKS) --extra $(EXTRA) --variants $(VARIANTS) --datasets $(DATASETS) \
		&& exit $$made

.PHONY: runs
runs: $(foreach v,$(VARIANTS),$(foreach b,$(circuits),$(foreach d,$(DATASETS),$(B)/$(v)/$(b)/$(d).log)))

# `make ooo`, `make gemm`, `make gemm-ooo`, ...
.PHONY: $(VARIANTS) $(circuits)
$(VARIANTS):
	@$(MAKE) --no-print-directory all VARIANTS=$@
$(BENCHMARKS):
	@$(MAKE) --no-print-directory all BENCHMARKS=$@ EXTRA=
$(EXTRA):
	@$(MAKE) --no-print-directory all BENCHMARKS= EXTRA=$@

define shortcut
.PHONY: $(1)-$(2)
$(1)-$(2):
	@$$(MAKE) --no-print-directory $(1) VARIANTS=$(2)
endef
$(foreach b,$(circuits),$(foreach v,$(VARIANTS),$(eval $(call shortcut,$(b),$(v)))))

### Graphs

$(B)/dot/%.dot: ../%.dot
	@mkdir -p $(@D)
	cp $< $@
$(B)/dot/%.json: ../%.json
	@mkdir -p $(@D)
	cp $< $@

# gsum_single returns its loop counter and drops the sum. Here it is the other way round.
$(B)/dot/gsum_single_sum.dot: ../gsum_single.dot
	@mkdir -p $(@D)
	sed -e 's/"branch_0" -> "sink_0"/"branch_0" -> "ret_0"/; t' -e 's/"branch_1" -> "ret_0"/"branch_1" -> "sink_0"/' $< > $@
	test $$(diff $< $@ | grep -c '^>') = 2
$(B)/dot/gsum_single_sum.json: ../gsum_single.json
	@mkdir -p $(@D)
	cp $< $@

### Circuits

flags_ooo :=
flags_inorder := --parse-only

# Name of the package: a derived circuit has the interface of the original one.
package = $(patsubst %_sum,%,$(1))
mids = $$(jq -r '."mux-ids" | join(" ")' $(1))
tags = $$(jq -r '.tags' $(1))
graphiti = $(GRAPHITI) --python "$(GRAPHITI_PYTHON)" --mids $(call mids,$(1).json) --tag-nums $(call tags,$(1).json)

library := $(wildcard $(BSV_COMPONENTS)/Components/*/*.bsv)
empty :=
library_path := $(subst $(empty) ,:,$(sort $(patsubst %/,%,$(dir $(library)))))

# $(call bsc,directory,package,path): compile tb/Tb_package.bsv and link it to directory/sim. check.py reads the schedules.
define bsc
	@mkdir -p $(1)/obj
	($(BSC) -u -sim $(BSC_FLAGS) -show-schedule -suppress-warnings S0028 -bdir $(1)/obj -simdir $(1)/obj -info-dir $(1)/obj \
		-p +:tb:$(3) tb/Tb_$(2).bsv && \
	$(BSC) -sim $(BSC_FLAGS) -bdir $(1)/obj -simdir $(1)/obj -e mkTb_$(2) -o $(1)/sim) > $(1)/bsc.log 2>&1 \
		|| { tail -n 40 $(1)/bsc.log; exit 1; }
endef

# $(1) variant, $(2) benchmark. The old logs go away first, so that they cannot be taken for those of a new circuit.
define circuit
$(B)/$(1)/$(2)/$(call package,$(2)).bsv: $(B)/dot/$(2).dot $(B)/dot/$(2).json $(GRAPHITI)
	@mkdir -p $$(@D); rm -f $$(@D)/*.log
	$$(call graphiti,$(B)/dot/$(2)) $(flags_$(1)) --mem-size $(MEM_SIZE) $(GRAPHITI_FLAGS) --bluespec -o $$@ -- $$<

$(B)/$(1)/$(2)/sim: $(B)/$(1)/$(2)/$(call package,$(2)).bsv $(library) tb/Testbench.bsv tb/Tb_$(call package,$(2)).bsv Makefile
	@rm -f $$(@D)/*.log
	$$(call bsc,$$(@D),$(call package,$(2)),$$(@D):$(library_path))

$(B)/$(1)/$(2)/%.log: $(B)/$(1)/$(2)/sim $(B)/data/$(2)/%/ref.txt
	cd $(B)/data/$(2)/$$* && { timeout $(SIM_SECONDS) $$(abspath $$<); echo "EXIT $$$$?"; } > $$(abspath $$@) 2>&1
endef
$(foreach v,$(VARIANTS),$(foreach b,$(circuits),$(eval $(call circuit,$(v),$(b)))))

### Data and references

$(B)/ref/%: ref/%.c ref/ref.h
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) -o $@ $<
$(B)/ref/gsum_single_sum: ref/gsum_single.c ref/ref.h
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) -DSUM -o $@ $<

define data
$(B)/data/$(1)/$(2)/ref.txt: $(B)/ref/$(1) gen.py
	$(PYTHON) gen.py $(1) $(2) $$(@D) --mem-size $(MEM_SIZE)
	cd $$(@D) && $$(abspath $$<) > ref.txt
endef
$(foreach b,$(circuits),$(foreach d,$(DATASETS),$(eval $(call data,$(b),$(d)))))

### Checks of the harness itself

# The graphs without hardware: compares the C references with interp.py on the original and on the rewritten graphs.
# This tells a wrong graph from wrong hardware.
SEEDS := 1 2
.PHONY: interp
interp: $(foreach b,$(circuits),$(foreach d,$(DATASETS),$(B)/interp/$(b)/$(d).ok))

$(B)/dot/%.ooo.dot: $(B)/dot/%.dot $(B)/dot/%.json $(GRAPHITI)
	$(call graphiti,$(B)/dot/$*) $(GRAPHITI_FLAGS) --bluespec-dot -o $@ -- $<

define interp
$(B)/interp/$(1)/$(2).ok: $(B)/dot/$(1).dot $(B)/dot/$(1).ooo.dot $(B)/data/$(1)/$(2)/ref.txt interp.py
	@mkdir -p $$(@D)
	for dot in $(B)/dot/$(1).dot $(B)/dot/$(1).ooo.dot; do for seed in $(SEEDS); do \
		$(GRAPHITI_PYTHON) --project $(GRAPHITI_REPO) interp.py $$$$dot $(B)/data/$(1)/$(2) --init-merges --seed $$$$seed \
			--tags $$(call tags,$(B)/dot/$(1).json) > $$@.txt && cmp $$@.txt $(B)/data/$(1)/$(2)/ref.txt || exit 1; \
	done; done
	mv $$@.txt $$@
endef
$(foreach b,$(circuits),$(foreach d,$(DATASETS),$(eval $(call interp,$(b),$(d)))))

# Faults in a stand-in circuit that the testbench and check.py have to find. Needs neither graphiti nor the library.
.PHONY: selftest
selftest: $(B)/test/sim $(B)/data/gsum_many/mixed/ref.txt
	$(PYTHON) test/selftest.py $< $(B)/data/gsum_many/mixed $(B)/test/run

$(B)/test/sim: $(wildcard test/*.bsv) tb/Testbench.bsv tb/Tb_gsum_many.bsv Makefile
	$(call bsc,$(@D),gsum_many,test)

.PHONY: clean
clean:
	rm -rf $(B)

.SECONDARY:
.DELETE_ON_ERROR:
