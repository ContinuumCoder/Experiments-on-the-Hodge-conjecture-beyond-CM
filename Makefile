PDFLATEX ?= pdflatex
PYTHON ?= python3

BUILD_DIR := build
PAPER_NAMES := mumford-fourfolds generalized-kummer-varieties elliptic-elliptic-surfaces-k3
PAPER_PDFS := $(PAPER_NAMES:%=$(BUILD_DIR)/%.pdf)

.PHONY: all papers check
.DELETE_ON_ERROR:

all: papers

papers: $(PAPER_PDFS)

$(BUILD_DIR):
	mkdir -p "$@"

$(BUILD_DIR)/%.pdf: papers/%.tex | $(BUILD_DIR)
	@for pass in 1 2 3; do \
		$(PDFLATEX) -interaction=nonstopmode -halt-on-error -file-line-error \
			-no-shell-escape -output-directory="$(BUILD_DIR)" "$<" \
			> "$(BUILD_DIR)/$*.stdout" || { cat "$(BUILD_DIR)/$*.stdout"; exit 1; }; \
	done
	@printf '%s\n' "Built $@"

check:
	$(PYTHON) computations/verify_cubic_model.py
	$(PYTHON) computations/verify_intersection_identities.py
