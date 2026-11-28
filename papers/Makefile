# Build all four SilicaMine papers.
#
#   make            build every paper (latexmk: pdflatex + bibtex + reruns)
#   make check      run the shared consistency checker on all papers
#   make clean      remove auxiliary files from every paper
#   make distclean  also remove the PDFs
#
# Requires a TeX distribution with IEEEtran.cls, IEEEtran.bst, TikZ/PGF,
# booktabs, listings and amsthm (TeX Live full, MacTeX, or Overleaf).

PAPERS := mxfp8-accelerator approx-refinement protocol-library agent-audit

.PHONY: all check clean distclean $(PAPERS)

all: $(PAPERS)

$(PAPERS):
	$(MAKE) -C $@ pdf

check:
	python3 check_papers.py

clean:
	@for p in $(PAPERS); do $(MAKE) -C $$p clean; done

distclean:
	@for p in $(PAPERS); do $(MAKE) -C $$p distclean; done
