# SilicaMine paper --- build rules
#
#   make            build main.pdf (latexmk: pdflatex + bibtex + reruns)
#   make quick      one pdflatex pass (fast syntax check)
#   make clean      remove auxiliary files (keeps main.pdf)
#   make distclean  remove auxiliary files and main.pdf
#   make view       open the built PDF
#
# Requires a TeX distribution shipping IEEEtran.cls, IEEEtran.bst,
# TikZ/PGF, booktabs, listings and amsthm (TeX Live full, MacTeX, or
# Overleaf's default TeX Live image).  No shell-escape is needed.

LATEX     ?= pdflatex
BIBTEX    ?= bibtex
LATEXMK   ?= latexmk
TARGET    ?= main
SRC       := $(TARGET).tex
BIB       := references.bib

.PHONY: all pdf quick clean distclean view

all: pdf

pdf: $(TARGET).pdf

$(TARGET).pdf: $(SRC) $(BIB)
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error $(SRC)

quick:
	$(LATEX) -interaction=nonstopmode -halt-on-error $(SRC)

clean:
	-$(LATEXMK) -c $(SRC)
	rm -f $(TARGET).bbl $(TARGET).blg $(TARGET).aux $(TARGET).out \
	      $(TARGET).log $(TARGET).fls $(TARGET).fdb_latexmk \
	      $(TARGET).synctex.gz $(TARGET).nav $(TARGET).snm

distclean: clean
	rm -f $(TARGET).pdf

view: $(TARGET).pdf
	xdg-open $(TARGET).pdf 2>/dev/null || open $(TARGET).pdf
