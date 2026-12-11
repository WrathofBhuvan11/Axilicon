#!/usr/bin/env bash
# Build the logo variants from logo.tex: PDF (paper), SVG and PNG (README).
# Needs pdflatex (with TikZ) and pdftocairo (poppler).
set -e
cd "$(dirname "$0")"
build() {  # name variant lockup
  pdflatex -interaction=nonstopmode -jobname="$1" "\\def\\variant{$2}\\def\\lockup{$3}\\input{logo.tex}" > /dev/null
  pdftocairo -svg "$1.pdf" "$1.svg"
  pdftocairo -png -transp -r 300 -singlefile "$1.pdf" "$1"
}
build axilicon-mark       light 0
build axilicon-mark-dark  dark  0
build axilicon            light 1
build axilicon-dark       dark  1
rm -f ./*.aux ./*.log
echo "built: $(ls ./*.svg | tr '\n' ' ')"
