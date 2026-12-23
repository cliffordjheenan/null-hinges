#!/bin/sh
# Builds both editions with Tectonic: paper.pdf (plain) and paper-macmillan.pdf, from one text.
cd "$(dirname "$0")" && python3 plain.py && tectonic -X compile paper.tex && tectonic -X compile paper-macmillan.tex
