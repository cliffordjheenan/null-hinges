#!/bin/sh
# Builds paper.pdf with Tectonic.
cd "$(dirname "$0")" && tectonic -X compile paper.tex
