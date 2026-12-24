# Version 3: Exact gravitational waves in Regge calculus from the finite-element Laplace equation

Clifford James Heenan. DOI [10.5281/zenodo.25609944](https://doi.org/10.5281/zenodo.25609944); for all versions, [10.5281/zenodo.25554145](https://doi.org/10.5281/zenodo.25554145). `paper.pdf` is the paper, `paper.tex` its source (`tectonic -X compile paper.tex`; it reads `light-figure.tex`, Figure 2, made by `../version-3-programs/focusing/light_figure.py`). `paper-macmillan.pdf` is the same text set as a book of the 1870s: `python3 macmillan.py`, then `tectonic -X compile paper-macmillan.tex -Z search-path=..`. `paper.json` holds the title, author and abstract. Not peer reviewed, and not yet read by a person who works in the field.

**New in version 3:** what the waves do to light, at one sheet (section 3.5) and through many (section 3.6), with the exact width of the strip of light behind one wave on the regular lattice and a figure of it (Figure 2), claims C19 to C26 in `claims.md` at the repository's root; and one more step in the proof of Lemma 1, the exclusion of the second sign near a null hinge. Versions 1 and 2 are in the folders `..` and `../version-2/`.

Made with Claude, Anthropic's AI model, under the author's direction; the paper's Acknowledgements say for what. The same model wrote the proofs and the programs.

**Programs.** For sections 3.5 and 3.6, and the Lean files: `../version-3-programs/`. For everything else: `../version-2/`, whose README says which program belongs to which part. Its section numbers and those of version 3 agree; the statements after Theorem 3 have moved on by two: Corollaries 4 to 6, Lemma 7 and Theorem 8 there are Corollaries 6 to 8, Lemma 9 and Theorem 10 here.

Text under CC BY 4.0, programs under MIT.
