# Programs and Lean files for version 3 of the second paper

For "Exact gravitational waves in Regge calculus from the finite-element Laplace equation", version 3, sections 3.5 and 3.6 and a part of Lemma 1. The paper is in `../version-3/` and at [10.5281/zenodo.25554145](https://doi.org/10.5281/zenodo.25554145), which always leads to its newest version. The programs for the rest of the paper are in `../version-2/`.

Made with Claude, Anthropic's AI model, under the author's direction. Not peer reviewed.

## Focusing (`focusing/`)

Python 3.9 or later with numpy; a few seconds each, `strip.py` about half a minute, `signature.py` about a minute.

| In the paper | Command | Stored output |
|---|---|---|
| Proposition 4, one sheet | `python3 focus.py` | `focus.txt` |
| Proposition 4 (b), the signature of the area form, exact; Theorem 5 (d), the bound reached for q = 3/5 | `python3 signature.py` | `signature.txt` |
| Theorem 5, many sheets | `python3 many.py` | `many.txt` |
| Section 3.6, the width W of the strip on the lattice of equilateral triangles, exact | `python3 strip.py` | `strip.txt` |
| Figure 2 | `python3 light_figure.py` | `../../version-3/light-figure.tex` |

What each test would count as a failure is at the head of each program and was written before the run. `many-first-run.txt` is a run that failed: the equations seemed to have a solution with tr Q = 0.3, where the theorem says there is none (its first line, second number). The program mixed up two copies of a corner at the edge of the repeating cell. It was mended.

## Lean (`lean/`)

Lean 4.36.0 with Mathlib v4.36.0: `sh check.sh <folder of a Lake project that has Mathlib built>`.

| File | In the paper | Main statement | Output |
|---|---|---|---|
| `Wall.lean` | Lemma 1, one wall: exactly one transport keeps orientation, null walls included, and it is analytic | `one_wall`, `transport_analytic` | `wall.txt` |
| `ZeroArea.lean` | Lemma 1, a null hinge; across zero area; part (d) | `null_unique`, `hinge_analytic`, `null_hinge_counts` | `zero-area.txt` |
| `NoFlip.lean` | Lemma 1, part (b) near a null hinge, with the second sign excluded | `beta_analytic` | `no-flip.txt` |
| `WallForm.lean` | Lemma 1, one wall: two metrics that agree on the wall n = 0 differ by n q + q n, for exactly one q | `metrics_differ` | `wall-form.txt` |
| `Focus.lean` | equation (10); Proposition 4 (a); the last step in the proof of Proposition 4 (b), with the signature of the form as a hypothesis | `triangle_identity`, `patch_area`, `equation_iff`, `negative_of_orthogonal` | `focus.txt` |
| `ManySheets.lean` | Theorem 5, for the matrix M: concavity within a slab; the bound in (d); an example with q = 3/5 that reaches it | `root_concave`, `focus`, `sharp_ok`, `sharp_first` | `many-sheets.txt` |
| `Strip.lean` | section 3.6, the width W of the strip, for side 1 and chi from 0 to 30 degrees, and its least and greatest values | `slope`, `strip`, `width_eq`, `range` | `strip.txt` |

No `sorry`; the axioms are Lean's usual three (propext, Classical.choice, Quot.sound). The files `*control.txt` are the messages Lean gives when one sign in the hypotheses or formulas is changed on purpose: the proofs then stop.

**Not covered:** in Lemma 1, that the holonomy is the product of the walls' transports (part (a)); that beta is the deficit angle over 16 times the area where the hinge is not null; part (c). Theorem 2, apart from equation (10), and Theorem 3. In Proposition 4 (b), the signature and the sentence on Delaunay triangulations; part (c). In Theorem 5, parts (a), (b) and (e), that is, also that the light follows M. For the width of the strip, that every direction can be brought to chi between 0 and 30 degrees by the symmetry of the lattice, and the sentence on discs. No theorem of the paper is covered as a whole. The Lean statements were compared with the paper by reading, by the same AI model that wrote both. The paper rests on its written proofs, not on these files.

Text under CC BY 4.0, programs and Lean files under MIT.
