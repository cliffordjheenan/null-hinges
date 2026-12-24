# Null hinges and exact waves in Regge calculus

Regge calculus builds spacetime from flat blocks. On the usual grid the two polarizations of a gravitational wave travel at slightly different speeds. Two papers study one tilt of the flat
background, kappa = 1/3, where some of the grid's triangles lie along light rays and have zero area.

1. **Null hinges and the vanishing of leading-order graviton birefringence in Regge calculus** (v0.1): the difference vanishes at leading order in every direction. It leaves the reason open.
2. **Exact gravitational waves in Regge calculus from the finite-element Laplace equation** (version 3, new in v0.4): cut flat spacetime along light-like sheets and join the pieces again with a shift. If every block of a sheet has a light-like edge, all the equations of Regge calculus come down to one linear equation on each sheet, on any net and for strong waves. From these waves comes a reason for the first result. New in version 3 is what the waves do to light: the equation at a corner says that a wave does not focus the light round it at first order, and a succession of such waves, each a plane wave on average, gathers parallel light as a whole to a strip within a distance that is bounded. DOI [10.5281/zenodo.25554145](https://doi.org/10.5281/zenodo.25554145), always the newest version there.
   Version 1, *Exact gravitational waves in Regge calculus on a lattice with null hyperplanes*, is kept as it was. **It was wrong on one point:** it drew a contrast with M. van de Meent's wave front of 2011, which in fact solves the same equations exactly. Versions 2 and 3 correct this.

Clifford James Heenan, ORCID [0009-0002-6449-3302](https://orcid.org/0009-0002-6449-3302).

**Release v0.4.1**, with version 3 of the second paper and its DOI. Not peer reviewed, and not yet read by a person who works in the field. Corrections are welcome: please open an issue.

- `papers/null-hinges/paper.pdf` and `papers/sheet-waves/version-3/paper.pdf` -- the papers (`papers/sheet-waves/paper.pdf` is version 1, `papers/sheet-waves/version-2/paper.pdf` version 2); each folder holds the source, the scripts and the output of their runs, with a README on running them
- `papers/sheet-waves/version-3-programs/` -- programs and Lean files for what is new in version 3 (how the waves focus light); the programs for the rest of it are in `papers/sheet-waves/version-2/`
- `claims.md` -- the twenty-six claims, each with its status and evidence; C19 to C26 are new
- `review/attack.md`, `review/sheet-waves-attack.md` -- attempts to break the results of the first paper and of version 1 of the second, and `papers/sheet-waves/version-2/math/attack.md`, of version 2, by the same AI model that wrote them; not independent reviews
- `AI-DISCLOSURE.md` -- how the work was made

That the published formula for the splitting has a zero at 1/3 was noted first by J. Washburn and E. Allahyarov, on whose work this builds. The nearest work to the exact waves is M. van de Meent's (arXiv:1106.5380). No single reason is known for the formula's three zeros, 0, 1/5 and 1/3.

## Licence

Code under the MIT licence (`LICENSE`); the papers and other writing under Creative Commons Attribution 4.0 (`papers/LICENSE.md`). How to cite: `CITATION.cff`.
