# The sheet theorem in d + 2 dimensions: proof, tests, attack

2026-12-23. Theorem 3 of `../paper.tex`; claim C15. Status: derived (written proof; read again by a second session of the same model, not by a person) and tested in exact fractions. The four-dimensional case is `../math/sheet-theorem.md`.

## Statement

Minkowski space of dimension d + 2, d >= 1, metric dy^2 - 2 du dv, y in Euclidean d-space. Slabs, sheets and shifts phi_n as in four dimensions, with: (S1) each slab is triangulated by non-degenerate simplices; (S2) every (d+1)-simplex in a sheet has a null edge; (S3) the join is y -> y, v -> v + phi_n, with phi_n constant on each null line and affine on each simplex of the sheet.
Then each sheet projects onto a triangulation T_n of d-space on which phi_n is piecewise linear, and

1. every Regge equation holds for every phi_n, except those of the null edges in the sheets;
2. the null edge of step l over the vertex i has the left side +-(d!/l) times the integral of grad(phi_n).grad(lambda_i), one sign throughout, with lambda_i the piecewise linear function that is 1 at i and 0 at the other vertices.

So all the equations hold if and only if each phi_n solves the Laplace equation in linear finite elements on its T_n. For d = 1 that means phi_n is affine and spacetime is flat.

## Regge's equations in the form used

A hinge is a d-simplex with edge vectors U_1..U_d from one vertex, Gram matrix G, D = det G, volume |W| = sqrt|D|/d!. The equation of the edge e is the sum over hinges of eps d|W|/ds_e. Let the holonomy be exp(tB), B = *(U_1^...^U_d). B is a generator in the plane normal to the hinge, with eigenvalues 0 (d times) and +-sqrt(D), so B^3 = D B, and eps = t sqrt|D|.
Then eps d|W| = +-(t/(2 d!)) dD, and the equation is: **sum over hinges of t dD/ds_e = 0**. (In four dimensions this D is a quarter of the 16A^2 used there, and t = 8 beta.)

## The null hinge lemma in d + 2 dimensions

*The holonomy is analytic in the squared lengths, t is analytic, t = eps/sqrt|D| off D = 0, and a null hinge fixes t uniquely.* Hypotheses as in four dimensions.

1. One wall: Step 1 of `../math/null-hinge-lemma.md` uses a covector n and two metrics that agree on n = 0, and no dimension.
2. A null hinge: its d-dimensional span contains a null l, and a space-like complement of dimension d - 1. An isometry fixing l acts on l-perp/l, a Euclidean space of dimension d. Fixing the hinge, it fixes d - 1 dimensions there, so it is +-1 on the last one, and +1 because the determinant is 1. So it is a null rotation, with its vector in that last direction: the group exp(tB), with B nilpotent and not zero.
3. Across D = 0: with B^3 = D B, (H - H^-1)/2 = m B with m = t f(t^2 D), f(z^2) = sinh(z)/z. m is analytic, and the t-derivative of t f(t^2 D) is cosh(t sqrt D) = 1 at D = 0. The implicit function theorem gives t.
4. **A null hinge with a null edge U_1 enters the equation of that edge only.** U_1 is orthogonal to the whole hinge, so the first row and column of G vanish. Hence dD = det(G') dG_11, with G' the Gram matrix of the other U's, and G_11 is the squared length of U_1. det G' = ((d-1)! |F|)^2, with F the projection of the hinge along U_1.

## Proof of the theorem

1. **Projection.** A (d+1)-simplex of a sheet has d + 2 vertices. Two lie on one null line, so it projects onto the simplex of the other d and that one, a d-simplex. The d facets that contain the null edge are vertical; the other two project one to one onto the whole d-simplex. So the simplices stand in columns over a triangulation T_n.
2. **Hinges that do not bend.** Not contained in a sheet: inside a flat slab. In a sheet and not vertical: it is one of the two facets of the second kind, both neighbours stand in one column, phi has one gradient alpha there, and the join is the restriction of the isometry y -> y + alpha u', v -> v + alpha.y + |alpha|^2 u'/2 + const. So t = 0.
3. **Vertical hinges** stand over a (d-1)-face F of T_n and contain one null edge, l d_v. By part 4 of the lemma they enter its equation only, with ((d-1)!|F|)^2 t. This is statement 1.
4. **The bend.** The gradients on the two sides of F differ by J_F nu_F. The holonomy is the null rotation with vector J_F nu_F, and B is the generator with vector l (d-1)! |F| nu_F, up to sign. So t l (d-1)!|F| = +-J_F, and the term is +-(d-1)! |F| J_F / l.
5. **Each null edge once.** The column over F is filled by hinges that project onto all of F. Over an interior point of F near i, the hinges with their null edge over i cut out intervals that tend to those null edges, and the others shrink to points. The intervals do not overlap. So a null edge over i is in exactly one hinge over each F that contains i.
6. **The sum.** In one d-simplex s with gradient alpha, the faces times outward normals add to zero, so the faces containing i give -|F_i| alpha.nu_i, F_i the face opposite i. Since grad(lambda_i) = -nu_i |F_i|/(d |s|), this is d |s| alpha.grad(lambda_i). Adding: (d-1)! d / l = d!/l times the integral. QED

For d = 2 this is (1/(2l)) times the cotangent sum, after the change of normalization (factor 1/2 from t dD = 2 beta d(16A^2)).

## Test

`regge_n.py` (full equations from squared lengths, exact fractions) and `test-n.py` (criteria in its header, written before the runs), outputs `runs/`. Irregular stars of one interior vertex from convex hulls of random directions.

| dimension | seeds | hinges at the vertex | other equations | shift | light-like edges |
|---|---|---|---|---|---|
| 3 | 1 | 14 | 12, all exactly 0 | random, size 50 | exactly -1 x (d!/l) x Laplacian |
| 4 | 1 | 150 | 28, all exactly 0 | same | same |
| 5 | 3 | 664, 920, 1048 | 32, 40, 44, all exactly 0 | same | same |
| 6 | 1 | 1895 | 32, all exactly 0 | same | same |

With phi solving the finite-element equation every equation is exactly 0. Controls that failed as they should (dimensions 4 and 5): the plain mean; phi changed at one vertex of a null line (12 to 20 other equations; 4 in dimension 3); a sheet simplex with no null edge (3 or 4 other equations), which hold again when phi is affine on it.

## Attack

- **A failure, explained.** With corners moved from sheet to sheet, dimension 5 seed 1 failed: 10 other equations not zero. Hypothesis written before looking: the move folded blocks of the slab over, against (S1). Count (`runs/fold-*.txt`): 12 of 300 folded there, 0 in the four cases that held. Smaller moves of the same net: 6 folded, fails; 0 folded, 0 folded, exact. So (S1) is needed, and the test had no screen for it. A second net in dimension 4 (`runs/fold-n4-7corners.txt`, added later) had 20 of 140 blocks folded and failed too.
- **Untested:** the control with a neighbouring sheet's weights, run in dimension 4 only (`../math/`); dimension 6 with moved corners and with the controls; nets with more than one interior vertex for d >= 3; dimensions above 6.
- **Not claimed:** the exception for corners on a circle (d = 2) in higher dimensions.
- Read by a second session of the same model, no gap found; not an independent reading. One line of `regge_n.py` was changed after the first runs (a 0/0 case at a wall); the nine runs listed in the table and under "A failure, explained" were then repeated and are identical, line for line.
- **A route without the lemma** (`test-n-angles.py`, prediction in its header): the same nets in dimensions 4, 5 (three) and 6, strong waves, every squared length moved off its value at random by 1e-20 and 1e-30, so that no hinge is null, and ordinary dihedral angles. The other equations tend to 0 and those of the null edges to the exact values, with an error proportional to the move, from both sides of zero volume. The control, phi changed at one vertex of a null line, stays away from 0. The net and the statement are shared with `test-n.py`; the evaluation is not. Outputs `runs/angles-*`.
