# The sheet theorem

2026-12-23. Theorem 2 and section 3.3 of `../paper.tex`; claims C14 and C16. "Version 1" is `../../paper.tex`. Status: derived (written proof; read again by a second session of the same model, not by a person) and tested in exact fractions (`test-sheets.py`, `test-sheets-2.py`, `test-sheets-3.py`; outputs `runs/s1-*`, `s2-*`, `s3*`). The refutation criteria are in the scripts' headers, written before the runs.
Uses the null hinge lemma (`null-hinge-lemma.md`).

## Setting

Minkowski space with metric dy^2 - 2 du dv, y in the Euclidean plane. The slab S_n is n <= u <= n + 1; its two boundary hyperplanes are null, with null direction v. A **sheet** is the hyperplane where two slabs are glued.

(S1) Each slab is triangulated by non-degenerate 4-simplices. Vertices inside a slab are allowed, and change nothing.
(S2) **Every tetrahedron in a sheet has a null edge**, that is, two of its vertices lie on one null line.
(S3) The top of S_(n-1) is glued to the bottom of S_n by y -> y, v -> v + phi_n, matching the two triangulations, with phi_n constant along each null line and affine on each tetrahedron.

By (S2) and (S3) the sheet projects along v onto a triangulation T_n of the plane, and phi_n is a function linear on each triangle of T_n (Step 1). T_n, its corners p_i, the heights of the vertices along the null lines, and phi_n may all differ from sheet to sheet.

## Theorem

1. Every Regge equation holds, for every phi_n, except those of the null edges in the sheets.
2. Let e be a null edge over the corner i of T_n, and l its step in v. The left side of its equation is, up to one overall sign,
       (1/(2 l)) sum_j (cot a_ij + cot b_ij) (phi_n(j) - phi_n(i)),
   over the neighbours j of i in T_n, with a_ij, b_ij the angles opposite the edge ij in its two triangles.
So all Regge equations hold if and only if every phi_n satisfies the finite-element (cotangent) Laplace equation of its own T_n at every corner. No equation joins two sheets, no bound on phi_n is needed, and angles may be obtuse (negative weights).

## Proof

**Step 1, projection.** A tetrahedron with a null edge over i and two further vertices projects onto a triangle ijk. (If it also projected to a segment it would be degenerate.) Two of its faces contain the null edge and are vertical. The other two project one to one onto ijk, and the next tetrahedron across either of these also projects onto ijk.
So the tetrahedra over ijk fill the column over it, and the columns give a triangulation of the plane. phi_n is constant along v and affine on each tetrahedron, so it is linear on ijk.

**Step 2, hinges that cannot bend.** A hinge not contained in a sheet has its interior inside one slab, which is flat: beta = 0. A hinge in a sheet that is not vertical projects one to one onto a triangle ijk, and the two tetrahedra of the sheet that meet there lie in the same column. Near it the gluing is v -> v + alpha.y + const
with one vector alpha. This is the restriction to the sheet of the isometry
    N(alpha):  y -> y + alpha u',  v -> v + alpha.y + |alpha|^2 u'/2 + const,  u' = u - n,
so a neighbourhood of the hinge's interior is flat: beta = 0.

**Step 3, vertical hinges.** The others contain a null edge and lie over an edge c = ij of T_n. Their squared sides are |c|^2, |c|^2, 0. By part 4 of the null hinge lemma they enter the equation of their null edge, with factor 4|c|^2 beta, and no other. With Step 2 this is statement 1.

**Step 4, the bend.** Let alpha, alpha' be the gradients of phi_n on the two sides of c. They agree along c, so alpha' - alpha = J_c nu, with nu the unit normal to c in the plane. The holonomy is N(J_c nu), whose generator sends d_u to J_c nu and nu to J_c d_v.
For U = l d_v and V over c, *(U^V) is the same generator with l|c| in place of J_c, up to sign. By part 2 of the lemma, 8 beta l |c| = +-J_c, with one sign for all.

**Step 5, the sum.** The strip over the plane edge ij is cut into triangles, each with one null edge, over i or over j. So a null edge over i lies in exactly one hinge over each plane edge at i. Its left side is the sum over j of 4|c|^2 beta = +-(1/(2l)) sum_j |c_ij| J_ij.
In a triangle ijk with gradient alpha, the edges ij and ik contribute alpha.(|c_ij| nu_ij + |c_ik| nu_ik) with outward normals. The three edges times their outward normals add to zero, so this is -|c_jk| alpha.nu_jk = 2 (area) alpha.grad(lambda_i), with lambda_i the linear function that is 1 at i and 0 at j and k. For linear functions on a triangle this is
    cot(k)(phi_i - phi_j) + cot(j)(phi_i - phi_k).
Adding the triangles at i gives statement 2. QED

The sum in Step 5 is the integral of grad(phi).grad(lambda_i), so the equation is that of linear finite elements. The cotangent form is standard (Pinkall and Polthier, Experiment. Math. 2, 15 (1993)).

## How the slab may be cut

- The theorem asks nothing of the cut inside the slab beyond (S1). What decides is the cut of the **sheet**, (S2).
- For squared lengths given beforehand (a fixed abstract triangulation, with phi put in afterwards) one must also know that the simplices stay non-degenerate. If every **4-simplex** has a null edge, its determinant does not contain v at all, and there is no bound on phi: this is the staircase cut of triangle x interval x interval.
  The Kuhn cut has simplices with no null edge, and there the bound 1 + phi(x') - phi(x) > 0 is needed. At steps up to 3 the Kuhn case fails (17 other equations not zero), while the staircase holds at steps up to 178.

## Where it fails

Let one tetrahedron of a sheet have no null edge. It then lies over a plane quadrilateral ABCD, with one diagonal below and the other above. With sum c_i = 0 and sum c_i p_i = 0, the gluing multiplies its null direction by r = 1 + (sum c_i phi_i)/(sum c_i v_i), a boost, and its four space-like faces bend by +-log r. Since dA/ds_e = cot(opposite angle)/4,
the equation of the diagonal AC has left side +-(1/2) log r (cot B + cot D), and that of the side AB has +-(1/2) log r (cot ACB - cot ADB). So, for one such tetrahedron on its own, statement 1 fails **unless** phi is affine on ABCD, or **A, B, C, D lie on one circle**. In the circle case all the equations tested still hold with r not 1 (test Q), and the null edges on the two sides
give the same Laplace equation, since the diagonal's weight is zero. Two or more such tetrahedra sharing edges were not studied.
Statement 1 also fails if phi changes along a null line (control: 10 to 16 equations fail).

## Its cases

- **Version 1's Theorem 1.** T_n is the equilateral lattice: all weights equal, so phi is the mean of its six neighbours.
- **Version 1's Theorem 3** (homogeneous sheets) is also a case. The corners p_i(n) = P_n c_i change from sheet to sheet and phi_n is the quadratic form (1/2) J_n. By h^-1 = (1/2A) sum_a cot(theta_a) c_a c_a (sum over the three edges of a triangle), the equation is tr(h_n^-1 J_n) = 0. So those two theorems become one.
- **Van de Meent's front** (arXiv:1106.5380v2): the rectangular grid there is a T_n with right angles. The weight of a diagonal is cot 90 + cot 90 = 0 and the sides carry the rest, so the equation is the balance of positive and negative densities imposed there (`../van-de-meent-grid.py`).

## Test

`regge.py` has the full Regge equations from squared lengths, in exact fractions, for any triangulation. It uses no formula of the theorem and no code of the paper.

- Six irregular nets (5, 6 and 8 neighbours at the centre; angles up to 149 degrees; smallest cotangent sum -0.78), random phi of size 1 and 100: 69 to 81 other equations each, **all exactly 0**. Ratio to the cotangent sum: exactly 1/2, at all six null edges.
- Cotangent-harmonic phi of size 30: all null edges exactly 0.
- One net with an angle of 177.7 degrees and a weight of -23.75 (`test-sheets-4.py`): the same, 47 other equations exactly 0.
- Corners moved from sheet to sheet (three nets): the same, with each sheet's own cotangents.
- Arbitrary heights: left side x l / cotangent sum = 1/2 exactly.
- Controls that failed as they should: the plain mean of the neighbours; phi harmonic for the neighbouring sheet's net; phi changing along the null line; Kuhn steps up to 3; the quadrilateral off the circle, at the predicted size (ratio 0.500000000000).

## What went wrong on the way

- I had written that moving one corner of one sheet breaks "the other equations". It breaks only the null edges' equations. That is why the corners may differ from sheet to sheet, a stronger theorem than the one first written.
- The header of `test-sheets.py` says its obtuse nets have angles near 180 degrees. They reach 149 (`check-small.py`); hence the fourth test.
- I had written that the constant 1/2 does not depend on the heights. It is 1/(2l). Corrected once; first run in `runs/first-s3.txt`. No solution changes.

## Is it known

Web searches in general terms found no statement of it. The ingredients are known: cut and paste along a null hyperplane (Penrose), light-like defects (van de Meent; Wieland), the junction conditions on a null hypersurface (Clarke and Dray, as quoted by Wainwright and Williams, gr-qc/0405031, section 5.2; the original not read), the cotangent formula. What we have not found stated is that Regge's equations on such a triangulation **are** the finite-element Laplace equation. A specialist
could call it expected; the claim to make is "to our knowledge", for the exact statement and its proof.
