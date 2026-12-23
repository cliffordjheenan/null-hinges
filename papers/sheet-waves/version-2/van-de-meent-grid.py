"""Does van de Meent's square grid of light-like defects (arXiv:1106.5380v2, section III) satisfy the Regge equations at finite spacing?

Prediction, written before the first run (2026-12-23). That front has one slope jump across the lines y = const and the opposite one across x = const. As a shift v -> v + phi along the null
direction, phi is piecewise linear with phi = (A x^2 + B y^2)/2 at the grid points (spacings a, b). Triangulate the null hyperplanes with the vertices on the null lines through the grid points:
Kuhn combinatorics with c1 = (a,0), c2 = (0,b), c3 = -(c1+c2). phi = f(x) + g(y) has no fold on the diagonals. By the weights |c| * jump (paper.tex, proof of Theorem 1) the equation of the null
edge is proportional to A + B: zero if and only if A = -B, at every spacing and amplitude; the other fourteen equations are zero for any A, B.
Against: another equation nonzero; the null-edge one nonzero at A = -B; or zero at A != -B (controls).
blocks.py computes the equations from the edge lengths only and uses no formula of the paper. Condition of validity: neighbouring phi differ by less than 1.
Run from this folder: PYTHONDONTWRITEBYTECODE=1 uv run --no-project --with numpy python van-de-meent-grid.py"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')); sys.dont_write_bytecode = True
from blocks import *
def run(a, b, A, B):
    c = np.array([[a, 0.], [0, b], [-a, -b], [0, 0]])
    def phi(x):
        y = np.array(x) @ c; return (A*y[0]**2 + B*y[1]**2)/2 if x[3] == 1 else 0.
    def s(S_, x):
        e = vec(S_); y = e @ c; dv = (e[0]+e[1]+e[2]-e[3])/3; return np.array(y @ y - 2*e[3]*dv + (2*phi(tuple(np.array(x))) if 3 in S_ else 0) + 0j)
    base = (1, -1, 2, 1); r, w = equations(lambda S_, x: s(S_, tuple(np.add(x, base)))); i = IX[(0, 1, 2)]
    step = max(abs(phi(tuple(np.add(base, d))) - phi(base)) for d in ((1,0,0,0), (0,1,0,0), (0,0,1,0), (-1,0,0,0), (0,-1,0,0), (0,0,-1,0)))
    print(f'spacings {a}, {b}; A {A:+.2f}, B {B:+.2f}; largest neighbour step {step:.2f}: other 14 equations {abs(np.delete(r, i)).max():.1e}; null edge {r[i].real:+.3e}', flush=True)
print('opposite densities (that front)'); [run(*t) for t in ((1, 1, .25, -.25), (1, .7, .3, -.3), (.5, .5, .8, -.8))]
print('controls, densities not opposite'); [run(*t) for t in ((1, 1, .3, -.2), (1, 1, .25, -.24), (1, 1, .15, .15))]
