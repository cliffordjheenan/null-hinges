"""Test of the sheet rule at 1/3 with blocks.py. s_S(x) = flat + 2 phi(x) if 4 in S, else flat. phi(x) = f_n(c), n = x4, c = x1 c1 + x2 c2 + x3 c3 in the plane, c1+c2+c3 = 0."""
from blocks import *
import sys
job=sys.argv[1]; kap=float(eval(sys.argv[2])) if len(sys.argv)>2 else 1/3
g,L=flat(kap); r=np.sqrt(2/3); C=r*np.exp(2j*np.pi*np.arange(3)/3); rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 1)
co=rng.normal(size=(9,4))+1j*rng.normal(size=(9,4)); tab=rng.normal(size=(9,40,40)); amp=1.
def phi(x):
    z=x[0]*C[0]+x[1]*C[1]+x[2]*C[2]; n=x[3]%9
    if job=='rule': return amp*sum((co[n,m]*z**(m+2)).real*3.**-(m) for m in range(4))     # z^2..z^5: each the mean of its six neighbours
    return amp*tab[n,(x[0]-x[2])%40,(x[1]-x[2])%40]                                       # any numbers
def field(e,x): return np.array(L[e]+(2*phi(x) if 3 in e else 0)+0j)
nb=[(1,0,0),(0,1,0),(0,0,1),(-1,0,0),(0,-1,0),(0,0,-1)]
for size in (.02,.1,.3,.6):
    amp=1.; pts=[(0,0,0,1),(1,0,0,2),(0,1,-1,3)]
    near=[tuple(np.add(p,(a,b,c,d))) for p in pts for a in(-1,0,1) for b in(-1,0,1) for c in(-1,0,1) for d in(-1,0,1)]
    dm=max(abs(phi(tuple(np.add(p,d+(0,))))-phi(p)) for p in near for d in nb); amp=size/dm
    for p in pts[:2]:
        e,w=equations(lambda S_,x:field(S_,tuple(np.add(x,p)))); i=IX[(0,1,2)]; lap=sum(phi(tuple(np.add(p,d+(0,)))) for d in nb)-6*phi(p)
        print(f'{job} kappa {kap:.3f}: largest step of phi {size}: other 14 equations {abs(np.delete(e,i)).max():.0e}; light edge {e[i].real:+.6e}; sum of neighbours - 6 phi {lap:+.6e}; ratio {(e[i].real/lap if abs(lap)>1e-9 else float("nan")):.6f}; bends: axis error {w:.0e}')
