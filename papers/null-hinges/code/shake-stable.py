"""Every wave the shaken grid allows, for a given pattern in space. A wave is z^t, one step of time per edge. |z| = 1: it only shakes. Any other: it, or its mirror, grows without end.
Sliding is removed exactly: hold the four single edges, divide by the factor that this brings in. What is left is a polynomial in z; all its roots are found."""
import importlib.util, os, math, cmath, random
sp=importlib.util.spec_from_file_location('w',os.path.join(os.path.dirname(os.path.abspath(__file__)),'shake-waves.py')); W=importlib.util.module_from_spec(sp); sp.loader.exec_module(W)
from fractions import Fraction as Fr
def table(c): return {k:float(v) for k,v in W.lin(c).items() if v!=0}
def det(M):
    M=[r[:] for r in M]; n=len(M); d=1
    for i in range(n):
        p=max(range(i,n),key=lambda r:abs(M[r][i]))
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        if d==0: return 0
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for j in range(i,n): M[r][j]-=f*M[i][j]
    return d
def f(R,q,z):
    y=[z*cmath.exp(1j*x) for x in q]; M=[[0j]*15 for _ in range(15)]
    for (a,b,s),v in R.items():
        t=v
        for x,m in zip(y,s): t*=x**m
        M[a][b]+=t
    d=det([r[4:] for r in M[4:]])
    for x in y: d/=(x-1)*(1/x-1)
    return d
def roots(R,q,n=64):
    r0=1.0; sh=cmath.exp(.123j)                                 # points on a circle, turned off the special places
    v=[f(R,q,sh*cmath.exp(2j*math.pi*j/n)) for j in range(n)]
    co=[sum(v[j]*cmath.exp(-2j*math.pi*j*m/n) for j in range(n))/n*sh**(-m) for m in range(-n//2,n//2)]
    big=max(map(abs,co)); on=[i for i,c in enumerate(co) if abs(c)>1e-9*big]; p=co[on[0]:on[-1]+1]; deg=len(p)-1
    noise=max([abs(c) for i,c in enumerate(co) if i<on[0] or i>on[-1]])/big
    x=[(.4+.9j)**i for i in range(deg)]
    for _ in range(3000):
        mv=0
        for i in range(deg):
            t=0
            for c in reversed(p): t=t*x[i]+c
            den=p[-1]
            for j in range(deg):
                if j!=i: den*=x[i]-x[j]
            s=t/den; x[i]-=s; mv=max(mv,abs(s))
        if mv<1e-14: break
    return x,deg,noise
norm=lambda v:[x/math.sqrt(sum(y*y for y in v)) for x in v]
def show(c,qs,label):
    R=table(c); print(label)
    for q in qs:
        x,deg,noise=roots(R,q); off=sorted((max(abs(z),1/abs(z)) for z in x),reverse=True)
        print(f'  size {math.sqrt(sum(a*a for a in q)):.2f}: waves {deg} (noise {noise:.0e}); growing or fading {sum(o>1+1e-5 for o in off)}; most growth in one step {off[0]:.6f}; steady shakes, angle per step:',sorted({round(abs(cmath.phase(z)),4) for z in x if abs(abs(z)-1)<1e-5}))
if __name__=='__main__':
    random.seed(3); qs=[[.3*a for a in norm([3,-1,-1,-1])],[.3*a for a in norm([1,-.3,-1.1,.4])]]
    for s in (1.,2.5,4.):
        v=[random.gauss(0,1) for _ in range(4)]; m=sum(v)/4; qs.append([s*a for a in norm([a-m for a in v])])
    show(Fr(4,3),qs,'ours, c = 4/3'); show(Fr(5,4),qs[:4],'light slower than our walls, c = 5/4'); show(Fr(3,2),qs[:4],'light faster than our walls, c = 3/2'); show(Fr(2),qs[:3],'c = 2')
