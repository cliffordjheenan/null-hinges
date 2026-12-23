"""Attack on the draft's hand steps, 2026-12-23. New code except blocks.py (full equations) where named. Each line: what must hold; NULL lines must fail."""
import sys,os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import numpy as np, sympy as sp, itertools as I
from blocks import equations,flat,S,IX,vec,hessian,HINGES,beta
rng=np.random.default_rng(11); r=np.sqrt(2/3); c=np.array([[r*np.cos(t),r*np.sin(t)] for t in 2*np.pi*np.arange(3)/3]); g,L=flat(1/3)
def pos(x): y=x[0]*c[0]+x[1]*c[1]+x[2]*c[2]; return np.array([x[3],*y,(x[0]+x[1]+x[2]-x[3])/3])
def nb(x,y): z=np.subtract(y,x)[:3]; return tuple(z-z.min())
# a determinant factor, all 24 orders, random phi on the plane points
bad=0
for o in I.permutations(range(4)):
    ph={}; f=lambda x:ph.setdefault((x[0]-x[2],x[1]-x[2]),rng.uniform(-.4,.4)); X=[np.zeros(4,int)]
    for i in o: X.append(X[-1]+np.eye(4,dtype=int)[i])
    A=[pos(x) for x in X]; B=[a+np.array([0,0,0,f(x) if x[3]==0 else 0]) for a,x in zip(A,X)]
    low=[x for x in X if x[3]==0]; want=1 if len(low) in(1,4) else 1+f(low[-1])-f(low[0]); d=lambda q:np.linalg.det([q[i+1]-q[i] for i in range(4)]); bad+=abs(d(B)/d(A)-want)>1e-12
print('a determinants: wrong orders',bad,'of 24')
# c identity (11), random triangle, exact
v=sp.symbols('v0:4',positive=True); c1=sp.Matrix(v[:2]); c2=sp.Matrix(v[2:]); c3=-c1-c2; hm=sp.Matrix(2,2,[3,1,1,2]); n2=lambda x:(x.T*hm*x)[0]; ar2=hm.det()*sp.Matrix.hstack(c1,c2).det()**2/4
R=-(n2(c1)*(c2*c3.T+c3*c2.T)+n2(c2)*(c1*c3.T+c3*c1.T)+n2(c3)*(c1*c2.T+c2*c1.T))/(8*ar2); print('c identity (11):',sp.simplify(R-hm.inv())==sp.zeros(2,2))
# h powers y^m
C=[complex(*z) for z in c]; N=C+[-z for z in C]; print('h  y^m mean of neighbours, m=1..7:',[bool(abs(sum((z0+d)**m for d in N)/6-z0**m)<1e-10) for z0 in [1.3+.7j] for m in range(1,8)])
# f Theorem 3 exactly as printed: s_{K4} = M(c_K,c_K) - (2/3)(|K|-1), M h^-1 M = h'
def sq(X): d=np.sqrt(np.linalg.det(X)); return (X+d*np.eye(2))/np.sqrt(np.trace(X)+2*d)
def chain(shapes,wrong=0):
    t=[np.sqrt(np.trace(np.linalg.solve(shapes[n],shapes[n+1]))+2) for n in range(len(shapes)-1)]; s=[1.,1.01]
    for n in range(1,len(shapes)-1): s.append((4*s[n]-t[n-1]*s[n-1])/t[n]+wrong)
    return [a*a*b for a,b in zip(s,shapes)],s
sh=[]
for n in range(7): a,b=rng.uniform(-.3,.3,2); w,V=np.linalg.eigh(np.array([[a,b],[b,-a]])); sh.append(V@np.diag(np.exp(w))@V.T)
for wrong in (0,.01):
    h,sg=chain(sh,wrong)
    def s(K,x):
        n=min(max(x[3],0),6); d=sum((c[i] for i in K if i<3),np.zeros(2))
        if 3 not in K: return np.array(d@h[n]@d+0j)
        M=h[n]@sq(np.linalg.solve(h[n],h[min(n+1,6)])); return np.array(d@M@d-2/3*(len(K)-2)+0j)
    print('f Theorem 3 as printed' if not wrong else 'f NULL, sizes off the rule by 0.01','largest left side %.0e'%max(abs(equations(lambda K,x:s(K,(*x[:3],x[3]+n)))[0]).max() for n in(2,3,4)),'sizes',np.round(sg,3))
# e continuity through null: beta of all hinges, strong solution, lengths shaken by eps
ph=lambda x:(lambda z:.15*(z**2).real+.05*(z**3).imag)(x[0]*C[0]+x[1]*C[1]+x[2]*C[2])*np.cos(x[3]); sh1={}
def f(K,x,e): return np.array(L[K]+(2*ph(x) if 3 in K else 0)+e*sh1.setdefault((K,tuple(int(i) for i in x)),rng.normal())+0j)
b=lambda e:np.array([beta(p,q,ring,lambda K,x:f(K,x,e),(0,0,0,1))[0] for p,q,ring in HINGES]); b0=b(0)
print('e continuity of beta through null hinges, change for shakes 1e-3..1e-6 (both signs):',['%.0e'%abs(b(e)-b0).max() for e in(1e-3,-1e-3,1e-4,-1e-4,1e-5,-1e-5,1e-6)])
