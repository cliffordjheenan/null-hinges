"""The width of the strip of light at the focus: one plane wave on the lattice of equilateral triangles (section 3.6 of version 3 of the paper).
Run: python3 strip.py   (standard library only; exact arithmetic in Q(sqrt 3); a few seconds)
Statement: side 1, phi = quadratic at the corners, matrix Q trace-free with det Q = -q^2, light y -> y + g/q with g the slope of the triangle.
The width across the stretched direction e is W = (5c - 4c^3)/sqrt 3 for every beam that holds a whole triangle of each orientation, c the middle one
of the three numbers |cos| of the angles between e and the edges; no beam is wider.
e = (a, b) is not normalized, n = |e|^2, so that sqrt(n) W is in Q(sqrt 3) and is compared exactly.
Marks, written before the first run:
 T1 random directions, q, origins of the quadratic function and beams of whole triangles: the width is W exactly, no exception
 T2 the light of each triangle lies in the strip of width W about the line through the shifted origin; each triangle has a corner on its edge
 T3 the least and greatest W over a grid of directions are 1 and 5 sqrt5/9, and ten values computed before the formula was known are on it (floating point, 1e-6)
 T4 closed discs of radius 2/sqrt3 hold a whole triangle of each orientation (floating point, random centres); some of radius 1.0 do not
 Controls: C1 trace not zero: the formula fails.  C2 another lattice, trace zero: the formula fails, but the width is the same for all q and beams.
           C3 the smooth slope Qy: width 0.  C4 at nine tenths of the distance: the width grows with the beam."""
from fractions import Fraction as F
import math, random
random.seed(24121)
class S:  # x + y sqrt3
    __slots__=("x","y")
    def __init__(s,x,y=0): s.x=F(x); s.y=F(y)
    def __add__(s,o): o=o if isinstance(o,S) else S(o); return S(s.x+o.x,s.y+o.y)
    __radd__=__add__
    def __neg__(s): return S(-s.x,-s.y)
    def __sub__(s,o): return s+(-(o if isinstance(o,S) else S(o)))
    def __rsub__(s,o): return S(o)-s
    def __mul__(s,o): o=o if isinstance(o,S) else S(o); return S(s.x*o.x+3*s.y*o.y,s.x*o.y+s.y*o.x)
    __rmul__=__mul__
    def inv(s): d=s.x*s.x-3*s.y*s.y; return S(s.x/d,-s.y/d)
    def __truediv__(s,o): return s*(o if isinstance(o,S) else S(o)).inv()
    def sign(s):
        a,b=s.x,s.y
        if a>=0 and b>=0: return int(a>0 or b>0)
        if a<=0 and b<=0: return -1
        t=a*a-3*b*b; return (1 if t>0 else -1) if a>0 else (-1 if t>0 else 1)
    def __lt__(s,o): return (s-o).sign()<0
    def __eq__(s,o): return (s-o).sign()==0
    def __float__(s): return float(s.x)+float(s.y)*math.sqrt(3)
r3=S(0,1); half=F(1,2)
dot=lambda a,b:a[0]*b[0]+a[1]*b[1]
EQ=((S(1),S(0)),(S(half),r3*half))
def tri(L,i,j,up):
    P=lambda a,b:(L[0][0]*a+L[1][0]*b,L[0][1]*a+L[1][1]*b)
    return (P(i,j),P(i+1,j),P(i,j+1)) if up else (P(i+1,j+1),P(i,j+1),P(i+1,j))
def matrix(e,q,t=0):  # +q along e, -q across, plus t times the identity
    n=dot(e,e); m=lambda x,y,k:q*(2*e[x]*e[y]/n-k)+t*k
    return m(0,0,1),m(0,1,0),m(1,1,1)
def slope(T,Q,o,lin=False):
    def phi(p): x,y=p[0]-o[0],p[1]-o[1]; return half*(Q[0]*x*x+2*Q[1]*x*y+Q[2]*y*y)
    p,a,b=T; u=(a[0]-p[0],a[1]-p[1]); v=(b[0]-p[0],b[1]-p[1]); du,dv=phi(a)-phi(p),phi(b)-phi(p); D=u[0]*v[1]-u[1]*v[0]
    return ((du*v[1]-dv*u[1])/D,(dv*u[0]-du*v[0])/D)
def heights(T,Q,e,s,o,smooth=False):  # f.(y + s g) less f.o at the three corners, f = (-b, a) not normalized
    f=(-e[1],e[0]); g=slope(T,Q,o); out=[]
    for z in T:
        if smooth: x,y=z[0]-o[0],z[1]-o[1]; g=(Q[0]*x+Q[1]*y,Q[1]*x+Q[2]*y)
        out.append(dot(f,(z[0]-o[0]+s*g[0],z[1]-o[1]+s*g[1])))
    return out
def formula(e):  # sqrt(n) W
    n=dot(e,e); edges=[(S(1),S(0)),(S(half),r3*half),(S(-half),r3*half)]
    c=sorted((x if x.sign()>=0 else -x) for x in (dot(e,k) for k in edges))[1]   # sqrt(n) c
    return (5*c-4*c*c*c/n)/r3
rnd=lambda k=9:F(random.randint(-k,k),random.randint(1,5))
def direction():
    while True:
        e=(S(rnd(),rnd()),S(rnd(),rnd()))
        if dot(e,e).sign()>0: return e
def beam(k=9): # whole triangles at random places, both orientations at least once
    return [(random.randint(-30,30),random.randint(-30,30),u) for u in [True,False]+[random.random()<.5 for _ in range(k)]]
def width(L,Q,e,s,o,B,smooth=False): h=[x for b in B for x in heights(tri(L,*b),Q,e,s,o,smooth)]; return max(h)-min(h)
if __name__=="__main__":
    N=400; bad=out=corner=0
    for _ in range(N):
        e=direction(); q=F(random.randint(1,40),random.randint(1,20)); o=(S(rnd(),rnd()),S(rnd(),rnd())); Q=matrix(e,q); W=formula(e); B=beam()
        bad+=not width(EQ,Q,e,1/q,o,B)==W
        for b in B:
            m=max((x if x.sign()>=0 else -x) for x in heights(tri(EQ,*b),Q,e,1/q,o)); out+=W*half<m; corner+=not m==W*half
    print("T1 width not W in",bad,"of",N,"beams"); print("T2 triangles beyond the strip",out,"; without a corner on its edge",corner)
    w=lambda deg:(lambda c:(5*c-4*c**3)/math.sqrt(3))(sorted(abs(math.cos(math.radians(deg-k))) for k in (0,60,120))[1])
    g=[w(k/1000) for k in range(180001)]; print("T3 least",round(min(g),9),"greatest",round(max(g),9),"5 sqrt5/9 =",round(5*math.sqrt(5)/9,9),"at",round(g[:30001].index(max(g[:30001]))/1000,3),"degrees")
    first={0:1.154701,5:1.219987,10:1.242227,15:1.224745,20:1.173227,25:1.095305,30:1.0,45:1.224745,60:1.154701,90:1.0}
    print("   earlier values off the formula:",sum(abs(w(k)-v)>1e-6 for k,v in first.items()),"of",len(first))
    def holds(x,y,r,up): return any(all(math.hypot(float(p[0])-x,float(p[1])-y)<=r+1e-12 for p in t) for t in TT[up])
    TT={u:[tri(EQ,i,j,u) for i in range(-5,6) for j in range(-5,6)] for u in (True,False)}
    c=[(random.uniform(-.5,1),random.uniform(-.5,1)) for _ in range(400)]
    for r in (2/math.sqrt(3),1.0): print(f"T4 discs of radius {r:.4f} without a whole triangle of each orientation:",sum(not(holds(x,y,r,True) and holds(x,y,r,False)) for x,y in c),"of 400")
    c1=0
    for _ in range(60):
        e=direction(); q=F(random.randint(2,9)); t=F(random.choice((-1,1)),2); Q=matrix(e,q,t); c1+=not width(EQ,Q,e,1/(q-t),(S(0),S(0)),beam())==formula(e)
    print("C1 trace not zero: formula fails in",c1,"of 60")
    c2=same=0
    for _ in range(60):
        L=((S(1),S(0)),(S(F(random.randint(-3,3),7)),S(F(random.randint(4,9),6)))); e=direction(); v=[]
        for _ in range(4): q=F(random.randint(1,20),random.randint(1,9)); v.append(width(L,matrix(e,q),e,1/q,(S(rnd()),S(rnd())),beam()))
        same+=all(x==v[0] for x in v); c2+=not v[0]==formula(e)
    print("C2 other lattices, trace zero: formula fails in",c2,"of 60 ; width the same for four q and beams in",same,"of 60")
    e=direction(); print("C3 smooth slope: width",float(width(EQ,matrix(e,F(2)),e,F(1,2),(S(0),S(0)),beam(),True)))
    e=(S(1),S(0)); print("C4 at 0.9/q, blocks of 5, 10, 20:",[round(float(width(EQ,matrix(e,F(1)),e,F(9,10),(S(0),S(0)),[(i,j,u) for i in range(k) for j in range(k) for u in (True,False)])),3) for k in (5,10,20)])
