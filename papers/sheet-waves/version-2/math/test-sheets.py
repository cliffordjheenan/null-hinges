"""TEST OF THE SHEET THEOREM, 2026-12-23.  STATEMENT UNDER TEST. A triangulated plane, any corners p_i, any function phi_n(i). Sheet n: the light-like hyperplane u = n, vertices (i,m) at p_i, height
v = m + w_i. Slab n: seen from above, the vertices of sheet n are moved v -> v + phi_n(i). Then (A) every equation but those of the light-like edges holds for every phi; (B) the light-like edge over i in sheet n
has left side = K * sum_j (cot a_ij + cot b_ij)(phi_n(j) - phi_n(i)), one constant K for all vertices, plane triangulations and sheets, sign included; (C) if every 4-simplex of the slab has a light-like edge
(staircase cut) there is NO bound on phi; with the Kuhn cut the bound is 1 + phi(x') - phi(x) > 0.
WHAT WOULD REFUTE IT (written before the first run): (A) one other equation not exactly zero; (B) a ratio that differs between two vertices; (C) a staircase case that fails at a large step.
CONTROLS THAT MUST FAIL: phi equal to the plain mean of its neighbours on an irregular net; phi that changes along the light-like line; one corner of one sheet moved in the plane; Kuhn cut with a step above 1.
PRE-RUN BLOCK  quantity: left sides, exact fractions (criterion: equal to 0, and equal ratios). noise: none (floats appear only if a non-null bend is nonzero, i.e. on failure).
inputs: rational corners and phi. independence: regge.py knows lengths only; the cotangents are computed from the corners. null: random phi gives nonzero (B). inference: any failure kills that clause as worded."""
import random, sys
from regge import *
from itertools import permutations
def staircase(tris,ms,ns):
    out=[]
    for t in tris:
        t=sorted(t)
        for m in ms:
            for n in ns:
                for p in set(permutations('iimn')):
                    i=0; a=b=0; ch=[(t[0],m,n)]
                    for c in p:
                        if c=='i': i+=1
                        elif c=='m': a=1
                        else: b=1
                        ch.append((t[i],m+a,n+b))
                    out.append(tuple(ch))
    return out
def cot(p,q,r):  # at r
    a=(p[0]-r[0],p[1]-r[1]); b=(q[0]-r[0],q[1]-r[1]); return (a[0]*b[0]+a[1]*b[1])/abs(a[0]*b[1]-a[1]*b[0])
def net(kind,rng):
    """centre 0 with a first ring, then a second ring, so that vertices of the first ring are interior too"""
    F=lambda x:Fr(round(x*60),60)
    k={'six':6,'five':5,'eight':8,'obtuse':5}[kind]; P=[(Fr(0),Fr(0))]
    for a in range(k): 
        th=2*math.pi*(a+rng.uniform(-.25,.25))/k; r=rng.uniform(.6,1.5); P.append((F(r*math.cos(th)),F(r*math.sin(th))))
    if kind=='obtuse': P[1]=(Fr(1,10),Fr(0))      # one corner very near the centre: obtuse angles, negative cotangent sums (largest angle reached: 149 degrees, check-small.py)
    for a in range(k):
        th=2*math.pi*(a+.5+rng.uniform(-.2,.2))/k; r=rng.uniform(2.4,3.2); P.append((F(r*math.cos(th)),F(r*math.sin(th))))
    T=[]
    for a in range(k):
        b=(a+1)%k; T+=[(0,1+a,1+b),(1+a,1+b,1+k+a),(1+b,1+k+a,1+k+b)]
    ar=lambda t:(lambda p,q,r:(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))(*[P[x] for x in t])
    if any(ar((0,1+a,1+(a+1)%k))<=0 or ar((1+a,1+k+a,1+(a+1)%k))<=0 or ar((1+(a+1)%k,1+k+a,1+k+(a+1)%k))<=0 for a in range(k)): return net(kind,rng)
    lab=list(range(len(P))); rng.shuffle(lab); inv_={l:i for i,l in enumerate(lab)}      # random order of the corners
    return [P[inv_[l]] for l in range(len(P))],[tuple(lab[x] for x in t) for t in T],[lab[x] for x in range(k+1)]
def lap(P,T,f,i):
    tot=0; mx=[]
    for j in {x for t in T if i in t for x in t}-{i}:
        w=sum(cot(P[i],P[j],P[x]) for t in T if i in t and j in t for x in t if x not in(i,j)); tot+=w*(f[j]-f[i]); mx.append(w)
    return tot,min(mx)
def lengths(P,w,phi,extra=None,move=None):
    def pos(i,n,side): return P[i] if move is None or (i,n)!=move[0] else move[1]
    def s(X,Y):
        if X[2]>Y[2]: X,Y=Y,X
        (i,m,n),(j,M,N)=X,Y; p,q=pos(i,n,0),pos(j,N,0); d=(p[0]-q[0])**2+(p[1]-q[1])**2
        if n==N: return d if extra is None or i!=j else d
        return d-2*(M-m+w[j]-w[i]-phi[n][i]-(extra(i,m,n) if extra else 0))
    return s
def report(name,simps,s,P,T,phi,inner,want='hold'):
    ms=[(i,0,1) for i in inner]; E={tuple(sorted((a,b))) for q in simps for a in q for b in q if a<b and (a in ms or b in ms)}
    try: r,B=equations(simps,s,E)
    except AssertionError as e: print(f'{name}: STOPPED, {e}'); return None
    null={e for e in r if e[0][0]==e[1][0] and e[0][2]==e[1][2]}; oth=[r[e] for e in r if e not in null and r[e] is not None]; ch=[e for e in null if r[e] is not None]
    bad=[x for x in oth if x!=0]; rat=set(); zero=True; mn=[]
    for e in ch:
        L,mi=lap(P,T,phi[e[0][2]],e[0][0]); mn.append(mi); zero&=(r[e]==0)
        rat.add(Fr(r[e])/L if L!=0 and isinstance(r[e],Fr) else (0 if r[e]==0 and L==0 else float(r[e])/float(L) if L else 'nonzero over 0'))
    st=max(abs(phi[1][a]-phi[1][b]) for t in T for a in t for b in t)
    print(f'{name}: other equations checked {len(oth)}, not exactly zero {len(bad)}{" (largest %.1e)"%max(abs(float(x)) for x in bad) if bad else ""}; light-like edges {len(ch)}, all exactly zero {zero}, ratio to cotangent sum {sorted(map(str,rat))[:3]}; smallest cotangent pair {float(min(mn)):.2f}; largest step {float(st):.2f}',flush=True); return r
def harmonic(P,T,inner,rng,size,plain=False):
    f={i:Fr(rng.randint(-1000,1000),1000)*size for i in range(len(P))}; I_=list(inner); A=[]; b=[]
    for i in I_:
        row={}; 
        for j in {x for t in T if i in t for x in t}-{i}: row[j]=Fr(1) if plain else sum(cot(P[i],P[j],P[x]) for t in T if i in t and j in t for x in t if x not in(i,j))
        A.append([(-sum(row.values()) if j==i else row.get(j,Fr(0))) for j in I_]); b.append(-sum(w*f[j] for j,w in row.items() if j not in I_))
    Ai,_=inv(A); 
    for i,r in zip(I_,Ai): f[i]=sum(x*y for x,y in zip(r,b))
    return f
if __name__=='__main__':
    seed=int(sys.argv[2]); rng=random.Random(seed); kind=sys.argv[1]; P,T,inner=net(kind,rng); w=[Fr(rng.randint(-9,9),7) for _ in P]
    S=staircase(T,(-2,-1,0,1),(0,1)); zero={i:Fr(0) for i in range(len(P))}
    rnd=lambda z:{i:Fr(rng.randint(-1000,1000),1000)*z for i in range(len(P))}
    print(f'net {kind}, seed {seed}: {len(P)} corners, {len(T)} triangles, {len(S)} simplices')
    ph={0:rnd(1),1:rnd(1),2:rnd(1)}; report('random phi, size 1',S,lengths(P,w,ph),P,T,ph,inner[:3])
    ph={0:rnd(100),1:rnd(100),2:rnd(100)}; report('random phi, size 100',S,lengths(P,w,ph),P,T,ph,inner[:3])
    ph={0:rnd(1),1:harmonic(P,T,inner,rng,30),2:rnd(1)}; report('cotangent-harmonic phi, size 30',S,lengths(P,w,ph),P,T,ph,inner[:3])
    ph={0:rnd(1),1:harmonic(P,T,inner,rng,1,True),2:rnd(1)}; report('CONTROL plain mean of the neighbours',S,lengths(P,w,ph),P,T,ph,inner[:3])
    ph={0:zero,1:harmonic(P,T,inner,rng,1),2:zero}; report('CONTROL phi changes along the light-like line',S,lengths(P,w,ph,extra=lambda i,m,n:Fr(1,10) if (i,m,n)==(inner[0],0,1) else 0),P,T,ph,inner[:1])
    report('CONTROL one corner of one sheet moved',S,lengths(P,w,ph,move=((inner[0],1),(P[inner[0]][0]+Fr(1,20),P[inner[0]][1]))),P,T,ph,inner[:1])
