"""FOURTH TEST OF THE SHEET THEOREM, 2026-12-23: a triangle with an angle above 175 degrees (the "obtuse" nets of test-sheets.py reached 149 only). PREDICTION: as before, other equations exactly 0, light-like edges exactly 1/2 of the
cotangent sum, with a large negative weight. REFUTED BY any inexact zero or a ratio other than 1/2. CONTROL: the plain mean. Exact fractions."""
import importlib.util, random, math
sp=importlib.util.spec_from_file_location('ts','test-sheets.py'); ts=importlib.util.module_from_spec(sp); sp.loader.exec_module(ts); from regge import *
rng=random.Random(21); P,T,inner=ts.net('five',rng); o=inner[0]; a,b=[x for x in next(t for t in T if o in t) if x!=o]
P[o]=tuple((P[a][k]+P[b][k])/2*Fr(49,50) for k in(0,1))
ang=[math.degrees(math.atan2(1,float(ts.cot(P[t[i-2]],P[t[i-1]],P[t[i]])))) for t in T for i in range(3)]; ar=[(P[t[1]][0]-P[t[0]][0])*(P[t[2]][1]-P[t[0]][1])-(P[t[1]][1]-P[t[0]][1])*(P[t[2]][0]-P[t[0]][0]) for t in T]
def side(t,x): return None
print('largest angle %.2f degrees; total area unchanged by the move (net not folded):'%max(ang), sum(map(abs,ar))==sum(abs((Q[t[1]][0]-Q[t[0]][0])*(Q[t[2]][1]-Q[t[0]][1])-(Q[t[1]][1]-Q[t[0]][1])*(Q[t[2]][0]-Q[t[0]][0])) for t in T) if (Q:=[*P[:o],(Fr(0),Fr(0)),*P[o+1:]]) else 0)
w=[Fr(rng.randint(-9,9),7) for _ in P]; S=ts.staircase(T,(-2,-1,0,1),(0,1)); r=lambda z:{i:Fr(rng.randint(-1000,1000),1000)*z for i in range(len(P))}
for name,f in(('random phi, size 50',r(50)),('cotangent-harmonic',ts.harmonic(P,T,inner,rng,5)),('CONTROL plain mean',ts.harmonic(P,T,inner,rng,5,True))):
    ph={0:r(1),1:f,2:r(1)}; ts.report(name,S,ts.lengths(P,w,ph),P,T,ph,[o,a])
