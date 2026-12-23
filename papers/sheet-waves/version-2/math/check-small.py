"""Two small checks, 2026-12-23. (1) Largest plane angle in the nets of test-sheets.py. (2) Null hinge lemma, H3: the wall n = 0 null for h, g - h = nq + qn, b = h^-1(n,q). PREDICTION: b = -2: the only linear isometry fixing the wall has
det = 1 + b = -1, and with the wall tilted off null by d, the orientation-keeping one has entries growing as 1/d. CONTROL b = +0.5: entries stay bounded."""
import importlib.util, random, math
sp=importlib.util.spec_from_file_location('ts','test-sheets.py'); ts=importlib.util.module_from_spec(sp); sp.loader.exec_module(ts); from regge import *
for k,s in(('six',1),('six',2),('five',1),('eight',1),('obtuse',1),('obtuse',2)):
    P,T,_=ts.net(k,random.Random(s)); print(k,s,'largest angle %.1f degrees'%max(math.degrees(math.atan2(1,float(ts.cot(P[t[i-2]],P[t[i-1]],P[t[i]])))) for t in T for i in range(3)))
for b in(-2.,.5):
    for d in(1e-2,1e-3,1e-4):
        hi=[[d,-1.,0,0],[-1.,0,0,0],[0,0,1.,0],[0,0,0,1.]]   # inverse metric h^-1, coordinates (u,v,y,z); n = du, h^-1(n,n) = d
        n=[1.,0,0,0]; q=[0,-b,.3,0]; dot=lambda x,y:sum(x[i]*hi[i][j]*y[j] for i in range(4) for j in range(4)); a,B,nu=dot(q,q),dot(n,q),dot(n,n); disc=(1+B)**2-a*nu; c=a/(1+B+math.sqrt(disc))
        print(f'b={b} d={d}: b computed {B}, det T = {1+B-c*nu:.6f}, c = {c:.4g}')
