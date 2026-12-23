"""Section 6: solutions that grow with time on the background kappa = 1/3. For a real spatial wave number q (perpendicular to the time direction 1111) every root z of the determinant is found;
a wave grows or fades when |z| is not 1. Prints the largest |z| or 1/|z| per step over the directions sampled. Floating point. Usage: python3 growth.py [seed]"""
import importlib.util, os, random, sys
from fractions import Fraction as F
here=os.path.dirname(os.path.abspath(__file__)); sp=importlib.util.spec_from_file_location('s',os.path.join(here,'code','shake-stable.py')); S=importlib.util.module_from_spec(sp); sp.loader.exec_module(S)
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1); R=S.table(F(4,3)); D=[[3,-1,-1,-1],[1,1,-1,-1],[1,-1,0,0],[1,-.3,-1.1,.4]]
while len(D)<10:
    v=[random.gauss(0,1) for _ in range(4)]; m=sum(v)/4; D.append([a-m for a in v])
for size in (.05,.1,.15,.2,.25,.3,.5,1.):
    g=[]
    for d in D:
        x,deg,noise=S.roots(R,[size*a for a in S.norm(d)]); g.append(max(max(abs(z),1/abs(z)) for z in x)-1)
    print(f'|q| {size:4.2f}: largest growth per step minus 1, over {len(D)} directions: {max(g):.2e}; directions with more than 1e-4: {sum(a>1e-4 for a in g)}',flush=True)
