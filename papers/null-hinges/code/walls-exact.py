"""The bending rule exactly at kappa = 1/3. For each kind of triangle: area x bend as a rule on edge changes, a fraction at every step. Single blocks have no value at 1/3; is the sum round a triangle finite there?"""
import importlib.util, os
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location('t',os.path.join(os.path.dirname(os.path.abspath(__file__)),'why-third.py')); W=importlib.util.module_from_spec(sp); sp.loader.exec_module(W)
SUB=W.SUB
def lagr(xs,ys,x):
    t=F(0)
    for i,a in enumerate(xs):
        p=ys[i]
        for j,b in enumerate(xs):
            if j!=i: p=p*(x-b)/(a-b)
        t+=p
    return t
pts=[F(2,7),F(3,4),F(2,5),F(3,5),F(4,5),F(6,7),F(5,9)]; B={p:W.bends(4*p) for p in pts}
HS=[((0,),(1,)),((0,),(1,2)),((0,1),(2,)),((0,),(1,2,3)),((0,1),(2,3))]; nm=lambda e:''.join(str(i) for i in SUB[e])
def value(h,k,x,mult):
    """rational function: try polynomial of degree <=2 after multiplying by (3kappa-1)^mult; checked on the points left"""
    ys=[B[p][h].get(k,F(0))*(3*p-1)**mult for p in pts]
    ok=all(lagr(pts[:4],ys[:4],p)==y for p,y in zip(pts[4:],ys[4:])); return (lagr(pts[:4],ys[:4],x),ok)
if __name__=='__main__':
    for h in HS:
        keys=set().union(*(B[p][h] for p in pts)); print('triangle',h)
        for mult in (0,1,2):
            v={k:value(h,k,F(1,3),mult) for k in keys}
            if all(o for _,o in v.values()):
                print('   times (3k-1)^',mult,': exact; terms at 1/3:',{(nm(k[0]),k[1]):str(x) for k,(x,_) in sorted(v.items()) if x!=0}); break
        else: print('   not of this form')
