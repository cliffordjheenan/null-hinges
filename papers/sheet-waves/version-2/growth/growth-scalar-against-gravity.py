# scalar (P1 elements) against gravity on the same uniform grid, same directions, same reading of growth as papers/null-hinges/growth.py
import sys,os,random,importlib.util,numpy as np
from fractions import Fraction as F
H=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','null-hinges','code'); sp=importlib.util.spec_from_file_location('s',H+'/shake-stable.py'); S=importlib.util.module_from_spec(sp); sp.loader.exec_module(S)
def sroots(q,b):  # (4-b) - sum cos(q_i+w) + b cos 4w = 0, z=e^{iw}
    A=np.exp(1j*np.array(q)).sum(); c=np.zeros(9,complex); c[0]=b/2; c[8]=b/2; c[4]=4-b; c[3]=-A/2; c[5]=-np.conj(A)/2
    return np.roots(c)
gr=lambda z:max(abs(z),1/abs(z))-1
random.seed(1); D=[[3,-1,-1,-1],[1,1,-1,-1],[1,-1,0,0],[1,-.3,-1.1,.4]]
while len(D)<10: v=[random.gauss(0,1) for _ in range(4)]; m=sum(v)/4; D.append([a-m for a in v])
R=S.table(F(4,3))
print('scalar at q=0, all growth factors:',sorted(round(1+gr(z),4) for z in sroots([0]*4,1.)))
print('|q|   | scalar: worst mode | scalar: light-like pair (the two roots nearest z=1) worst, dirs>1e-4 | gravity worst, dirs>1e-4')
for s in (.02,.05,.1,.15,.2,.22,.25,.3,.5,1.):
    a=[];b=[];g=[]
    for d in D:
        q=[s*x for x in S.norm(d)]; z=sroots(q,1.); a.append(max(map(gr,z))); b.append(max(map(gr,sorted(z,key=lambda t:abs(t-1))[:2])))
        x,_,_=S.roots(R,q); g.append(max(map(gr,x)))
    print(f'{s:4.2f} | {max(a):.2e} | {max(b):.2e} {sum(t>1e-4 for t in b)} | {max(g):.2e} {sum(t>1e-4 for t in g)}',flush=True)
print('scalar at q=0, worst growth by kappa:',{k:round(max(map(gr,sroots([0]*4,k/(4*k-1)))),5) for k in (.255,.265,.27,.275,.3,1/3,.5,1.)})
