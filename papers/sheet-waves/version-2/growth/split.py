from common import *
for a in sys.argv[1:]:
    c=F(a); R=S.table(c); lc=float(np.sqrt(float(c)-1)/2)
    for n in ('pair','generic','random1'):
        r=[]
        for s in (.3,.6,1.2):
            x,_,_=S.roots(R,[s*t for t in S.norm(DIR[n])]); p=s*lc; y=sorted(x,key=lambda z:abs(z-np.exp(1j*p)))[:2]; th=[float(np.angle(z)) for z in y]; r.append((abs(th[0]-th[1])/p,abs(np.mean(th)/p-1)))
        print(f'kappa {float(c/4):.4f} {n:8s} speed difference at |q| .3 .6 1.2:',[f'{t[0]:.2e}' for t in r],'power of |q|',[round(float(np.log2(r[i+1][0]/r[i][0])),2) for i in (0,1)],'| off light speed',[f'{t[1]:.1e}' for t in r],flush=True)
