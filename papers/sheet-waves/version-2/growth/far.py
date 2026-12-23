from common import *
R=S.table(F(4,3)); names=sys.argv[1:]
for n in names:
    u=S.norm(DIR[n]); prev=None; out=[]; dirty=None
    for s in np.arange(.1,3.01,.1):
        x,_,noise=S.roots(R,[s*a for a in u]); x=list(x)
        if prev is None: ph=sorted(x,key=lambda z:abs(np.angle(z)))[:4]; 
        else:
            pred=[prev[i]*np.exp(1j*np.angle(prev[i]/pp[i])) if pp else prev[i]*np.exp(1j*np.angle(prev[i])*.1/(s-.1)) for i in range(4)]; ph=[]; y=x[:]
            for p in pred: z=min(y,key=lambda t:abs(t-p)); y.remove(z); ph.append(z)
        pp=prev; prev=ph; rest=[z for z in x if not any(z is p for p in ph)]
        gp=max(max(abs(z),1/abs(z)) for z in ph)-1; gr=max(rest,key=lambda z:max(abs(z),1/abs(z)))
        out.append((s,gp,max(abs(gr),1/abs(gr))-1,abs(np.angle(gr))))
        if gp>1e-3 and dirty is None: dirty=s
    print(n,'| gravity waves first grow at |q| =',dirty,'| worst of them up to 1.0:',f'{max(o[1] for o in out if o[0]<1.05):.1e}','| angle of the grower:',[(round(o[0],1),round(o[2],3),round(o[3],2)) for o in out if o[2]>1e-3][::5],flush=True)
