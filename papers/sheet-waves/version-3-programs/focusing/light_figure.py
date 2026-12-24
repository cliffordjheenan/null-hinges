"""The figure of the light for section 3.6 of version 3 of the paper: four cross-sections of one round beam behind one sheet.
Run: python3 light_figure.py   (standard library only); writes light-figure.tex, which paper.tex reads.
The sheet: the lattice of equilateral triangles of side 1, phi equal to the quadratic function of matrix q diag(-1, 1) at the corners; in the drawing
an edge direction is upright and is the direction that is stretched. Each ray y goes to y + u' g, g the slope of phi in the triangle that it crosses,
so u' g depends on u' q alone and the drawing is the same for every q. Drawn: the piece of the beam in each triangle, moved, at u'q = 0, 1/3, 2/3, 1.
The beam is a disc of radius 5 about a corner of the lattice. The unit of length in the drawing is set in paper.tex by the options of tikzpicture."""
import math
H=math.sqrt(3)/2; RAD=5.0; K=720
P=lambda i,j:(H*j,i+j/2)                      # an edge direction upright
disc=[(RAD*math.cos(2*math.pi*k/K),RAD*math.sin(2*math.pi*k/K)) for k in range(K)]
def clip(poly,tri):                            # the disc's polygon cut by a triangle, both anticlockwise (Sutherland and Hodgman)
    for k in range(3):
        a,b=tri[k],tri[(k+1)%3]; side=lambda p:(b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0]); out=[]
        for m in range(len(poly)):
            p,r=poly[m-1],poly[m]; sp,sr=side(p),side(r)
            if (sp>=0)!=(sr>=0): t=sp/(sp-sr); out.append((p[0]+t*(r[0]-p[0]),p[1]+t*(r[1]-p[1])))
            if sr>=0: out.append(r)
        poly=out
        if not poly: return poly
    return poly
phi=lambda p:(p[1]**2-p[0]**2)/2
def slope(t):
    p,a,b=t; u=(a[0]-p[0],a[1]-p[1]); v=(b[0]-p[0],b[1]-p[1]); du,dv=phi(a)-phi(p),phi(b)-phi(p); D=u[0]*v[1]-u[1]*v[0]
    return ((du*v[1]-dv*u[1])/D,(dv*u[0]-du*v[0])/D)
area=lambda p:sum(p[k-1][0]*p[k][1]-p[k-1][1]*p[k][0] for k in range(len(p)))/2
pieces=[]
for i in range(-14,15):
    for j in range(-14,15):
        for t in ((P(i,j),P(i+1,j),P(i,j+1)),(P(i+1,j+1),P(i,j+1),P(i+1,j))):
            if area(t)<0: t=(t[0],t[2],t[1])
            c=clip(disc,t)
            if len(c)>2 and area(c)>1e-9: pieces.append((c,slope(t)))
if __name__=="__main__":
    assert abs(sum(area(c) for c,_ in pieces)-area(disc))<1e-9          # nothing of the beam is left out
    out=["% Made by light_figure.py; edit that file, not this one."]; x=0.0; gap=1.35; base=-2*RAD-1.0
    for s,label in ((0,"0"),(1/3,r"\frac1{3q}"),(2/3,r"\frac2{3q}"),(1,r"\frac1q")):
        moved=[[(p[0]+s*g[0],p[1]+s*g[1]) for p in c] for c,g in pieces]; xs=[p[0] for c in moved for p in c]; ys=[p[1] for c in moved for p in c]
        cx=x+max(xs)+(0.75 if s==1 else 0); print(f"u'q = {s:.3f}: {len(moved)} pieces, width {max(xs)-min(xs):.6f}, length {max(ys)-min(ys):.4f}")
        assert abs(max(xs)+min(xs))<1e-2
        for c in moved:
            out.append(r"\path[light] "+"--".join(f"({p[0]+cx:.2f},{p[1]:.2f})" for p in c)+"--cycle;")
        out.append(rf"\node at ({cx:.3f},{base:.3f}) {{$u'={label}$}};"); x=cx+max(xs)+gap
    print(f"the whole drawing is {x-gap:.3f} wide"); out.append(rf"\draw[|-|] ({RAD*1.9:.2f},{RAD-.5:.2f}) -- node[right]{{$a$}} ({RAD*1.9:.2f},{RAD+.5:.2f});")
    open("light-figure.tex","w").write("\n".join(out)+"\n")
