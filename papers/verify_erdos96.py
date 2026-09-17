"""Reproducible exact interval certificate for one d=2 illustration.
All inequality checks use Fraction, integer arithmetic, and integer square-root.
This verifies a finite instance, not the manuscript's asymptotic theorem.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

BITS=400
class I:
    def __init__(self,a,b=None): self.lo=F(a);self.hi=F(a if b is None else b)
    def __add__(self,b):
        b=b if isinstance(b,I) else I(b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+-b if isinstance(b,I) else self+(-F(b))
    def __mul__(self,b):
        b=b if isinstance(b,I) else I(b)
        v=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=b if isinstance(b,I) else I(b)
        assert b.lo>0 or b.hi<0
        return self*I(1/b.hi,1/b.lo)
    def mid(self):return (self.lo+self.hi)/2

def sqrt_q(q):
    assert q>=0
    n=isqrt((q.numerator << (2*BITS))//q.denominator)
    # Exact check: these bound sqrt(q).
    lo=F(n,1<<BITS);hi=F(n+1,1<<BITS)
    assert lo*lo<=q<=hi*hi
    return I(lo,hi)

def sqrt_i(x):
    return I(sqrt_q(max(F(0),x.lo)).lo,sqrt_q(x.hi).hi)

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm2(a):return a[0]*a[0]+a[1]*a[1]
def distance2(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2

e=F(1,10**10)
L=[(x,1+x*x) for x in [1,5,25,125]]
R=[(x+y,1+x*x+y*y) for x in [1,5] for y in [25,125]]
B=[(e*x,-F(1,2)+e*e*(x*x+F(t,2))) for x,t in L]+[(-e*x,F(1,2)+e*e*(-x*x+F(t,2))) for x,t in R]
names=['L{1}','L{5}','L{25}','L{125}','R{1,25}','R{1,125}','R{5,25}','R{5,125}']
edges=[(0,4),(2,4),(0,5),(3,5),(1,6),(2,6),(1,7),(3,7)]
W=[]
for i,j in edges:
    a,b=B[i],B[j]
    qr=a[0]*b[0]+a[1]*b[1]
    qi=a[0]*b[1]-a[1]*b[0]
    qnorm=qr*qr+qi*qi
    c=(norm2(a)+norm2(b)-1)/2
    rad=qnorm-c*c
    assert rad>0
    t=sqrt_q(rad)
    # (c-i*t)/(qr+i*qi)
    w=((I(c*qr)-t*qi)/qnorm,(-I(c*qi)-t*qr)/qnorm)
    W.append(w)
    # Algebraic proof (with t²=qnorm-c²) gives |w|²=1;
    # Re(conj(a)*b*w)=c, hence |a-b*w|²=norm²(a)+norm²(b)-2c=1.
    assert norm2(a)+norm2(b)-2*c==1

radius2=[norm2(a) for a in B]
assert all(0<r<1 for r in radius2)
assert len(set(radius2))==8
supports=[a[0]*(b[0]-a[0])+a[1]*(b[1]-a[1]) for i,a in enumerate(B) for j,b in enumerate(B) if i!=j]
max_support=max(supports)
H=sum((sqrt_i((wr-1)*(wr-1)+wi*wi) for wr,wi in W),I(0))
assert max_support < -2*H.hi
products=[]
for mask in range(256):
    p=(I(1),I(0))
    for k,w in enumerate(W):
        if mask&(1<<k):p=mul(p,w)
    products.append(p)
ordered=sorted(range(256),key=lambda i:products[i][1].mid())
gaps=[products[b][1].lo-products[a][1].hi for a,b in zip(ordered,ordered[1:])]
assert min(gaps)>0

# Exact proof by Lemma 2.2 now applies: distinct radii distinguish seed labels;
# disjoint imaginary intervals distinguish all subset products; strict radial
# supports retain all vertices; each (edge,mask without that edge) is a unit pair.
# v=8,m=8 => 2048 points, 8*128=1024 selected unordered unit pairs.

def fl(q):return float(q)
def dec(q):
    from decimal import Decimal,localcontext
    with localcontext() as ctx:
        ctx.prec=100
        return str(Decimal(q.numerator)/Decimal(q.denominator))
output={
 'model':'Erdos 96 d=2 exact construction instance',
 'source':'erdos96-convex-unit-distances.pdf, pp.2-4, Lemma 2.2 and formulas (4.1)-(4.10)',
 'scope':'Finite illustration, not an independent proof of the asymptotic manuscript claim. Seed and rotations follow the manuscript. For this d=2 instance no radius perturbation is needed: the 256 products are separated by exact rational intervals.',
 'epsilon':'1/10000000000',
 'vertexCount':2048,'selectedUnitEdgeCount':1024,
 'inequalityCertificate':{
   'method':'Exact Fraction arithmetic with square-root enclosures certified by integer inequalities at 400 binary digits',
   'maxRadialSupport':dec(max_support),'twiceRotationBudgetUpperBound':dec(2*H.hi),
   'minSquaredRadiusGap':dec(min(abs(x-y) for i,x in enumerate(radius2) for j,y in enumerate(radius2) if i<j)),
   'minSubsetProductImaginaryGapLowerBound':dec(min(gaps)),
   'allChecksPassed':True
 },
 'seed':[
  {'id':i,'label':names[i],'class':'L' if i<4 else 'R','X':(L+R)[i][0],'T':(L+R)[i][1],
   'x':dec(a[0]),'y':dec(a[1]),
   'seedLens':{'xOverEpsilon':fl(a[0]/e),'yDisplacementOverEpsilonSquared':fl((a[1]-(F(-1,2) if i<4 else F(1,2)))/(e*e))}}
  for i,a in enumerate(B)],
 'incidenceEdges':[{'id':k,'left':i,'right':j,'rotationReal':dec(W[k][0].mid()),'rotationImag':dec(W[k][1].mid())} for k,(i,j) in enumerate(edges)],
 'subsetProducts':[{'mask':mask,'real':dec(p[0].mid()),'imag':dec(p[1].mid()),'angleScaled1e21':fl(p[1].mid()*10**21)} for mask,p in enumerate(products)],
 'displayGuidance':{
  'trueScale':'The full geometry has two very narrow arcs near (0,-0.5) and (0,0.5). At ordinary resolution the 2048 vertices visually merge into two clusters.',
  'seedLenses':'Show x/epsilon and (y +/- 0.5)/epsilon^2 in separately labeled lenses. These anisotropic views preserve exact coordinate data but not angles, distances, or aspect ratio. Label them coordinate magnifications, not unit-distance scale drawings.',
  'subsetLens':'Each seed yields 256 nearby points on its own circle. angleScaled1e21 is the subset rotation angle to plotting precision; show as a zoomed one-dimensional circular arc, label angular magnification 10^21.',
  'incidenceDiagram':'A freely arranged 8-vertex diagram may show the exact combinatorial graph if labeled incidence diagram, not to scale. These seed edges are approximately unit distance before correction.',
  'interaction':'Use camera rotation/zoom and selection to preserve mathematical coordinates; any decorative ripple layer must not relabel deformed positions as the exact geometry.'
 }
}
path=Path(__file__).parent/'erdos96-model.json'
path.write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps(output['inequalityCertificate'],indent=2))
print('Wrote',path)
