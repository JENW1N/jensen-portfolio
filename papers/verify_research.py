"""Rebuild the October research illustrations using independent finite checks.

Run from any directory with Python 3. No third-party dependencies. Decimal
circle coordinates are numerical checks, NOT rigorous interval certificates
or a replay of the manuscripts' global optimality proofs.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import hashlib
import json
import math
import re

ROOT = Path(__file__).resolve().parent.parent


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def scale(a, t):
    return a[0] * t, a[1] * t


def norm2(a):
    return a[0] ** 2 + a[1] ** 2


def mirror(a):
    return -a[0], a[1]


def construction(n, q):
    h, k = 1 - 2 / q**2, 2 * (q**2 - 1).sqrt() / q**2
    def rotate(p):
        return h * p[0] - k * p[1], k * p[0] + h * p[1]
    if n == 16:
        outer = [(D(0), -q)]
        for _ in range(5):
            outer.append(rotate(outer[-1]))
        a = outer[1][1] + (4 - (outer[1][0] - 1)**2).sqrt()
        c = outer[5][1] - (4 - outer[5][0]**2).sqrt()
        t = c - a
        u = ((15 - t*t) / (4 * (1 + t*t))).sqrt()
        A, B, C = (D(1), a), (D('.5') + t*u, (a+c)/2+u), (D(0), c)
        points = outer + list(map(mirror, outer[1:])) + [A, mirror(A), B, mirror(B), C]
        names = ['Q0'] + ['Q'+str(i) for i in range(1,6)] + ['Q'+str(i)+'′' for i in range(1,6)] + ['A','A′','B','B′','C']
        return points, names, norm2(sub(B, outer[3]))-4
    if n == 17:
        P = (D(1), -(q*q-1).sqrt()); Q = rotate(P)
        A = (D(0), P[1]+D(3).sqrt()); B = (Q[0]-1, Q[1]+D(3).sqrt())
        T = (D(0), B[1]+(4-B[0]**2).sqrt())
        b2 = norm2(B); a = (b2+q*q-4)/(2*b2); u = (q*q/b2-a*a).sqrt()
        W = (a*B[0]-u*B[1], a*B[1]+u*B[0]); V = rotate(W)
        dx, dy = V[0], V[1]-T[1]; ell = dx*dx+dy*dy; v = (4/ell-D('.25')).sqrt()
        C = (dx/2-dy*v, (V[1]+T[1])/2+dx*v)
        Z = (D(0), C[1]+(4-C[0]**2).sqrt())
        E = ((C[0]+D(3).sqrt()*(Z[1]-C[1]))/2, (C[1]+Z[1]+D(3).sqrt()*C[0])/2)
        points = [p for v in (P,Q,B,W,V,C,E) for p in (v,mirror(v))] + [A,T,Z]
        names = [name+s for name in ('P','Q','B','W','V','C','E') for s in ('','′')] + ['A','T','D']
        return points, names, norm2(E)-q*q
    if n == 18:
        s = D(3).sqrt(); points = []; names = []
        for x,y in ((2+s,D(1)),(D(1),2+s),(1+s,1+s)):
            for sx in (-1,1):
                for sy in (-1,1):
                    points.append((sx*x,sy*y))
        points += [(D(-2),D(0)),(D(2),D(0))] + [(D(x),sy*s) for x in (-1,1) for sy in (-1,1)]
        names = ['O'+str(i+1) for i in range(12)] + ['I'+str(i+1) for i in range(6)]
        return points, names, D(0)
    def left(p, z):
        d = sub(z, p); t = (4/norm2(d)-D('.25')).sqrt()
        return ((p[0]+z[0])/2-t*d[1], (p[1]+z[1])/2+t*d[0])
    outer = [(D(1), -(q*q-1).sqrt())]
    for _ in range(5):
        outer.append(rotate(outer[-1]))
    A = (D(1), outer[0][1]+2); B = left(A,outer[2]); C = left(B,outer[4])
    Z = (D(0),C[1]+(4-C[0]**2).sqrt())
    points = outer + list(map(mirror,outer)) + [A,mirror(A),B,mirror(B),C,mirror(C),Z,(D(0),D(0))]
    names = ['Q'+str(i) for i in range(6)] + ['Q'+str(i)+'′' for i in range(6)] + ['A','A′','B','B′','C','C′','D','O']
    return points, names, norm2(sub(Z,outer[5]))-4


def circles():
    starts = {16:'4.6154255948731939855392441619919652476082',17:'4.7920337483105791701491239532956924864150',20:'5.1223207369915283214476857922008406476319'}
    rows = []
    with localcontext() as ctx:
        ctx.prec = 85
        tol = D('1e-55')
        for n in (16,17,18,20):
            if n == 18:
                radius = 1+D(2).sqrt()+D(6).sqrt(); bracket = None
            else:
                lo = D(starts[n])-1; hi = lo+D('1e-40'); flo = construction(n,lo)[2]
                assert flo * construction(n,hi)[2] < 0
                for _ in range(120):
                    mid = (lo+hi)/2; fm = construction(n,mid)[2]
                    if flo*fm <= 0:
                        hi = mid
                    else:
                        lo, flo = mid, fm
                radius = 1+(lo+hi)/2; bracket = [str(1+lo),str(1+hi)]
            pts,names,residual = construction(n,radius-1)
            assert len(pts)==n and len(set(pts))==n
            contacts,wall,others = [],[],[]
            for i,j in combinations(range(n),2):
                d = norm2(sub(pts[i],pts[j])); assert d >= 4-tol
                (contacts if abs(d-4)<tol else others).append([i,j] if abs(d-4)<tol else d)
            for i,p in enumerate(pts):
                clearance = (radius-1)**2-norm2(p); assert clearance >= -tol
                if abs(clearance)<tol: wall.append(i)
            assert len(contacts)=={16:21,17:25,18:30,20:26}[n]
            assert len(wall)=={16:11,17:10,18:12,20:12}[n]
            if n==20: assert all(19 not in c for c in contacts)
            rows.append({'n':n,'radius':float(radius),'radiusDecimal':str(radius),'bracket':bracket,'density':float(D(n)/radius**2),'points':[[float(x),float(y)] for x,y in pts],'labels':names,'contacts':contacts,'wall':wall,'minimumNoncontactSquared':str(min(others)),'residual':str(residual),'exactRadius':'1 + √2 + √6' if n==18 else None})
    return rows


def graceful(edges, coords):
    q = len(edges); N=q+1; neighbors=[[] for _ in range(N)]
    for a,b in edges: neighbors[a].append(b);neighbors[b].append(a)
    assert len(coords)==N and sum(len(v)==1 for v in neighbors)==5
    labels=[None]*N; used=set(); diffs=set()
    def search():
        if len(used)==N: return True
        v=max((i for i in range(N) if labels[i] is None),key=lambda i:(sum(labels[j] is not None for j in neighbors[i]),len(neighbors[i])))
        for label in range(N):
            if label in used: continue
            ds=[abs(label-labels[j]) for j in neighbors[v] if labels[j] is not None]
            if 0 in ds or len(set(ds))!=len(ds) or any(d in diffs for d in ds):continue
            labels[v]=label;used.add(label);diffs.update(ds)
            if search():return True
            labels[v]=None;used.remove(label);diffs.difference_update(ds)
        return False
    assert search()
    weights=[abs(labels[a]-labels[b]) for a,b in edges]
    assert sorted(labels)==list(range(N)) and sorted(weights)==list(range(1,N))
    return {'q':q,'edges':edges,'points':coords,'labels':labels,'weights':weights}


def trees():
    e10=[(0,1),(0,2),(0,3),(0,4),(1,5),(1,6)]
    p10=[(-.55,0),(.55,0),(-1.25,.9),(-1.35,-.15),(-.85,-1),(.9,-1),(1.25,.85)]
    e11=[(0,1),(1,2),(0,3),(0,4),(1,5),(2,6),(2,7)]
    p11=[(-.9,0),(0,0),(.9,0),(-1.3,.85),(-1.3,-.85),(0,1),(1.3,.85),(1.3,-.85)]
    def subdivide(edges,pts,ids):
        edges=list(edges);pts=list(pts)
        for edge_id in ids:
            a,b=edges[edge_id];v=len(pts);pts.append(((pts[a][0]+pts[b][0])/2,(pts[a][1]+pts[b][1])/2));edges[edge_id]=(a,v);edges.append((v,b))
        return edges,pts
    rows={}
    for name,edges,pts in [('source10',e10,p10),('source11',e11,p11)]:
        rows[name]=[graceful(edges,pts),graceful(*subdivide(edges,pts,[1,4]))]
    return rows


def max_loneliness(speeds):
    # On each interval every distance-to-integer is affine. A maximum of their
    # lower envelope occurs at a peak or intersection: denominators 2v, u±v.
    denominators={2*v for v in speeds}|{u+v for u,v in combinations(speeds,2)}|{abs(u-v) for u,v in combinations(speeds,2)}
    times={F(k,d) for d in denominators for k in range(d//2+1)}
    def distance(x):
        r=x%1;return min(r,1-r)
    value,t=max((min(distance(v*t) for v in speeds),t) for t in times)
    return value,t


def runners():
    rows=[]
    for n,r,s,A,B in [(6,None,None,None,None),(6,3,4,6,8),(8,4,6,8,12),(10,6,8,12,16)]:
        speeds=sorted((set(range(1,n))-{r,s})|({A,B} if A else set()))
        value,t=max_loneliness(speeds)
        windows=[]
        if A:
            assert n-1<2*r and n-1<2*s and A>=n and B>=n and A!=B
            for deleted,inserted in [(r,A),(s,B)]:
                multiple=inserted//deleted;left=n-deleted;right=multiple*left
                witnesses=[i for i in range(left,right) if math.gcd(i,deleted)==1]
                windows.append({'r':deleted,'m':multiple,'left':left,'right':right,'coprimeWitnesses':witnesses})
            if value==F(1,n):assert not any(w['coprimeWitnesses'] for w in windows)
        else: assert value==F(1,n)
        rows.append({'n':n,'removed':[r,s] if A else [],'inserted':[A,B] if A else [],'speeds':speeds,'value':str(value),'valueFloat':float(value),'time':str(t),'timeFloat':float(t),'positions':[float((v*t)%1) for v in speeds],'windows':windows})
    return rows


def carmichael():
    limit=1_000_000;spf=list(range(limit+1))
    for p in range(2,math.isqrt(limit)+1):
        if spf[p]==p:
            for k in range(p*p,limit+1,p):
                if spf[k]==k:spf[k]=p
    values=[];facts={}
    for n in range(3,limit+1,2):
        if spf[n]==n:continue
        x=n;factors=[];squarefree=True
        while x>1:
            p=spf[x];x//=p;factors.append(p)
            if x%p==0:squarefree=False;break
        if squarefree and all((n-1)%(p-1)==0 for p in factors):
            values.append(n);facts[n]=factors
    assert values[:3]==[561,1105,1729] and len(values)==43
    examples=[]
    for n in (561,1105,1729,41041):
        factors=facts[n]
        assert math.prod(factors)==n
        assert all(pow(a,n-1,n)==1 for a in range(1,n) if math.gcd(a,n)==1)
        examples.append({'n':n,'factors':factors,'quotients':[(n-1)//(p-1) for p in factors]})
    return {'limit':limit,'values':values,'examples':examples}


def source_audit():
    files=['QuarticMinimalGraphs.lean','SixteenCirclesInACircle.lean','SeventeenCirclesInACircle.lean','EighteenCirclesInACircle.lean','TwentyCirclesInACircle.lean','TwoEntryLonelyRunner.lean','GracefulFiveLeafSource10.lean','GracefulFiveLeafSource11.lean','Erdos1057.lean','PolynomialMinimalGraphsDimensionEight.lean']
    rows=[]
    for name in files:
        raw=(ROOT/'papers'/name).read_bytes();s=raw.decode();out=[];i=0;depth=0
        while i<len(s):
            if depth:
                if s.startswith('/-',i):depth+=1;i+=2
                elif s.startswith('-/',i):depth-=1;i+=2
                else:i+=1
            elif s.startswith('/-',i):depth=1;i+=2;out.append(' ')
            elif s.startswith('--',i):
                j=s.find('\n',i);i=len(s) if j<0 else j;out.append(' ')
            elif s[i]=='"':
                i+=1
                while i<len(s):
                    if s[i]=='\\':i+=2
                    elif s[i]=='"':i+=1;break
                    else:i+=1
                out.append(' ')
            else:out.append(s[i]);i+=1
        assert depth==0
        flags=re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b|\bset_option\s+debug\.', ''.join(out))
        assert not flags,(name,flags)
        rows.append({'file':name,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'static_flags':flags})
    return rows


def main():
    data={'circles':circles(),'trees':trees(),'runners':runners(),'carmichael':carmichael()}
    audit=source_audit()
    record=json.loads((ROOT/'papers/erdos1057-verification.json').read_text())
    assert next(r['sha256'] for r in audit if r['file']=='Erdos1057.lean')==record['source_sha256']
    certificate={'scope':'Independent finite illustrations and a static source scan only. Decimal checks do not certify interval bounds or global circle optimality. No Lean compilation is performed. Circle module dependencies are not included.','decimal_precision':85,'data':data,'sources':audit}
    (ROOT/'research-data.js').write_text('/* Generated by papers/verify_research.py. */\nwindow.ResearchData = '+json.dumps(data,separators=(',',':'))+';\n')
    (ROOT/'papers/research-certificate.json').write_text(json.dumps(certificate,indent=2)+'\n')
    print('Verified four circle constructions, four graceful trees, four runner examples, 43 Carmichael numbers, and ten supplied Lean source scans.')


if __name__=='__main__':
    main()
