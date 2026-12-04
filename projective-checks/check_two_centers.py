"""Test the complete two-center boundary reduction by a stronger leaf-pair rule."""
from itertools import permutations,product
from functools import cache

P=range(4)

def matchings(verts):
    if len(verts)<=1:
        yield ();return
    if len(verts)%2:
        for v in verts:
            yield from matchings(tuple(w for w in verts if w!=v))
        return
    u=verts[0]
    for v in verts[1:]:
        for tail in matchings(tuple(w for w in verts if w not in (u,v))):yield ((u,v),)+tail

def geometries():
    for inner0,inner1 in ((0,0),(0,1),(1,1)):
        for between in (0,1):
            n0=4-inner0-between;n1=4-inner1-between
            for root0_shared,root1_shared in product((0,1),repeat=2):
                for shared in range(min(n0-1-root1_shared,n1-1-root0_shared)+1):
                    # Nonnegative terminal identifiers index one exterior vertex.
                    e0=list(range(n0));e1=[None]*n1;pos=1
                    if root0_shared:e1[pos]=0;pos+=1
                    if root1_shared:e1[0]=1
                    for i in range(shared):e1[pos+i]=1+root1_shared+i
                    new=n0
                    for j in range(n1):
                        if e1[j] is None:e1[j]=new;new+=1
                    yield inner0,inner1,between,tuple(e0),tuple(e1)

def canonical_points(choices):
    out=[]
    def visit(pos,hi):
        if pos==len(choices):yield tuple(out);return
        for v in choices[pos]:
            if v>hi+1:continue
            out.append(v);yield from visit(pos+1,max(hi,v));out.pop()
    yield from visit(0,-1)

def bitmask(seq):return sum(1<<i for i,val in enumerate(seq) if val)

def check(geo,proper=True,root_vertices=None,center_proper=True):
    inner0,inner1,between,e0,e1=geo
    n=max(e0+e1)+1;roots={e0[0],e1[0]} if root_vertices is None else root_vertices;inc=[e0.count(v)+e1.count(v) for v in range(n)]
    degrees=(len(e0)+between,len(e1)+between)
    rows=[]
    for a in permutations(P,degrees[0]):
        for b in permutations(P,degrees[1]):
            if between and a[-1]!=b[-1]:continue
            used=[0]*n
            for e,colors in ((e0,a),(e1,b)):
                for v,c in zip(e,colors):used[v]|=1<<c
            if any(m.bit_count()!=degree for m,degree in zip(used,inc)):continue
            rows.append((sum(1<<c for c in a),sum(1<<c for c in b),used))
    allow_center=[[bitmask(not used[i]&(1<<c) for used in rows) for c in P] for i in range(2)]
    allow_term=[[bitmask(not row[2][v]&(1<<c) for row in rows) for c in P] for v in range(n)]
    whole=(1<<len(rows))-1
    @cache
    def pair_allowed(u,v,fu,fv,parity):
        du=0 if fu<0 else 1<<fu;dv=0 if fv<0 else 1<<fv
        return bitmask((row[2][u]|du)!=((row[2][v]|dv)^(15 if parity else 0)) for row in rows)
    termchoices=[(-1,) if v in roots else tuple(P) if inc[v]==1 else (-1,*P) for v in range(n)]
    count=patterns=0
    for labels in canonical_points([tuple(P) if inner0 else (-1,),tuple(P) if inner1 else (-1,),*termchoices]):
        c0,c1,*phi=labels
        if center_proper and between and c0>=0 and c0==c1:continue
        if proper and (any(c0>=0 and phi[v]==c0 for v in e0) or any(c1>=0 and phi[v]==c1 for v in e1)):continue
        feasible=whole
        for i,c in enumerate((c0,c1)):
            if c>=0:feasible&=allow_center[i][c]
        for v,c in enumerate(phi):
            if c>=0:feasible&=allow_term[v][c]
        if not feasible:return False,(geo,labels,'uncolorable bare stars'),count,patterns
        leaves=tuple(v for v in range(n) if inc[v]+int(phi[v]>=0)==2)
        for matching in matchings(leaves):
            F=[feasible]
            for u,v in matching:
                bits=[pair_allowed(u,v,phi[u],phi[v],parity) for parity in (0,1)]
                F=[f&bit for f in F for bit in bits]
            patterns+=len(F)
            if not all(F):return False,(geo,labels,matching,F.index(0)),count,patterns
        count+=1
    return True,None,count,patterns

def main():
    from argparse import ArgumentParser
    cli=ArgumentParser();cli.add_argument('--arbitrary',action='store_true');cli.add_argument('--terminal-labels',action='store_true');args=cli.parse_args()
    total=summaries=shapes=0
    for geo in geometries():
        ok,witness,num,np=check(geo,not (args.arbitrary or args.terminal_labels),center_proper=not args.arbitrary);summaries+=num;total+=np;shapes+=1
        if not ok:
            print('STRONGER TEST FAILURE:',witness,flush=True);return 1
    print('Two-center star geometries:',shapes,'canonical point assignments:',summaries,'signed leaf matchings:',total)
    return 0
if __name__=='__main__':raise SystemExit(main())
