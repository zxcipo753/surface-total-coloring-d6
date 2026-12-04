"""Compare the source matching condition to direct choice and cycle enumeration."""
from collections import Counter
from itertools import product
from random import Random
import networkx as nx


def source_test(options):
    n=len(options);h=nx.DiGraph();h.add_nodes_from(range(n))
    h.add_edges_from((parent,i) for i,ops in enumerate(options) for _,parent in ops if parent is not None)
    condensation=nx.condensation(h)
    src=[set(condensation.nodes[x]['members']) for x in condensation if not condensation.in_degree(x)]
    domains=[{v for i in s for v,p in options[i] if p is None} for s in src]
    graph=nx.Graph(); left=[('source',j) for j in range(len(domains))]; graph.add_nodes_from(left)
    graph.add_edges_from((left[j],('neutral',v)) for j,group in enumerate(domains) for v in group)
    assigned=nx.bipartite.maximum_matching(graph,top_nodes=left)
    return all(x in assigned for x in left),src,domains


def direct(options):
    for pick in product(*options):
        if len({v for v,p in pick})<len(options):continue
        for start in range(len(options)):
            seen=set();cur=start
            while cur is not None and cur not in seen:
                seen.add(cur);cur=pick[cur][1]
            if cur is not None:break
        else:return True
    return False


def trial(n,rng):
    old=[0]*n;options=[[] for _ in range(n)]
    for i in range(n):
        for j in sorted({(i-1)%n,(i+1)%n}):
            for k in range(2):
                if old[i]<2 and rng.randrange(4)<2:
                    options[j].append((('old',i,j,k),i));old[i]+=1
    for i in range(n):
        if rng.randrange(3):
            j=(i+1)%n;cent=('shared',i)
            options[i].append((cent,None));options[j].append((cent,None))
    for i,ops in enumerate(options):
        while len(ops)<2 or (len(ops)<4 and rng.randrange(9)==0):ops.append((('private',i,len(ops)),None))
        rng.shuffle(ops);del ops[4:]
    return options


if __name__=='__main__':
    rng=Random(6421);stats=Counter()
    for n in range(2,8):
        for _ in range(500):
            opts=trial(n,rng)
            ans,src,ds=source_test(opts)
            assert ans==direct(opts)
            if min(map(len,opts))>=3:assert ans;stats['three-or-more']+=1
            for g,dom in zip(src,ds):
                if dom:continue
                assert all(len(opts[i])==2 for i in g)
                assert len(g)==2 or len(g)==n
            stats['neutral-seeded forest' if ans else 'requires a closed-source seed']+=1
    # A path-source with four distinct common neighbours and no neutral seed.
    control=[[(('d',i,k),1-i) for k in range(2)] for i in range(2)]
    assert not source_test(control)[0] and not direct(control)
    print('Source test against direct enumeration:',dict(stats))
