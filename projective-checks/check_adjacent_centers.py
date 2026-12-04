"""The two-center boundary test for consecutive releases xy and yb."""
from check_two_centers import check

def main():
    geometries=assignments=total=0
    for inner in (0,1):
        # Centers y and b share the new edge yb. Outside, the edge yx
        # ends at a free root; b may have an old edge to that same root.
        first=(0,1,2)
        nsecond=3-inner
        for shared_root in (0,1):
            for common in range(min(2,nsecond-shared_root)+1):
                second=((0,) if shared_root else ())+tuple(range(1,common+1))+tuple(range(3,3+nsecond-common-shared_root))
                ok,witness,n,tested=check((0,inner,1,first,second),True,{0})
                if not ok:raise RuntimeError(witness)
                geometries+=1;assignments+=n;total+=tested
    print('Consecutive releases: geometries',geometries,'assignments',assignments,'signed matchings',total)

if __name__=='__main__':main()
