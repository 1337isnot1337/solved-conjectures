"""Exercise terminal, interior and tied contacts on glued bridge paths."""
from collections import Counter
from random import Random

from verify_alternating_spokes import edges_of
from verify_forest_anchors import compatible, options, outputs
from verify_pseudoforests import verify


def check(host, records):
    chosen, anchors = [], []
    for a, x, c in sorted(records, key=lambda item: host.index(item[0])):
        assert set(host).intersection(c) == {a}
        row = options(host, c, a, x)
        assert len(row) == 2
        choice = next(o for o in row if not chosen or
                      compatible([anchors[-1], a], [chosen[-1], o]))
        anchors.append(a)
        chosen.append(choice)
    paths = outputs(host, anchors, chosen)
    graph = edges_of(host) + [e for _, _, c in records for e in edges_of(c+c[:1])]
    assert len(graph) == len(set(graph))
    assert all(len(p) == len(set(p)) for p in paths)
    assert Counter(e for p in paths for e in edges_of(p)) == Counter(graph)
    ends = Counter(v for p in paths for v in (p[0],p[-1]))
    assert ends == Counter({host[0]:1,host[-1]:1,**{x:2 for _,x,_ in records}})
    return paths,graph


def main():
    parts,graph = check([0,1,2],[(1,5,[1,3,4,5])])
    verify(list("OUOOOUOO"),graph+edges_of([3,6])+edges_of([4,7]),
           parts+[[3,6],[4,7]])
    rng=Random(58318)
    cycles=0
    for _ in range(3500):
        host=list(range(rng.randint(2,14)))
        a=rng.choices(host,k=rng.randint(1,12))
        n=len(host)
        records=[(v,n+3*i,[v,n+3*i+1,n+3*i+2,n+3*i])
                 for i,v in enumerate(a)]
        check(host,records)
        cycles+=len(records)
    print("3,500 bridge-host batches with",cycles,"cycles, plus a forced square")


if __name__ == "__main__":
    main()
