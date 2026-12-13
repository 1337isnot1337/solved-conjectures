"""Finite construction replay for the exterior-return cycle interval."""
from collections import defaultdict
from random import Random


def pairs(path):
    return list(zip(path,path[1:]))


def edge(u,v):
    return frozenset((u,v))


def run_groups(starts):
    groups = []
    for i in sorted(starts):
        if not groups or i != groups[-1][-1]+2:
            groups.append([])
        groups[-1].append(i)
    return groups


def case(w,u,v,starts,hits):
    eligible = set(i for i in starts if u<i and i+3<v)
    assert set(hits) <= eligible
    ears = {i:[i,("block",i,0),("block",i,1),i+3] for i in starts}
    p = v-u
    return_path = [u]
    side = u%2
    for i in hits:
        pair = ears[i][1:3]
        return_path += pair if side==i%2 else list(reversed(pair))
    extra = int(p%2==0)
    if not hits and not extra:
        extra = 2
    return_path += [("return",i) for i in range(extra)] + [v]
    t = len(return_path)-1
    assert t%2==p%2
    E = {edge(i,i+1) for i in range(w)}
    for ear in ears.values():
        E |= {edge(a,b) for a,b in pairs(ear)}
    E |= {edge(a,b) for a,b in pairs(return_path)}
    N = defaultdict(set)
    for a,b in E:
        N[a].add(b)
        N[b].add(a)
    assert max(map(len,N.values())) <= 3
    B = (t-1)//2
    touched = {i for i in eligible if set(ears[i][1:3]) & set(return_path)}
    assert touched == set(hits)
    assert len(touched) <= B
    before = run_groups(eligible)
    after = run_groups(eligible-touched)
    cap = sum(len(group)-1 for group in after)
    assert 2*cap >= max(0,2*(len(eligible)-len(before))-4*B)
    if p >= 5:
        d=(w-3)//2-len(starts)
        assert 2*cap >= max(0,p-6-p%2-4*d-4*B)

    for gain in range(cap+1):
        left = gain
        a = u
        path = []
        for group in after:
            # Use an old prefix, a run of zigzags and the old suffix.
            q = min(left,len(group)-1)
            if q == 0:
                continue
            use = group[:q+1]
            path.extend(range(a,use[0]))
            for i in use:
                path.extend(ears[i])
            a = use[-1]+4
            left -= q
        path.extend(range(a,v+1))
        assert left == 0 and len(path)==p+1+2*gain
        assert len(path)==len(set(path))
        assert set(path)&set(return_path)=={u,v}
        cycle = path+list(reversed(return_path[1:-1]))+[u]
        assert len(cycle)-1==p+t+2*gain
        assert all(edge(a,b) in E for a,b in pairs(cycle))
    return p+t,2*cap


def main():
    assert case(25,2,22,[i for i in range(1,22,2) if i!=19],[])==(22,14)
    rng = Random(296)
    total = touching = 0
    for _ in range(5000):
        w=rng.randrange(9,52,2)
        u=rng.randrange(0,w-4)
        v=rng.randrange(u+5,w+1)
        starts=[]
        for i in range(1,w-3):
            if i in (u,v) or i+3 in (u,v):
                continue
            if starts and i-starts[-1] in (1,3):
                continue
            if rng.random()<0.65:
                starts.append(i)
        eligible = [i for i in starts if u<i and i+3<v]
        hit_count = rng.randrange(min(4,len(eligible))+1)
        hits = rng.sample(eligible,hit_count)
        case(w,u,v,starts,hits)
        total += 1
        touching += int(bool(hits))
    print(f"Checked {total} constructed returns, including {touching} with matched-block collisions.")
        

if __name__=="__main__":
    main()
