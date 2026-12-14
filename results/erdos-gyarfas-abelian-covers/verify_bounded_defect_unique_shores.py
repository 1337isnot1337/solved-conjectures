#!/usr/bin/env python3
"""Check the small residual and translated exact-two returns in actual words."""


def contacts(word):
    n = len(word)
    last = [dict(), dict()]
    right = [{i} for i in range(n)]
    for j,pair in enumerate(word):
        previous = [last[c].get(a) for c,a in enumerate(pair)]
        if previous[0] is not None and previous[0] == previous[1]:
            return None
        for c,(a,i) in enumerate(zip(pair,previous)):
            if i is not None:
                right[i].add(j)
            last[c][a] = j
    return right


def physical_edges(word):
    rr = contacts(word)
    assert rr is not None
    return {frozenset(((0,i),(1,j))) for i,js in enumerate(rr) for j in js}


def table_audit():
    known = [
        ["0"],
        ["01","02","03"],
        ["012","013","021","023","031","032"],
        ["0120","0123","0132","0210","0213","0231"],
        ["01320","02310"],
        ["013201","023102"],
    ]
    survivors = ["0"]
    for signs in known[1:]:
        nxt = []
        for w in survivors:
            for s in "0123":
                u = w+s
                out = contacts([divmod(int(x),2) for x in u])
                if out is not None and all(len(a&b)<2 for i,a in enumerate(out) for b in out[:i]):
                    nxt.append(u)
        assert nxt == signs
        survivors = nxt
    p = [(0,0),(1,1),(0,1),(1,4),(0,4),(1,5),(0,2),(1,3)]
    assert len(set(p)) == len(p) == 8
    for w in survivors:
        e = physical_edges([divmod(int(x),2) for x in w])
        assert all(frozenset((a,b)) in e for a,b in zip(p,p[1:]+p[:1]))
    print("All normalized 2x2 C4-free prefixes reproduced; both six-contact survivors have physical C8")


def translated_replay():
    # One B-wire, three A-rails. The boundary offset changes by +2 on
    # every copy of the period, never repeating at the chosen rung type.
    pat = (0,1,0,2,0,1,2,1)
    periods = 240
    word = [(pat[i%len(pat)],0) for i in range(periods*len(pat))]
    e = physical_edges(word)
    site = {}
    rails = [[],[],[]]
    for i,(x,_) in enumerate(word):
        site[1,i] = (x,len(rails[x]))
        rails[x].append((1,i))
        site[0,i] = (x,len(rails[x]))
        rails[x].append((0,i))

    def rung(period,phase):
        i = period*len(pat)+phase
        return site[0,i],site[1,i+1]

    boundary = [rung(i,2) for i in range(periods-1)]
    deltas = [p-q for ((x,p),(y,q)) in boundary if (x,y)==(0,2)]
    assert len(deltas) == len(boundary)
    assert all(y-x==2 for x,y in zip(deltas,deltas[1:]))
    def gain(i,j):
        return 2+deltas[i]-deltas[j]
    assert (gain(1,2),gain(2,3),gain(1,3)) == (0,0,-2)

    low0,low1 = rung(0,0)
    prep = 8
    def baseline(t):
        a,b = rung(t,0)
        return a[1]+b[1]-low0[1]-low1[1]+2+prep*gain(1,3)

    def advance(path,u):
        rail,old = path[-1]
        assert rail==u[0] and u[1]>old
        path.extend((rail,k) for k in range(old+1,u[1]+1))

    checked = 0
    for target in range(1000,2201,2):
        t = next(i for i in range(80,200) if baseline(i)>target)-1
        k = (target-baseline(t))//2
        assert 0<=k<=prep
        paths = [[low0],[low1]]
        for j in range(prep):
            first = 1+9*j
            pairs = ((first,first+1),(first+4,first+5)) if j<k else ((first+6,first+8),)
            for a,b in pairs:
                x0,z0 = boundary[a]
                x1,z1 = boundary[b]
                advance(paths[0],x0)
                paths[0].append(z0)
                advance(paths[0],z1)
                paths[0].append(x1)
        u,v = rung(t,0)
        advance(paths[0],u)
        advance(paths[1],v)
        cyc = [rails[x][i] for x,i in paths[0]+paths[1][::-1]]
        assert len(cyc)==len(set(cyc))==target
        assert all(frozenset((a,b)) in e for a,b in zip(cyc,cyc[1:]+cyc[:1]))
        checked += 1
    print(f"{checked} exact expanded even cycles with strictly drifting offsets, including powers of two")


if __name__ == "__main__":
    table_audit()
    translated_replay()
