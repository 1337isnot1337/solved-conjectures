"""Independent physical sign enumeration for the cubic remainder and pinned multipoles."""

from itertools import combinations, product

from verify_high_forest_socket_sums import connected_graphs, degeneracy_condition, native_demands, subsets, verify_span
from verify_subcubic_socket_sums import partial_sums, unit_sums


def neighbors(n, edges):
    return [{u for e in edges if v in e for u in e if u != v} for v in range(n)]


def clique_free(adj):
    return all(not all(b in adj[a] for a,b in combinations(bank,2)) for bank in combinations(range(len(adj)),4))


def remainder_condition(adj, protected):
    high = {u for u,bank in enumerate(adj) if len(bank) >= 4}
    choices = [set()]
    if protected:
        choices.extend(bank for bank in adj if len(bank) == 3)
    for pinned in choices:
        rest = high.copy()
        while True:
            removable = {u for u in rest if len(adj[u] & rest) <= 2 - (u in pinned)}
            if not removable:
                break
            rest -= removable
        if any(len(adj[u] & rest) >= 4 for u in rest):
            return False
    return True


def pinned_sums(n, adj, sockets, demands):
    banks = [set(bank) for k in range(min(3,n)+1) for bank in combinations(range(n),k)
             if k < 3 or not all(b in adj[a] for a,b in combinations(bank,2))]
    rows = list(demands)
    status = [[sum(1 << i for i,row in enumerate(rows) if row[v] == t) for t in range(3)]
              for v in range(n)]
    all_rows = (1 << len(rows)) - 1
    joint = single = 0
    for left in banks:
        for right in banks:
            candidates = all_rows
            for u in left | right:
                free_ports = sockets[u] - (u in left) - (u in right)
                already = (u in left) - (u in right)
                allowed = {(t+already) % 3 for t in unit_sums(free_ports)}
                candidates &= sum(status[u][t] for t in allowed)
            assert candidates, (adj,left,right)
            joint += 1

        if n > 4:
            continue
        free = tuple(s-(u in left) for u,s in enumerate(sockets))
        residues = {tuple((row[u]-(u in left)) % 3 for u in range(n)) for row in rows}
        residues = {row for row in residues if all(t in unit_sums(s) for s,t in zip(free,row))}
        for marked in product(*(range(s+1) for s in free)):
            if sum(marked) in (0,sum(free)):
                continue
            values = set()
            for row in residues:
                options = {0}
                for k,s,t in zip(marked,free,row):
                    options = {(a+b) % 3 for a in options for b in partial_sums(k,s-k,t)}
                values.update(options)
                if len(values) >= 2:
                    break
            assert len(values) >= 2, (adj,left,marked)
            single += 1
    return joint,single


def strict_remainder_example():
    edges = [(u,v) for u in range(3) for v in range(3,6)]
    edges += [(u,6+u) for u in range(6)]
    sockets = (1,)*6 + (4,)*6
    adjacency = neighbors(12,edges)
    assert clique_free(adjacency)
    assert not degeneracy_condition(12,edges)
    assert remainder_condition(adjacency,protected=True)
    demands = native_demands(12,edges,sockets)
    verify_span(12,edges,sockets,demands)
    probes = set()
    for length in (1,2):
        for support in combinations(range(12),length):
            probes.add(tuple(int(u in support) for u in range(12)))
    return subsets(12,edges,sockets,demands,probes)


if __name__ == '__main__':
    joint = single = ranks = profiles = number = 0
    for n,edges in connected_graphs():
        adj = neighbors(n,edges)
        if not clique_free(adj):
            continue
        sockets = tuple(5-len(a) for a in adj)
        if min(sockets) >= 2:
            demands = native_demands(n,edges,sockets)
            a,b = pinned_sums(n,adj,sockets,demands)
            joint += a
            single += b
        elif remainder_condition(adj,protected=False):
            demands = native_demands(n,edges,sockets)
            verify_span(n,edges,sockets,demands)
            ranks += 1
            if remainder_condition(adj,protected=True):
                profiles += subsets(n,edges,sockets,demands)
                number += 1
    strict_count = strict_remainder_example()
    print(f'{joint} joint prescriptions through order six and {single} conditional subset profiles through order four passed')
    print(f'{ranks} physical ranks and {profiles} marked profiles on {number} eligible high-containing exteriors checked')
    print(f'Full physical span and {strict_count} probes on a twelve-site exterior with cubic K3,3 remainder passed')
