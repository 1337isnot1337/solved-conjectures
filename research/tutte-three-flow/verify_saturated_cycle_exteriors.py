"""Linear ternary tests against independent native gate and cap calculations."""

from itertools import combinations, product
from random import Random

from verify_diamond_network_smoothing import physical_gate


def layout(parents):
    n = len(parents)+1
    children = [[] for _ in range(n)]
    for child, parent in enumerate(parents, 1):
        children[parent].append(child)
    unary = [[i]*(3-len(group)-(i != 0)) for i,group in enumerate(children)]
    return [i for group in unary for i in group], list(enumerate(parents, 1))


def forms(data, layout):
    unary, edges = layout
    candidates = [[] for _ in range(len(edges)+1)]
    tests = []
    for i,(a,x,y) in zip(unary,data):
        z = (x-a) % 3
        candidates[i].append(z)
        tests.extend([y, (a+x-y+z) % 3])
    for (child,parent),(a,b,c) in reversed(list(zip(edges, data[len(unary):]))):
        s,t = candidates[child]
        tests.append((s-t) % 3)
        chosen = (-s-t) % 3
        blocked = (a+chosen-b) % 3
        candidates[parent].append(blocked)
        tests.extend([(c+chosen) % 3, (a+b-c+blocked) % 3])
    tests.extend((a-b) % 3 for a,b in combinations(candidates[0],2))
    assert len(tests) == 5*(len(edges)+1)+4
    return tests


def feasible(data, layout, gate):
    # Use the actual gate values, without leaf elimination or linear tests.
    unary, edges = layout
    for row in product(range(3),repeat=len(edges)+1):
        if any(((a+row[i]) % 3,x,(a+x-y+row[i]) % 3,y) not in gate
               for i,(a,x,y) in zip(unary,data)):
            continue
        if all(((a+row[u]) % 3,(b+row[v]) % 3,(c+row[u]) % 3,
                (a+b-c+row[v]) % 3) in gate
               for (u,v),(a,b,c) in zip(edges, data[len(unary):])):
            return True
    return False


def combine(rows, signs):
    return [tuple(sum(s*cell[j] for s,cell in zip(signs,cells)) % 3 for j in range(3))
            for cells in zip(*rows)]


def tree_checks():
    rng = Random(53275)
    gate = physical_gate()
    count = orbits = zeros = 0
    for parents in [(), (0,), (0,0), (0,1), (0,0,0), (0,0,1,1), (0,1,1,3,3)]:
        spec = layout(parents)
        blocks = sum(map(len,spec))
        for iteration in range(90):
            rows = [[tuple(rng.choices(range(3),k=3)) for _ in range(blocks)] for _ in range(3)]
            if iteration % 3 == 0:
                # Force a failed baseline using a different local label at each incidence.
                used = [0]*(len(parents)+1)
                edges = []
                for child,parent in spec[1]:
                    a,b=(1-used[child]) % 3,(1-used[parent]) % 3
                    edges.append((a,b,a))
                    used[child] += 1
                    used[parent] += 1
                native = []
                for i in spec[0]:
                    native.append(((1-used[i]) % 3,1,1))
                    used[i] += 1
                rows[0] = native+edges
                if iteration % 2 == 0:
                    rows[1:] = [[(0,0,0)]*blocks for _ in range(2)]
            test_rows = [forms(row,spec) for row in rows]
            all_failed = True
            for signs in product((1,2),repeat=len(rows)):
                joint = combine(rows,signs)
                tests = forms(joint,spec)
                assert tests == [sum(s*x for s,x in zip(signs,values)) % 3
                                 for values in zip(*test_rows)]
                ok = feasible(joint,spec,gate)
                assert ok == (0 in tests)
                all_failed &= not ok
                zeros += not ok
                count += 1
            assert all_failed == all(sum(x != 0 for x in col) == 1 for col in zip(*test_rows))
            orbits += 1
    return count, orbits, zeros


def cap_checks():
    points = [(1,1,1), (0,1,2), (1,0,2), (1,2,0)]
    expansions = [[v,tuple(-x % 3 for x in v)] for v in points]
    complete = list(combinations(range(4),2))
    sockets = [sorted(v for e in complete for v in e if i in e and i != v) for i in range(4)]
    cap_cases = 0
    for size in range(3):
        for active in combinations(range(4),size):
            if not active:
                continue
            # One cap for each set of at most two available projective lines.
            orders = [list(range(3)) for _ in range(4)]
            if 0 not in active:
                missing = next(j for j in (1,2,3) if j not in active)-1
                for u in (1,2,3):
                    orders[u].remove(missing)
                    orders[u].insert(sockets[u].index(0),missing)
            elif len(active) == 2:
                permitted = active[1]-1
                for u in range(4):
                    orders[u].remove(permitted)
                    orders[u].insert(sockets[u].index((u+1) % 4),permitted)
            words=[w for j in active for w in expansions[j]]
            for assignment in product(words,repeat=4):
                flux=lambda u,v: assignment[u][orders[u][sockets[u].index(v)]]
                assert any((flux(u,v)+flux(v,u)) % 3 for u,v in complete)
                cap_cases += 1

    # With nonzero class moment the strong terminal is zero on every unpaired
    # site. Both terminals incident to the two-copy side would have to be live.
    dipoles = [w for j in (1,2,3) for w in expansions[j]]
    for a,b in product(dipoles,repeat=2):
        assert any(a[i] == 0 or b[i] == 0 or (a[i]+b[i]) % 3 for i in range(3))
        cap_cases += 1
    for values in product((1,2),repeat=3):
        assert any(values[i] == values[(i+1) % 3] for i in range(3))
        cap_cases += 1
    return cap_cases


def cut_checks():
    selected = range(5)
    triples = list(combinations(selected,3))
    labels = [sum(1<<k for k,t in enumerate(triples) if i in t) for i in selected]
    assert all(label.bit_count() == 6 for label in labels)
    assert all((a^b).bit_count() == 6 for a,b in combinations(labels,2))
    assert 3*(4*2+3) > 3*len(triples)
    quartet = list(combinations(range(4),2))
    for mask in range(1,15):
        crossing = [(a,b) for a,b in quartet if ((mask>>a) ^ (mask>>b)) & 1]
        assert sum(2 if e in ((0,1),(2,3)) else 1 for e in crossing) >= 4


if __name__ == '__main__':
    count,orbits,failed = tree_checks()
    print(f'{count} exact native rows, {failed} failed, {orbits} signed exterior orbits')
    print(f'{cap_checks()} physical terminal assignments in the exterior caps')
    cut_checks()
    print('All five ear codes and every corner cut in the two-copy cap verified')
