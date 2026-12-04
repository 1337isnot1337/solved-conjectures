"""Compare light-matching cut tests with physical F5 currents on all prism spokes."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def ring_currents(spokes):
    """Outgoing rim currents in cyclic order, with an outward spoke at each site."""
    rows = []
    for incoming in range(1, 5):
        y = incoming
        row = []
        for j in spokes:
            y = (y-j) % 5
            if not y:
                break
            row.append(y)
        else:
            if y == incoming:
                rows.append(tuple(row))
    return rows


def all_direct_currents(k):
    witnesses = []
    for spokes in product(range(-2, 3), repeat=k):
        rings = ring_currents(spokes), ring_currents([-j for j in spokes])
        for upper, lower in product(*rings):
            witnesses.append((spokes, upper+lower))
    return witnesses


def audit_robust_classes(k, marked, rim, mate, all_edges, no_carry_rows, reference, counts):
    """Check the exact worst cut demand independently on each proper bipartition."""
    n = 2*k
    full = (1 << n)-1
    shores = range(1, full, 2)
    crossing_marks = {s: [j for j,i in enumerate(marked)
                          if ((s >> mate[i][0]) ^ (s >> mate[i][1])) & 1]
                      for s in shores}
    widths = {s: sum(((s >> u) ^ (s >> v)) & 1 for u,v in all_edges) for s in shores}
    for magnitudes in product((0,1,2), repeat=len(marked)):
        rows = no_carry_rows.get(magnitudes, ())
        # At a light vertex or an odd pinned current the two rim centers differ.
        if (k-len(marked)+sum(m % 2 for m in magnitudes)) % 2:
            assert not rows and magnitudes not in reference
            counts['parity-incompatible magnitude classes'] += 1
            continue
        number_signs = 2**sum(m != 0 for m in magnitudes)
        assert len(rows) == 4*number_signs
        centers = reference[magnitudes]
        maximum = [0]*(1 << (n-1))
        for target, _ in rows:
            # These are the actual signed unit divergences, computed separately
            # from the predicted maximum. Evaluate all subset sums as integers.
            subset_sums = [0]
            for value in target:
                subset_sums += [x+value for x in subset_sums]
            for s in shores:
                maximum[s//2] = max(maximum[s//2], abs(subset_sums[s]))

        passes_all_cuts = True
        for s in shores:
            ring_terms = [0,0]
            for i,(u,v) in enumerate(rim):
                cut_sign = ((s >> u) & 1)-((s >> v) & 1)
                ring_terms[i//k] += cut_sign*(2*centers[i]-5)
            predicted_twice = (2*sum(magnitudes[j] for j in crossing_marks[s])
                               + sum(abs(t) for t in ring_terms))
            assert 2*maximum[s//2] == predicted_twice
            passes_all_cuts &= predicted_twice <= 2*widths[s]
        # Feasibility here comes from original F5 row enumeration per sign and phase.
        assert passes_all_cuts == all(feasible for _,feasible in rows)
        counts['parity-compatible magnitude classes'] += 1
        counts['robust magnitude classes'] += passes_all_cuts
        counts['shore maxima up to complementation'] += len(shores)
        counts['direct no-carry sign/phase comparisons'] += len(rows)


def run_prism(k):
    n = 2*k
    vertices = range(n)
    full = (1 << n)-1
    rim = [(v, k*(v//k)+(v%k+1)%k) for v in vertices]
    mate = [(i, k+i) for i in range(k)]
    physical = rim+mate
    neighbors = [sum(1 << w for a,b in physical for u,w in ((a,b),(b,a)) if u == v)
                 for v in vertices]

    def connected(s):
        reach = s & -s
        while reach:
            expanded = reach
            for v in vertices:
                if (reach >> v) & 1:
                    expanded |= neighbors[v] & s
            if expanded == reach:
                return reach == s
            reach = expanded
        return False

    def boundary(edges, s):
        return sum(((s >> u) ^ (s >> v)) & 1 for u,v in edges)

    # Absolute cut differences let us store just the shore containing site zero.
    bonds = [(s, boundary(physical,s)) for s in range(1,full,2)
             if connected(s) and connected(s ^ full)]
    direct = all_direct_currents(k)
    counts = Counter()

    for mark_count in range(k+1):
        for marked in combinations(range(k),mark_count):
            light = [i for i in range(k) if i not in marked]
            terminal = tuple(v for i in marked for v in (i,k+i))
            terminal_set = set(terminal)
            physical_sections = Counter()
            for spokes,y in direct:
                if any(abs(spokes[i]) != 1 for i in light):
                    continue
                values = tuple(spokes[i] for i in marked)
                lifts = tuple(y[v]-y[k*(v//k)+(v%k-1)%k] for v in terminal)
                phase = tuple(2 if y[k*i] % 2 else 3 for i in range(2))
                physical_sections[values,lifts,phase] += 1

            edges = rim+[mate[i] for i in light]
            # Count every orientation of H by its signed unit divergence.
            @lru_cache(maxsize=None)
            def orientation_counts(index):
                if index == len(edges):
                    return {(0,)*n: 1}
                u,v = edges[index]
                result = Counter()
                for old, multiplicity in orientation_counts(index+1).items():
                    for sign in (-1,1):
                        target = list(old)
                        target[u] += sign
                        target[v] -= sign
                        result[tuple(target)] += multiplicity
                return result

            actual_orientations = orientation_counts(0)
            orientation_counts.cache_clear()
            cut_data = [
                (tuple(v for v in vertices if (s >> v) & 1), boundary(edges,s), c,
                 tuple(pos for pos,i in enumerate(marked) if boundary([mate[i]],s)))
                for s,c in bonds
            ]
            cut_data.sort(key=lambda entry: entry[2])
            visited_feasible = set()
            no_carry_rows = defaultdict(list)
            reference_centers = {}

            @lru_cache(maxsize=None)
            def check_residual_capacities(centers):
                # Work in doubled units so every half-capacity stays exact.
                for s,_ in bonds:
                    directed = [((s >> u) & 1)-((s >> v) & 1) for u,v in edges]
                    c = sum(abs(x) for x in directed)
                    divergence = sum(centers[i]*directed[i] for i in range(n))
                    upper = lower = 0
                    for i,direction in enumerate(directed):
                        if direction:
                            twice_baseline = 5-2*centers[i] if i < n else 0
                            upper += 2-direction*twice_baseline
                            lower += 2+direction*twice_baseline
                    assert upper == 2*(c+divergence) and lower == 2*(c-divergence)
                    assert min(upper,lower) >= c
                return True

            @lru_cache(maxsize=None)
            def first_violated_bond(target):
                for sites, residual_width, physical_width, crossing in cut_data:
                    if abs(sum(target[v] for v in sites)) > residual_width:
                        return physical_width, crossing
                return None

            for values in product(range(-2,3), repeat=mark_count):
                sockets = tuple(j for x in values for j in (x,-x))
                choices = [tuple(t for t in range(-3,4) if (t+j)%5 == 0) for j in sockets]
                feasible = no_carry = False
                for lifts in product(*choices):
                    if sum(lifts):
                        continue
                    r = dict(zip(terminal,lifts,strict=True))
                    literal = all(t == -j for t,j in zip(lifts,sockets,strict=True))
                    for phase in product((2,3),repeat=2):
                        centers = []
                        for ring_index,seed in enumerate(phase):
                            value = seed
                            base = k*ring_index
                            for i in range(k):
                                centers.append(value)
                                v = base+(i+1)%k
                                if v not in terminal_set or r[v]%2:
                                    value = 5-value
                            if value != seed:
                                break
                        else:
                            target = tuple(r.get(v,0)-centers[v]+centers[k*(v//k)+(v%k-1)%k]
                                           for v in vertices)
                            assert check_residual_capacities(tuple(centers))
                            amount = physical_sections[values,lifts,phase]
                            assert amount == actual_orientations.get(target,0)
                            witness = first_violated_bond(target)
                            assert bool(amount) == (witness is None)
                            if witness is not None:
                                width, crossing = witness
                                assert width <= 7*mark_count - 2 - 2*(k % 2)
                                assert width <= sum(abs(t) for t in lifts) + len(crossing) - 2
                                if literal:
                                    assert width <= sum(1 + 2*abs(values[i]) for i in crossing) - 2
                            counts['balanced carry/phase sections'] += 1
                            counts['feasible sections'] += bool(amount)
                            if literal:
                                magnitudes = tuple(abs(j) for j in values)
                                no_carry_rows[magnitudes].append((target, bool(amount)))
                                if phase == (2,2):
                                    assert reference_centers.setdefault(magnitudes, tuple(centers)) == tuple(centers)
                            if amount:
                                visited_feasible.add((values,lifts,phase))
                                feasible = True
                                no_carry |= literal
                counts['prescriptions'] += 1
                counts['feasible prescriptions'] += feasible
                counts['require a carry'] += feasible and not no_carry
                if k == 3 and marked == (0,1) and values == (2,2):
                    assert feasible and not no_carry
            # Every directly obtained row must occur in a closed, balanced section.
            assert visited_feasible == set(physical_sections)
            audit_robust_classes(k, marked, rim, mate, edges, no_carry_rows,
                                 reference_centers, counts)
            check_residual_capacities.cache_clear()
            first_violated_bond.cache_clear()
    assert counts['prescriptions'] == 6**k
    print(f'{k}-gonal prism: {dict(counts)}',flush=True)
    return counts


if __name__ == '__main__':
    total = sum((run_prism(k) for k in (3,4,5)), Counter())
    assert total == {
        'prescriptions': 9288,
        'feasible prescriptions': 3192,
        'require a carry': 1174,
        'balanced carry/phase sections': 171024,
        'feasible sections': 9362,
        'parity-compatible magnitude classes': 672,
        'parity-incompatible magnitude classes': 672,
        'robust magnitude classes': 186,
        'shore maxima up to complementation': 278880,
        'direct no-carry sign/phase comparisons': 18576,
    }
    print('total:',dict(total))
