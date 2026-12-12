from pathlib import Path
s=Path('seven_order.py').read_text()
a='            for Y in combinations(left, 3):'
b='''            # In a counterexample every D-admissible trial must leave just
            # one J-failure and a four-point obstruction after fixing it.
            opts = []
            for v in left:
                F = sum(B)+v
                opts.append(inc(v, sum(B)) > 57)
                arcs = []
                for x in left:
                    if x != v:
                        arcs.append(smt.Or(*[inc(y, F+x) > 42 for y in left
                                             if y != v and y != x]))
                opts.append(smt.And(inc(v, sum(B)) > 36, w[F] <= 42, *arcs,
                                    *[inc(x, sum(B)) <= 36 for x in left if x != v]))
            solver.add(smt.Or(*opts))
'''
s=s.replace(a,b+a)
Path('fast.py').write_text(s)
