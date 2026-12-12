from pathlib import Path

s = Path("uniform_seven_check.py").read_text()
s = (s.replace("for uniform-seven.md", "for uniformities seven and eight")
     .replace("    V = 127", "    V = (1 << len(rates))-1")
     .replace("for i in range(7)]", "for i in range(len(rates))]")
     .replace("def main():", "def seven():")
     .replace('print("Parameters"', 'print("Seven", "parameters"'))
s = s[:s.index('if __name__')]
s += '''def eight():
    rng = Random(1240808)
    counts = Counter()
    for delta in [Q(1, 30), Q(1, 21), Q(2, 35), Q(1, 10), Q(1, 2)]:
        H = Q(1, 2)+delta
        s = min(60*delta, Q(24, 7))
        T, h = 12-s, 60*delta-s
        assert 7*T >= 60 and 2*T <= 20
        assert 14+2*s < 21 and 2+3*s <= 12+s and 2+3*s < 2*T
        assert 16-T < T and 60-3*T < 40 and 2*T+3*(12+s) > 60
        assert 12+3*T >= 40-s and 2*(3*s-8) < T
        rates = tuple(Q(x, 60) for x in (0, s, 0, 8+h, 0, 10, s, 0))
        assert sum(rates) == min(H-Q(1, 7), delta+H-Q(1, 5))
        if delta == Q(1, 30):
            assert sum(rates) == H-Q(1, 6)
        examples = [[(255, d, 1)] for d in range(8)]
        examples += [[(3, 1, 4), (252, 3, 2)], [(15, 2, 3), (240, 2, 1)]]
        for _ in range(50):
            terms = []
            for _ in range(rng.randint(2, 8)):
                B = rng.randint(1, 255)
                terms.append((B, rng.randrange(B.bit_count()), rng.randint(1, 20)))
            examples.append(terms)
        for terms in examples:
            if test_order(H, rates, terms):
                counts[str(delta)] += 1
    print("Eight", "deltas", len(counts), "sample orders", sum(counts.values()), dict(counts))


if __name__ == "__main__":
    seven()
    eight()
'''
Path("branch_check.py").write_text(s)
