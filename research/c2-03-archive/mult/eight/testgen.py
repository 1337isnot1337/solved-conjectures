from pathlib import Path
import os
p=Path(os.environ['f'])
d=Path(__file__).parent
s=(p/'middle_check.py').read_text()
s=s.replace('assert Q(3, q) <= P and', 'assert Q(3, q) <= min(P+U-t, Q(1, 3)) and')
s=s.replace('assert 6*t-Q(1, 3) <= P','assert 6*t-Q(1, 3) <= Q(1, 3) and 5*t-Q(1, 3) <= P')
s=s.replace('N-4-(Q(1, 3)-T)/T','N-3-(Q(1, 3)-T)/T').replace('if q == 11:','if q <= 11:').replace('(1 if q == 11 else 2)','(1 if q <= 11 else 2)')
s=s.replace('all(cost(y, F) <= P for y in Y)','all(cost(y, F) <= P+s*unit*(y == u) for y in Y)')
s=s.replace('for q in range(10, 15):','for q in range(9, 15):').replace('if q >= 11:', 'if q >= 10:')
a=s.index('def main():')
s=s[:a]+'''def eight():
    P, D = Q(7, 24), Q(11, 24)
    assert 3*P-Q(2, 3) > Q(1, 8)
    assert Q(5, 8)-Q(1, 3) == P
    assert Q(9, 10)-3*P == Q(1, 40)
    assert 2*D > Q(9, 10)
    for M in (4, 5, 6):
        budget = Q(M, 8)
        count = min(M, 5)
        for j in range(count+1):
            if j*P < budget:
                c = count-j
                assert c >= 3
                assert budget-j*P <= {3: Q(1, 3), 4: Q(1, 2), 5: Q(5, 6)}[c]
    assert Q(9, 10)-2*P <= Q(1, 3) and Q(9, 10)-P <= Q(2, 3)


'''+s[a:]
s=s.replace('    rng = Random(1815)', '    eight()\n    rng = Random(1815)')
(d/'middle_check.py').write_text(s)
