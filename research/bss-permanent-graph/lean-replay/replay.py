"""Integer grid control for the guarded rational lowering of a 2x2 example."""
from fractions import Fraction
from itertools import product

count = false_accepts_without_guard = 0
for a, b, c, d, y in product(range(-2, 3), repeat=5):
    perm = a*d + b*c
    oracle = y == perm
    if a == 0:
        actual = y == perm             # Explicit fallback, never divide by zero.
    else:
        assert Fraction(a, a) == 1     # Ambient identity not a factor witness.
        actual = Fraction(a*y, a) == Fraction(a*perm, a)
    numerator = (a*y)*a - (a*perm)*a
    assert numerator == a*a*(y-perm)
    assert actual == oracle
    if a != 0:
        assert (numerator == 0) == actual
    false_accepts_without_guard += numerator == 0 and not actual
    count += 1
assert (count, false_accepts_without_guard) == (3125, 520)
print(f"{count} exact inputs agreed; removing the guard gives {false_accepts_without_guard} false accepts.")
