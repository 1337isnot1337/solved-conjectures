"""Check the finite state recurrence and exact values for 4 and 4k+6.

Run with python3 -I -B check.py. Only the standard library is needed.
"""

from functools import cache


def mex(values):
    value = 0
    while value in values:
        value += 1
    return value


# Direct play on the least representatives of 1, 2, 3 modulo four.
@cache
def direct(x, y, z):
    assert y <= min(2*x, 2*z) and abs(x-z) <= y
    # A move to 2 or 3.
    options = {(min(x, z)-3)//2, 1 if x == 5 else 2}
    for a in range(5, x, 4):
        b = min(y, 2*a)
        options.add(direct(a, b, min(z, a+b)))
    for b in range(6, y, 4):
        options.add(direct(min(x, z+b), b, min(z, x+b)))
    for c in range(7, z, 4):
        b = min(y, 2*c)
        options.add(direct(min(x, c+b), b, c))
    return mex(options)


def compare(i, row, mask):
    for k, layer in enumerate(row):
        effective = min(i, k)
        assert len(layer) == effective + 2
        for a, bit in enumerate(layer):
            x, z = 2*i+3, 2*(i+2*a+1)+3
            if x % 4 == 3:
                x, z = z, x
            y = 4*effective + 6
            assert bit == (1 << direct(x, y, z)) & mask


def next_row(i, bound, mask, history, past):
    # One bit per tracked value. Larger values are represented by zero.
    row = []
    for k in range(bound+1):
        if k > i:
            row.append(row[i])
            continue
        blocked = past[k] | (2 if i == 1 else 4)
        if i < mask.bit_length():
            blocked |= 1 << i
        # Reduce the larger label below i.
        for d in range(1, len(history)+1, 2):
            earlier = history[-d][k]
            blocked |= earlier[min(d//2, len(earlier)-1)]
        layer = []
        for a in range(k+2):
            options = blocked
            # Reduce i. The difference of the odd labels increases by d.
            for d in range(2, len(history)+1, 2):
                earlier = history[-d][k]
                options |= earlier[min(a+d//2, len(earlier)-1)]
            # Reduce the even coin.
            for t in range(k):
                options |= row[t][min(a, t+1)]
            bit = (options+1) & ~options & mask
            layer.append(bit)
            # The next larger label may also be lowered to this one.
            blocked |= bit
        row.append(tuple(layer))
    return tuple(row)


def certify(bound, cutoff, stop):
    mask = (1 << (cutoff+1))-1
    width = 2*bound + 3
    past = [0]*(bound+1)
    history = []
    seen = {}
    terminals = [set() for _ in range(bound+1)]
    for i in range(1, stop+1):
        if len(history) == width:
            retired = history.pop(0)
            for k, layer in enumerate(retired):
                past[k] |= layer[-1]
        if i > max(width, cutoff):
            # Compare complete states, including every retained table entry.
            state = (i % 2, tuple(past), tuple(history))
            if state in seen:
                return seen[state], i, terminals
            seen[state] = i
        row = next_row(i, bound, mask, history, past)
        if i <= 28:
            compare(i, row, mask)
        history.append(row)
        for k, layer in enumerate(row):
            if layer[-1]:
                terminals[k].add(layer[-1].bit_length()-1)
    raise AssertionError("No repeated state certified")


def main():
    assert __debug__, "Use a Python interpreter with assertions enabled"
    cutoff = 18
    start, end, terminals = certify(11, cutoff, 2700)
    assert (start, end) == (1213, 2653)
    values = []
    for moves in terminals:
        result = mex({2, *values} | moves)
        assert result <= cutoff
        values.append(result)
    assert values == [0, 1, 4, 6, 7, 10, 11, 12, 13, 15, 17, 18]
    print(f"Repeated state before rows {start} and {end}, period {end-start}.")
    print(f"Direct comparison evaluated {direct.cache_info().currsize} positions.")
    print("Values after 4 and 4k+6 for k from 0 to 11:", *values)


if __name__ == "__main__":
    main()
