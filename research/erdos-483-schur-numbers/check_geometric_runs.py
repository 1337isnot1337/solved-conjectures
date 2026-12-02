"""Check the geometric progression bound against all even shifts through modulus 1024."""

for q in range(3, 11):
    n = 1 << q
    branch = n // 4
    counts = 0
    for ratio in range(1, n, 4):
        order = []
        x = 1
        while not order or x != 1:
            order.append(x)
            x = x * ratio % n
        # First prefix length containing x,y with x-y=z; order+1 if absent.
        first = [len(order) + 1] * n
        for i, x in enumerate(order):
            for j in range(i):
                y = order[j]
                for z in ((x - y) % n, (y - x) % n):
                    first[z] = min(first[z], i + 1)
        for z in range(2, n, 2):
            v = (z & -z).bit_length() - 1
            max_len = first[z] - 1
            assert max_len / branch <= 2 * (2 ** (-v) + 2 ** (-(q - v)))
            counts += 1
    print(q, counts)
