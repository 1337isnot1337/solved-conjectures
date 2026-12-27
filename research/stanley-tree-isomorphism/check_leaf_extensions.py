"""Exact finite checks of the spacing and leaf-extension arguments."""

from collections import Counter
from math import prod

from check_spine_transfer import bag_test, edge_polynomial, forests, reduce_tree, trees
from check_twig_order import coefficients, polynomial_values, require, transfer


def multiply(left, right, n=None):
    size = len(left) + len(right) - 1
    if n is not None:
        size = min(size, n)
    out = [0] * size
    for i, a in enumerate(left):
        for j, b in enumerate(right[:size-i] if i < size else []):
            out[i+j] += a * b
    return out


def invert(series, n):
    require(series[0] == 1, "constant term")
    out = [1]
    for i in range(1, n):
        out.append(-sum(a * out[i-j] for j, a in enumerate(series[1:i+1], 1)))
    return out


def evaluate(message, x):
    return sum(a * x[j] for j, a in enumerate(message, 1))


def extend(message, x, length=1):
    for _ in range(length):
        message = [evaluate(message, x)] + message
    return message


def attach(message, x, twigs):
    for d in twigs:
        message = multiply(message, extend([1], x, d))
    return message


def path_message(bags, lengths, x):
    row = attach([1], x, bags[0])
    for length, bag in zip(lengths, bags[1:]):
        row = attach(extend(row, x, length), x, bag)
    return row


def prefixes(lengths, bags, x, n):
    """Compute the left series using cuts and independently using (8)."""
    y = extend([1], x, n-1)[::-1]
    denominators = [1]
    for d in bags[0]:
        denominators = multiply(denominators, y[:d+1], n)
    w = attach([1], x, bags[0])
    bare = w
    initial = [0] * n
    for j in range(len(w), n):
        initial[j] = evaluate(bare, x)
        bare = extend(bare, x)
    predicted = multiply(initial, invert(denominators, n), n)
    predicted[0] = 1
    direct = [1] + [0] * (n-1)
    for i, l in enumerate(lengths):
        inv = invert(denominators, n)
        for _ in range(l):
            if len(w) < n:
                v = evaluate(w, x)
                for j in range(n-len(w)):
                    direct[len(w)+j] += v * inv[j]
            w = extend(w, x)
        if i+1 == len(lengths):
            break
        d, = bags[i+1]
        denominators = multiply(denominators, y[:d+1], n)
        runs = []
        bare = w
        for _ in range(d):
            runs.append(evaluate(bare, x))
            bare = extend(bare, x)
        correction = multiply(multiply(runs, y, n), invert(denominators, n), n)
        for j in range(n-len(w)):
            predicted[len(w)+j] -= correction[j]
        w = attach(w, x, [d])
    require(direct == predicted, ("prefix series", lengths, bags))
    return direct


def check_small(tree, lengths, bags):
    order = len(tree)
    x = [0] + [(-1)**i * (i*i + 3*i + 7) for i in range(1, order+1)]
    n = order - max(sum(bags[0]), sum(bags[-1]), max(map(sum, bags)))
    left = prefixes(lengths, bags, x, n)
    right = prefixes(lengths[::-1], bags[::-1], x, n)
    polynomial = multiply(left, right, n)
    for bag in bags:
        for d in bag:
            polynomial = multiply(polynomial, extend([1], x, d)[::-1], n)
    explicit = [0] * n
    all_forests = forests(tree)
    for parts, count in all_forests.items():
        for i, size in enumerate(parts):
            if order-size < n:
                explicit[order-size] += count * prod(
                    x[j] for k, j in enumerate(parts) if k != i)
    require(polynomial == explicit, ("marked forest", lengths, bags))
    return sum(all_forests.values())


def check_variation(bags, lengths):
    """The next coefficient after (1) of the ordered-twig theorem."""
    order = 1 + sum(lengths) + sum(map(sum, bags))
    word = tuple(b[0] for b in bags[1:-1])
    n = len(word)
    t = lengths[1:] + lengths[:1]
    points = list(range(2, n+6))
    v = [1] * (n+3) + [-n-2]
    samples = []
    for h in range(order+1):
        x = polynomial_values(order, h, points, v)
        samples.append(evaluate(path_message(bags, lengths, x), x)
                       - evaluate(path_message(bags, t, x), x))
    coeffs = coefficients(samples)
    predicted = sum(
        (a-b) * sum(transfer(word[:i] + (0,) + word[i:], points, v))
        for i, (a, b) in enumerate(zip(lengths, t)))
    require(not any(coeffs[:n+4]) and coeffs[n+4] == predicted,
            ("inserted zero", lengths, bags))
    return predicted != 0


def check_extensions(k):
    x = [0] + [i**3 - 2*i + 3 for i in range(1, 80)]
    a = path_message([[1, 2], [2], []], [3, 1], x)
    b = path_message([[1, 2], [1], []], [3, 2], x)
    require(evaluate(a, x) == evaluate(b, x), "same unrooted prefix")
    for delay, d in ((1, k), (k, 1)):
        before = extend(attach(a, x, [d]), x, delay)
        after = attach(extend(a, x, delay), x, [d])
        diff = evaluate(multiply(after, b), x) - evaluate(multiply(before, b), x)
        expected = evaluate(a, x) * (evaluate(extend(b, x, k), x)
                                      - evaluate(extend(a, x, k), x))
        require(diff == expected and diff != 0, ("commutator", delay, d))
    if k > 1:
        fork = attach(a, x, [1, k-1])
        extra = evaluate(fork, x) - evaluate(extend(a, x, k), x)
        expected = (x[1] * evaluate(extend(a, x, k-1), x)
                    - evaluate(extend([1], x, k-1), x) * evaluate(a, x))
        require(extra == expected, ("fork", k))


def main():
    counts = Counter()
    for tree in trees(12):
        hubs = {i for i, adj in enumerate(tree) if len(adj) == 3}
        if len(hubs) < 2:
            continue
        edges = reduce_tree(tree)
        shape = bag_test(edges, hubs, edge_polynomial(edges, hubs))
        if shape:
            lengths, bags = shape
            counts["forests"] += check_small(tree, lengths, bags)
            counts["prefix products"] += 1
    for n in range(2, 10):
        for a in (2, 3, 4):
            lengths = [1 + (i*i+a*i+1) % 4 for i in range(n+1)]
            bags = [[1, a]] + [[1+(a*i+i*i) % 5] for i in range(n)] + [[1, a]]
            counts["nonzero"] += check_variation(bags, lengths)
            counts["spacing tests"] += 1
    require(counts["nonzero"] > 0, "nontrivial spacing variations")
    for k in range(1, 13):
        check_extensions(k)
        counts["brackets"] += 2
        counts["forks"] += k > 1
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
