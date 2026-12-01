"""Exact finite covering certificate for a freely prescribed ternary digit."""

from check_suffix_cover import verify_gap, verify_log_approximation


def verify_head_cover():
    modulus = 27
    rows = [1] + [0] * (modulus - 1)
    total = 0
    for base, depth in [(5, 9), (7, 7)]:
        for position in range(1, depth):
            weight = base**position
            change = weight if base == 5 else 0
            for _ in range(base // 2):
                rows = [
                    row | (rows[(r - change) % modulus] << weight)
                    for r, row in enumerate(rows)
                ]
                total += weight

    # A target h accepts head sums h-1 through h-5.
    buffered = []
    for row in rows:
        combined = 0
        for t in range(1, 6):
            combined |= row << t
        buffered.append(combined)

    top = total + 6
    assert top == 1388334
    fringe = 128564
    core = ((1 << (top + 1 - 2 * fringe)) - 1) << fringe
    for start in range(modulus):
        valid = 0
        for t in range(5):
            valid |= buffered[(start + t) % modulus]
        assert valid & core == core


if __name__ == "__main__":
    verify_head_cover()
    verify_log_approximation()
    verify_gap(9, 7, 1000000)
    print("Verified every central head target, every five-residue arc, and all later anchor gaps.")
