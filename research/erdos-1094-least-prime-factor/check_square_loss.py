"""Cross-check the exact loss from successful powers following a failed power."""

from math import comb, isclose, isqrt, log, sqrt

from check_position import position_divisor, primes_through


def log_loss(k, r, primes):
    loss = 0.0
    for p in primes:
        if p * p > k:
            break
        power = p
        prefix = True
        while power <= k:
            passed = r % power >= k % power
            if passed and not prefix:
                loss += log(p)
            prefix = prefix and passed
            power *= p
    return loss


def main():
    small_primes = primes_through(100)
    for k in range(2, 101):
        for r in range(k):
            d = k * comb(k - 1, r)
            m = position_divisor(k, r, small_primes)
            assert isclose(log_loss(k, r, small_primes), log(d // m), abs_tol=1e-11)

    print("k   loss/sqrt(k) at floor(k/3) and floor(k/2)")
    primes = primes_through(isqrt(10**10))
    for k in (10**4, 10**6, 10**8, 10**10):
        values = [log_loss(k, k // div, primes) / sqrt(k) for div in (3, 2)]
        print(k, *(f"{value:.5f}" for value in values))


if __name__ == "__main__":
    main()
