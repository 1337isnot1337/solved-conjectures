"""Check a specified period, or reproduce the exploratory finite Fourier scan."""

import argparse

import numpy as np


def probe(terms, scale, period):
    cutoff = 16 * scale
    if int(terms[-1]) < cutoff:
        raise ValueError("the input must cover sixteen times the requested scale")
    stop = terms.searchsorted(cutoff)
    times = terms[:stop].astype(float) / cutoff
    weights = np.exp(-16 * times)
    total = weights.sum()

    def amplitude(cycles):
        return abs(np.sum(weights * np.exp(2j * np.pi * cycles * times))) / total

    if period is not None:
        return [(period, amplitude(cutoff / period))]

    from scipy.optimize import minimize_scalar

    bins = 1 << 19
    edges = np.linspace(0, cutoff, bins + 1)
    counts = np.diff(terms.searchsorted(edges))
    expected = np.diff(np.sqrt(8 * edges / np.pi))
    centers = (np.arange(bins) + 0.5) / bins
    spectrum = abs(np.fft.rfft((counts - expected) * np.exp(-16 * centers)))
    candidates = np.arange(40, bins // 5)
    strongest = candidates[np.argsort(spectrum[candidates])[-36:][::-1]]
    selected = []
    results = []
    for candidate in strongest:
        if any(abs(candidate - earlier) < 3 for earlier in selected):
            continue
        selected.append(candidate)
        peak = minimize_scalar(
            lambda cycles: -amplitude(cycles),
            bounds=(candidate - 1.0, candidate + 1.0),
            method="bounded",
            options={"xatol": 0.005},
        )
        results.append((cutoff / peak.x, amplitude(peak.x)))
        if len(results) == 2:
            break
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", help="sorted little-endian uint64 positive terms")
    parser.add_argument("scale", type=int)
    parser.add_argument("--period", type=float, help="test this period directly")
    args = parser.parse_args()
    if args.scale < 1 or (args.period is not None and args.period <= 0):
        parser.error("scale and period must be positive")
    sequence = np.memmap(args.terms, dtype="<u8", mode="r")
    for period, value in probe(sequence, args.scale, args.period):
        print(f"{args.scale} {period:.6f} {value:.6f}")
