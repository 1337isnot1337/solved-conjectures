"""Count ordered pairs of Rosen terms at distance at most isqrt(X) in [X, 2X)."""

import argparse
from collections import deque
import gzip
import hashlib
from math import isqrt
from pathlib import Path


def count_intervals(source, scales):
    with gzip.open(source, 'rt', encoding='ascii') as terms:
        header = next(terms).rstrip().split(',')
        if len(header) != 2:
            raise ValueError('expected two columns in the release CSV')
        rows = (int(line.split(',', 1)[1]) for line in terms)
        value = next(rows, None)
        for scale in scales:
            while value is not None and value < scale:
                value = next(rows, None)
            width = isqrt(scale)
            neighbors = deque()
            count = pairs = occupied = 0
            previous_bin = -1
            while value is not None and value < 2 * scale:
                while neighbors and value - neighbors[0] > width:
                    neighbors.popleft()
                pairs += 1 + 2 * len(neighbors)
                neighbors.append(value)
                count += 1
                current_bin = (value - scale) // width
                occupied += current_bin != previous_bin
                previous_bin = current_bin
                value = next(rows, None)
            if value is None:
                raise ValueError('the file ends before the requested interval is certified complete')
            yield scale, width, count, pairs, occupied


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('terms', type=Path, help='terms_1e14.csv.gz from cubres v1.2.0')
    args = parser.parse_args()
    with args.terms.open('rb') as compressed:
        digest = hashlib.file_digest(compressed, 'sha256').hexdigest()
    if digest != '8914a11c41a88399ea720fc4d6f03cc9abb33510b7252ff4bf3c94e009c23c1b':
        raise SystemExit('the compressed CSV differs from the v1.2.0 release manifest')
    print('X width terms ordered_pairs occupied_bins')
    for result in count_intervals(args.terms, [10**k for k in (6, 8, 10, 12, 13)]):
        print(*result)
