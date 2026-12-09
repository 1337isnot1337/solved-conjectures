#!/usr/bin/env python3
"""Exact checks for the endpoint exchanges in the finite Erdős 36 problem."""

from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_adjacent_contacts import autocorrelation, dot, midpoint_row, odd_column
from check_cell_transfers import columns, expansions, gradients, slopes
from check_end_depths import data, endpoint_counts, moved_peak
from check_plateau_exchanges import require
from check_reflection_rates import incidence, reflection_parts
from check_shift_distribution import direction


def side(values, i, j):
    return values[i+j] - values[i] if 0 <= i+j < len(values) else 0


def end_pair(a, k):
    end = len(a)-1
    even = [s+t for s,t in zip(direction(a,end), direction(a,end-k))]
    odd = [s+t for s,t in zip(odd_column(a,end), odd_column(a,end-k))]
    return even, odd


def covariance(pair, k):
    return sum(autocorrelation(v,k) for v in pair)


def check_identities():
    total = 0
    for n in range(1, 6):
        length, end = 2*n, 2*n-1
        for other_red in combinations(range(1,end), n-1):
            a = [int(i == 0 or i in other_red) for i in range(length)]
            u = [x-y for x,y in zip(a,a[::-1])]
            moment = dot(range(length),u)
            for i in range(length):
                row = sum((2*j-end)*side(u,i,j)+(length+1-2*j)*side(u,i,-j)
                          for j in range(1,length))
                require(row == 2*(moment+length*sum(u[:i])), "weighted endpoint response")
                for r in range(2*length-1):
                    value = u[r-i]+u[i] if 0 <= r-i < length else 0
                    require(value == -side(u,i,end-r), "polynomial coefficient at each lag")
            for j in range(1,length):
                v, o = direction(a,j), odd_column(a,j)
                for k in range(1,length):
                    x = v[k]-v[end-k]
                    y = o[k]+o[end-k]
                    require(x+y == 2*side(u,k,j) and x-y == 2*side(u,k,-j),
                            "even and odd endpoint derivatives")
            for k in range(1,length):
                v, o = end_pair(a,k)
                for i in range(length):
                    require((1-2*a[i])*v[i] >= abs(o[i]), "inward pulse on both phases")
                    require(v[i]+o[i] == 2*(side(a,i,end)+side(a,i,end-k))
                            and v[i]-o[i] == 2*(side(a,i,-end)+side(a,i,k-end)),
                            "two directed supports")
                h, g = a[k], a[end-k]
                expected = 2*(h*(2-g)+(1-g)*(1+h))
                require(covariance((v,o),k) == expected, "last covariance coefficient")
                require(all(covariance((v,o),j) == 0 for j in range(k+1,length)),
                        "zero above selected magnitude")
            total += 1
    return total


def independent_modulo(columns_, prime):
    """A pivot in every integer column modulo a prime proves rational independence."""
    basis = {}
    for values in columns_:
        v = [x % prime for x in values]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                scale = pow(v[i],-1,prime)
                basis[i] = [(x*scale) % prime for x in v[i:]]
                break
            factor = v[i]
            v[i:] = [(x-factor*y) % prime for x,y in zip(v[i:],basis[i])]
        else:
            return False
    return True


def return_columns(u):
    prefix = 0
    for k,value in enumerate(u):
        if k and prefix == 0:
            yield k, [0]*k+[x+value for x in u]+[0]*(len(u)-1-k)
        prefix += value


def check_centered_words():
    counts = []
    for n in range(2, 15, 2):
        length = 2*n
        count = 0
        for tail in product((-1,0,1),repeat=n-1):
            half = (1,)+tail
            if half.count(0) % 2 or sum((2*i+1-length)*x for i,x in enumerate(half)):
                continue
            u = half+tuple(-x for x in reversed(half))
            matrix = [col for _,col in return_columns(u)]
            require(independent_modulo(matrix,1009), "dependent return columns modulo 1009")
            count += 1
        counts.append(count)
    require(counts == [0,1,6,34,233,1634,11837], "all feasible centered half-words")
    return sum(counts)


def check_mirror_complements():
    count = 0
    for n in range(1,11):
        for rest in product((-1,1),repeat=n-1):
            half = (1,)+rest
            u = half+tuple(-x for x in reversed(half))
            entries = list(return_columns(u))
            require(all(k%2 == 0 for k,_ in entries), "even returns on a unit-step bridge")
            require(independent_modulo([col for _,col in entries],1009), "surjective mirror-complement responses")
            count += 1
    return count


def check_example():
    a = list(map(int,"1000001011011101111110000100"))
    length = len(a)
    _, _, peak, pos, neg = data(a)
    require(peak == 6 and pos == [1,2,4,5,6,7,8,10] and neg == [4,5,6,8,10,11,15],
            "all maximizing knots")
    contacts = pos+[-k for k in neg]
    J = [4,5,6,8,10]
    require(endpoint_counts(a,contacts) == (14,14), "every cell is a maximizing endpoint")
    rows = gradients(a,contacts)
    v, w = reflection_parts(a)
    require(slopes(gradients(a,[1,5]),v) == [8,-3]
            and slopes(gradients(a,[1,5]),w) == [-4,2], "incompatible reflection rates")
    u = [-x for x in w]
    require(dot(range(length),u) == 0 and [u[j] for j in J] == [0,0,1,0,-1],
            "centered endpoints and exceptional largest magnitude")
    # A prescribed mean. Its unmodified quadratic term raises two of the tied overlaps.
    d = [-3774,3774,3774,3774,27410,3774,-6751,6751,-4526,-3774,3774,-3774,
         -19471,-3774,53948,-3774,-43062,-44731,-3774,-4526,-3774,3774,3774,
         27410,32146,-110482,3774,82110]
    native, odd = columns(a), [odd_column(a,j) for j in range(1,length)]
    rank, (coeff,) = expansions(native,[d])
    require(rank == 25 and expansions(odd,[])[0] == 26 and
            [dot(row,coeff) for row in zip(*native)] == d, "native mean and both ranks")
    require(all((1-2*h)*x>0 for h,x in zip(a,d)) and sum(d)==0, "strict inward mean")
    first = slopes(rows,d)
    require(max(first) == 0 and {k for k,x in zip(contacts,first) if x == 0}
            == {j*s for j in J for s in (-1,1)}, "precisely the five paired magnitudes")
    require([autocorrelation(d,k) for k in J] ==
            [2444509032,551348544,-850329963,2762986338,-518468317], "native curvatures")
    D = incidence(a)[1]
    require([dot(midpoint_row(a,k),D) for k in [-6,-5,4,5]] == [-2]*4,
            "strict incidence on the four zero-slope edges")
    B = [0]*len(J)
    for k in reversed(J[:-1]):
        cov = [covariance(end_pair(a,k),j) for j in J]
        factor = 1
        while B[J.index(k)]+factor**2*cov[J.index(k)] <= 0:
            factor += 1
        B = [x+factor**2*y for x,y in zip(B,cov)]
    require(min(B[:-1])>0 and B[-1] == 0, "triangular covariance")
    require(max(slopes(gradients(a,[10,-10]),direction(a,10))) <= -peak,
            "second-order correction at both remaining knots")
    # Signed perturbations at already fractional means, including the exceptional knot.
    b = [1]+[0]*(length-2)+[-1]
    c = [1]+[0]*(length-2)+[1]
    x = [-p-q+r for p,q,r in zip(native[3],native[5],native[14])]
    y = [-p-q+r for p,q,r in zip(odd[3],odd[5],odd[14])]
    require([x[k]-x[-1-k]+y[k]+y[-1-k] for k in J] == [2]*len(J),
            "common signed endpoint response")
    dirs = ([16*p+q for p,q in zip(b,x)], [16*p+q for p,q in zip(c,y)])
    require([covariance(dirs,k) for k in J] == [26,38,2,6,14],
            "actual autocorrelations on all five magnitudes")

    move = [p+q+r for p,q,r in zip(native[0],native[1],native[6])]
    require(moved_peak([8*h+x for h,x in zip(a,move)],8) ==
            (Fraction(379,896),[-4,3]), "ordinary native competitor at every real shift")
    return B


if __name__ == "__main__":
    n = check_identities()
    B = check_example()
    mirror_count = check_mirror_complements()
    count = check_centered_words()
    print(f"Endpoint identities on {n} balanced opposite-ended words with the first cell red.")
    print(f"Verified the 28-cell prescribed mean, triangular covariance {B}, and peak 379/896.")
    print(f"Certified rational independence on every return for {count} centered asymmetries through length 28.")
    print(f"Verified the complete return rank on {mirror_count} mirror-complementary words through length 20.")
