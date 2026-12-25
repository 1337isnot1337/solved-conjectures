import numpy as np
import math

def distinct_dists(pts, tol=1e-7):
    n = len(pts)
    d2 = []
    for i in range(n):
        for j in range(i+1, n):
            dx = pts[i][0] - pts[j][0]
            dy = pts[i][1] - pts[j][1]
            d2.append(dx*dx + dy*dy)
    d2.sort()
    cnt = 1
    last = d2[0]
    for x in d2[1:]:
        if x - last > tol * max(1.0, last):
            cnt += 1
            last = x
    return cnt

def has_collinear(pts, tol=1e-7):
    n = len(pts)
    for i in range(n):
        x1, y1 = pts[i]
        for j in range(i+1, n):
            x2, y2 = pts[j]
            dx1, dy1 = x2 - x1, y2 - y1
            for k in range(j+1, n):
                x3, y3 = pts[k]
                area2 = abs(dx1*(y3 - y1) - dy1*(x3 - x1))
                if area2 < tol:
                    return True
    return False

# Test 1: Concentric rings of sizes m1, m2 (where m2 divides m1 or shares symmetry), plus optional center!
# Note: To get coincidences, ratio r must satisfy some distance equation:
#   (a) r * d1 = d2 (inner chord = outer chord)
#   (b) cross_dist(1, r, angle) = outer chord or inner chord
best = []
for m in range(5, 25):
    # outer ring m points, inner ring m points (offset 0 or pi/m)
    outer = [(math.cos(2*math.pi*j/m), math.sin(2*math.pi*j/m)) for j in range(m)]
    outer_d2 = sorted(set(round((outer[0][0]-outer[j][0])**2 + (outer[0][1]-outer[j][1])**2, 9) for j in range(1, m//2+1)))
    # Candidate r values from outer_d2[a]/outer_d2[b], and from 1 + r^2 - 2r cos(ang) = outer_d2[a]
    cand_r = set()
    for a in outer_d2:
        for b in outer_d2:
            if a < b:
                cand_r.add(math.sqrt(a / b))
    for off_idx, off in enumerate([0.0, math.pi/m]):
        angs = [2*math.pi*j/m + off for j in range(m)]
        for ang in set(round(math.cos(a), 9) for a in angs):
            for d2 in outer_d2:
                # r^2 - 2*r*ang + (1 - d2) = 0
                disc = 4*ang*ang - 4*(1 - d2)
                if disc >= -1e-12:
                    sd = math.sqrt(max(0.0, disc))
                    for r in [(2*ang + sd)/2, (2*ang - sd)/2]:
                        if 1e-4 < r < 1.0 - 1e-4:
                            cand_r.add(r)
        # Also cross = inner: 1 + r^2 - 2r*ang = r^2 * d2 => (1-d2)r^2 - 2r*ang + 1 = 0
        for ang in set(round(math.cos(a), 9) for a in angs):
            for d2 in outer_d2:
                A = 1.0 - d2
                if abs(A) < 1e-9:
                    if ang > 1e-4:
                        r = 1.0/(2*ang)
                        if 1e-4 < r < 1.0 - 1e-4: cand_r.add(r)
                else:
                    disc = 4*ang*ang - 4*A
                    if disc >= -1e-12:
                        sd = math.sqrt(max(0.0, disc))
                        for r in [(2*ang + sd)/(2*A), (2*ang - sd)/(2*A)]:
                            if 1e-4 < r < 1.0 - 1e-4:
                                cand_r.add(r)
        # Deduplicate cand_r
        rs = sorted(cand_r)
        uniq_r = []
        for r in rs:
            if not uniq_r or r - uniq_r[-1] > 1e-8:
                uniq_r.append(r)
        for r in uniq_r:
            inner = [(r*math.cos(2*math.pi*j/m + off), r*math.sin(2*math.pi*j/m + off)) for j in range(m)]
            pts = outer + inner
            k = distinct_dists(pts)
            target = len(pts)//2
            if k <= target + 1:
                col = has_collinear(pts)
                if not col or k < target:
                    best.append((k - target, len(pts), k, m, off_idx, r, col, '2ring'))
            # Also try + origin if m is odd
            if m % 2 == 1:
                pts0 = pts + [(0.0, 0.0)]
                k0 = distinct_dists(pts0)
                t0 = len(pts0)//2
                if k0 <= t0 + 1:
                    col0 = has_collinear(pts0)
                    if not col0 or k0 < t0:
                        best.append((k0 - t0, len(pts0), k0, m, off_idx, r, col0, '2ring+O'))
            # Also try outer(m) + sub-ring(m//2) if m even!
            if m % 2 == 0 and m >= 8:
                sub = inner[::2]
                pts_s = outer + sub
                ks = distinct_dists(pts_s)
                ts = len(pts_s)//2
                if ks <= ts + 1:
                    cols = has_collinear(pts_s)
                    if not cols or ks < ts:
                        best.append((ks - ts, len(pts_s), ks, m, off_idx, r, cols, 'm+m/2'))

best.sort()
print(f"Found {len(best)} near-tight configs; top 25:")
for row in best[:25]:
    print(row)
