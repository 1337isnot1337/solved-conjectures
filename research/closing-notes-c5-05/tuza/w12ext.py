import itertools,json
FA = {(0, 1, 2), (0, 4, 5), (1, 3, 5), (2, 3, 4), (0, 1, 3), (0, 2, 3), (0, 1, 4), (1, 2, 4), (0, 2, 5), (1, 2, 5)}
FORB_FA=set(itertools.combinations(range(6),3))-FA
def run():
    # Complete N = 12 balanced symmetric Class A classification
    forb_mask = [[0] * 6 for _ in range(6)]
    for a, b, c in FORB_FA:
        for x, y, z in itertools.permutations((a, b, c)):
            forb_mask[x][y] |= 1 << z

    def enum_n12(row0, collect_all=False):
        n = 12
        adj = [[-1] * n for _ in range(n)]
        deg = [[0] * 6 for _ in range(n)]
        allowed = [[63] * n for _ in range(n)]
        trail = []

        def set_val(u, v, c):
            w = 1 if u == v else 1
            if u == v:
                adj[u][u] = c
                deg[u][c] += 1
                trail.append(("E", u, u, c))
                if deg[u][c] > 2:
                    return False
                if deg[u][c] == 2:
                    bit = ~(1 << c)
                    for y in range(n):
                        if adj[u][y] == -1 and (allowed[u][y] & (1 << c)):
                            trail.append(("M", u, y, allowed[u][y]))
                            allowed[u][y] &= bit
                            if y != u:
                                allowed[y][u] &= bit
                            if allowed[u][y] == 0:
                                return False
                return True

            adj[u][v] = adj[v][u] = c
            deg[u][c] += 1
            deg[v][c] += 1
            trail.append(("E", u, v, c))
            if deg[u][c] > 2 or deg[v][c] > 2:
                return False
            for x in (u, v):
                if deg[x][c] == 2:
                    bit = ~(1 << c)
                    for y in range(n):
                        if adj[x][y] == -1 and (allowed[x][y] & (1 << c)):
                            trail.append(("M", x, y, allowed[x][y]))
                            allowed[x][y] &= bit
                            if y != x:
                                allowed[y][x] &= bit
                            if allowed[x][y] == 0:
                                return False
            for z in range(n):
                if z == u or z == v:
                    continue
                cuz, cvz = adj[u][z], adj[v][z]
                if cuz != -1 and cvz == -1:
                    fm = forb_mask[c][cuz]
                    if allowed[v][z] & fm:
                        trail.append(("M", v, z, allowed[v][z]))
                        allowed[v][z] &= ~fm
                        allowed[z][v] &= ~fm
                        if allowed[v][z] == 0:
                            return False
                elif cvz != -1 and cuz == -1:
                    fm = forb_mask[c][cvz]
                    if allowed[u][z] & fm:
                        trail.append(("M", u, z, allowed[u][z]))
                        allowed[u][z] &= ~fm
                        allowed[z][u] &= ~fm
                        if allowed[u][z] == 0:
                            return False
                elif cuz != -1 and cvz != -1:
                    if (forb_mask[c][cuz] >> cvz) & 1:
                        return False
            for x in range(n):
                for col in range(6):
                    need = 2 - deg[x][col]
                    if need > 0:
                        avail = 0
                        bit = 1 << col
                        for y in range(n):
                            if adj[x][y] == -1 and (allowed[x][y] & bit):
                                avail += 1
                        if avail < need:
                            return False
            return True

        def undo(mark):
            while len(trail) > mark:
                item = trail.pop()
                if item[0] == "E":
                    _, u, v, c = item
                    if u == v:
                        adj[u][u] = -1
                        deg[u][c] -= 1
                    else:
                        adj[u][v] = adj[v][u] = -1
                        deg[u][c] -= 1
                        deg[v][c] -= 1
                else:
                    _, u, v, oldm = item
                    allowed[u][v] = oldm
                    if u != v:
                        allowed[v][u] = oldm

        for j, c in enumerate(row0):
            assert set_val(0, j, c)

        sols = []
        nodes = 0

        def bt():
            nonlocal nodes
            nodes += 1
            best_e = None
            best_cnt = 10
            for u in range(1, n):
                for v in range(u, n):
                    if adj[u][v] == -1:
                        cnt = allowed[u][v].bit_count()
                        if cnt == 0:
                            return False
                        if cnt < best_cnt:
                            best_cnt = cnt
                            best_e = (u, v)
            if best_e is None:
                sols.append([r[:] for r in adj])
                return not collect_all
            u, v = best_e
            m = allowed[u][v]
            for c in range(6):
                if (m >> c) & 1:
                    mark = len(trail)
                    if set_val(u, v, c) and bt():
                        return True
                    undo(mark)
            return False

        bt()
        return sols, nodes
    l_sols, l_nodes = enum_n12([3, 3, 0, 0, 1, 1, 2, 2, 4, 4, 5, 5], collect_all=True)
    assert len(l_sols) == 641
    json.dump(l_sols,open("w12all.json","w"))
run()
