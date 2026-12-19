#!/usr/bin/env python3
"""Exact joins of the necessary cap face templates."""
from itertools import permutations

LEFT = ((0,4),(4,1),(1,5),(5,2),(2,6),(6,0),(6,3))
LEFT_STUBS = (0,1,2,3,3)
STEP = ((7,8),(8,3),(8,1))
STEP_STUBS = (0,2,3,7,7)


def right(kind, switch, gap):
    if kind == 0:
        return [(j + 11, 16 + j) if leg == 0 else (16 + j, 11 + (j+1)%5)
                for j in range(5) if j != gap for leg in range(2)], range(11,16)
    size = 5 if kind == 1 else 4
    root, other, middle = 11, 21, 22
    edges = [(root,middle),(middle,other)]
    for j in range(size):
        if j == gap:
            continue
        u, v = 11+j, 11+(j+1)%size
        if u == root and switch != 1:
            u = other
        if v == root and switch != 0:
            v = other
        edges.extend(((u,16+j),(16+j,v)))
    ports = list(range(11,11+size))
    if kind == 2:
        ports.append(root if switch == 2 else other)
    return edges, ports


def survivor_count(kind, switch, gap, has_step):
    edges, ports = right(kind,switch,gap)
    edges += list(LEFT) + (list(STEP) if has_step else [])
    left = STEP_STUBS if has_step else LEFT_STUBS
    count = 0
    for dest in sorted(set(permutations(ports))):
        graph = [set() for _ in range(23)]
        for u,v in edges:
            assert u != v and v not in graph[u]
            graph[u].add(v)
            graph[v].add(u)

        def path(start,end,length):
            def dfs(u,k,visited):
                if u == end:
                    return k == 0
                if k == 0:
                    return False
                return any(dfs(v,k-1,visited | (1 << v))
                           for v in graph[u] if not visited & (1 << v))
            return dfs(start,length,1 << start)

        for u,v in zip(left,dest):
            if u == v or v in graph[u] or any(path(u,v,l) for l in (3,7,15)):
                break
            graph[u].add(v)
            graph[v].add(u)
        else:
            count += 1
    return count


if __name__ == "__main__":
    for kind, switches, gaps in ((0,(-1,),range(5)), (1,range(3),(-1,)), (2,range(3),range(4))):
        for step in (0,1):
            cases = [survivor_count(kind,switch,gap,step) for switch in switches for gap in gaps]
            assert not any(cases), (kind, step, cases)
            print(kind,step,cases)

