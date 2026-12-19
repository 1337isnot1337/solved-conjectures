#!/usr/bin/env python3
"""Expanded unequal-rate rail witness for the terminal-clock extension."""


def witness(j, s):
    a = [(0,0)]
    b = [(1,x) for x in range(8*j+1)]
    x = 0
    for i in range(1,2*j+1):
        a.extend(((x,2*i-1),(x,2*i)))
        if i in range(1,4*s,4) or i in range(3,4*s,4):
            x = 2-x
            a.append((x,2*i))
    assert x == 0
    z = a+b[::-1]
    assert len(z) == len(set(z)) == 12*j+2+2*s
    for (x,u),(y,v) in zip(z,z[1:]+z[:1]):
        assert (x==y and abs(u-v)==1) or (
            ({x,y}=={0,1} and (u if x==0 else v)*2==(v if x==0 else u)
             and (u if x==0 else v)%4==0) or
            ({x,y}=={0,2} and u==v and u%4==2))
    return len(z)


if __name__ == "__main__":
    observed = {witness(j,s) for j in range(10,50) for s in range(j//2+1)}
    assert set(range(122,600,2)) <= observed
    print("Expanded unequal-rate example: every even length 122 through 598 checked")
