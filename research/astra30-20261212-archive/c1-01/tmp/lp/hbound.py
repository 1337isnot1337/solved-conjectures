from math import isqrt

N = 10**9
MIN_H = 24081000  # 1 - 2 y/3, rounded down
MAX_H = 24083000  # rounded up
THIRD = N // 3
HALF = N // 2


def ceil(a, b):
    return -((-a) // b)


def contract(box):
    (l, v, d, h), (u, w, y, i) = box
    for _ in range(6):
        # parameters lambda, v=T/lambda, delta, h=lambda e
        d = max(d, MIN_H + 2 * MIN_H * N // u, v * h // N)
        hi = HALF - d - 3 * (MIN_H * (N+l) + h*N) // (2*N)
        if hi <= 0:
            return
        y = min(y, ceil(3*hi*hi, 4*N))
        if d > y:
            return
        # L >= sqrt(4d/3)
        root = isqrt(4*d*N//3)
        i = min(i, ceil(y*N, v), ceil(2*(HALF-d-root)*N - 3*MIN_H*(N+l), 3*N))
        l = max(l, 2 * MIN_H * N // (y-MIN_H))
        u = min(u, ceil((2*(HALF-d-root)-3*h)*N, 3*MIN_H) - N)
        w = min(w, ceil(y*N, h))
        if l > u or v > w or h > i:
            return
        lo = max(HALF-y-ceil(3*(MAX_H*(N+u)+i*N),2*N),root)
        e0, e1 = h*N//u, ceil(i*N,l)
        r0, r1 = HALF+e0//2, HALF+ceil(e1,2)
        a = max(l*N//w, lo*N//r1)
        b = min(ceil(u*N,v), ceil((N-lo)*N,N-r1))
        if y <= e0:
            return
        p = max(l*v//N, ((y+h)*N+MIN_H*(l+N))//(y-e0))
        q = min(ceil(u*w,N),ceil(y*N,e0))
        if lo > hi or a > b or p > q:
            return
        rad = hi*hi - 4*d*N//3
        if rad < 0:
            return
        c = (hi-isqrt(rad)-1)//2
        beta = THIRD+c
        m, M = HALF+d//2, HALF+ceil(y,2)
        C = min(hi-d,ceil((hi*N+b*(N-r0))*w*w, N*(2*w*w+N*N)),
                ceil(((N-lo)*N-a*(N-r1))*v*v,N*(v*v-N*N)))
        if C < c:
            return
        # Cost of the maximum class and active mass upper bound
        phi = ceil(q*(N-r0)-h*v,N)+M-N+y
        if phi < 0:
            return
        B = min(THIRD+1+C, ceil(b*(N-r0-e0+ceil(min(2*C,hi)*N,2*p)),N),
                ceil(phi*N*N,v*v-N*N))
        if B < beta:
            return
        C = min(C, ceil(B,2), ceil(B*(B-THIRD-d),2*B-(THIRD+1)-d-hi))
        if c > C:
            return
        a = max(a, beta*N//(N-r0-e0+ceil(C*N,p)))
        if a > b:
            return
        w0, w1 = max(0,r0-ceil(hi*N,a)),r1-lo*N//b
        if w1 < 0:
            return
        v = max(v,p*N//u,l*N//b)
        w = min(w,ceil(q*N,l),ceil(u*N,a))
        l = max(l,p*N//w,a*v//N)
        u = min(u,ceil(q*N,v),ceil(b*w,N))
        if l > u or v > w or 3*q*(M-r0) < (M-hi)*N:
            return
        # h v <= delta, T (M-r) >= M-b
        i = min(i,ceil(y*N,v),ceil(y*(q-N)*u-MIN_H*(N+l)*u, u*N+q*N))
        if h > i:
            return
    return ((l,v,d,h),(u,w,y,i)), (r0,r1,m,M,lo,hi,a,b,p,q,c,C,beta,THIRD+1+C,w0,w1,e0,phi,d,B)

