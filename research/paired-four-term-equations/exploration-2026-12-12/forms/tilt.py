from pathlib import Path
p=Path('check_strips.py')
s=p.read_text()
s=s.replace('6: (6000, "125.629", "153.565", "297.991", "1444.610", "462.566"),','6: (6000, "121.965", "152.720", "304.703", "1167.570", "198.042"),').replace('91669','80134')
i=s.index('def spectrum(')
j=s.index('    if g:',i)
z=s.index('    # Multiply the difference',j)
s=s[:i]+'''def shifted_average(l, r, a, b, c, d, k, g):
    # Test the average of the unshifted and shifted cyclic sums in (5).
    require(2/r-b >= 5*g/4)

    def elementary(S, U):
        # Power sums of v_i, then of alpha*S+(2/r-beta*S)*v_i-gamma*S*v_i^2.
        cosines = [1, 1-2*U, 1-8*U+8*U*U]
        power = []
        for j in range(2*l+1):
            val = comb(2*j, j)+2*sum((-1)**(h*l)*comb(2*j, j-h*l)*cosines[h]
                                      for h in range(1,j//l+1))
            power.append(F(l*val, 4**j))
        elementary_values = [F(1)]
        sums = [0]
        poly = [F(1)]
        for j in range(1,l+1):
            out = [F(0)]*(len(poly)+2)
            for i, v in enumerate(poly):
                out[i] += a*S*v
                out[i+1] += (2/r-b*S)*v
                out[i+2] -= g*S*v
            poly = out
            sums.append(sum(x*y for x,y in zip(poly, power)))
            elementary_values.append(sum((-1)**(i-1)*sums[i]*elementary_values[j-i]
                                         for i in range(1,j+1))/j)
        return elementary_values[-2:]

    def test(S):
        e, f = elementary(S, 0)
        u, v = elementary(S, S)
        return l*r*r*(c+(c*k+d)*S)*f*v-4*S*(1+k*S)*(e*v+u*f)

    # Newton forward interpolation on the consecutive integers.
    vals = [test(i) for i in range(2*l+6)]
    p = [F(0)]*len(vals)
    term = [F(1)]
    t = 0
    while vals:
        for j, v in enumerate(term):
            p[j] += v*vals[0]
        vals = [y-x for x, y in zip(vals, vals[1:])]
        term = [(x-t*y)/(t+1) for x,y in zip([F(0)]+term, term+[F(0)])]
        t += 1
    require(p[:2] == [0,0])
    p = p[2:]
    m = len(p)-1
    return positive_bernstein([sum(p[i]*comb(j, i)/comb(m,i) for i in range(j+1))
                               for j in range(m+1)])


'''+s[i:j]+'''    if g:
        return shifted_average(l, r, a, b, c, d, k, g)
'''+s[z:]
p.write_text(s)
