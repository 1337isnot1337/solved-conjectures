from flint import fmpz_poly as P,ctx,arb
ctx.prec=100
for d in range(9,24):
 f=P([1]*(d-4)+[0,-1,-1,-1,1])
 for g,k in f.factor()[1]:
  rp=[float(z.real) for z,i in g.complex_roots() if z.imag.is_zero() and z.real>arb(2).sqrt() and z.real<(arb(5).sqrt()+1)/2]
  if len(rp)>1:
   print(d,f,g,rp,flush=True)
   quit()
