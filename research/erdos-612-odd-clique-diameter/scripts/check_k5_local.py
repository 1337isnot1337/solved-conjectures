# Random numerical test of the purely algebraic local inequality k5_local_four_layer
# from KitaKen1/erdos-612-lean (lean/Erdos612/Local.lean).  Not a proof; Lean proves it.
# Phi(delta,a,b,c) = b/2 + c - (c-a)(2delta-b)/(10(a+c)).
# Hyp: a,b,c,d>=0, a<=d, a+c>0, b+d>0, t=a+b+c-delta, e=d-a, k in 1..4, b<=k t,
#      4t+(4-k)e-b-c>=0.   Claim: Phi(b,c,d)-Phi(a,b,c) <= d - 2delta/5.
import random
def Phi(dl,a,b,c): return b/2 + c - (c-a)*(2*dl-b)/(10*(a+c))
random.seed(1); worst=-1e18; tested=0
for _ in range(2_000_000):
    dl=random.uniform(1,100); a=random.uniform(0,3*dl)*random.choice([0,1,1]); b=random.uniform(0,3*dl)
    c=random.uniform(0,3*dl); d=a+random.uniform(0,3*dl)*random.choice([0,1,1]); k=random.randint(1,4)
    t=a+b+c-dl; e=d-a
    if a+c<=0 or b+d<=0 or b>k*t or 4*t+(4-k)*e-b-c<0: continue
    tested+=1
    worst=max(worst,(Phi(dl,b,c,d)-Phi(dl,a,b,c))-(d-2*dl/5))
print("tested",tested,"max violation (should be <= ~0):",worst)
