default(parisizemax,1500000000);
B=bnfinit(y^4+6*y^2-3,1);a=Mod(y,B.pol);print("quartic certified ",bnfcertify(B)," discriminant ",B.disc);f=rnfequation(B,x^3-60*a^3);L=bnfinit(f,1);print("degree12 discr ",L.disc," cyc ",L.cyc," abs ",f);print("degree twelve certified ",bnfcertify(L));
