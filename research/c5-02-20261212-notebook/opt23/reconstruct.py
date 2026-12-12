# Recover which inequalities enter the projection.
s=open('pal5.py').read()
s=s.replace('pdata=defaultdict(list)','pdata=defaultdict(list)\nallscales=defaultdict(list)')
s=s.replace('A*=n/(sp.linalg.norm(A)*1.5)','factor=n/(sp.linalg.norm(A)*1.5);A*=factor\n allscales[n].append(np.sqrt(factor)/d)')
s=s.replace('for key,n,u,a,b0 in cb:','captured=[]\nfor key,n,u,a,b0 in cb:')
s=s.replace('for key,n,u,at,ar in cb:', 'for n0,(key,n,u,at,ar) in enumerate(cb):\n  r=[0,1,2,3,4][sum(n0>=k for k in (1,2,5,12))]')
s=s.replace('  yield R','  captured.extend([("cut",n0,key,u,aa.astype(int)) for aa in U])\n  yield R')
s=s.replace('import indep','import indesc as indep')
s=s.replace('a=list(cutupdate(x))+list(indep.separate(ctx,x))','''a=list(cutupdate(x))
 ext=list(indep.separate(ctx,x))
 if ext:
  captured.extend([desc for row,desc in ext]);a.extend([row for row,desc in ext])''')
s=s.replace("with open(args.prefix+'-mat','wb') as out:pickle.dump((ineq,pdata,H.shape[0]),out)",'''with open(args.prefix+'-mat','wb') as out:pickle.dump((ineq,pdata,H.shape[0],captured,allscales,hz),out)''')
open('recover.py','w').write(s)
