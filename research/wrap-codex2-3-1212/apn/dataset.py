import requests,zlib,struct,re,collections
for u in ['https://media.githubusercontent.com/media/Darrionat/dim8-quadratic-apn-exclude-multiplicities/main/dim8_quadratics_August25_BLLPR.zip','https://raw.githubusercontent.com/Darrionat/dim8-quadratic-apn-exclude-multiplicities/main/dim8_quadratics_August25_BLLPR.zip']:
 try:
  with requests.get(u,headers={'Range':'bytes=0-262143'},stream=True,timeout=22) as r:
   print(r.status_code,r.headers.get('Content-Range'),flush=True)
   if not r.ok:continue
   b=next(r.iter_content(262144))
   if not b.startswith(b'PK'):print(b[:82]);continue
   n,m=struct.unpack_from('<HH',b,26);print(b[30:30+n])
   z=zlib.decompressobj(-15).decompress(b[30+n+m:],3500000);open('sample','wb').write(z)
   print(z[:90],len(z));rows=z.splitlines()[:-1]
   for row in rows:
    v=list(map(int,re.findall(rb'\d+',row)))
    if len(v)!=255:continue
    if any(x%4!=1 for x in v):print('mixed',collections.Counter(v));break
   else:print('no mixed',len(rows))
   break
 except Exception as e:print(str(e)[:160])
