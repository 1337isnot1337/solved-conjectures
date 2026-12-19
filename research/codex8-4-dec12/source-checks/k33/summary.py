import glob, json,re,pathlib
for name in sorted(glob.glob('pl[0-9]')+glob.glob('hx[0-9]')+['lm','oc','dem']):
 try:raw=pathlib.Path(name).read_text();d=json.loads(raw)
 except: continue
 if name=='dem':print(str(d['data']['attributes']['descriptions'])[:850]);continue
 print(name,len(raw),raw[:90], re.findall(r'.{0,22}(?:Erd[oő]s (?:problem )?#?567\b|size.linear|K_?\{?3,3).{0,65}',raw,re.I)[:4])
for name in ['openai','mathdiscoveries','wiki.txt','day.txt','fc','candidate','ed.txt','forum.txt','aux.R1','aux.R2']:
 try:r=pathlib.Path(name).read_text()
 except:continue
 print(name,len(r),re.findall(r'.{0,18}(?:Erd[oő]s (?:problem )?#?567\b|size.linear|K_?\{?3,3|theorem erdos_567).{0,56}',r,re.I)[:4])
