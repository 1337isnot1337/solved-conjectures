import json,os,re
from pathlib import Path
from bs4 import BeautifulSoup
for key in ['henrec','pr183']:
 a=json.load(open(key))
 print(key,str(a.get('metadata',{}).get('title') or a.get('body'))[:280])
for key in ['trureturing','formal-conjectures','awards','solved-conjectures','personal','open-math-agents','ssdoi0','ssdoi1','ssdoi2','ss2301.12878','ss1805.05454','valency','pal2']:
 try:a=json.load(open(key))
 except: print(key,open(key).read()[:70]);continue
 b=(a.get('items') or a.get('data')or a.get('results')or [])
 if not isinstance(b,list):print(key,str(b)[:90]); continue
 w=[str(e.get('citingPaper',{}).get('title')or e.get('title')or e.get('full_name')or ((e.get('attributes',{}).get('titles') or [''])[0])) for e in b if isinstance(e,dict)]
 print(key,len(w),[i[:85] for i in w if re.search('1192|basis|bases|square.mean|representations?|sumset|[rR]uzsa',i,re.I)][:8])
for f in ['aix','social','claims','pris','eap','mathdisc','openai','omega']:
 a=' '.join(BeautifulSoup(Path(f).read_bytes(),'html.parser').stripped_strings)
 b=re.findall('.{0,25}(?:1192|additive bas|square.mean|asymptotic bas|just basis).{0,65}',a,re.I)
 print(f,len(a),len(b),b[:2])
