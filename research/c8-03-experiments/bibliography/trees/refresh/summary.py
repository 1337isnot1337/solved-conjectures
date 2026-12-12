from pathlib import Path
import json
P=Path(".")
from bs4 import BeautifulSoup
for f in ["a","b","c","ix"]:
 if P.joinpath(f).exists():open(f+'.txt','w').write(BeautifulSoup(open(f,"rb").read(),"html.parser").get_text("\n",strip=True))
if P.joinpath('ss').exists():
 for z in json.load(open("ss")).get('data',[]):print("cites",z['citingPaper']['title'])
for p in P.glob('dc*'):
 for a in json.load(open(p))['data']:
  s=a['attributes']['titles'][0]['title']
  if 'ramsey' in s.lower() or 'hypertree' in s.lower(): print(p,a['id'],s[:105])
