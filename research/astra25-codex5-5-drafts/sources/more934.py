from pathlib import Path
from bs4 import BeautifulSoup
import json,re,requests,concurrent.futures
for f in ['omega','wiki','aix','eap','mathdisc','cambie','status','thread','openai']:
 d=' '.join(BeautifulSoup(Path(f).read_text(),'html.parser').stripped_strings)
 print(f, [x[:192] for x in re.findall(r'.{0,38}(?:line.graph diameter|Erd[oő]s.{0,6}(?:#)?934\b|253.?/?.?225|2607\.02698|2103\.11898|2608\.03965|strong clique index|Kumar.{1,22}Pragada).{0,120}',d,re.I)[:3]])
def get(f):
 u=json.loads(f.read_text())['id'].split('/')[-1]
 r=requests.get('https://api.openalex.org/works?filter=cites:'+u,timeout=27)
 print(f,r.status_code,[a['title'] for a in r.json().get('results',[])])
 Path('c'+str(f)).write_bytes(r.content)
with concurrent.futures.ThreadPoolExecutor(2) as X: list(X.map(get,Path('.').glob('oa*')))
