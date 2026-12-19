import os,json,subprocess as sp,sys,re
from pathlib import Path
w=Path(os.environ['W']);n=w/sys.argv[1];b=w/sys.argv[2]
a={d["number"]:d for d in json.loads((n/'open.json').read_bytes())};cs=json.loads((w/'comments.json').read_bytes())
def git(*args):return sp.check_output(["git",*args]).decode(errors='replace')
main,r=(n/'refs').read_text().splitlines()
adds=set((n/'candidates').read_text().splitlines())-set((b/'candidates').read_text().splitlines())
for f in sorted(adds):
 body=git("show",r+':'+f)
 text=next((s for s in body.splitlines()if re.search(r"partial|unresolved|remains open|does not|not a proof|full (?:conjecture|claim|problem)",s,re.I)),"")
 print('signal',f.split('/')[-1],text[:165])
print('main open matches')
for line in (n/'triage.tsv').read_text().splitlines():
 s=line.split('\t')
 if s[2] or not s[3]:continue
 i=int(s[0])
 print(i,a[i]['title'],a[i].get('labels',[{}])[:1] and [l['name']for l in a[i]['labels']])
 for f in s[3].split(','):
  body=git('show',main+':'+f)
  print(f,' '.join(body.splitlines()[:5])[:220],next((y[:175]for y in body.splitlines()if re.search(r'partial|unresolved|remaining|remains open|endpoint|restricted|we do not',y,re.I)),'' ))
 if cs[str(i)]:print(cs[str(i)][-1]['createdAt'],cs[str(i)][-1]['body'][-270:].replace('\n',' '))
