import re,json,pathlib,subprocess,collections,sys
from pathlib import Path
d=Path(__file__).parent
def git(*args,input=None):
 return subprocess.check_output(['git',*args],input=input)
def files(ref,dirs):return git('ls-tree','-r','--name-only',ref,'--',*dirs).decode().splitlines()
r=sys.argv[1] if len(sys.argv)>1 else 'origin/research'
m=sys.argv[2] if len(sys.argv)>2 else 'origin/main'
rr=files(r,['research','results']);mm=files(m,['results','docs/research-results'])
dirs={};targs=[]
for f in rr:
 if not f.endswith('.md'):continue
 t=f.split('/')[1];b=f.split('/')[-1]
 if re.search('AUDIT|REVIEW|PROOF|RESULTS|README|RESOLUTION|CLOSURE',b,re.I):dirs.setdefault(t,[]).append(f)
mainset={t for f in mm for t in f.split('/')[1:-1]}
for t,fs in sorted(dirs.items()):
 if t in mainset:continue
 targs+=fs
data=git('cat-file','--batch',input=(''.join(r+':'+f+'\n' for f in targs)).encode())
off=0
bygroup=collections.defaultdict(list);refs=collections.defaultdict(set)
title={}
for f in targs:
 t=f.split('/')[1];b=f.split('/')[-1];k=data.index(b'\n',off);n=int(data[off:k].split()[-1]);s=data[k+1:k+1+n].decode(errors='replace');off=k+1+n+1
 refs[t].update(re.findall('(?:issues/|pull/|#)([0-9]{2,4})(?:\\b|/)',s))
 if t not in title or b=='README.md':title[t]=s[:160].replace('\n',' ')
 for p in re.split(r'\n\s*\n',s):
  if re.search(r'complete (?:proof|answer|solution|resolution)|we (?:answer|resolve|disprove|settle)|full (?:argument|result|proof|theorem)|\bremains open|\bstill open|\bunresolved (?:case|problem)|\bpublication|independent (?:mathematical )?review|\bwithdrawn|earlier resolution',p,re.I):
   bygroup[t].append((f,re.sub(r'\s+',' ',p)[:320]))
pr=json.load(open(d/'prs.json'))
pbrief=[(x['number'],(x['body'] or '')+x['head']['ref'],set(re.findall(r'(?:#|issues/)([0-9]{4})\b',x['body'] or ''))) for x in pr]
with open(d/'proof-gates' ,'w') as f:
 for t,fl in bygroup.items():
  tags=[n for n,body,rset in pbrief if t in body or rset & refs[t]]
  print(t,','.join(sorted(refs[t])[-7:]),','.join(map(str,tags))[:70],title[t][:92],sep='\t',file=f)
(d/'evidence.json').write_text(json.dumps(bygroup,ensure_ascii=False))
print('Research and published paths, screened proof files, distinct directories with gate language',len(rr),len(mm),len(targs),len(bygroup))
