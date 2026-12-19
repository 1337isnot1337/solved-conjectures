import json,re,os,sys,collections
from pathlib import Path
d=Path(os.environ['ST'])/sys.argv[1];a=json.load(open(d/'artifacts.json'));plist=json.load(open(d/'open.json'));b=json.load(open(d/'gql.json'))
pr=[x for x in plist if 'pull_request' in x];phrases='closes? |positive answer|negative answer|[Dd]isprov|counterexample to|[Ss]olves?|[Rr]esolv|[Ff]ull (?:resolution|answer|theorem|proof)|[Cc]omplete (?:proof|disproof|solution|resolution)|confirms? (?:the|this) (?:proof|disproof)|[Pp]rior resolution|publication.ready'
ign='remain[s]? (?:open|unresolved)|no (?:full|claim|resolution|complete)|does not |do not |not a (?:resolution|counterexample|complete|proof)|unresolved|no unconditional|not (?:solve|settle|disprove)|not (?:a )?full|would (?:resolve|solve|prove)|solved-conjectures|doesn.t (?:settle|resolve)|not resolved|not an? (?:answer|resolution)|incomplete'
def match(t):
 t=re.sub(r'https?://\S+','',t);t=re.sub('solved-conjectures','',t);s=re.split(r'(?<=[.!?]) |\n',t)
 return next((x for x in s if not re.search(ign,x,re.I) and re.search('(?:^|[^a-z])(?:'+phrases+')',x,re.I)),None)
z=collections.defaultdict(list)
for x in a:
 if x['covered']:continue
 sl=x['f'].split('/')[1]
 t='\n'.join([x['first']]+x['hits']);h=match(t)
 if h:z[sl].append((x,h))
out=open(d/'sift','w')
for sl,v in z.items():
 issues={n for x,_ in v for n in x['issues']};pids={p['number'] for p in pr if sl in str(p['body']) or any('#'+str(i) in str(p['body']) for i in issues if i>20)}
 print(sl,','.join(map(str,issues)),','.join(map(str,pids)),v[0][1][:134],sep='\t',file=out)
out.close()
print('sift',len(z),'prs',len(pr),'new to main',[(x['number'],x['title'][:38]) for x in pr if x['number']>=1696 and str(x['number']) in b and b[str(x['number'])]['baseRefName']=='main'][:35])
print('statuses',collections.Counter((p['baseRefName'],p['mergeStateStatus']) for p in b.values()))
