import json,subprocess,pathlib
t=' "cyclotomic Littlewood" OR "Littlewood cyclotomic" OR "Borwein-Choi" '
groups=['repo:1337isnot1337/solved-conjectures','repo:the-omega-institute/trureturing','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','repo:PrincipiaMathOrg/math-solutions repo:leanprover-community/mathlib4','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards']
qs=[('ISSUE',x+t) for x in groups[:-1]]+[('REPOSITORY',t+'in:name,description,readme'), ('ISSUE','"Littlewood cyclotomic" "Borwein"'),('REPOSITORY','"Littlewood cyclotomic" "Borwein" in:readme'),('ISSUE','repo:1337isnot1337/solved-conjectures "cyclotomic Littlewood"'),('ISSUE','repo:the-omega-institute/trureturing "cyclotomic Littlewood"'),('ISSUE','repo:lefttosolve2/open-math-agents "cyclotomic Littlewood"')]
qs+= [('ISSUE', 'repo:1337isnot1337/solved-conjectures "Littlewood cyclotomic"'), ('ISSUE', '"1807.11693" "Borwein"'), ('REPOSITORY','"Littlewood cyclotomic" "Choi" "Borwein" in:readme'), ('ISSUE','"Borwein" "Choi"')]
q='query {'+'\n'.join('q%d:search(type:%s,query:%s,first:30){issueCount repositoryCount nodes{ ...on Issue{url title} ...on PullRequest{url title} ...on Repository{nameWithOwner} }}'%(i,typ,json.dumps(s)) for i,(typ,s) in enumerate(qs))+'}'
z=subprocess.run(['gh','api','graphql','-f','query='+q],capture_output=True);pathlib.Path('gitq').write_bytes(z.stdout);print(z.stderr.decode()[:260])
for key,v in (json.loads(z.stdout).get('data') or {}).items():
 if v: print(key,v['issueCount']+v['repositoryCount'],[(x.get('nameWithOwner') or (x['url'].split('/')[-1]+':'+x['title']))[:95] for x in v['nodes']][:14])
