import json,subprocess,pathlib
t=' "van der Waerden radius" OR "Minc 13" OR "Sinkhorn radius" '
groups=['repo:1337isnot1337/solved-conjectures','repo:the-omega-institute/trureturing','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','repo:PrincipiaMathOrg/math-solutions repo:leanprover-community/mathlib4','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards']
qs=[('ISSUE',x+t) for x in groups[:-1]]+[('REPOSITORY',t+'in:name,description,readme'), ('ISSUE','"Sinkhorn" "permanent"'),('REPOSITORY','"Sinkhorn" "permanent" in:readme'),('ISSUE','repo:1337isnot1337/solved-conjectures "van der Waerden radius"'),('ISSUE','repo:the-omega-institute/trureturing "van der Waerden radius"'),('ISSUE','repo:lefttosolve2/open-math-agents "van der Waerden radius"')]
qs+= [('ISSUE', 'repo:1337isnot1337/solved-conjectures "Sinkhorn"'), ('ISSUE', '"2612.00614" "permanent"'), ('REPOSITORY','"van der Waerden" "Frobenius" "permanent" in:readme'), ('ISSUE','"real van der Waerden" "Lavi"')]
q='query {'+'\n'.join('q%d:search(type:%s,query:%s,first:30){issueCount repositoryCount nodes{ ...on Issue{url title} ...on PullRequest{url title} ...on Repository{nameWithOwner} }}'%(i,typ,json.dumps(s)) for i,(typ,s) in enumerate(qs))+'}'
z=subprocess.run(['gh','api','graphql','-f','query='+q],capture_output=True);pathlib.Path('gitq').write_bytes(z.stdout);print(z.stderr.decode()[:260])
for key,v in (json.loads(z.stdout).get('data') or {}).items():
 if v: print(key,v['issueCount']+v['repositoryCount'],[(x.get('nameWithOwner') or (x['url'].split('/')[-1]+':'+x['title']))[:95] for x in v['nodes']][:14])
