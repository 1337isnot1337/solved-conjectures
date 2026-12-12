import json,subprocess,pathlib
t=' "Neumann-Lara" OR "dichromatic number" OR "Erdos 761" OR "2603.01020" '
groups=['repo:1337isnot1337/solved-conjectures','repo:the-omega-institute/trureturing','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','repo:PrincipiaMathOrg/math-solutions repo:leanprover-community/mathlib4','repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards']
qs=[('ISSUE',x+t) for x in groups[:-1]]+[('ISSUE',s) for s in ['"2603.01020"','"Neumann-Lara" "orientation"', 'repo:the-omega-institute/trureturing "dichromatic"','repo:the-omega-institute/trureturing "Neumann-Lara"', 'repo:google-deepmind/formal-conjectures "761"','repo:PrincipiaMathOrg/math-solutions "373385"','repo:lefttosolve2/open-math-agents "Erdos 761"']]+[('REPOSITORY',s+' in:readme') for s in ['"Neumann-Lara" "orientation"','"Erdos 761"','"Erdős 761"','"dichromatic" "orientations"']]
q='query {'+'\n'.join('q%d:search(type:%s,query:%s,first:30){issueCount repositoryCount nodes{ ...on Issue{url title} ...on PullRequest{url title} ...on Repository{nameWithOwner} }}'%(i,typ,json.dumps(s)) for i,(typ,s) in enumerate(qs))+'}'
z=subprocess.run(['gh','api','graphql','-f','query='+q],capture_output=True);pathlib.Path('gitq').write_bytes(z.stdout);print(z.stderr.decode()[:260])
for key,v in (json.loads(z.stdout).get('data') or {}).items():
 if v: print(key,v['issueCount']+v['repositoryCount'],[(x.get('nameWithOwner') or (x['url'].split('/')[-1]+':'+x['title']))[:95] for x in v['nodes']][:14])
