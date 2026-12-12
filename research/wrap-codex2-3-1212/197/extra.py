exec(open('screen.py').read().split('D={')[0])
D={'cites':'https://api.openalex.org/works?filter=cites:W1005731694&per_page=100','aixiv':'https://aixiv.online/problems/erdos-197','proofnet':'https://openproofnetwork.org/problems/erdos-197/','gcl':'https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0197/','dval':'https://api.datacite.org/dois?query=prefix:10.83295%20AND%20%22permutation%22&page%5Bsize%5D=100','extra':'https://api.datacite.org/dois?query=creators.name:Kasel%20AND%20%22197%22&page%5Bsize%5D=100','oma-r1':'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos197.erdos_197.R1.lean','oma-r2':'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos197.erdos_197.R1.H2.R1.lean','oma-r3':'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos197.erdos_197.R1.H2.R1.H2.R1.lean'}
for x in json.load(open('yu'))['files']:
 if x['key'].endswith('.pdf'):D['yu.pdf']=x['links']['self']
for s in ['Alex-lop/erdos-197-bounded-lag','Galuisss/erdos-197-lean','Wkasel/erdos197','vibemathing/problem-um-ep-197-erd-s-problem-197-82f655e8']:
 D[s.split('/')[0]]='https://raw.githubusercontent.com/'+s+'/HEAD/README.md'
for x in (208226,154682,154665,112425):
 D['pr'+str(x)]='https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/'+str(x)
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
