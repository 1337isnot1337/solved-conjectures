from update import get,cf
s={'jay':'https://raw.githubusercontent.com/Jaaaayden/erdos-lean-proofs/HEAD/README.md','gs':'https://arxiv.org/pdf/2011.13678','ej':'https://real.mtak.hu/162708/1/ejc40.pdf','authors':'https://users.renyi.hu/~gyarfas/','auth2':'https://web.cs.wpi.edu/~gsarkozy/','fc':'https://api.github.com/repos/google-deepmind/formal-conjectures/git/trees/HEAD?recursive=1','mt':'https://api.github.com/repos/leanprover-community/mathlib4/git/trees/HEAD?recursive=1','lm':'https://api.github.com/repos/'+__import__('subprocess').check_output('git -C ai-math-results remote get-url origin',shell=True,text=True).strip().split('github.com/')[-1].removesuffix('.git')+'/releases?per_page=100'}
for k,re in enumerate(['10m-u/open-problems-catalog','suvrit/count-ex-machina','graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']):s['re'+str(k)]='https://api.github.com/repos/'+re+'/git/trees/HEAD?recursive=1'
for i,a in enumerate(['W2755279689','W3107619927','W4296905093','W4318016882']):
 s['oa'+str(i)]='https://api.openalex.org/works/'+a;s['oac'+str(i)]='https://api.openalex.org/works?filter=cites:'+a+'&per_page=200'
def st(ss):
 with cf.ThreadPoolExecutor(4) as pool:list(pool.map(get,ss.items()))
st(s)
import json
def doi(i):
 try:return 'DOI:'+json.load(open('oa'+str(i)+'.raw'))['doi'].split('doi.org/')[1]
 except:return ['DOI:10.1002/jcd.21585','ARXIV:2011.13678','',''][i]
ss={str(i):doi(i) for i in range(4)}
print(ss)
st({'ss'+k:'https://api.semanticscholar.org/graph/v1/paper/'+a+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000' for k,a in ss.items() if a})
