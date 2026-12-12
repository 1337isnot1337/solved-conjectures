import requests,os,concurrent.futures,urllib.parse,sys,json,glob,re,pathlib,subprocess as sp
from urllib.parse import quote
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=35);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,str(e)[:140],flush=True)
D={k:v.replace("1192","197") for k,v in json.load(open('../1192/urls.json')).items() if k in ['statement','proofs','forum','fc','ad','uly','openai','mathdis']}
D.update({'source.pdf':'https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf','s2ref':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-34-1-81-90/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oaj':'https://api.openalex.org/works/https://doi.org/10.4064/aa-34-1-81-90','gen.pdf':'https://arxiv.org/pdf/2608.12604','kasel.pdf':'https://arxiv.org/pdf/2609.02939','hex.pdf':'https://hexagonmath.org/pdf/2612.00104v1','yu':'https://zenodo.org/api/records/24732205','crab':'https://crabresearch.com/research/erdos-197-residue-deficits?lang=en','ep':'https://erdosproblems.ai/problems/197','vela':'https://problems.science/problems/erdos-problems/197','cio':'https://conjectures.io/problems/erdos197-erdos-197','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','cross':'https://api.crossref.org/works?query.title=two-set+permutation+arithmetic+progression+Erdos&rows=40','mo':'https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=permutation%20arithmetic%20progression&filter=withbody','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22permutations%22+AND+all:%22arithmetic+progressions%22&max_results=50&sortBy=submittedDate&sortOrder=descending','ulam':'https://www.ulam.ai/research/erdos197.pdf','sharma.pdf':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r63/pdf'})
for i,s in enumerate(['"Erdős" AND "197" AND "permutation"','"Erdos 197"','"3-permutable"','"two-set permutation"','"3-free" AND "permutation"','"permutation" AND "arithmetic progressions"','"Erdos" AND "197" AND "permutation"','creators.name:Kasel AND "progressions"','creators.name:Geneson AND "permutations"','"3-permutability"','"197" AND "Erdős–Graham"','"monotone" AND "progression" AND "permutations"']):
 D['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(s)+'&page%5Bsize%5D=100&sort=-created'
for i,s in enumerate(['Erdos problem 197','Erdos 197','two-set permutation','3-permutable','Kasel','Geneson','permutation','arithmetic progression']):
 D['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(s)+'&per_page=100'
 D['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(s)
for i,p in enumerate(['Alex-lop/erdos-195-197-paper','parksumin1017/erdos197-notes','crabsatellite/erdos-197-residue-deficits','hapybeing/erdos-197-density-and-barriers']):
 D['prv'+str(i)]='https://raw.githubusercontent.com/'+p+'/HEAD/README.md'
json.dump(D,open('urls.json','w'))
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
