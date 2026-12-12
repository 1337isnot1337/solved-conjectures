import requests,json,concurrent.futures as cf,pathlib
urls={
"ep":"https://www.erdosproblems.com/757","forum":"https://www.erdosproblems.com/forum/thread/757","ledger":"https://raw.githubusercontent.com/teorth/optimizationproblems/main/constants/5b.md","eplab":"https://raw.githubusercontent.com/kyleglsn22-spec/open-problems-lab/main/ledger/erdos-757.md","formal":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/757.lean","five":"https://erdosproblemaday.com/day/757-reader-five-ninths-refereed","ouahchi":"https://raw.githubusercontent.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/main/paper.tex","arxiv":"https://arxiv.org/abs/2602.23282","matang":"https://arxiv.org/pdf/2602.23282","ulam":"https://www.ulam.ai/research/erdos757.pdf","aixiv":"https://aixiv.online/?search=Sidon","sem":"https://api.semanticscholar.org/graph/v1/paper/arXiv:2602.23282/citations?fields=title,publicationDate,abstract&limit=1000","axquery":"https://export.arxiv.org/api/query?search_query=all:%22Sidon%20subsets%22&sortBy=submittedDate&sortOrder=descending&max_results=40",
}
for w in ['W2078747615','W7131902288']: urls[w]='https://api.openalex.org/works?filter=cites:'+w+'&per_page=100&select=title,doi,publication_date,abstract_inverted_index'
for q in ['"Erdős 757"','"757" "Sidon"','"Sidon subsets"','"4,5"-sets "Sidon"','"Ma" "weak Sidon"','"Sidon" "5/9"']:
 urls['dc'+str(len(urls))]='https://api.datacite.org/dois?query='+requests.utils.quote(q)+'&page[size]=50'
for q in ['Sidon','757']:
 urls['hex'+q]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
 urls['pal'+q]='https://data.palomar-registry.org/api/v1/results?q='+q
def get(kv):
 k,v=kv
 try:
  r=requests.get(v,timeout=35)
  pathlib.Path(k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e: print(k,str(e),flush=True)
pathlib.Path('sources.json').write_text(json.dumps(urls))
with cf.ThreadPoolExecutor(4) as e:list(e.map(get,urls.items()))
