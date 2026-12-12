import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={'oa2':'https://api.openalex.org/works?filter=cites:W2113268225&select=id,title,abstract_inverted_index&per_page=100','s2c':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BFb0063064/citations?fields=title,publicationDate,abstract&limit=100','p1.pdf':'https://old.renyi.hu/~p_erdos/1977-27.pdf','p2.pdf':'https://renyi.hu/~p_erdos/1977-27.pdf','p3.pdf':'https://www.ulam.ai/research/erdos949.pdf','dcv':'https://api.datacite.org/dois?query=prefix:10.83295%20AND%20%22sum-free%22&page%5Bsize%5D=50','lee':'https://api.github.com/repos/leeejunmarshall/ai-math-results/releases?per_page=8'}
with concurrent.futures.ThreadPoolExecutor(3) as e:list(e.map(get,D.items()))
