import json,urllib.request,urllib.parse,concurrent.futures
from pathlib import Path
DOIS={'erdos1981':'10.1007/BF02579174','bruckryser1949':'10.4153/CJM-1949-009-2','goldhaber1960':'10.4153/CJM-1960-011-9','peluse2021':'10.48550/arXiv.2003.04929'}
def get(path,**kwargs):
 u='https://api.openalex.org/'+path+('?' + urllib.parse.urlencode(kwargs) if kwargs else '')
 with urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':'mathematical prior art'}),timeout=18) as f:
  return json.load(f)
def go(tag,doi):
 try:
  rec=get('works/https://doi.org/'+doi)
  cursor='*';i=0;total=0
  while cursor:
   data=get('works',filter='cites:'+rec['id'].split('/')[-1],**{'per-page':100,'cursor':cursor,'select':'id,doi,title,publication_year,abstract_inverted_index'})
   i+=1
   result=data['results']
   if not result:break
   Path('audit',f'openalex-{tag}-{i}.json').write_text(json.dumps(data))
   total+=len(result)
   cursor=data['meta']['next_cursor']
  print(tag,rec['id'],total,flush=True)
 except Exception as e:print(tag,str(e),flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as ex: list(ex.map(lambda x:go(*x),DOIS.items()))
