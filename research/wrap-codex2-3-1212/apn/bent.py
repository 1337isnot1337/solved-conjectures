import requests,os,concurrent.futures,urllib.parse,sys,json
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=38);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={ar+'.pdf':'https://arxiv.org/pdf/'+ar for ar in ['1905.10504','1801.06542','2604.08311','2407.11783','2609.27731']}
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(get,D.items()))
