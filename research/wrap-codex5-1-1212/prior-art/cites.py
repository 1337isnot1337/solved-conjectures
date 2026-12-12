import requests,pathlib
d=pathlib.Path("fresh892")
for k,doi in [("er80","10.1016/S0167-5060(08)70697-6"),("aks","10.1006/jnth.1999.2427"),("ess","10.1017/S1446788700005036"),("mp","10.5486/pmd.2011.5051")]:
 for api in ['https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,abstract,externalIds,publicationDate&limit=1000','https://api.openalex.org/works/https://doi.org/'+doi]:
  try:
   a=requests.get(api,timeout=18);print(k,api[:19],a.status_code)
   if not a.ok:continue
   (d/(k+'_'+api[12:16])).write_text(a.text);r=a.json()
   if 'openalex.org' in api:
    print(k,r['title'],r['id'],r.get('cited_by_count'))
    b=requests.get('https://api.openalex.org/works?filter=cites:'+r['id'].split('/')[-1]+'&per_page=200',timeout=20);print('cites',b.status_code)
    if b.ok:(d/(k+'oac')).write_text(b.text)
   else:print(len(r.get('data',[])))
  except Exception as e:print(str(e)[:100])
