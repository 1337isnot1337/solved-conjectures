exec(open('screen.py').read().split('with concurrent.futures')[0])
for s in ('24860975','24859002','24819494','24771247'):
 x=requests.get('https://zenodo.org/records/'+s,timeout=20)
 r=re.findall(r'https://zenodo.org/records/\d+/files/[^"]{1,120}\.pdf',x.text)
 if r:api[s+'.pdf']=r[0]
 print(s,x.status_code,r[:1],flush=True)
api['tri.pdf']='https://arxiv.org/pdf/2610.11021'
api['AK.pdf']='https://arxiv.org/pdf/1201.5232'
api['oa_cite']='https://api.openalex.org/works?filter=cites:W2070448530'
add=list(k for k in api if re.search('^([0-9]+|AK|tri)\.pdf|oa_cite',k))
for i,z in enumerate(json.load(open("oc0"))):
 q=re.search('doi:([^ ]+)',z["citing"])
 if q:
  v='xref'+str(i);api[v]='https://api.crossref.org/works/'+q[1];add.append(v)
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(get,add))
