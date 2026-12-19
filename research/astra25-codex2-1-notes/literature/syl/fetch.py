import pathlib,json,subprocess,concurrent.futures as cf,urllib.parse
dirs=['rudi-cilibrasi/sylver-coinage','Winston6399/sylver-coinage-16-42-70']
p=[('octledger',0,'sylver/campaigns/o16-2026-10-09/RESULT.md'),('scan',0,'sylver/campaigns/o16-2026-10-09/scan/README.md'),('ledger.csv',1,'sylver16/advance/frontier/updated-ledger.csv'),('priority',1,'sylver16/advance/records/frontier-priority.md'),('g4',1,'sylver16/advance/theory/G4的对称应答.md'),('front.csv',1,'sylver16/frontier-note/ledger.csv')]
def get(row):
 k,n,p=row
 repo=dirs[n]
 sha=json.load(open(repo.split('/')[1]+'.tree'))['sha']
 url='https://raw.githubusercontent.com/'+repo+'/'+sha+'/'+urllib.parse.quote(p)
 s=subprocess.run(['curl','--retry','1','--max-time','60','-Lsf',url,'-o',k]);print(k,s.returncode)
with cf.ThreadPoolExecutor(3)as e:list(e.map(get,p))
