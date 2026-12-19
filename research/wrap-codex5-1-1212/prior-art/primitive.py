from pathlib import Path
s=Path('gate.py').read_text()
s=s[:s.index("query='")]+"""query='primitive sets'; arx='0904.0026';doi='10.1007/BF01448032'
rx=r'primitive (?:sets?|sequences?)|Erd[oőö]s.{0,12}892|erdos892|erdos[-_ ]892|dyadic scale|prescribed peaks|s[aá]rk[oö]zy'
"""+s[s.index('enc=u.'):]
s=s.replace('1-intersection graph','primitive set').replace(' hypergraph',' primitive').replace('Blazsik','Erdos 892').replace('Blázsik','primitive sequences').replace('Lemons','dyadic').replace('2406.12118','erdos892').replace('one-intersection graph','primitive sequences').replace('chromatic Ramsey number','primitive set').replace('10.83295 AND primitive','10.83295 AND primitive').replace('creators.name:primitive sequences','"Erdos 892"')
s=s.replace('https://www.math.u-szeged.hu/~blazsik/publ_eng.html','https://www.erdosproblems.com/892').replace('https://dblp.org/pid/77/8044.html','https://www.erdosproblems.com/forum/thread/892').replace('https://www.erdosproblems.com/search?q=1-intersection','https://www.erdosproblemaday.com/report/892').replace('https://arxiv.org/abs/','https://arxiv.org/abs/')
s=s.replace("p=out/k","p=out/k\n if (k.startswith('tree') or k in ['openai','wiki','mathdisc','aixiv','epday','omega','releases']) and (root/'gate1'/k).exists():\n  if not p.exists():p.symlink_to(root/'gate1'/k)\n  return")
s=s.replace('for i,s in enumerate([','''urls.update({"ulam":"https://www.ulam.ai/research/erdos892.pdf","fconj":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/892.lean","data892":"https://api.datacite.org/dois?query=%22892%22+AND+Erdos&page%5Bsize%5D=50","hex3":"https://hexagonmath.org/api/v1/works?per_page=100&q=892","pal3":"https://data.palomar-registry.org/api/v1/results?q=892"})
for i,s in enumerate([''')
s=s.replace('created','created').replace("('personal2','\"Erdos 892\" primitive')","('personal2','erdos892')")
s=s.replace('c=r.text','c=r.text if not r.content.startswith(b"%PDF") else ("PDF "+str(len(r.content)))')
s=s.replace('https://export.arxiv.org/api/query?search_query=all:', 'https://export.arxiv.org/api/query?sortBy=submittedDate&sortOrder=descending&search_query=all:')
s=s.replace('0904.0026','1001.4553').replace('1509.00551','2202.02384')
exec(s)
