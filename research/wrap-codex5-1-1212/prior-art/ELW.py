from pathlib import Path
s=Path("gate.py").read_text()
s=s.replace("query='1-intersection graph'; arx='2406.12118';doi='10.1016/j.disc.2025.114810'","query='Elphick'; arx='2101.05229';doi='10.1016/j.laa.2023.12.010'").replace('1509.00551','2607.18044')
s=s[:s.index("\nrx=")+1]+"""rx=r'Elphick|Wocjan|2101[.]05229|Bollob[aá]s[- ]Nikiforov|strengthenings of Tur[aá]n'
"""+s[s.index("enc=u."):]
s=s.replace('1-intersection graph','spectral Turan').replace(' hypergraph',' graph').replace('Blazsik','Wocjan').replace('Blázsik','Elphick').replace('Lemons','Wocjan').replace('2406.12118','2101.05229').replace('one-intersection graph','Bollobas-Nikiforov').replace('chromatic Ramsey number','positive square energy').replace('10.83295 AND graph','10.83295 AND Turan')
s=s.replace('https://www.math.u-szeged.hu/~blazsik/publ_eng.html','https://williamlinz.com/').replace('https://dblp.org/pid/77/8044.html','https://raw.githubusercontent.com/shengtongz/BN/main/docs/sol.tex')
s=s.replace("p=out/k","p=out/k\n if (k.startswith('tree') or k in ['openai','wiki','mathdisc','aixiv','epday','omega','releases']) and (root/'gate1'/k).exists():p.symlink_to(root/'gate1'/k);return")
s=s.replace("for k,s in [('oth'", "for k,s in [('bl2','\"Elphick\" \"Wocjan\" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards'),('oth'")
s=s.replace("('personal2','\"Wocjan\" graph')","('personal2','Elphick graph'),('bn','Bollobas Nikiforov')")
exec(s)
