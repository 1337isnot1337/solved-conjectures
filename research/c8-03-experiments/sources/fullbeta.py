from pathlib import Path
s=Path('anti.cpp').read_text()
a=s.index('   for(int v:ord){')
b=s.index('   if(!ok){',a)
s=s[:a]+'''   ++tries;
   if(solver.check(ALL,5,cutoff)){ok=true;sol++;}
   trunc=solver.calls>solver.limit;
   '''+s[b:]
s=s.replace('if(rows%10000==0)','if(rows%1000==0)')
Path('antiFull.cpp').write_text(s)
