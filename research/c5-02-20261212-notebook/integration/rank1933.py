"""Use from the root with a copy of the new baseline README. Check the resulting diff."""
from pathlib import Path
import re,sys
sys.path.insert(0, "scripts")
from check_readme_verification import parse_results, cells
s="cosimple-zonotope-containment"
name="Blanco–Criado–Santos on cosimple zonotope containment"
def insert(readme):
 ranks=parse_results(readme)
 prefix,body=readme.split("\n## Results\n")
 gap=body[:len(body)-len(body.lstrip('\n'))]
 table,post=body[len(gap):].split('\n\n',1)
 lines=table.splitlines()
 halves=[[cells(x)[i:i+2] for x in lines[2:] if cells(x)[i]] for i in [0,2]]
 pairs=halves[0]+halves[1]
 assert len(pairs)==len(ranks)
 position=next(i for i,x in enumerate(ranks) if x[1]=='langi-wang-convex-tiling')+1
 assert ranks[position][1]=='kovalev-lipschitz-clustering'
 rank=ranks[position-1][0]
 assert ranks[position][0]==rank
 pairs.insert(position,[f'**{rank}.** [{name}](results/{s}/)','⬜'])
 for i,pair in enumerate(pairs):
  r=int(pair[0].split('**')[1][:-1])
  if r>rank:pair[0]=pair[0].replace(f'**{r}.**',f'**{r+1}.**',1)
 mid=(len(pairs)+1)//2
 if len(pairs)%2:pairs.append(['',''])
 rows=['| '+' | '.join(a+b)+' |' for a,b in zip(pairs[:mid],pairs[mid:])]
 result=prefix+'\n## Results\n'+gap+'\n'.join(lines[:2]+rows)+'\n\n'+post
 new=parse_results(result)
 assert new[position]==(rank,s,'⬜')
 assert [(a+int(a>rank),b,c) for a,b,c in ranks]==[r for r in new if r[1]!=s]
 pattern=r'\[([^]]+)\]\(results/([^/\s]+)/\)'
 assert sorted(re.findall(pattern,readme))==sorted(x for x in re.findall(pattern,result) if x[1]!=s)
 print('Ranks',len(ranks),'->',len(new),new[position-1:position+2])
 return result
readme=Path("README.md")
readme.write_text(insert(readme.read_text()))
