from pathlib import Path
import sys
DATA=Path(sys.argv[1]).read_text().split("GRID ")[1:]
def row(lo,hi,j,m):
    h,*rows=DATA[j].strip().splitlines()
    r,_,_,e,_=map(float,h.split())
    ans=[f'{lo} {hi} {round(100*e)}']
    for line in rows:
        a,b,w=map(float,line.split())
        if a+r*b < 0:continue
        c=round(m*w)
        if c:ans.append(f'{int(a)} {int(b)} {c}')
    return '\n'.join(ans)
Path("packets.txt").write_text('\n\n'.join(row(*map(int,s.split(','))) for s in sys.argv[2:])+'\n')
