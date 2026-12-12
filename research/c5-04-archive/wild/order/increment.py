import sys, time
sys.path.insert(0,"k51")
from verify_51 import *
os.environ.pop('PYTHONPATH',None)
srcpath=Path('.').resolve()
def get_band(w):
    _,a,b=w.name.split('-')
    a,b=map(int,(a,b))
    rows=[(a,b,*map(int,r.split()[:8]))for r in (w/'direct').read_text().splitlines()]
    cover(rows,a,b)
    return a,b,rows
def cache():
    triples=[]
    banks={}
    for w in sorted(srcpath.glob('fit-*')):
        try:a,b,rows=get_band(w)
        except (ValueError,FileNotFoundError):continue
        triples.extend(rows)
        banks[f'{a}-{b}']=json.load(gzip.open(w/'planes.json.gz'))
    return triples,banks
def pack():
    rows,banks=cache()
    cover(rows)
    (HERE/'boxes.txt').write_text(''.join(' '.join(map(str,r))+'\n'for r in rows))
    (HERE/'planes.json.gz').write_bytes(gzip.compress(json.dumps(banks,separators=(',',':'),sort_keys=True).encode(),mtime=0))
    print('packed',len(rows),len(banks))
def checklive():
    with TemporaryDirectory() as tmp:
        work=Path(tmp).resolve()
        print('verify tree at',work,flush=True)
        src=build((srcpath/'../ext').resolve(),work)
        print('built',flush=True)
        from socket_price_transfer import support_bank
        masks=support_bank(work/"supports")
        print('masks',len(masks),flush=True)
        done=set()
        while True:
            rows,banks=cache()
            todo=sorted({r[:2]for r in rows}-done)
            if not todo:
                try:cover(rows)
                except ValueError:
                    if (srcpath/'end-replay').exists():return
                    time.sleep(45)
                    continue
                pack()
                print('ALL OK',sorted(done),flush=True);return
            for a,b in todo:
                print('band',a,b,flush=True)
                prepare(src,work,a,b,banks[f'{a}-{b}'])
                for row in rows:
                    if row[:2]==(a,b):check(work,masks,row)
                done.add((a,b))
                print('cleared',a,b,flush=True)
if __name__=='__main__':
    if 'pack' in sys.argv:pack()
    else:checklive()

