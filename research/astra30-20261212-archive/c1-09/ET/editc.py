from pathlib import Path
p=Path('verify_c.py')
s=p.read_text()
s=s.replace('if x in base or any(tuple(x[i] for i in t) not in allowed\n                            for t in four_faces):','if x in base:')
s=s.replace('coeff * m[a[u], a[v]] * m[a[w], a[x]]','coeff * m.get((a[u], a[v]), 0) * m.get((a[w], a[x]), 0)')
s=s.replace('    count, minimum = 0, None','''    count, minimum = 0, None
    faces = [tuple(E5.index(e) for e in combinations(t,2)) for t in combinations(range(5),3)]
    M = 0
    ms = Counter()
    ct = Counter()
    print('base',len(base),len({z for z,_ in base.values()}),flush=True)''')
s=s.replace('            if any((c, z[i], z[j]) not in allowed for c, (i, j) in zip(y, E4)):\n                continue\n','')
s=s.replace('            count += 1','''            b = {tuple(sorted(x[k] for k in f)) for f in faces if tuple(x[k] for k in f) not in allowed}
            if len(b)>1:continue
            count += 1''')
s=s.replace('            minimum = score if minimum is None else min(minimum, score)','''            nbad = sum(tuple(x[k] for k in f) not in allowed for f in faces)
            ct[nbad]+=1
            ms[nbad] = min(ms[nbad], score)
            if nbad:
                M=max(M,-((score-72)//nbad))
                count -= 1
            else:minimum = score if minimum is None else min(minimum, score)
    print('counts',ct,ms,'M',M,'threshold',float(5*M/2/(72-expectation)),flush=True)''')
p.write_text(s)
