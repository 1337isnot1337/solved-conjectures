from pathlib import Path
import shutil
import os
root=Path(os.environ['D'])
for location,proof in [('research/research/erdos-757-stability','THIRTY-THREE.md'),('pub/results/erdos-757-sidon-subsets','PROOF.md')]:
    p=root/location
    shutil.copyfile("check_thirty_three.py",p/"check_thirty_three.py")
    f=p/proof
    s=f.read_text()
    assert '86,656,890' in s
    s=s.replace('Equivalently these three edges are $zxy,zac,xbd$.','The three edges are $zxy,zac,xbd$. **Allow $a=b$ in this variant.** In that case their common contact is a leaf of the first ten, distinct from $y$. The contacts $c,d$ remain distinct by incompatibility.')
    s=s.replace('The crossing argument now gives list $Z$.','The crossing argument now gives list $Z$. Here the two crossing edges start at different deleted points, so linearity allows them to have a common contact on the first side. It can occur twice only if its old degree is one. In the ordinary first construction both crossing edges go through $x$, excluding this repetition.')
    s=s.replace('It fixes the order of $a,b$ in the first by allowing both orders of $c,d$.','It fixes the order of $a,b$ in the first by allowing both orders of $c,d$. For $Z$ the roles of $z,x$ can be exchanged. There are 16 generation records with distinct contacts and 32 with a repeated contact, all leafless.')
    s=s.replace('34 | 672 | 86,656,890','34 | 800 | 103,397,226')
    f.write_text(s)
p=root/'pub/results/erdos-757-sidon-subsets/REVIEW.md'
a=p.read_text().replace('The additional list $Z$ accounts for it.', 'The additional list $Z$ accounts for it. The initial list omitted the repeated contact allowed when the two links start at different points. The corrected version includes 32 extra records, giving 128 more 34-point cases and 16,740,336 additional choices of three pairs.')
a=a.replace('16 records per 22-point family $X,Y,Z$.','16 records each for $X,Y$ and 48 for $Z$.').replace('87,140,145 ways to attach three pairs over 776','103,880,481 ways to attach three pairs over 904')
p.write_text(a)
