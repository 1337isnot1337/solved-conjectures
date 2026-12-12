from pathlib import Path
import sys
root=Path(sys.argv[1])
def change(file,old,new):
 p=root/file
 t=p.read_text()
 assert t.count(old)==1,(p,old)
 p.write_text(t.replace(old,new))
for file in ['README.md','SUPPORT.md','COVERS.md']:
 replacements={'197953':'197919','98965':'98948','685':'668','276':'259'}
 p=root/file
 t=p.read_text()
 for a,b in replacements.items():t=t.replace(a,b)
 p.write_text(t)
change('README.md','with additive correction between $`-259`$ and $`385`$ for the edge maximum.',r'''with additive correction between $`-259`$ and $`385`$ for the edge maximum. The [89-vertex construction](LIFT.md) gives the lower bound from order 107.''')
change('SUPPORT.md','and the option $`D_{23}\\ge-259`$ by choosing a 72-edge graph for $`H`$.',r'''and the [89-vertex construction](LIFT.md) gives $`D_{23}\ge-259`$. Its deletion is minimum, so the neighborhood inequalities hold.''')
change('COVERS.md','[known construction](SEVEN.md)','[89-vertex construction](LIFT.md)')
p=root/'SEVEN.md'
t=p.read_text()
if 'The [support bound]' not in t:
 t=t.replace('The value of $C_7$ and the sharp cutoff remain undetermined.',r'''The [support bound](SUPPORT.md#5-seven-colors) improves the upper bound to $385$ and the sufficient order to $197919$. The [89-vertex construction](LIFT.md) improves the lower bound to $-259$. The value of $C_7$ and the sharp cutoff remain undetermined.''')
else:
 t=t.replace('The [support bound](SUPPORT.md#5-seven-colors) below improves the upper bound to $385$ and the sufficient order to $197953$.','The [support bound](SUPPORT.md#5-seven-colors) improves the upper bound to $385$ and the sufficient order to $197919$. The [89-vertex construction](LIFT.md) improves the lower bound to $-259$.')
p.write_text(t)
