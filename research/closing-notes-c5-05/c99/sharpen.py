from pathlib import Path
p=Path("README.md")
s=p.read_text()
s=s.replace("is self-orthogonal.","is doubly even and hence self-orthogonal. Every word has weight divisible by four.")
s=s.replace("between 40 and 54.","between 40 and 52.")
i=s.index(" Then\n",s.index("Define the integral vector"))
j=s.index("## 2.",i)
s=s[:i]+r""" Summing and taking squared norms in $`Az=7z+2t`$, using disjoint supports and $`\lVert Az\rVert^2=5s+2s^2`$, gives

```math
\sum t=\frac{7s}{2},\qquad
\sum t^2=\frac{s(s-22)}2.
```

The second sum is even since $`s`$ is even. The two sums have the same parity. Thus **every weight is divisible by four**. For two words and their sum the same divisibility forces their supports to overlap in an even number of points.

"""+s[j:]
s=s.replace(r"\sum_{V}t=\frac{5s}{2},\qquad"+'\n'+r"\sum_{U\cup V}t^2=\frac{s(s-22)}{2}.",r"\sum_{V}t=\frac{5s}{2}.")
s=s.replace(r" For the last identity expand $`\lVert Az\rVert^2=5s+2s^2`$ using $`Az=7z+2t`$.","")
s=s.replace("exceeding 252. For $`s=38`$ the corresponding minimum is $`106+199=305`$, exceeding 304.","exceeding the required 252.")
s=s.replace(r"s\le54",r"s\le52")
s=s.replace("These are integers from zero through seven.","By Section 1 they are even integers from zero through six.")
i=s.index("By self-orthogonality")
j=s.index("Comparing",i)
s=s[:i]+s[j:]
s=s.replace("so equality holds again","so equality holds")
s=s.replace("\n\n\n","\n\n")
p.write_text(s)
p=Path("check.py")
s=p.read_text().replace("for s in range(36, 61, 2):","for s in range(36, 61, 4):").replace("range(40, 55, 2)","range(40, 53, 4)")
p.write_text(s)
p=Path("SOURCES.md")
s=p.read_text().replace("The overlap congruence","The weight congruence")
p.write_text(s)
