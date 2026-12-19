from pathlib import Path
s=Path('podd.py').read_text()
s=s[:s.index('v.f=')]+'''v.f=Path('peven')
v.urls={}
pat=r'36537[4-9]|2410[.\\-]13758|[Uu]ncommon.?[Ee]quation|even.{0,28}uncommon|uncommon.{0,28}(integers|even)|([Dd]ong|[Tt]idor).{0,24}([Mm]ani|[Pp]ham)|[Cc]ommonness|[Cc]ostello.{0,8}[Ee]lvin|[Pp]aired.{0,10}coefficients|[Ss]ymmetric.{0,10}equations'
'''+s[s.index('for p in glob.glob'):]
start=s.index('for j,q in enumerate(')
stop=s.index(" v.urls['dc'")
q=['"common over the integers"','"commonness" "symmetric linear equations"','"arithmetic Ramsey multiplicity"','"365376" "common"','"even" "uncommon equations"','"2410.13758"','"Dong" "Tidor" "commonness"','"uncommon" "four term"','"commonness" "linear equations"','"positive semidefinite" "uncommon equations"','"arithmetic" "uncommonness"','prefix:10.83295 AND monochromatic','"symmetric" "monochromatic solutions"','"monochromatic" "canceling partition"','"equations" "Costello" "Elvin"','"odd" "Tidor" "common"','"uncommon over the integers"','"uncommon" "Costello"']
s=s[:start]+"for j,q in enumerate("+repr(q)+"):\n"+s[stop:]
s=s.replace('if j in (0,1,3,4,7,13)','if j in (0,1,3,4,7,8,13,14,16)').replace('uncommon" AND all:"odd','symmetric" AND all:"equations').replace('Ramsey multiplicity" AND all:"equations','uncommon" AND all:"even')
exec(s)
