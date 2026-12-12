from grid import *
import inspect
text=inspect.getsource(tests).replace('np.linspace(0,1,n+1)','n').replace('np.linspace(0,1,(k or n)+1)','k').replace('1.3,4.125','1.2982,4.1253')
exec(text)
for a in ([0,.1,.3,.6,1],[0,.13,.32,.55,1],[0,.125,.25,.5,1],[0,.125,.315,1],[0,.125,.375,1]):
 for b in ([0,.125,.3,.55,.8,1],[0,.125,.375,.625,1],[0,.13,.39,.65,1],[0,.14,.4,.7,1],[0,.125,.4,.7,1]):tests(a,b)
