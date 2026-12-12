from scipy.optimize import linprog
from bernstein_psd import run,Q
import warnings
with warnings.catch_warnings():
 warnings.simplefilter("ignore")
 linprog([1.],bounds=[(0,None)],method="highs",options={"threads":1})
run(3,5,Q(3,56),600000)
