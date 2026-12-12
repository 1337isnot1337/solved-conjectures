from frame import *
from split import split
from nine import bands

def build(model, degrees, low, high, cap=9, marks=24, arms=True, detailed=True, steps=(28,34,40,85)):
    design(model, low, high)
    child = None
    for h in range(6, 37, 3):
        parent = Frame(model, h, cap, marks)
        if h == 9:
            bands(parent, degrees, steps, detailed)
            cost = 4*integrated(h, 1, U, U, parent.moment)
        if child:
            split(parent, child, arms)
        child = parent
    model.eq(parent.p-one+density*mass)
    return cost

