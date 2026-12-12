"""Combine the frame, subdivision and blocker inequalities."""

from frame import Frame, U, density, design, integrated, mass, one
from nine import bands
from split import split


def build(model, degrees):
    design(model)
    child = None
    for h in range(6, 37, 3):
        parent = Frame(model, h)
        if h == 9:
            bands(parent, degrees)
            cost = 4 * integrated(h, 1, U, U, parent.moment)
        if child:
            split(parent, child)
        child = parent
    model.eq(parent.p - one + density * mass)
    return cost
