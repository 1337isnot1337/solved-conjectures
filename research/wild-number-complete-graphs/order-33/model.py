"""Combine the frame, subdivision and blocker inequalities."""

from frame import Frame, density, degree_products, design, mass, one
from nine import bands
from split import split


def build(model, degrees):
    design(model)
    degree_products(model)
    child = None
    for h in range(6, 31, 3):
        parent = Frame(model, h)
        if h == 9:
            bands(parent, degrees)
        if child:
            split(parent, child)
        child = parent
    model.eq(parent.p - one + density * mass)
