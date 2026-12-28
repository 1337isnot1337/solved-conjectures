"""Compare the half-density determinant with direct preference-word counts."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod


def count_words(cars, spaces):
    coefficients = [0] * (cars + 1)
    for word in product(range(1, spaces + 1), repeat=cars):
        if all(value <= spaces - cars + i for i, value in enumerate(sorted(word), 1)):
            coefficients[sum(value > i for i, value in enumerate(word, 1))] += 1
    return coefficients


def determinant_coefficients(cars, spaces):
    coefficients = []
    for degree in range(cars + 1):
        coefficient = sum(
            prod(Fraction(spaces + 1 - i, i) for i in subset)
            * (1 - sum(Fraction(1, spaces + 1 - i) for i in subset))
            for subset in combinations(range(1, cars + 1), degree)
        )
        coefficients.append(factorial(cars) * coefficient)
    return coefficients


def main():
    for cars in range(1, 6):
        lower = max(cars + 1, 2 * cars - 1)
        for spaces in range(lower, lower + 2):
            if count_words(cars, spaces) != determinant_coefficients(cars, spaces):
                raise ArithmeticError((cars, spaces))
    print("Verified the determinant against direct counts for ten pairs.")


if __name__ == "__main__":
    main()
