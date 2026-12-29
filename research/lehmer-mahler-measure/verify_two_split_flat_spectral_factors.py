"""Check the restriction Fourier densities, spacing constant and FT10 bounds."""

import cmath
import math


def gamma_modulus_squared(value):
    argument = math.pi * abs(value)
    if argument == 0:
        return 1.0
    return argument / math.sinh(argument)


def simpson(f, left, right, steps):
    spacing = (right - left) / steps
    total = f(left) + f(right)
    for j in range(1, steps):
        total += (4 if j % 2 else 2) * f(left + j * spacing)
    return spacing * total / 3


def radial_mellin(t, frequency):
    def integrand(u):
        return cmath.exp(
            (2 - 1j * (frequency - t)) * u
            - (2 + 1j * t) * math.log1p(math.exp(2 * u))
        )

    return simpson(integrand, -22.0, 22.0, 3600)


def exact_density(t, frequency):
    numerator = gamma_modulus_squared((t + frequency) / 2)
    numerator *= gamma_modulus_squared((t - frequency) / 2)
    denominator = (1 + t * t) * gamma_modulus_squared(t)
    return 3 * numerator / denominator


def bound_denominator(spacing):
    # After this cutoff the arguments of sinh are at least 30*pi.
    cutoff = math.ceil(30 * math.sqrt(2) * spacing / math.pi)
    return sum(
        gamma_modulus_squared(math.pi * n / (math.sqrt(2) * spacing)) ** 4
        for n in range(cutoff + 1)
    )


def main():
    mellin_checks = 0
    for t in (0.0, 0.125, 1.0, 3.0, 5.0):
        for frequency in (0.0, 0.4, 1.0, 2.5, 4.0, 6.0):
            direct = 12 * abs(radial_mellin(t, frequency)) ** 2
            predicted = exact_density(t, frequency)
            assert math.isclose(direct, predicted, rel_tol=3e-11)
            mellin_checks += 1

    ratio_checks = 0
    for j in range(161):
        t = j / 8
        previous = 1.0
        for i in range(161):
            frequency = i / 8
            ratio = exact_density(t, frequency) / exact_density(t, 0)
            lower = gamma_modulus_squared(frequency / 2) ** 2
            assert lower * (1 - 2e-14) <= ratio <= previous + 2e-14
            previous = ratio
            ratio_checks += 1

    phase_checks = 0
    for order in range(1, 65):
        for sample in range(1, 513):
            half_angle = math.pi * sample / 1024
            kernel = math.sin((2 * order + 1) * half_angle) / math.sin(half_angle)
            assert -0.5 <= kernel / (2 * order + 1) <= 1.0
            phase_checks += 1

    zeta_difference = math.pi**2 / 6 - math.pi**4 / 90
    integral = simpson(lambda y: gamma_modulus_squared(y) ** 4, 0, 9, 3000)
    assert math.isclose(integral, 2 * zeta_difference / math.pi, rel_tol=2e-12)
    coefficient = 2 * math.sqrt(2) * zeta_difference / math.pi**2
    for spacing in (1.0, 4.0, 15.0, 100.0, 400.0):
        assert 0 <= bound_denominator(spacing) - coefficient * spacing <= 1

    phi = (1 + math.sqrt(5)) / 2
    quartic_spacing = math.sqrt(2) * math.log(phi + math.sqrt(phi))
    print(f"{mellin_checks} boundary Fourier checks and {ratio_checks} density bounds passed.")
    print(f"{phase_checks} normalized Dirichlet kernel bounds passed.")
    print(f"Sharp asymptotic coefficient c0 = {coefficient:.10f}.")
    print(f"UF5 quartic spacing {quartic_spacing:.9f}; FT5 upper fraction {1 / bound_denominator(quartic_spacing):.10f}.")


if __name__ == "__main__":
    main()
