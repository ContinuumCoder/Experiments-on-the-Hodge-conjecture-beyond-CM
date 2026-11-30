#!/usr/bin/env python3
"""Reproduce the finite calculations in Section 2.3 of the Mumford paper."""

from collections import Counter
from itertools import combinations

import sympy as sp


h, e, b, f, X, z, k = sp.symbols("h e b f X z k")
p, q, r, t, s, T = sp.symbols("p q r t s T")
fiber_coordinates = (e, b, f, X, z)
finite_coordinates = (h, *fiber_coordinates)
infinity_coordinates = (k, *fiber_coordinates)
local_coordinates = (h, b, f, X)
newton_coordinates = (p, q, r, t)


def check(actual, expected, description):
    if actual != expected:
        raise ValueError(f"{description}: expected {expected}, got {actual}")


def incidence_evaluation(point):
    """Evaluate the four Lagrange interpolation polynomials at a point."""
    nodes = range(4)
    return tuple(
        sp.prod(sp.Rational(point - other, node - other)
                for other in nodes if other != node)
        for node in nodes
    )


def cubic_equations():
    """Derive the equations from the eight ordered points and lambda = 8."""
    evaluations = [incidence_evaluation(point) for point in range(8)]
    l5, l6, l7, l8 = evaluations[4:]
    check(
        (l5, l6, l7, l8),
        ((-1, 4, -6, 4), (-4, 15, -20, 10), (-10, 36, -45, 20),
         (-20, 70, -84, 35)),
        "Incidence coefficients",
    )
    for rows in combinations(evaluations, 4):
        if sp.Matrix(rows).det() == 0:
            raise ValueError(f"Dependent set of four incidence forms: {rows}")

    a, u, v = sp.symbols("a u v")
    ell = -(l6[0] * a + l6[3] * e) / l6[2]
    d0 = (l5[0] * a - l5[1] * b - l5[3] * f) / l5[2]
    incidence_coords = (a * (u - v), b * v, ell * u + d0 * v, e * u + f * v)
    coeff_difference = l5[2] * l6[3] - l5[3] * l6[2]
    if l5[2] * l6[2] * coeff_difference == 0:
        raise ValueError("The witness lies outside the invertible substitution locus")
    expected_det = -u * v**2 * (u - v) * coeff_difference / (l5[2] * l6[2])
    det = sp.Matrix(incidence_coords).jacobian((a, b, e, f)).det()
    check(sp.expand(det - expected_det), 0, "Line-graph determinant")

    finite_substitution = {a: h * e, u: X / e, v: 1}
    x_finite = sp.Matrix([
        sp.cancel(coordinate.subs(finite_substitution, simultaneous=True))
        for coordinate in incidence_coords
    ])
    U, V1 = x_finite[2:]
    A5_bar, A6, J7, J8 = (sp.Matrix(row).dot(x_finite) for row in (l5, l6, l7, l8))
    A5_bar = sp.cancel(A5_bar / X)
    expected_forms = (
        (sp.Rational(1, 2) - h / 5) * X + 2 * (b + f) / 3 + e * h / 6,
        X + f,
        1 + h / 5,
        (5 * b + 2 * e * h - 10 * f) / 3,
        -(h + sp.Rational(5, 2)) * X + 6 * b + sp.Rational(5, 2) * e * h - 10 * f,
        -(16 * h / 5 + 7) * X + 14 * b + 6 * e * h - 21 * f,
    )
    for label, form, expected in zip(
        ("U", "V1", "A5/e", "A6", "J7", "J8"),
        (U, V1, A5_bar, A6, J7, J8),
        expected_forms,
    ):
        check(sp.expand(form - expected), 0, f"Finite-chart form {label}")

    finite = sp.expand(e * z**2 - 8 * h * b * U * V1 - A5_bar * A6 * J7 * J8)
    transition = {h: 1 / k, e: k * e, X: k * X, z: z / k}
    infinity = sp.cancel(k * finite.subs(transition, simultaneous=True)).expand()
    return finite, sp.Poly(infinity, *infinity_coordinates, domain=sp.QQ).as_expr()


def jacobian_equations(equation, coordinates):
    return (equation, *(sp.diff(equation, coordinate) for coordinate in coordinates))


def chart_basis(equations, coordinates, substitutions):
    specialized = [equation.subs(substitutions) for equation in equations]
    variables = [coordinate for coordinate in coordinates if coordinate not in substitutions]
    return sp.groebner(specialized, *variables, domain=sp.QQ, order="grevlex",
                       method="buchberger")


def check_singular_charts(finite, infinity):
    finite_jacobian = jacobian_equations(finite, finite_coordinates)
    infinity_jacobian = jacobian_equations(infinity, infinity_coordinates)

    for label, substitutions, fourth_powers in (
        ("X = 0", {e: 1, X: 0, z: 0}, (h**4, b**4, f**4)),
        ("X = 1", {e: 1, X: 1, z: 0}, ((h + 5)**4, b**4, (f + 1)**4)),
    ):
        basis = chart_basis(finite_jacobian, finite_coordinates, substitutions)
        check(len(basis.polys), 7, f"Basis length on e = 1, {label}")
        for polynomial in fourth_powers:
            check(basis.reduce(polynomial)[1], 0, f"Remainder of {polynomial} on {label}")

    e_zero_coordinates = (h, b, f, X)
    e_zero_jacobian = jacobian_equations(finite.subs(e, 0), e_zero_coordinates)
    for coordinate in (b, f, X):
        basis = chart_basis(e_zero_jacobian, e_zero_coordinates, {coordinate: 1})
        check(list(basis), [1], f"Basis on e = 0, {coordinate} = 1")

    check(
        sp.expand(sp.diff(finite, e).subs({e: 0, b: 0, f: 0, X: 0}) - z**2),
        0,
        "Remaining point on e = 0",
    )
    check(sp.expand(sp.diff(finite, z).subs(e, 1) - 2 * z), 0, "Finite z derivative")
    check(
        sp.expand(sp.diff(infinity, z).subs({k: 0, e: 1}) - 2 * z),
        0,
        "Infinity z derivative",
    )

    basis = chart_basis(infinity_jacobian, infinity_coordinates, {k: 0, z: 0, e: 1})
    check(list(basis), [1], "Basis on k = z = 0, e = 1")
    for coordinate in (b, f, X, z):
        basis = chart_basis(infinity_jacobian, infinity_coordinates, {k: 0, coordinate: 1})
        check(list(basis), [1], f"Basis on k = 0, {coordinate} = 1")

    for label, point in (
        ("o0", {h: 0, e: 1, b: 0, f: 0, X: 0, z: 0}),
        ("o1", {h: -5, e: 1, b: 0, f: -1, X: 1, z: 0}),
    ):
        check(tuple(equation.subs(point) for equation in finite_jacobian),
              (0,) * len(finite_jacobian), f"Jacobian equations at {label}")


def four_jet(equation, center, linear_forms, cubic_coefficient, label):
    translation = dict(zip(local_coordinates, (x + c for x, c in zip(local_coordinates, center))))
    translated = equation.subs({e: 1, z: 0}).subs(translation, simultaneous=True)
    transform = sp.Matrix((*linear_forms, h + sum(linear_forms))).jacobian(local_coordinates)
    change = dict(zip(local_coordinates, transform.inv() * sp.Matrix(newton_coordinates)))
    jet = sp.Poly(translated.subs(change, simultaneous=True), *newton_coordinates, domain=sp.QQ)
    degree_below_four = {
        powers: value for powers, value in jet.terms() if sum(powers) < 4
    }
    check(degree_below_four, {(1, 1, 1, 0): cubic_coefficient}, f"Cubic part at {label}")

    # A quartic monomial divisible by pq, qr, or rp can be removed by
    # a quadratic change in the remaining variable. Keep the other terms.
    retained = {
        powers: value for powers, value in jet.terms()
        if sum(powers) == 4 and sum(power > 0 for power in powers[:3]) <= 1
    }
    return sp.Poly.from_dict(retained, *newton_coordinates, domain=sp.QQ).as_expr()


def residue(coefficient, prime):
    numerator, denominator = sp.Rational(coefficient).as_numer_denom()
    if int(denominator) % prime == 0:
        raise ValueError(f"Coefficient {coefficient} has a denominator divisible by {prime}")
    return int(numerator) * pow(int(denominator), -1, prime) % prime


def modular_poly(expression, variable, prime):
    rational_poly = sp.Poly(expression, variable, domain=sp.QQ)
    coefficients = {powers: residue(value, prime) for powers, value in rational_poly.terms()}
    return sp.Poly.from_dict(coefficients, variable, modulus=prime)


def check_newton_faces(quartic, prime, expected_constant, expected_edges, expected_resultants,
                       label):
    constant = quartic.subs({p: 0, q: 0, r: 0, t: 1})
    constant_mod = residue(constant, prime)
    check(constant_mod, expected_constant, f"Coefficient of t^4 at {label}")
    critical_values = []
    for variable, expected_edge, expected_resultant in zip(
        (p, q, r), expected_edges, expected_resultants
    ):
        slice_at_one = {**dict.fromkeys((p, q, r), 0), t: 1, variable: s}
        edge = modular_poly(quartic.subs(slice_at_one, simultaneous=True) - constant, s, prime)
        check(edge, sp.Poly(expected_edge, s, modulus=prime), f"Edge {variable} at {label}")
        check(edge.degree(), 4, f"Degree of edge {variable} at {label}")

        # The degree stays four, so the integral resultant in these
        # coefficient representatives reduces to the finite-field resultant.
        edge_expression = edge.as_expr()
        resultant = sp.resultant(sp.diff(edge_expression, s), T - edge_expression, s)
        critical = modular_poly(resultant, T, prime).monic()
        check(critical, sp.Poly(expected_resultant, T, modulus=prime),
              f"Critical-value resultant {variable} at {label}")
        if critical.eval(-constant_mod) == 0:
            raise ValueError(f"Critical zero on edge {variable} at {label} modulo {prime}")
        critical_values.append((variable, critical))

    for (first_var, first), (second_var, second) in combinations(critical_values, 2):
        reflected = sp.Poly(second.as_expr().subs(T, -constant_mod - T), T, modulus=prime)
        check(sp.gcd(first, reflected).as_expr(), 1,
              f"Critical-value gcd for triangle {first_var}, {second_var} at {label}")


def check_local_calculations(finite):
    quartic_o0 = four_jet(
        finite, (0, 0, 0, 0),
        (5 * b - 10 * f + 2 * h, -5 * X + 12 * b - 20 * f + 5 * h,
         -7 * X + 14 * b - 21 * f + 6 * h),
        -sp.Rational(1, 6), "o0",
    )
    check_newton_faces(
        quartic_o0, 19, 17,
        (s**4 - 9 * s**3 + 3 * s**2 + 7 * s,
         -9 * s**4 + 6 * s**3 + 9 * s**2 - 4 * s,
         3 * s**4 + 4 * s**3 - 5 * s**2),
        (T**3 + 6 * T**2 - 5 * T - 1, T**3 + T**2 - 4 * T - 6, T**3 + 7 * T**2),
        "o0",
    )

    quartic_o1 = four_jet(
        finite, (-5, 0, -1, 1),
        (X + f, b, 45 * X + 20 * b + 20 * f - h),
        sp.Rational(4, 3), "o1",
    )
    check_newton_faces(
        quartic_o1, 13, 6,
        (5 * s**4 + 6 * s**3 + 4 * s**2 + 5 * s, 2 * s**4 + 5 * s**2,
         s**4 - s**3 + 2 * s**2 + 5 * s),
        (T**3 + 5 * T**2 + 4 * T + 6, T**3 + 3 * T**2 - T,
         T**3 + 5 * T**2 + 4 * T - 2),
        "o1",
    )

    # Use units of one quarter to add the three spectra.
    corner_spectrum = (4, 8, *(5, 6, 7) * 3)
    spectrum = Counter(number + t_term + 2 for number in corner_spectrum
                       for t_term in (1, 2, 3))
    check(dict(spectrum), dict(zip(range(7, 14), (1, 4, 7, 9, 7, 4, 1))),
          "Thom–Sebastiani spectrum multiplicities")


def check_global_jets():
    """Check the first-jet conditions on the odd double-pole numerators."""
    h1 = sp.Symbol("h1")
    coeffs_a = sp.symbols("A0:3")
    coeffs_b = sp.symbols("B0:3")
    coeffs_c = sp.symbols("C0:2")
    coeffs_d = sp.symbols("D0:2")
    coefficients = coeffs_a + coeffs_b + coeffs_c + coeffs_d
    numerator = sum(
        factor * sum(coefficient * h**power for power, coefficient in enumerate(block))
        for factor, block in ((1, coeffs_a), (X, coeffs_b), (b, coeffs_c), (f, coeffs_d))
    )
    jets = (numerator, *(sp.diff(numerator, variable) for variable in (h, X, b, f)))
    o0 = {h: 0, X: 0, b: 0, f: 0}
    o1 = {h: h1, X: 1, b: 0, f: -1}
    jet_map = sp.Matrix([jet.subs(point) for point in (o0, o1) for jet in jets])
    check(sp.expand(jet_map.jacobian(coefficients).det()), -h1**6,
          "Determinant of the global first-jet conditions")


def main():
    finite, infinity = cubic_equations()
    print("Incidence interpolation, determinant and chart equations verified.", flush=True)
    check_singular_charts(finite, infinity)
    print("Both singular points and all rational chart checks verified.", flush=True)
    check_local_calculations(finite)
    print("Newton edge and triangle checks modulo 19 and 13 verified.")
    print("Local spectrum multiplicities verified.")
    check_global_jets()
    print("Global first-jet conditions verified.")


if __name__ == "__main__":
    main()
