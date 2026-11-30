#!/usr/bin/env python3
"""Check exact intersection arithmetic in Sections 4.2 and 5.3 of the Kummer paper."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb, prod


def require_equal(description, actual, expected):
    if actual != expected:
        raise ValueError(f"{description}: got {actual!r}, expected {expected!r}")


def pairings(indices):
    """Generate the perfect matchings of the given positions."""
    if not indices:
        yield ()
        return
    first = indices[0]
    for position in range(1, len(indices)):
        rest = indices[1:position] + indices[position + 1 :]
        for matching in pairings(rest):
            yield ((first, indices[position]),) + matching


def polarized_pairings(vectors, inverse_forms=0):
    """Count the Fujiki pairings by external pairs and number of trace loops.

    Each copy of the inverse form gives an edge joining two dummy positions.
    Together with the edges of a perfect matching, it makes paths between
    external positions and closed loops. Each loop contributes the dimension
    of the quadratic space, and each path contributes one pairing of vectors.
    """
    external_count = len(vectors)
    positions = tuple(range(external_count + 2 * inverse_forms))
    dummy_edges = tuple(
        (start, start + 1) for start in range(external_count, len(positions), 2)
    )
    coefficients = Counter()
    for matching in pairings(positions):
        edges = [[] for _ in positions]
        for left, right in matching + dummy_edges:
            edges[left].append(right)
            edges[right].append(left)

        unseen = set(positions)
        loops = 0
        external_pairs = []
        while unseen:
            stack = [unseen.pop()]
            endpoints = []
            while stack:
                vertex = stack.pop()
                if vertex < external_count:
                    endpoints.append(vectors[vertex])
                for neighbor in edges[vertex]:
                    if neighbor in unseen:
                        unseen.remove(neighbor)
                        stack.append(neighbor)
            if not endpoints:
                loops += 1
            else:
                external_pairs.append("".join(sorted(endpoints)))
        coefficients[tuple(sorted(external_pairs)), loops] += 1
    return coefficients


def pairing_coefficient(coefficients, monomial, dimension):
    return sum(
        count * dimension**loops
        for (external_pairs, loops), count in coefficients.items()
        if external_pairs == monomial
    )


def valuation(integer, prime):
    exponent = 0
    while integer % prime == 0:
        exponent += 1
        integer //= prime
    return exponent


def verify_ogrady_intersection():
    """Derive the numerical contradiction for the deepest-stratum class."""
    # The letters e, x and y denote eta, a general vector, and a vector
    # orthogonal to eta. Orthogonality drops monomials with an ey factor.
    cubic = polarized_pairings("eeexxxxxxx")
    cubic_trace = polarized_pairings("exxxxxxx", inverse_forms=1)
    triple_pair = ("ex", "ex", "ex", "xx", "xx")
    linear_pair = ("ee", "ex", "xx", "xx", "xx")
    trace_pair = ("ex", "xx", "xx", "xx")
    require_equal("Fujiki normalization", sum(cubic.values()), 945)
    require_equal("Cubic pairing counts", cubic, {
        (triple_pair, 0): 630,
        (linear_pair, 0): 315,
    })
    require_equal("Cubic trace counts", cubic_trace, {
        (trace_pair, 0): 840,
        (trace_pair, 1): 105,
    })

    square_data = (
        (polarized_pairings("eeeeeeyyyy"), ("ee", "ee", "ee", "yy", "yy"), (45,)),
        (polarized_pairings("eeeeyyyy", 1), ("ee", "ee", "yy", "yy"), (72, 9)),
        (polarized_pairings("eeyyyy", 2), ("ee", "yy", "yy"), (144, 42, 3)),
    )
    for coefficients, monomial, expected in square_data:
        actual = tuple(
            coefficients[monomial, power] for power in range(len(expected))
        )
        require_equal("Pairing counts in the square", actual, expected)

    dimension = 24
    exceptional_square = -6
    three_cross_pairs = pairing_coefficient(cubic, triple_pair, dimension)
    one_cross_pair = pairing_coefficient(cubic, linear_pair, dimension)
    traced_cross_pair = pairing_coefficient(cubic_trace, trace_pair, dimension)
    # P = eta^3 - trace_correction * eta * Q^vee. Cancel the term
    # with one cross pair before comparing the coefficients of t^3.
    trace_correction = Fraction(one_cross_pair * exceptional_square, traced_cross_pair)
    require_equal("Trace correction", trace_correction, Fraction(-9, 16))

    # The fiber G is the quadric LG(2,4), with Plücker degree two and
    # Euler characteristic four. On G the class eta is -2 times the
    # Plücker class. The Fujiki constant on the base Y is three.
    geometric_cubic = comb(7, 3) * (-2) ** 3 * 2 * 3
    beta_coefficient = Fraction(geometric_cubic, three_cross_pairs * exceptional_square**3)
    require_equal("Coefficient of lambda^2 P in beta", beta_coefficient, Fraction(1, 81))

    squared_cubic = sum(
        comb(2, inverse_count)
        * (-trace_correction) ** inverse_count
        * pairing_coefficient(coefficients, monomial, dimension)
        * exceptional_square ** (3 - inverse_count)
        for inverse_count, (coefficients, monomial, _) in enumerate(square_data)
    )
    require_equal("P^2 intersection coefficient", squared_cubic,
                  Fraction(261, 16) * exceptional_square**3)
    geometric_square = (-1) ** 3 * 4 * 3
    required_square = Fraction(geometric_square, beta_coefficient**2 * squared_cubic)
    require_equal("Required rational square", required_square, Fraction(648, 29))
    val = valuation(required_square.numerator, 29) - valuation(required_square.denominator, 29)
    require_equal("29-adic valuation", val, -1)
    print(f"OG10 deepest-stratum calculation: lambda^2 = {required_square}, v_29 = {val}.")


def punctual_hook_contribution(length, leg_length):
    """Evaluate the three equivariant factors at a hook, taking t = 1."""
    rows = (length - leg_length,) + (1,) * leg_length
    contents = []
    even_hooks = []
    for row, width in enumerate(rows):
        for column in range(width):
            contents.append(column - row)
            hook_length = width - column + sum(lower > column for lower in rows[row + 1 :])
            if hook_length % 2 == 0:
                even_hooks.append(hook_length)

    require_equal("Number of invariant tangent weight pairs", len(even_hooks), length // 2)
    punctual_class = (-1) ** (length - 1) * length * prod(
        weight for weight in contents if weight
    )
    determinant_weight = sum(weight if weight % 2 == 0 else -weight for weight in contents)
    euler_class = prod(-hook_length**2 for hook_length in even_hooks)
    # The divisor class [D] is twice the difference of determinant classes.
    return Fraction(2 * punctual_class * determinant_weight, euler_class)


def verify_kummer_localization(max_pairs):
    for number_of_pairs in range(1, max_pairs + 1):
        length = 2 * number_of_pairs
        total = sum(punctual_hook_contribution(length, leg) for leg in range(length))
        require_equal(f"Punctual intersection at length {length}", total,
                      (-1) ** number_of_pairs * length)
    print(f"Kummer punctual localization: verified every even length from 2 to {2 * max_pairs}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-pairs", type=int, default=12,
                        help="check the first N even lengths (default: %(default)s)")
    args = parser.parse_args()
    if args.max_pairs < 1:
        parser.error("--max-pairs must be positive")
    verify_ogrady_intersection()
    verify_kummer_localization(args.max_pairs)


if __name__ == "__main__":
    main()
