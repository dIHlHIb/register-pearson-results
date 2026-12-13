"""Find all full-window variance alarms on uniformly sampled integer ramps."""

from bisect import bisect_right
from fractions import Fraction
from math import comb


def append_interval(output, left, right):
    """Append an inclusive interval, merging overlap and adjacency."""
    if left > right:
        return
    if output and left <= output[-1][1] + 1:
        output[-1] = (output[-1][0], max(output[-1][1], right))
    else:
        output.append((left, right))


def moments(length, first, step):
    triangular = length * (length - 1) // 2
    squares = length * (length - 1) * (2 * length - 1) // 6
    return (length * first + step * triangular,
            length * first**2 + 2 * first * step * triangular + step**2 * squares)


def newton_coefficients(values):
    coefficients = []
    while values:
        coefficients.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    while len(coefficients) > 1 and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def positive_intervals(coefficients, end):
    """Strict integer positivity on [0,end] in the forward-difference basis."""
    def positive(x):
        return sum(c * comb(x, i) for i, c in enumerate(coefficients)) > 0

    if len(coefficients) == 1 or end == 0:
        return [(0, end)] if coefficients[0] > 0 else []

    # Drop the first Newton coefficient to represent the forward difference.
    # Each interval of positive differences gives an increasing run of points.
    rising_edges = positive_intervals(coefficients[1:], end - 1)
    answer = []

    def process_monotone(left, right):
        start_on, end_on = positive(left), positive(right)
        if start_on == end_on:
            if start_on:
                append_interval(answer, left, right)
            return
        low, high = left, right
        while high - low > 1:
            middle = (high + low) // 2
            if positive(middle) == start_on:
                low = middle
            else:
                high = middle
        if start_on:
            append_interval(answer, left, low)
        else:
            append_interval(answer, high, right)

    left_point = 0
    for first_edge, last_edge in rising_edges:
        process_monotone(left_point, first_edge)
        process_monotone(first_edge, last_edge + 1)
        left_point = last_edge + 1
    process_monotone(left_point, end)
    return answer


def variance_alarms(ramps, window, threshold, *, interval_solver=positive_intervals):
    """Inclusive, zero-based *start* intervals with population variance > threshold.

    Each ramp (length, first, step) denotes first + step*k at its local indices.
    Inputs are exact integers; use Fraction for a nonintegral threshold.
    """
    threshold = Fraction(threshold)
    starts, sums, squares = [0], [0], [0]
    for length, first, step in ramps:
        if not all(isinstance(v, int) for v in (length, first, step)) or length < 1:
            raise ValueError("each ramp needs a positive integer length and two integers")
        first_moment, second_moment = moments(length, first, step)
        starts.append(starts[-1] + length)
        sums.append(sums[-1] + first_moment)
        squares.append(squares[-1] + second_moment)
    n = starts[-1]
    if not isinstance(window, int) or not 1 <= window <= n:
        raise ValueError("window must be an integer in [1,N]")

    def prefix(x):
        if x == n:
            return sums[-1], squares[-1]
        segment = bisect_right(starts, x) - 1
        _, first, step = ramps[segment]
        a, b = moments(x - starts[segment], first, step)
        return sums[segment] + a, squares[segment] + b

    def margin(x):
        left_sum, left_squares = prefix(x)
        right_sum, right_squares = prefix(x + window)
        total, energy = right_sum - left_sum, right_squares - left_squares
        return (threshold.denominator * (window * energy - total**2)
                - threshold.numerator * window**2)

    stop = n - window + 1
    cuts = {0, stop}
    for knot in starts[1:-1]:
        for event in (knot, knot - window):
            if 0 < event < stop:
                cuts.add(event)
    cuts = sorted(cuts)
    alarms = []
    for first, after in zip(cuts, cuts[1:]):
        values = [margin(x) for x in range(first, min(after, first + 5))]
        coef = newton_coefficients(values)
        for a, b in interval_solver(coef, after - first - 1):
            append_interval(alarms, a + first, b + first)
    return alarms
