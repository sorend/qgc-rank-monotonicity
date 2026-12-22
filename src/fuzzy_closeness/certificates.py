"""LP discovery and exact checks for strict-preference linear systems.

Rows of A must already represent independently certified preferences. Neither
this module nor a successful LP certificate validates the underlying scores.
"""

from dataclasses import dataclass
from fractions import Fraction
from numbers import Integral, Rational, Real
from typing import Literal

import numpy as np
from scipy.optimize import linprog

WeightDomain = Literal["free", "nonnegative"]


def _matrix(matrix):
    try:
        rows = tuple(tuple(row) for row in matrix)
    except TypeError as exc:
        raise ValueError("matrix must be a rectangular iterable of rows") from exc
    if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("matrix must be nonempty, rectangular, and have at least one column")
    if any(not isinstance(x, Integral) or isinstance(x, (bool, np.bool_)) for row in rows for x in row):
        raise ValueError("matrix entries must be integers")
    return tuple(tuple(int(x) for x in row) for row in rows)


def _domain(domain):
    if domain not in ("free", "nonnegative"):
        raise ValueError("domain must be 'free' or 'nonnegative'")


def _rational_vector(vector, size):
    try:
        values = tuple(vector)
    except TypeError:
        return None
    if len(values) != size or any(
        not isinstance(x, Rational) or isinstance(x, (bool, np.bool_)) for x in values
    ):
        return None
    return tuple(Fraction(x) for x in values)


def check_primal(matrix, vector, domain: WeightDomain) -> bool:
    """Check exact rational w, Aw >= 1 and the selected weight domain.

    Floats are rejected even if they happen to represent a rational exactly.
    Malformed matrices and domains raise ValueError; invalid vectors return False.
    """
    a = _matrix(matrix)
    _domain(domain)
    w = _rational_vector(vector, len(a[0]))
    if w is None or (domain == "nonnegative" and any(x < 0 for x in w)):
        return False
    return all(sum((x * y for x, y in zip(row, w)), Fraction()) >= 1 for row in a)


def check_alternative(matrix, vector, domain: WeightDomain) -> bool:
    """Check normalized rational lambda >= 0 and the exact dual alternative.

    The normalization sum(lambda) == 1 enforces nonzero. For free weights,
    lambda^T A == 0; for nonnegative weights, lambda^T A <= 0.
    """
    a = _matrix(matrix)
    _domain(domain)
    lam = _rational_vector(vector, len(a))
    if lam is None or any(x < 0 for x in lam) or sum(lam, Fraction()) != 1:
        return False
    products = (sum((lam[i] * row[j] for i, row in enumerate(a)), Fraction())
                for j in range(len(a[0])))
    return all(x == 0 if domain == "free" else x <= 0 for x in products)


@dataclass(frozen=True)
class DiscoveryResult:
    """A certified vector, or an explicitly noncertifying discovery outcome."""

    status: Literal["primal_certified", "alternative_certified", "unresolved", "numerical_failure"]
    vector: tuple[Fraction, ...] | None
    primal_solver_status: int | None
    alternative_solver_status: int | None
    details: tuple[str, ...]


def _candidate(result, size, max_denominator, normalize=False):
    try:
        raw = tuple(result.x)
        if len(raw) != size or any(
            not isinstance(x, Real) or isinstance(x, (bool, np.bool_)) for x in raw
        ):
            return None
        values = tuple(float(x) for x in raw)
        if not all(np.isfinite(x) for x in values):
            return None
        values = tuple(Fraction(x).limit_denominator(max_denominator) for x in values)
        if normalize:
            total = sum(values, Fraction())
            if total <= 0:
                return None
            values = tuple(x / total for x in values)
        return values
    except (TypeError, ValueError, OverflowError, AttributeError):
        return None


def discover(matrix, domain: WeightDomain, *, max_denominator: int = 1_000_000) -> DiscoveryResult:
    """Use separate HiGHS LPs to discover, then independently check, certificates.

    Returns a certificate only after exact checks against the original matrix.
    A numerical failure is a solver error, limit, anomalous unbounded status,
    exception, or malformed response; infeasibility statuses and failed
    rational reconstruction without a solver failure are unresolved.
    """
    a = _matrix(matrix)
    _domain(domain)
    if isinstance(max_denominator, bool) or not isinstance(max_denominator, Integral) or max_denominator < 1:
        raise ValueError("max_denominator must be a positive integer")
    m, n = len(a), len(a[0])
    statuses = [None, None]
    details = []
    failure = False
    try:
        af = np.asarray(a, dtype=float)
        if not np.isfinite(af).all():
            raise ValueError("matrix cannot be represented as finite floats")
    except (ValueError, OverflowError) as exc:
        return DiscoveryResult("numerical_failure", None, None, None, (str(exc),))

    for index in range(2):
        try:
            if index == 0:
                result = linprog(np.zeros(n), A_ub=-af, b_ub=-np.ones(m),
                                 bounds=[(None, None) if domain == "free" else (0, None)] * n,
                                 method="highs")
            else:
                kwargs = {"A_eq": np.vstack((np.ones(m), af.T)),
                          "b_eq": np.r_[1.0, np.zeros(n)]} if domain == "free" else {
                              "A_eq": np.ones((1, m)), "b_eq": np.ones(1),
                              "A_ub": af.T, "b_ub": np.zeros(n)}
                result = linprog(np.zeros(m), bounds=[(0, None)] * m, method="highs", **kwargs)
            raw_status = result.status
            if not isinstance(raw_status, Integral) or isinstance(raw_status, (bool, np.bool_)):
                raise ValueError("solver status must be an integer scalar")
            status = int(raw_status)
            statuses[index] = status
            details.append(f"{'primal' if index == 0 else 'alternative'}: status {status}: {result.message}")
            if status == 0:
                candidate = _candidate(result, n if index == 0 else m, max_denominator, index == 1)
                if candidate is None:
                    failure = True
                    details.append("invalid or non-finite solver solution")
                elif (check_primal(a, candidate, domain) if index == 0 else check_alternative(a, candidate, domain)):
                    return DiscoveryResult("primal_certified" if index == 0 else "alternative_certified",
                                           candidate, *statuses, tuple(details))
                else:
                    details.append("rational candidate failed exact validation")
            elif status != 2:
                failure = True
                if status == 3:
                    details.append("unexpected unbounded status for constant-zero objective")
        except Exception as exc:
            failure = True
            details.append(f"{'primal' if index == 0 else 'alternative'} solver error: {type(exc).__name__}: {exc}")
    return DiscoveryResult("numerical_failure" if failure else "unresolved", None, *statuses, tuple(details))
