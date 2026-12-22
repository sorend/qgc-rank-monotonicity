from fractions import Fraction as F
from types import SimpleNamespace

import pytest
import numpy as np

from fuzzy_closeness.certificates import check_alternative, check_primal, discover


def test_exact_primal_and_domains():
    assert check_primal([[-1]], [F(-1)], "free")
    assert not check_primal([[-1]], [F(-1)], "nonnegative")
    assert not check_primal([[2]], [F(49, 100)], "free")
    assert check_primal([[2]], [F(1, 2)], "nonnegative")
    assert not check_primal([[2]], [0.5], "free")
    assert not check_primal([[2]], [], "free")


def test_exact_alternatives_and_normalization():
    a = [[1, 2], [-2, -4]]
    assert check_alternative(a, [F(2, 3), F(1, 3)], "free")
    assert not check_alternative(a, [F(1, 2), F(1, 2)], "free")
    assert not check_alternative(a, [0, 0], "free")
    assert not check_alternative(a, [F(4, 3), F(2, 3)], "free")
    assert not check_alternative(a, [F(2, 3), F(1, 3) - F(1, 10**30)], "free")
    assert not check_alternative(a, [2 / 3, 1 / 3], "free")
    assert check_alternative([[-1, 0]], [1], "nonnegative")
    assert not check_alternative([[-1, 0]], [1], "free")
    assert not check_alternative([[1]], [1], "nonnegative")
    assert not check_alternative([[1], [-1]], [F(-1), F(2)], "nonnegative")


@pytest.mark.parametrize("matrix", [[], [[]], [[1], [1, 2]], [[0.5]], [[True]]])
def test_invalid_matrices(matrix):
    with pytest.raises(ValueError):
        discover(matrix, "free")


def test_invalid_options():
    with pytest.raises(ValueError):
        check_primal([[1]], [1], "invalid")
    with pytest.raises(ValueError):
        discover([[1]], "free", max_denominator=0)


def test_discover_primal_and_separate_domains():
    free = discover([[-1]], "free")
    assert free.status == "primal_certified"
    assert check_primal([[-1]], free.vector, "free")
    nonnegative = discover([[-1]], "nonnegative")
    assert nonnegative.status == "alternative_certified"
    assert check_alternative([[-1]], nonnegative.vector, "nonnegative")


def test_discover_free_alternative():
    a = [[1], [-2]]
    result = discover(a, "free")
    assert result.status == "alternative_certified"
    assert check_alternative(a, result.vector, "free")


def test_infeasible_status_is_not_a_certificate(monkeypatch):
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: SimpleNamespace(status=2, message="infeasible"))
    result = discover([[1]], "free")
    assert result.status == "unresolved"
    assert result.vector is None


def test_bad_reconstruction_is_unresolved(monkeypatch):
    answers = iter([SimpleNamespace(status=2, message="infeasible"),
                    SimpleNamespace(status=0, message="ok", x=[0.5, 0.5])])
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: next(answers))
    assert discover([[1], [-2]], "free").status == "unresolved"


@pytest.mark.parametrize("answer", [SimpleNamespace(status=4, message="numerical"),
                                    SimpleNamespace(status=1, message="limit"),
                                    SimpleNamespace(status=0, message="ok", x=[float("nan")])])
def test_numerical_failures(monkeypatch, answer):
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: answer)
    assert discover([[1]], "free").status == "numerical_failure"


def test_solver_exception_and_huge_integer(monkeypatch):
    def fail(*args, **kwargs):
        raise RuntimeError("solver unavailable")
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", fail)
    assert discover([[1]], "free").status == "numerical_failure"
    assert discover([[10**1000]], "free").status == "numerical_failure"


def test_certified_answer_overrides_other_lp_failure(monkeypatch):
    answers = iter([SimpleNamespace(status=4, message="error"),
                    SimpleNamespace(status=0, message="ok", x=[1.0])])
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: next(answers))
    assert discover([[-1]], "nonnegative").status == "alternative_certified"


@pytest.mark.parametrize("factory", [
    lambda: None, lambda: 1, lambda: [1], lambda: [None],
    lambda: iter([iter([])]), lambda: iter([]),
    lambda: np.array([np.array([1]), np.array([1, 2])], dtype=object),
    lambda: np.array(1), lambda: np.array([[True]]),
    lambda: [[float("nan")]], lambda: [[float("inf")]],
])
@pytest.mark.parametrize("operation", [
    lambda a: check_primal(a, [1], "free"),
    lambda a: check_alternative(a, [1], "free"),
    lambda a: discover(a, "free"),
])
def test_malformed_matrix_contract(factory, operation):
    with pytest.raises(ValueError):
        operation(factory())


@pytest.mark.parametrize("status", [False, np.bool_(False), 0.0, 0.9, 2.5, "0", float("nan"),
                                    np.array([0]), np.array(0), None])
def test_invalid_status_never_coerced(monkeypatch, status):
    answer = SimpleNamespace(status=status, message="bad", x=[1])
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: answer)
    result = discover([[1]], "free")
    assert result.status == "numerical_failure"
    assert result.vector is None
    assert result.primal_solver_status is None and result.alternative_solver_status is None


@pytest.mark.parametrize("answer", [SimpleNamespace(message="no status"),
                                    SimpleNamespace(status=0, x=[1]),
                                    SimpleNamespace(status=2),
                                    SimpleNamespace(status=5, message="unknown"),
                                    SimpleNamespace(status=3, message="unbounded")])
def test_bad_or_anomalous_status_response(monkeypatch, answer):
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: answer)
    result = discover([[1]], "free")
    assert result.status == "numerical_failure"
    assert result.vector is None
    if getattr(answer, "status", None) == 3:
        assert any("constant-zero" in item for item in result.details)


@pytest.mark.parametrize("x", [None, 1, [], [1, 2], [[1]], np.array([[1]]), [True],
                               [np.bool_(True)], ["1"], [complex(1)],
                               [float("nan")], [float("inf")], [-float("inf")]])
def test_malformed_solver_vectors(monkeypatch, x):
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog",
                        lambda *a, **k: SimpleNamespace(status=0, message="ok", x=x))
    result = discover([[1]], "free")
    assert result.status == "numerical_failure"
    assert result.vector is None


def test_malformed_solver_x_missing(monkeypatch):
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog",
                        lambda *a, **k: SimpleNamespace(status=0, message="ok"))
    assert discover([[1]], "free").status == "numerical_failure"


def test_failure_followed_by_noncertifying_result(monkeypatch):
    answers = iter([SimpleNamespace(status=4, message="failure"),
                    SimpleNamespace(status=2, message="infeasible")])
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: next(answers))
    result = discover([[1]], "free")
    assert result.status == "numerical_failure"
    assert (result.primal_solver_status, result.alternative_solver_status) == (4, 2)


def test_free_alternative_overrides_solver_failure(monkeypatch):
    answers = iter([SimpleNamespace(status=4, message="failure"),
                    SimpleNamespace(status=np.int64(0), message="ok", x=[0.5, 0.5])])
    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", lambda *a, **k: next(answers))
    result = discover([[1], [-1]], "free")
    assert result.status == "alternative_certified"
    assert result.primal_solver_status == 4
    assert check_alternative([[1], [-1]], result.vector, "free")
    assert any("failure" in item for item in result.details)


@pytest.mark.parametrize("value", [True, np.bool_(True), 1.5, "10", 0, -1])
def test_invalid_denominator(value):
    with pytest.raises(ValueError):
        discover([[1]], "free", max_denominator=value)


@pytest.mark.parametrize("vector", [None, 1, [], [1, 2], [True], [np.bool_(True)], [1.0]])
def test_invalid_exact_vectors(vector):
    assert not check_primal([[1]], vector, "free")
    assert not check_alternative([[0]], vector, "free")


def test_exact_large_integers_and_rational_provenance():
    huge = 10**1000
    assert check_primal([[huge]], [F(1, huge)], "free")
    assert check_alternative([[huge], [-huge]], [F(1, 2), F(1, 2)], "free")
    assert discover([[huge]], "free").status == "numerical_failure"
    intended = F("0.1")
    from_float = F(0.1)
    assert from_float != intended
    assert check_primal([[1]], [from_float * 10], "free")


def test_multi_column_dual_signs_and_scaling():
    a = [[1, -3], [-2, 2]]
    raw = [F(2), F(1)]
    normalized = [x / sum(raw) for x in raw]
    assert not check_alternative(a, raw, "nonnegative")
    assert check_alternative(a, normalized, "nonnegative")
    assert not check_alternative(a, normalized, "free")
    assert not check_alternative(a, [F(1, 3), F(2, 3)], "nonnegative")
    assert not check_alternative(a, [F(2, 3) + F(1, 100), F(1, 3) - F(1, 100)], "nonnegative")


@pytest.mark.parametrize("domain", ["free", "nonnegative"])
def test_solver_formulation_and_invalid_candidate(monkeypatch, domain):
    calls = []

    def solver(c, **kwargs):
        calls.append((c, kwargs))
        return SimpleNamespace(status=0, message="ok", x=[0, 0])

    monkeypatch.setattr("fuzzy_closeness.certificates.linprog", solver)
    a = [[1, 2], [-1, -2]]
    result = discover(a, domain)
    assert result.status == "numerical_failure"  # zero alternative cannot be normalized
    assert result.vector is None
    _, primal = calls[0]
    _, alternative = calls[1]
    np.testing.assert_array_equal(primal["A_ub"], -np.array(a))
    np.testing.assert_array_equal(primal["b_ub"], [-1, -1])
    assert primal["bounds"] == ([(None, None)] * 2 if domain == "free" else [(0, None)] * 2)
    assert alternative["bounds"] == [(0, None)] * 2
    assert primal["method"] == alternative["method"] == "highs"
    if domain == "free":
        np.testing.assert_array_equal(alternative["A_eq"], [[1, 1], [1, -1], [2, -2]])
        np.testing.assert_array_equal(alternative["b_eq"], [1, 0, 0])
        assert "A_ub" not in alternative
    else:
        np.testing.assert_array_equal(alternative["A_eq"], [[1, 1]])
        np.testing.assert_array_equal(alternative["b_eq"], [1])
        np.testing.assert_array_equal(alternative["A_ub"], np.array(a).T)
        np.testing.assert_array_equal(alternative["b_ub"], [0, 0])
