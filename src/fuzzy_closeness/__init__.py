"""Floating-point reference scores for finite unweighted graphs.

See ``research/s2-reference-notes.md`` for conventions and limitations.
"""

from .scores import (
    ReachProfile, exponential_discount, exponential_quantifier, harmonic_discount,
    incoming_profile, linear_score, most_quantifier, owa_score, power_mean,
    power_quantifier, ramp_quantifier, reach_score, step_quantifier,
)

__all__ = [
    "ReachProfile", "exponential_discount", "exponential_quantifier",
    "harmonic_discount", "incoming_profile", "linear_score", "most_quantifier",
    "owa_score", "power_mean", "power_quantifier", "ramp_quantifier",
    "reach_score", "step_quantifier",
]
