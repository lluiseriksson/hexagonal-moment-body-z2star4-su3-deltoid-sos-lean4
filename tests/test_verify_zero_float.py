"""Unit tests for M4 Paper #8 zero-float exact verification suite."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_gate() -> None:
    assert vzf.check_ast_gate() == (0, 0, 0)


def test_theorem1_hexagon_and_six_vertices() -> None:
    res = vzf.check_theorem1_hexagon()
    assert res["n_edge3_squares"] == 38
    assert res["n_edge2_squares"] == 99
    assert res["two_inv_exact_su3_floor"] == Fraction(-70921, 6912)


def test_theorem2_su3_deltoid_and_u128_violation() -> None:
    res = vzf.check_theorem2_deltoid()
    assert res["BH_u128"] == Fraction(-37, 54)
    assert res["h2_u128"] == Fraction(5, 27)


def test_theorem3_shatters_two_invariant_barrier() -> None:
    res = vzf.check_theorem3_barrier_break()
    assert res["n_squares"] == 166
    assert res["m_star"] == Fraction(3659, 7200)
    assert res["f4_floor"] == Fraction(-235611720179, 23328000000)
    assert res["f4_floor"] > Fraction(-101, 10)
    assert res["separation"] > Fraction(649, 100)


def test_theorem4_three_invariant_su2_obstruction() -> None:
    res = vzf.check_theorem4_three_inv_obstruction()
    assert res["BH"] > 0
    assert res["CH"] > 0
    assert res["m_C"] > Fraction(1, 2)
    assert res["F4_rational_witness"] < Fraction(-100715, 10000)
    assert res["F4_root_upper_bound"] < Fraction(-10072, 1000)
