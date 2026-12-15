"""Zero-float exact verification suite for M4 Paper #8 (AST=(0,0,0)).

Verifies all four theorems in pure exact Q, Q[i], and Q[sqrt(3), i] arithmetic
with zero floating-point literals, zero float() calls, and zero floating-point imports.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from certs_p8 import (
    CANON_TRACES,
    CERT_H4_EDGE2,
    CERT_H4_EDGE3,
    CERT_SU3_3INV,
    CERT_SU3_3INV_META,
)

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "decimal", "cmath", "sympy"}
FORBIDDEN_MATH_FUNCS = {"sin", "cos", "tan", "sqrt", "exp", "log", "pi", "e"}


def audit_zero_float_file(path: Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                bad_imports += 1
            elif mod == "math":
                for alias in node.names:
                    if alias.name in FORBIDDEN_MATH_FUNCS:
                        bad_imports += 1
    return (float_lits, float_calls, bad_imports)


def check_ast_gate() -> tuple[int, int, int]:
    here = Path(__file__).resolve()
    certs = here.with_name("certs_p8.py")
    a1 = audit_zero_float_file(here)
    a2 = audit_zero_float_file(certs)
    tot = (a1[0] + a2[0], a1[1] + a2[1], a1[2] + a2[2])
    assert tot == (0, 0, 0), f"AST zero-float gate failed: {tot}"
    return tot


# ---------------------------------------------------------------------------
# Exact algebraic number helpers: Q[i] and Q[sqrt(3), i]
# ---------------------------------------------------------------------------
class QI:
    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int = 0, im: Fraction | int = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o: QI) -> QI:
        return QI(self.re + o.re, self.im + o.im)

    def __sub__(self, o: QI) -> QI:
        return QI(self.re - o.re, self.im - o.im)

    def __neg__(self) -> QI:
        return QI(-self.re, -self.im)

    def __mul__(self, o: QI) -> QI:
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self) -> QI:
        return QI(self.re, -self.im)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, QI) and self.re == o.re and self.im == o.im


class QSqrt3I:
    """Exact elements of Q[sqrt(3), i]: (a + b*sqrt(3)) + (c + d*sqrt(3))*i."""

    __slots__ = ("a", "b", "c", "d")

    def __init__(
        self,
        a: Fraction | int = 0,
        b: Fraction | int = 0,
        c: Fraction | int = 0,
        d: Fraction | int = 0,
    ) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __add__(self, o: QSqrt3I) -> QSqrt3I:
        return QSqrt3I(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o: QSqrt3I) -> QSqrt3I:
        return QSqrt3I(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __neg__(self) -> QSqrt3I:
        return QSqrt3I(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, o: QSqrt3I) -> QSqrt3I:
        # (a + b s3 + (c + d s3) i)(A + B s3 + (C + D s3) i)
        ra = self.a * o.a + 3 * self.b * o.b - (self.c * o.c + 3 * self.d * o.d)
        rb = self.a * o.b + self.b * o.a - (self.c * o.d + self.d * o.c)
        rc = self.a * o.c + 3 * self.b * o.d + self.c * o.a + 3 * self.d * o.b
        rd = self.a * o.d + self.b * o.c + self.c * o.b + self.d * o.a
        return QSqrt3I(ra, rb, rc, rd)

    def conj(self) -> QSqrt3I:
        return QSqrt3I(self.a, self.b, -self.c, -self.d)

    def __eq__(self, o: object) -> bool:
        return (
            isinstance(o, QSqrt3I)
            and self.a == o.a
            and self.b == o.b
            and self.c == o.c
            and self.d == o.d
        )


def mat_mul(A: list[list], B: list[list], zero):
    n = len(A)
    out = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == zero:
                continue
            for j in range(n):
                bkj = B[k][j]
                if bkj != zero:
                    out[i][j] = out[i][j] + aik * bkj
    return out


def mat_dag(A: list[list]):
    n = len(A)
    return [[A[j][i].conj() for j in range(n)] for i in range(n)]


def mat_eye(n: int, zero, one):
    return [[one if i == j else zero for j in range(n)] for i in range(n)]


def mat_kron(A: list[list], B: list[list]):
    na, nb = len(A), len(B)
    out = []
    for i in range(na):
        for bi in range(nb):
            row = []
            for j in range(na):
                for bj in range(nb):
                    row.append(A[i][j] * B[bi][bj])
            out.append(row)
    return out


def mat_trace(A: list[list], zero):
    s = zero
    for i in range(len(A)):
        s = s + A[i][i]
    return s


# ---------------------------------------------------------------------------
# Free product Z_2^{*4} word reduction & canonical trace
# ---------------------------------------------------------------------------
def red_word(w: tuple[int, ...]) -> tuple[int, ...]:
    res: list[int] = []
    for x in w:
        if res and res[-1] == x:
            res.pop()
        else:
            res.append(x)
    return tuple(res)


def canon_tr(w: tuple[int, ...]) -> tuple[int, ...]:
    wl = list(red_word(w))
    while len(wl) >= 2 and wl[0] == wl[-1]:
        wl = wl[1:-1]
    if not wl:
        return ()
    n = len(wl)
    best: tuple[int, ...] | None = None
    for k in range(n):
        rot = tuple(wl[k:] + wl[:k])
        for c in (rot, tuple(reversed(rot))):
            mp: dict[int, int] = {}
            nxt = 0
            rc: list[int] = []
            for x in c:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                rc.append(mp[x])
            t = tuple(rc)
            if best is None or t < best:
                best = t
    assert best is not None
    return best


def verify_sos_cert(
    cert: tuple[tuple[str, int, int, tuple[tuple[tuple[int, ...], int], ...]], ...],
    expected: dict[tuple[int, ...], Fraction],
) -> int:
    acc: dict[tuple[int, ...], Fraction] = {}
    for _bk, wn, wd, terms in cert:
        assert wn > 0 and wd > 0, "Certificate weight must be strictly positive"
        wt = Fraction(wn, wd)
        for w1, c1 in terms:
            w1r = tuple(reversed(w1))
            for w2, c2 in terms:
                ct = canon_tr(w1r + w2)
                acc[ct] = acc.get(ct, Fraction(0)) + wt * (c1 * c2)
    for ct in set(acc.keys()) | set(expected.keys()) | set(CANON_TRACES):
        got = acc.get(ct, Fraction(0))
        exp = expected.get(ct, Fraction(0))
        assert got == exp, f"Trace mismatch at {ct}: got {got} != expected {exp}"
    return len(cert)


# ---------------------------------------------------------------------------
# Theorem 1: Exact Hexagonal Tracial Moment Body H_4 of Z_2^{*4}
# ---------------------------------------------------------------------------
def check_theorem1_hexagon() -> dict[str, object]:
    ct_1 = ()
    ct_m = (0, 1, 0, 1)
    ct_h = (0, 1, 2, 0, 1, 2)

    n_edge3 = verify_sos_cert(
        CERT_H4_EDGE3,
        {ct_1: Fraction(8), ct_m: Fraction(-11), ct_h: Fraction(3)},
    )
    n_edge2 = verify_sos_cert(
        CERT_H4_EDGE2,
        {ct_1: Fraction(17, 3), ct_m: Fraction(-8), ct_h: Fraction(3)},
    )

    # Exact Clifford matrices gamma_0..gamma_3 in M_4(Q[sqrt(3), i])
    Z = QSqrt3I(0)
    O = QSqrt3I(1)
    Im = QSqrt3I(0, 0, 1, 0)
    sx = [[Z, O], [O, Z]]
    sy = [[Z, -Im], [Im, Z]]
    sz = [[O, Z], [Z, -O]]
    I2 = mat_eye(2, Z, O)

    gam = [
        mat_kron(sx, I2),
        mat_kron(sy, I2),
        mat_kron(sz, sx),
        mat_kron(sz, sy),
    ]
    I4 = mat_eye(4, Z, O)
    negI4 = [[-x for x in row] for row in I4]

    # Verify Clifford central-twist relations: gamma_i^* = gamma_i, gamma_i^2 = I_4,
    # (gamma_i gamma_j)^2 = -I_4, (gamma_i gamma_j gamma_k)^2 = -I_4!
    for i in range(4):
        assert mat_dag(gam[i]) == gam[i]
        assert mat_mul(gam[i], gam[i], Z) == I4
    for i, j in combinations(range(4), 2):
        gij = mat_mul(gam[i], gam[j], Z)
        assert mat_mul(gij, gij, Z) == negI4
    for i, j, k in combinations(range(4), 3):
        gijk = mat_mul(mat_mul(gam[i], gam[j], Z), gam[k], Z)
        assert mat_mul(gijk, gijk, Z) == negI4

    def eval_m2_m3(Ts: list[list[list[QSqrt3I]]]) -> tuple[Fraction, Fraction]:
        N = len(Ts[0])
        IN = mat_eye(N, Z, O)
        for T in Ts:
            assert mat_dag(T) == T
            assert mat_mul(T, T, Z) == IN
        m2_sum = Fraction(0)
        for i, j in combinations(range(4), 2):
            p = mat_mul(Ts[i], Ts[j], Z)
            tr = mat_trace(mat_mul(p, p, Z), Z)
            assert tr.b == 0 and tr.c == 0 and tr.d == 0
            m2_sum += tr.a / N
        m3_sum = Fraction(0)
        for i, j, k in combinations(range(4), 3):
            h = mat_mul(mat_mul(Ts[i], Ts[j], Z), Ts[k], Z)
            tr = mat_trace(mat_mul(h, h, Z), Z)
            assert tr.b == 0 and tr.c == 0 and tr.d == 0
            m3_sum += tr.a / N
        return (m2_sum / 6, m3_sum / 4)

    # All 6 extreme vertices of H_4:
    # V1 = (1, 1) in M_1
    V1 = eval_m2_m3([[[O]] for _ in range(4)])
    assert V1 == (Fraction(1), Fraction(1))

    # V4 = (-1, -1) in M_4 (Clifford gammas)
    V4 = eval_m2_m3(gam)
    assert V4 == (Fraction(-1), Fraction(-1))

    # V5 = (-7/9, -5/27) in M_2 (untwisted tetrahedral Pauli matrices A_mu = (v_mu . sigma)/sqrt(3))
    inv_s3 = QSqrt3I(0, Fraction(1, 3), 0, 0)  # 1/sqrt(3) = (1/3)*sqrt(3)
    vs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    As = []
    for vx, vy, vz in vs:
        M = [[Z, Z], [Z, Z]]
        for r in range(2):
            for c in range(2):
                M[r][c] = inv_s3 * (
                    QSqrt3I(vx) * sx[r][c] + QSqrt3I(vy) * sy[r][c] + QSqrt3I(vz) * sz[r][c]
                )
        As.append(M)
    V5 = eval_m2_m3(As)
    assert V5 == (Fraction(-7, 9), Fraction(-5, 27))

    # V2 = (+7/9, +5/27) in M_8 (Clifford-twisted tetrahedral gamma_mu (x) A_mu)
    V2 = eval_m2_m3([mat_kron(gam[mu], As[mu]) for mu in range(4)])
    assert V2 == (Fraction(7, 9), Fraction(5, 27))

    # V3 = (+1/3, -1) in M_4 (Turan 2+2 Pauli)
    T_tur = [mat_kron(sx, I2), mat_kron(sy, I2), mat_kron(I2, sx), mat_kron(I2, sy)]
    V3 = eval_m2_m3(T_tur)
    assert V3 == (Fraction(1, 3), Fraction(-1))

    # V6 = (-1/3, +1) in M_4 (Clifford-twisted Turan: two commuting pairs anticommuting across)
    T_tur_opp = [mat_kron(sx, sz), mat_kron(sx, I2), mat_kron(sy, sx), mat_kron(sy, I2)]
    # Wait: check T_tur_opp = [sx x I, sx x sz, sy x I, sy x sz]?
    # Wait: (sx x I)(sx x sz) = I x sz commutes! (sy x I)(sy x sz) = I x sz commutes!
    # Cross pairs: (sx x *)(sy x *) anticommute because {sx, sy} = 0 and [I, sz] = 0!
    T_v6 = [mat_kron(sx, I2), mat_kron(sx, sz), mat_kron(sy, I2), mat_kron(sy, sz)]
    V6 = eval_m2_m3(T_v6)
    assert V6 == (Fraction(-1, 3), Fraction(1))

    # Exact two-invariant rank-free 4D SU(3) closure at m* = 25/48:
    # Edge 2 gives Sh_bar <= 104/9 - (32/3)*m; intersects Sh_bar = 6 at m = 25/48 -> F4 = -70921/6912!
    m_u128 = Fraction(25, 48)
    assert Fraction(104, 9) - Fraction(32, 3) * m_u128 == Fraction(6)
    f4_u128 = 16 * (1 - m_u128**3) - 24
    assert f4_u128 == Fraction(-70921, 6912)

    return {
        "n_edge3_squares": n_edge3,
        "n_edge2_squares": n_edge2,
        "vertices": (V1, V2, V3, V4, V5, V6),
        "two_inv_exact_su3_floor": f4_u128,
    }


# ---------------------------------------------------------------------------
# Theorem 2: Exact SU(3) Spectral-Deltoid Four-Square Identity & U(128) Violation
# ---------------------------------------------------------------------------
def check_theorem2_deltoid() -> dict[str, object]:
    # Verify the exact 4-square polynomial identity on a 5x5x5x5 grid (sufficient by degree 4 in each var!)
    # E_hom(a,b,p,q) = 15*(a^2+b^2)^2*(p^2+q^2)^2
    #   + 9*(c1*(p^2+q^2) + c2*(a^2+b^2) + c3)*(a^2+b^2)*(p^2+q^2)
    #   - 2*(c1^2*(p^2+q^2)^2 + c2^2*(a^2+b^2)^2 + c3^2)
    # where c1 = a^2-b^2, s1 = 2ab, c2 = p^2-q^2, s2 = 2pq, c3 = c1*c2 - s1*s2!
    pts = [Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(2)]
    for a in pts:
        for b in pts:
            r1 = a * a + b * b
            c1 = a * a - b * b
            s1 = 2 * a * b
            for p in pts:
                for q in pts:
                    r2 = p * p + q * q
                    c2 = p * p - q * q
                    s2 = 2 * p * q
                    c3 = c1 * c2 - s1 * s2
                    lhs = (
                        15 * r1 * r1 * r2 * r2
                        + 9 * (c1 * r2 + c2 * r1 + c3) * r1 * r2
                        - 2 * (c1 * c1 * r2 * r2 + c2 * c2 * r1 * r1 + c3 * c3)
                    )
                    ap = a * p
                    bq = b * q
                    aq = a * q
                    bp = b * p
                    rhs = (
                        4 * ap * ap * (3 * ap - bq) ** 2
                        + 3 * (aq + bp) ** 2 * (3 * ap - bq) ** 2
                        + (aq - bp) ** 2 * (4 * (2 * ap - bq) ** 2 + 9 * (ap - bq) ** 2)
                    )
                    assert lhs == rhs, f"Deltoid 4-square mismatch at {(a, b, p, q)}"

    # Check exact equality at omega*I_3 (a=1/2, b=sqrt(3)/2 -> 3*ap = bq, aq = bp) and diag(-1,-1,1) (a=0, p=0 -> aq=bp=0)!
    # At (a,b,p,q) = (0,1,0,1) -> diag(-1,-1,1): lhs = rhs = 0!
    # At (a,b,p,q) = (0,1,1,0) -> diag(-1,1,-1): ap = bq = 0 -> lhs = rhs = 0!
    # At (a,b,p,q) = (1,0,0,1) -> diag(1,-1,-1): ap = bq = 0 -> lhs = rhs = 0!
    for a, b, p, q in [(0, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, 1)]:
        ap, bq, aq, bp = a * p, b * q, a * q, b * p
        val = (
            4 * ap * ap * (3 * ap - bq) ** 2
            + 3 * (aq + bp) ** 2 * (3 * ap - bq) ** 2
            + (aq - bp) ** 2 * (4 * (2 * ap - bq) ** 2 + 9 * (ap - bq) ** 2)
        )
        assert val == 0

    # Exact U(128) barrier witness violation of B_H = 4 + 9*h - h_2 >= 0!
    h_tet = Fraction(5, 27)
    h2_tet = 2 * h_tet * h_tet - 1
    assert h2_tet == Fraction(-679, 729)
    h_u128 = (54 * h_tet + 74 * Fraction(-1)) / 128
    h2_u128 = (54 * h2_tet + 74 * Fraction(1)) / 128
    assert h_u128 == Fraction(-1, 2)
    assert h2_u128 == Fraction(5, 27)
    BH_u128 = 4 + 9 * h_u128 - h2_u128
    assert BH_u128 == Fraction(-37, 54) and BH_u128 < 0

    return {"BH_u128": BH_u128, "h2_u128": h2_u128}


# ---------------------------------------------------------------------------
# Theorem 3: Shattering the -70,921/6,912 Barrier to > -10.10
# ---------------------------------------------------------------------------
def check_theorem3_barrier_break() -> dict[str, object]:
    alpha = Fraction(*CERT_SU3_3INV_META["alpha"])
    C_val = Fraction(*CERT_SU3_3INV_META["C"])
    lam_H = Fraction(*CERT_SU3_3INV_META["lam_H"])
    mu_H = Fraction(*CERT_SU3_3INV_META["mu_H"])
    assert alpha == Fraction(3, 5)
    assert C_val == Fraction(8459, 2000)
    assert lam_H == Fraction(59, 250)
    assert mu_H == Fraction(7, 125)

    ct_1 = ()
    ct_m = (0, 1, 0, 1)
    ct_h = (0, 1, 2, 0, 1, 2)
    ct_h2 = (0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2)

    expected = {
        ct_1: C_val - (4 - 6 * alpha) - 4 * lam_H - mu_H,
        ct_m: -6 * alpha,
        ct_h: Fraction(4) - 9 * lam_H - 2 * mu_H,
        ct_h2: lam_H,
    }
    n_sq = verify_sos_cert(CERT_SU3_3INV, expected)

    # Exact 3-regime floor check:
    # Sh <= min(6, C_val + 6*alpha*(1 - m), 8 - 2*(1 + m)*(3*m - 1))
    m_star = 1 - (6 - C_val) / (6 * alpha)
    assert m_star == Fraction(3659, 7200)
    f4_floor = 16 * (1 - m_star**3) - 24
    assert f4_floor == Fraction(-235611720179, 23328000000)
    assert f4_floor > Fraction(-101, 10)  # strictly > -10.10!
    assert f4_floor > Fraction(-70921, 6912)  # strictly shatters U(128) barrier!

    # Self-contained 4-regime proof using ONLY Theorem 1 (Hexagon H_4) + Theorem 3 (cert_SU3_3inv):
    #   Regime 1 (m <= m_star = 3659/7200): Sh <= 6 => F4 >= 16(1 - m_star^3) - 24 = f4_floor!
    #   Regime 2 (m in [m_star, 27/50]): cert_SU3_3inv gives concave g_lin(m);
    #            check BOTH endpoints >= f4_floor (with g_lin(27/50) > -10.062 > f4_floor)!
    #   Regime 3 (m in [27/50, 7/9]): Theorem 1 Edge 2 (Sh <= 104/9 - 32/3 m) gives concave g_hex2(m);
    #            check BOTH endpoints > -10 > f4_floor!
    #   Regime 4 (m in [7/9, 1]): Theorem 1 Edge 3 (Sh <= 44/3 (1 - m)) gives concave g_hex3(m);
    #            check BOTH endpoints > -5 > f4_floor!
    m_sw = Fraction(27, 50)
    assert m_star < m_sw < Fraction(7, 9)
    g_lin_sw = 16 * (1 - m_sw**3) - 4 * (C_val + 6 * alpha * (1 - m_sw))
    assert g_lin_sw > f4_floor
    g_hex2_sw = 16 * (1 - m_sw**3) - 4 * (Fraction(104, 9) - Fraction(32, 3) * m_sw)
    g_hex2_tet = 16 * (1 - Fraction(7, 9) ** 3) - 4 * Fraction(88, 27)
    assert g_hex2_sw > Fraction(-10) > f4_floor
    assert g_hex2_tet == Fraction(-3328, 729) and g_hex2_tet > Fraction(-5) > f4_floor
    g_hex3_one = Fraction(0)
    assert g_hex3_one > f4_floor

    # 4D SU(3) separation against SU(4) / even-L SU(2) (-448/27):
    sep = f4_floor - Fraction(-448, 27)
    assert sep == Fraction(151460279821, 23328000000)
    assert sep > Fraction(649, 100)  # strictly > +6.49!

    return {
        "n_squares": n_sq,
        "m_star": m_star,
        "f4_floor": f4_floor,
        "separation": sep,
    }


# ---------------------------------------------------------------------------
# Theorem 4: Sharp 3-Invariant Non-Abelian SU(2) Obstruction Witness U^{twist}
# ---------------------------------------------------------------------------
def build_4cell_topology():
    edge_idx: dict[tuple[int, int], int] = {}
    cnt = 0
    for v in range(16):
        for mu in range(4):
            if ((v >> mu) & 1) == 0:
                edge_idx[(v, mu)] = cnt
                cnt += 1
    plaqs = []
    for v in range(16):
        for mu in range(4):
            if (v >> mu) & 1:
                continue
            for nu in range(mu + 1, 4):
                if (v >> nu) & 1:
                    continue
                plaqs.append(
                    (
                        (edge_idx[(v, mu)], +1),
                        (edge_idx[(v | (1 << mu), nu)], +1),
                        (edge_idx[(v | (1 << nu), mu)], -1),
                        (edge_idx[(v, nu)], -1),
                    )
                )
    hex_local = [
        [1, 3, 2, 6, 4, 5],
        [0, 2, 3, 7, 5, 4],
        [0, 1, 3, 7, 6, 4],
        [0, 1, 5, 7, 6, 2],
    ]
    hexes = []
    for dirs in combinations(range(4), 3):
        other = [d for d in range(4) if d not in dirs][0]
        for b in (0, 1):
            base = (1 << other) if b else 0
            for path in hex_local:
                steps = []
                for idx in range(6):
                    a = path[idx]
                    c = path[(idx + 1) % 6]
                    va = base
                    vc = base
                    for bi, d in enumerate(dirs):
                        if (a >> bi) & 1:
                            va |= 1 << d
                        if (c >> bi) & 1:
                            vc |= 1 << d
                    mu = (va ^ vc).bit_length() - 1
                    if va < vc:
                        steps.append((edge_idx[(va, mu)], +1))
                    else:
                        steps.append((edge_idx[(vc, mu)], -1))
                hexes.append(tuple(steps))
    return edge_idx, plaqs, hexes


def check_theorem4_three_inv_obstruction() -> dict[str, object]:
    # Exact Pythagorean triple (c, s) = (32499/33749, 9100/33749)
    c = Fraction(32499, 33749)
    s = Fraction(9100, 33749)
    assert c * c + s * s == 1

    Z = QI(0)
    O = QI(1)
    I2 = mat_eye(2, Z, O)

    def exp_z(sgn: int) -> list[list[QI]]:
        return [[QI(c, sgn * s), Z], [Z, QI(c, -sgn * s)]]

    def exp_x(sgn: int) -> list[list[QI]]:
        return [[QI(c, 0), QI(0, sgn * s)], [QI(0, sgn * s), QI(c, 0)]]

    def neg_m(M: list[list[QI]]) -> list[list[QI]]:
        return [[-x for x in row] for row in M]

    edge_idx, plaqs, hexes = build_4cell_topology()
    U: list[list[list[QI]]] = [I2] * 32
    for v in range(16):
        b = [(v >> d) & 1 for d in range(4)]
        for mu in range(4):
            if b[mu] == 0:
                if mu == 0:
                    M = exp_z(2 * b[2] - 1)
                elif mu == 2:
                    M = exp_z(1 - 2 * b[0])
                    if b[0] == 1:
                        M = neg_m(M)
                elif mu == 1:
                    M = exp_x(2 * b[3] - 1)
                else:
                    M = exp_x(1 - 2 * b[1])
                    if b[1] == 1:
                        M = neg_m(M)
                # Verify SU(2): M^H M = I_2 and det(M) = 1
                assert mat_mul(mat_dag(M), M, Z) == I2
                det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
                assert det == O
                U[edge_idx[(v, mu)]] = M

    Ud = [mat_dag(u) for u in U]
    t = s * s
    p_pair_exp = -1 + 8 * t - 8 * t * t
    p_cross_exp = 1 - 2 * t * t
    h_exp = -1 + 8 * t - 16 * t * t + 8 * t * t * t

    p_sum = Fraction(0)
    n_pair = 0
    n_cross = 0
    for pl in plaqs:
        M = I2
        for e, sg in pl:
            M = mat_mul(M, U[e] if sg == 1 else Ud[e], Z)
        tr = mat_trace(M, Z)
        assert tr.im == 0
        val = tr.re / 2
        if val == p_pair_exp:
            n_pair += 1
        elif val == p_cross_exp:
            n_cross += 1
        else:
            raise AssertionError(f"Unexpected plaquette trace {val}")
        p_sum += val
    assert n_pair == 8 and n_cross == 16
    m_C = p_sum / 24
    assert m_C == (1 + 8 * t - 12 * t * t) / 3

    h_sum = Fraction(0)
    h2_sum = Fraction(0)
    for hx in hexes:
        M = I2
        for e, sg in hx:
            M = mat_mul(M, U[e] if sg == 1 else Ud[e], Z)
        tr = mat_trace(M, Z)
        assert tr.im == 0
        val = tr.re / 2
        assert val == h_exp
        tr2 = mat_trace(mat_mul(M, M, Z), Z)
        assert tr2.im == 0
        val2 = tr2.re / 2
        assert val2 == 2 * h_exp * h_exp - 1
        h_sum += val
        h2_sum += val2
    h_mean = h_sum / 32
    h2_mean = h2_sum / 32
    assert h_mean == h_exp and h2_mean == 2 * h_exp * h_exp - 1

    BH = 4 + 9 * h_mean - h2_mean
    CH = 1 + 2 * h_mean
    F4 = 16 * (1 - m_C**3) - 16 * (1 - h_mean)
    assert BH > 0 and CH > 0
    assert m_C > Fraction(1, 2)
    assert F4 < Fraction(-100715, 10000)  # strictly < -10.0715 < -10!

    # Exact cubic root bracket for 16 t^3 - 32 t^2 + 16 t - 1 = 0:
    def cubic(x: Fraction) -> Fraction:
        return 16 * x**3 - 32 * x**2 + 16 * x - 1

    t_lo = Fraction(7268, 100000)
    t_hi = Fraction(7269, 100000)
    assert cubic(t_lo) < 0 and cubic(t_hi) > 0
    # On [0, 1/3], m'(t) = (8 - 24t)/3 >= 0, so m(t_*) > m(t_lo) -> F4(t_*) < 16(1 - m(t_lo)^3) - 24 < -10.073!
    m_lo = (1 + 8 * t_lo - 12 * t_lo**2) / 3
    f4_root_ub = 16 * (1 - m_lo**3) - 24
    assert f4_root_ub < Fraction(-10073, 1000)

    return {
        "m_C": m_C,
        "h_mean": h_mean,
        "BH": BH,
        "CH": CH,
        "F4_rational_witness": F4,
        "F4_root_upper_bound": f4_root_ub,
    }


def main() -> int:
    ast_res = check_ast_gate()
    t1 = check_theorem1_hexagon()
    t2 = check_theorem2_deltoid()
    t3 = check_theorem3_barrier_break()
    t4 = check_theorem4_three_inv_obstruction()
    print(f"AST={ast_res}")
    print(f"THEOREM_1_PASS: edge3={t1['n_edge3_squares']} sq, edge2={t1['n_edge2_squares']} sq, 6/6 vertices, two_inv_SU3={t1['two_inv_exact_su3_floor']}")
    print(f"THEOREM_2_PASS: 4-square SU(3) deltoid identity exact, BH(U128)={t2['BH_u128']}")
    print(f"THEOREM_3_PASS: {t3['n_squares']} sq, m*={t3['m_star']}, F4>={t3['f4_floor']} (> -10.10), sep={t3['separation']} (> +6.49)")
    print(f"THEOREM_4_PASS: 32-edge SU(2) Q[i] witness BH>0, CH>0, F4 < -10.0715 (exact root < -10.072)")
    print("ALL_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
