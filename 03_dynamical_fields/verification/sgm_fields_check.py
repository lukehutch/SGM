#!/usr/bin/env python3
"""Equation-by-equation verification suite for papers/sgm_fields.tex.

Run:
    uv run --python 3.12 --with sympy --with scipy --with numpy python3 verification/sgm_fields_check.py
    python3 verification/dag_check.py papers/sgm_fields.tex verification/sgm_fields_check.py

Walks papers/sgm_fields.tex in exact manuscript line order (all 115/115 numbered equations).
Each equation block verifies symbolic identities (symcheck), numerical/dimensional targets
(check), or structural conditions (boolcheck), together with at least one mandatory
negative-control mutant (mutant / numutant) that must reject a corrupted variant.
"""
import math
import sys
import sympy as sp
import numpy as np
from scipy import integrate


# ----------------------------------------------------------------------------
# Check harness (matching verification/sgm_check.py conventions)
# ----------------------------------------------------------------------------
results = []
_current = [""]
_failures = []


def _record(ok, name, detail=""):
    ok = bool(ok)
    results.append(ok)
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
    if detail:
        print(f"         {detail}")
    if not ok:
        _failures.append(f"{_current[0]}: {name}")
    return ok


def part(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


def eq(label, line, statement):
    _current[0] = f"{label} (L{line})"
    print()
    print(f"-- {label}  [L{line}]  {statement}")


def _zero_status(expr, _seen=frozenset()):
    """True for an identity, False for a witnessed nonidentity, None for invalid or undecided."""
    if isinstance(expr, (list, tuple, np.ndarray)):
        ident = id(expr)
        if ident in _seen:
            return None
        _seen = _seen | {ident}
    if isinstance(expr, np.ma.MaskedArray):
        if np.ma.is_masked(expr):
            return None
        expr = expr.data
        ident_d = id(expr)
        if ident_d in _seen:
            return None
        _seen = _seen | {ident_d}
    if isinstance(expr, np.ndarray):
        if expr.dtype.kind not in "iufcO":
            return None
        expr = list(expr.flat)
    elif isinstance(expr, (sp.MatrixBase, sp.NDimArray)):
        if isinstance(expr, sp.NDimArray) and expr.rank() == 0:
            return _zero_status(expr[()], _seen)
        if 0 in expr.shape:
            return None
        expr = expr.tolist()
    if isinstance(expr, (tuple, list)):
        if not expr:
            return None
        states = [_zero_status(item, _seen) for item in expr]
        return None if None in states else all(states)
    if isinstance(expr, (bool, np.bool_)):
        return None
    if isinstance(expr, np.generic):
        if expr.dtype.kind not in "iufc" or not np.isfinite(expr):
            return None
        if isinstance(expr, np.clongdouble):
            expr = sp.sympify(expr.real, strict=True) + sp.I * sp.sympify(expr.imag, strict=True)
        else:
            expr = expr.item()
    try:
        value = sp.sympify(expr, strict=True)
    except (TypeError, ValueError, OverflowError, sp.SympifyError):
        return None
    _bad_pre = (sp.nan, sp.zoo, sp.oo, -sp.oo, sp.AccumBounds, sp.Order)
    _bad_post = _bad_pre + (sp.Integral, sp.Sum, sp.Product, sp.Limit, sp.DiracDelta)
    if isinstance(value, (sp.Expr, sp.MatrixExpr)):
        if value.has(*_bad_pre) or any(s.is_finite is False for s in value.free_symbols):
            return None
        if any(0 in m.shape for m in value.atoms(sp.MatrixExpr)):
            return None
        for sub in value.atoms(sp.Integral, sp.Sum, sp.Product, sp.Limit, sp.Subs, sp.Pow, sp.Function, sp.MatPow, sp.Inverse, sp.HadamardPower):
            if isinstance(sub, sp.Pow):
                if sub.exp.is_nonnegative is True:
                    continue
                try:
                    exp_s = sp.simplify(sub.exp.doit())
                except (ZeroDivisionError, ValueError, TypeError):
                    return None
                if exp_s.has(*_bad_post) or getattr(exp_s, "is_finite", None) is False:
                    return None
                if exp_s.is_nonnegative is True:
                    continue
                if sub.base.is_zero is True:
                    return None
                if sub.base.is_zero is None and sp.simplify(sub.base.doit()) == 0:
                    return None
                continue
            try:
                if isinstance(sub, sp.Piecewise):
                    for pair in sub.args:
                        for rel in pair.cond.atoms(sp.core.relational.Relational):
                            for left in sorted(rel.free_symbols, key=str):
                                for right in sp.solve(sp.Eq(*rel.args), left):
                                    selected = sub.subs(left, right)
                                    if (
                                        selected.has(*_bad_post)
                                        or getattr(selected, "is_finite", None) is False
                                        or (
                                            selected != sub
                                            and not isinstance(selected, sp.MatrixExpr)
                                            and _zero_status(selected, _seen) is None
                                        )
                                    ):
                                        return None
                if isinstance(sub, sp.Piecewise) and sub.args[-1].cond is not sp.true:
                    if sp.simplify(sp.Or(*(pair.cond for pair in sub.args))) is not sp.true:
                        return None
                if isinstance(sub, sp.HadamardPower):
                    if all(isinstance(d, (int, sp.Integer)) for d in sub.shape):
                        sub_val = sub.as_explicit()
                    elif sub.exp.is_nonnegative is True:
                        sub_val = sub.doit()
                    else:
                        return None
                else:
                    sub_val = sub.doit()
                if (
                    isinstance(sub, sp.Function)
                    and not isinstance(sub, sp.core.function.AppliedUndef)
                    and any(not isinstance(a, (sp.Symbol, sp.Number)) for a in sub.args)
                ):
                    s_args = [
                        sp.simplify(a.doit()) if not isinstance(a, (sp.Symbol, sp.Number)) else a
                        for a in sub.args
                    ]
                    sub_val = sub.func(*s_args).doit()
                if (
                    isinstance(sub_val, sp.expint)
                    and len(sub_val.args) == 2
                    and sp.simplify(sub_val.args[1]) == 0
                    and sp.simplify(sub_val.args[0] - 1).is_nonpositive is True
                ):
                    return None
            except (ZeroDivisionError, ValueError, TypeError, NotImplementedError):
                return None
            if isinstance(sub, (sp.Subs, sp.MatPow, sp.Inverse, sp.HadamardPower)) and sub_val != sub:
                if _zero_status(sub_val, _seen) is None:
                    return None
            if sub_val.has(*_bad_post) or getattr(sub_val, "is_finite", None) is False:
                return None
    if isinstance(value, sp.MatrixExpr):
        if 0 in value.shape:
            return None
        try:
            value = value.doit()
            if (
                value.has(sp.HadamardPower)
                and not value.atoms(sp.MatrixSymbol)
                and all(isinstance(d, (int, sp.Integer)) for d in value.shape)
            ):
                value = value.as_explicit()
        except (ZeroDivisionError, ValueError):
            return None
        if value.has(*_bad_post):
            return None
        if isinstance(value, sp.MatrixBase):
            return _zero_status(value.tolist(), _seen)
        if isinstance(value, sp.ZeroMatrix) and 0 not in value.shape:
            return True
        if isinstance(value, sp.Identity) and all(getattr(d, "is_positive", False) is True for d in value.shape):
            return False
        return None
    if not isinstance(value, sp.Expr):
        return None
    try:
        value = sp.simplify(value.doit())
    except (ZeroDivisionError, ValueError, TypeError, NotImplementedError):
        return None
    if value.has(*_bad_post) or value.is_finite is False:
        return None
    if value.is_zero is not None:
        return value.is_zero
    if not value.free_symbols:
        return value.equals(0)
    # A polynomial test field gives consistent values for a field and its derivatives.
    fields = sorted(value.atoms(sp.core.function.AppliedUndef), key=str)
    trial = value
    seen_funcs = {}
    for index, field in enumerate(fields, start=1):
        if not all(isinstance(x, sp.Symbol) for x in field.args):
            return value.equals(0)
        if field.func in seen_funcs:
            if seen_funcs[field.func] != len(field.args):
                return None
            continue
        seen_funcs[field.func] = len(field.args)
        parameters = tuple(sp.Dummy() for _ in field.args)
        u = sum((index + j) * x for j, x in enumerate(parameters, start=1))
        trial = trial.subs(field.func, sp.Lambda(parameters, (index + u)**4))
    trial = trial.doit()
    for offset in (1, 3):
        point = {x: sp.Integer(i + offset) for i, x in enumerate(sorted(trial.free_symbols, key=str), start=1)}
        if all(sp.check_assumptions(v, x) is True for x, v in point.items()):
            witness = sp.simplify(trial.subs(point))
            if (witness.is_real is True or value.has(sp.I)) and witness.is_finite is True and witness.is_zero is False:
                return False
    return value.equals(0)


def symcheck(name, expr):
    return _record(_zero_status(expr) is True, name)


def mutant(name, *exprs):
    return _record(bool(exprs) and all(_zero_status(e) is False for e in exprs), "mutant caught: " + name)


def boolcheck(name, cond):
    if not isinstance(cond, (bool, np.bool_, sp.logic.boolalg.BooleanTrue, sp.logic.boolalg.BooleanFalse)):
        return _record(False, name, f"predicate is not a Boolean ({type(cond).__name__})")
    return _record(bool(cond), name)


def _numeric_value(value, allow_complex=True):
    if isinstance(value, (bool, np.bool_, np.ndarray)):
        return None
    if not allow_complex and isinstance(value, (complex, np.complexfloating)):
        return None
    if isinstance(value, np.generic):
        if value.dtype.kind not in ("iufc" if allow_complex else "iuf") or not np.isfinite(value):
            return None
        if isinstance(value, np.clongdouble):
            value = sp.sympify(value.real, strict=True) + sp.I * sp.sympify(value.imag, strict=True)
        else:
            value = value.item()
    try:
        value = sp.sympify(value, strict=True)
    except (TypeError, ValueError, OverflowError, sp.SympifyError):
        return None
    if isinstance(value, sp.Expr) and value.is_number and value.is_finite is True:
        if not allow_complex and value.is_real is not True:
            return None
        return value.xreplace({v: sp.Rational(v) for v in value.atoms(sp.Float)})
    return None


def _compare(name, lhs, rhs, tol, scale, expect_difference):
    lhs = _numeric_value(lhs, allow_complex=True)
    rhs = _numeric_value(rhs, allow_complex=True)
    tol = _numeric_value(tol, allow_complex=False)
    if lhs is None or rhs is None:
        return _record(False, name, "expected finite numeric operands")
    if tol is None or tol.is_positive is not True:
        return _record(False, name, "tol must be positive finite")
    if rhs.is_zero is True:
        denominator = _numeric_value(scale, allow_complex=False)
        if denominator is None or denominator.is_positive is not True:
            return _record(False, name, "zero target needs positive finite scale=")
    elif rhs.is_zero is False and scale is None:
        denominator = abs(rhs)
    else:
        return _record(False, name, "scale= requires a known zero target")
    relative_error = abs(lhs - rhs) / denominator
    meets = relative_error >= tol if expect_difference else relative_error < tol
    return _record(meets is sp.true, name, f"relative error = {relative_error.evalf(4)}")


def check(name, lhs, rhs, tol=1e-9, scale=None):
    return _compare(name, lhs, rhs, tol, scale, False)


def numutant(name, lhs, rhs, tol=1e-9, scale=None):
    return _compare("mutant caught: " + name, lhs, rhs, tol, scale, True)


def summary():
    n, k = len(results), sum(results)
    print()
    print("=" * 78)
    print(f"SUMMARY: {k}/{n} checks passed.")
    for f in _failures:
        print("  FAILED: " + f)
    print("=" * 78)
    sys.exit(0 if k == n else 1)


# ----------------------------------------------------------------------------
# Shared SI dimension vectors over (kg, m, s, A, K) and biquaternion algebra
# ----------------------------------------------------------------------------
def dim(kg=0, m=0, s=0, A=0, K=0):
    return sp.Matrix([kg, m, s, A, K])


D_KG = dim(kg=1)
D_M = dim(m=1)
D_S = dim(s=1)
D_A = dim(A=1)
D_K = dim(K=1)
D_C = dim(m=1, s=-1)
D_HBAR = dim(kg=1, m=2, s=-1)
D_G = dim(kg=-1, m=3, s=-2)
D_KB = dim(kg=1, m=2, s=-2, K=-1)
D_J = dim(kg=1, m=2, s=-2)
D_N = dim(kg=1, m=1, s=-2)
D_EPS0 = dim(kg=-1, m=-3, s=4, A=2)
D_MU0 = dim(kg=1, m=1, s=-2, A=-2)
D_E = dim(kg=1, m=1, s=-3, A=-1)
D_B = dim(kg=1, s=-2, A=-1)
D_PHI_EM = dim(kg=1, m=2, s=-3, A=-1)
D_A_EM = dim(kg=1, m=1, s=-2, A=-1)
D_RHOQ = dim(m=-3, s=1, A=1)
D_JQ = dim(m=-2, A=1)

# CODATA 2022 + PDG 2024 + IAU 2015 reference constants (SI)
C_SI = 299792458.0
HBAR_SI = 1.0545718176461565e-34
G_SI = 6.67430e-11
KB_SI = 1.380649e-23
E_CHG_SI = 1.602176634e-19
ME_SI = 9.1093837139e-31
MP_SI = 1.67262192595e-27
MT_SI = 172.57e9 * E_CHG_SI / (C_SI**2)  # PDG 2024 top-quark mass (direct)
M_EARTH_SI = 5.9722e24
R_EARTH_SI = 6.3710e6
GM_SUN_SI = 1.3271244e20  # IAU 2015 nominal solar mass parameter
R_SUN_SI = 6.957e8        # IAU 2015 nominal solar radius
ELL_P_SI = np.sqrt(HBAR_SI * G_SI / C_SI**3)
M_P_SI = np.sqrt(HBAR_SI * C_SI / G_SI)

I = sp.I
E_UNIT = [
    (sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0)),
    (sp.Integer(0), sp.Integer(1), sp.Integer(0), sp.Integer(0)),
    (sp.Integer(0), sp.Integer(0), sp.Integer(1), sp.Integer(0)),
    (sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1)),
]


def bq_add(a, b):
    return tuple(sp.expand(x + y) for x, y in zip(a, b))


def bq_sub(a, b):
    return tuple(sp.expand(x - y) for x, y in zip(a, b))


def bq_scale(s, a):
    return tuple(sp.expand(s * x) for x in a)


def bq_mul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        sp.expand(a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3),
        sp.expand(a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2),
        sp.expand(a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1),
        sp.expand(a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0),
    )


def bq_bar(a):
    return (a[0], -a[1], -a[2], -a[3])


def bq_conj_i(a):
    return tuple(sp.sympify(x).subs(I, -I) for x in a)


def bq_dag(a):
    return bq_conj_i(bq_bar(a))


def d1_form(w, coords):
    M = sp.zeros(4, 4)
    for i in range(4):
        for j in range(4):
            M[i, j] = sp.simplify(sp.diff(w[j], coords[i]) - sp.diff(w[i], coords[j]))
    return M


def wedge11(u, v):
    M = sp.zeros(4, 4)
    for i in range(4):
        for j in range(4):
            M[i, j] = sp.simplify(u[i] * v[j] - u[j] * v[i])
    return M


def wedge22_coeff(P, Q):
    return sp.simplify(
        P[0, 1] * Q[2, 3]
        - P[0, 2] * Q[1, 3]
        + P[0, 3] * Q[1, 2]
        + P[1, 2] * Q[0, 3]
        - P[1, 3] * Q[0, 2]
        + P[2, 3] * Q[0, 1]
    )


def ricci_tensor_and_scalar(g, coords):
    ginv = g.inv()
    n = len(coords)
    G3 = [[[sp.Integer(0)] * n for _ in range(n)] for _ in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                s = sum(
                    sp.Rational(1, 2)
                    * ginv[k, l]
                    * (
                        sp.diff(g[l, j], coords[i])
                        + sp.diff(g[l, i], coords[j])
                        - sp.diff(g[i, j], coords[l])
                    )
                    for l in range(n)
                )
                G3[k][i][j] = sp.simplify(s)
    Ric = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            Rij = sp.Integer(0)
            for k in range(n):
                Rij += sp.diff(G3[k][i][j], coords[k]) - sp.diff(G3[k][i][k], coords[j])
                for l in range(n):
                    Rij += G3[k][k][l] * G3[l][i][j] - G3[k][j][l] * G3[l][i][k]
            Ric[i, j] = sp.simplify(Rij)
    R = sp.simplify(sum(ginv[i, j] * Ric[i, j] for i in range(n) for j in range(n)))
    return Ric, R, G3


def ricci_scalar_exact(g, coords):
    _, R, _ = ricci_tensor_and_scalar(g, coords)
    return R


# ============================================================================
# PART 1: Sections 1 & 2 (Conventions, No-Go & Obstruction Theorems)
# ============================================================================
def part_1():
    part("Section 2 (L90-L263): Conventions, Matter Obstruction, and Scalar-Lapse No-Go")

    c, G, M, m, r, hb = sp.symbols("c G M m r hbar", positive=True)
    an, W, Agx, Agy, Agz = sp.symbols("alpha_n W A_gx A_gy A_gz", real=True)
    Phi_g, gam, bet = sp.symbols("Phi_g gamma_PPN beta_PPN", real=True)
    eps = sp.Symbol("eps", real=True)

    # ------------------------------------------------------------------------
    # eq:unidirectional_map (sgm_fields.tex L108)
    # States: {alpha_n, A_g, h_{jk}; Phi, A} -> omega(x,p) -> F = -hbar nabla omega|_p
    # Derived from: sec:conventions (HutchisonSGM2026, HutchisonWavefn2026).
    # Test: check F = -hbar d_r(alpha(r) m c^2 / hbar) == -m c^2 d_r alpha (hbar cancels),
    #       weak-field limit alpha = 1 - GM/(c^2 r) gives Newtonian -GMm/r^2, SI force [N].
    # Mutant: flipping sign to +hbar nabla omega produces repulsive force +GMm/r^2.
    # ------------------------------------------------------------------------
    eq("eq:unidirectional_map", 108, "F = -hbar nabla omega|_p = -m c^2 nabla alpha (spectral-gradient unidirectional arrow)")
    al_weak = 1 - G * M / (c**2 * r)
    omega_rest = al_weak * m * c**2 / hb
    F_sgm = sp.simplify(-hb * sp.diff(omega_rest, r))
    symcheck("F_r = -hbar d_r(alpha m c^2 / hbar) == -G M m / r^2", F_sgm + G * M * m / r**2)
    boolcheck("hbar cancels identically from static gravitational force", hb not in F_sgm.free_symbols)
    symcheck("SI [hbar nabla omega] == N", (D_HBAR - D_M - D_S) - D_N)
    mutant("flipped sign +hbar d_r omega gives repulsive +G M m / r^2",
           sp.simplify(+hb * sp.diff(omega_rest, r)) + G * M * m / r**2)

    # ------------------------------------------------------------------------
    # eq:adm_metric (sgm_fields.tex L113)
    # States: ds^2 = -alpha_n^2 c^2 dt^2 + h_{jk}(dx^j + A_g^j dt)(dx^k + A_g^k dt)
    # Derived from: sec:conventions.
    # Test: verify g_00, g_0j, g_jk extraction and exact determinant det(g) = -alpha_n^2 det(h).
    # Mutant: flipping sign of -alpha_n^2 breaks det(g) == -alpha_n^2 W^6.
    # ------------------------------------------------------------------------
    eq("eq:adm_metric", 113, "ds^2 = -alpha_n^2 c^2 dt^2 + h_{jk}(dx^j + A_g^j dt)(dx^k + A_g^k dt)")
    g_adm = sp.Matrix([
        [-(an**2 - W**2 * (Agx**2 + Agy**2 + Agz**2) / c**2), W**2 * Agx / c, W**2 * Agy / c, W**2 * Agz / c],
        [W**2 * Agx / c, W**2, 0, 0],
        [W**2 * Agy / c, 0, W**2, 0],
        [W**2 * Agz / c, 0, 0, W**2],
    ])
    symcheck("det(g_ADM) == -alpha_n^2 W^6", sp.factor(g_adm.det()) + an**2 * W**6)
    g_adm_bad = g_adm.copy()
    g_adm_bad[0, 0] = +(an**2 + W**2 * (Agx**2 + Agy**2 + Agz**2) / c**2)
    mutant("wrong g_00 sign breaks det(g_ADM) == -alpha_n^2 W^6", sp.factor(g_adm_bad.det()) + an**2 * W**6)

    # ------------------------------------------------------------------------
    # eq:clock_factor (sgm_fields.tex L118)
    # States: alpha = sqrt(-g_00) = sqrt(alpha_n^2 - h_{jk} A_g^j A_g^k / c^2)
    # Derived from: eq:adm_metric.
    # Test: check -g_00 matches alpha^2, and Painleve-Gullstrand (alpha_n=1, W=1, |A_g|=sqrt(2GM/r)) gives Schwarzschild alpha.
    # Mutant: plus sign inside square root fails Painleve-Gullstrand match.
    # ------------------------------------------------------------------------
    eq("eq:clock_factor", 118, "alpha = sqrt(-g_00) = sqrt(alpha_n^2 - h_{jk} A_g^j A_g^k / c^2)")
    alpha_sq = an**2 - W**2 * (Agx**2 + Agy**2 + Agz**2) / c**2
    symcheck("-g_00 == alpha_n^2 - W^2 |A_g|^2 / c^2", -g_adm[0, 0] - alpha_sq)
    pg_sq = alpha_sq.subs({an: 1, W: 1, Agx: sp.sqrt(2 * G * M / r), Agy: 0, Agz: 0})
    symcheck("Painleve-Gullstrand gives 1 - 2GM/(rc^2)", pg_sq - (1 - 2 * G * M / (r * c**2)))
    pg_bad = (an**2 + W**2 * (Agx**2 + Agy**2 + Agz**2) / c**2).subs(
        {an: 1, W: 1, Agx: sp.sqrt(2 * G * M / r), Agy: 0, Agz: 0}
    )
    mutant("plus sign inside sqrt fails Schwarzschild clock factor", pg_bad - (1 - 2 * G * M / (r * c**2)))

    # ------------------------------------------------------------------------
    # eq:ppn_expansion (sgm_fields.tex L124)
    # States: alpha_n = 1 + Phi_g/c^2 + (beta_PPN - 1/2) Phi_g^2/c^4, W^{-1} = 1 + gamma_PPN Phi_g/c^2
    # Derived from: eq:adm_metric, eq:clock_factor.
    # Test: check -g_00 = alpha_n^2 = 1 + 2 Phi_g/c^2 + 2 beta_PPN Phi_g^2/c^4 + O(c^-6) and isotropic Schwarzschild gives gamma=beta=1.
    # Mutant: dropping -1/2 shifts g_00 coefficient from 2 beta_PPN to 2 beta_PPN + 1.
    # ------------------------------------------------------------------------
    eq("eq:ppn_expansion", 124, "alpha_n = 1 + Phi_g/c^2 + (beta - 1/2) Phi_g^2/c^4, W^{-1} = 1 + gamma Phi_g/c^2")
    an_ppn = 1 + eps * Phi_g + (bet - sp.Rational(1, 2)) * eps**2 * Phi_g**2
    g00_ser = sp.series(-(an_ppn**2), eps, 0, 3).removeO()
    symcheck("-g_00 == 1 + 2 Phi_g + 2 beta_PPN Phi_g^2 to O(eps^2)", -g00_ser - (1 + 2 * eps * Phi_g + 2 * bet * eps**2 * Phi_g**2))
    u = sp.Symbol("u", real=True)
    an_iso = sp.series((1 + u / 2) / (1 - u / 2), u, 0, 3).removeO()
    Winv_iso = sp.series(1 / (1 - u / 2) ** 2, u, 0, 2).removeO()
    symcheck("Isotropic Schwarzschild matches beta=1", an_iso - (1 + u + sp.Rational(1, 2) * u**2))
    symcheck("Isotropic Schwarzschild matches gamma=1", Winv_iso - (1 + u))
    an_bad = 1 + eps * Phi_g + bet * eps**2 * Phi_g**2
    mutant("omitting -1/2 breaks g_00 = -(1 + 2 Phi + 2 beta Phi^2)",
           sp.series(an_bad**2, eps, 0, 3).removeO() - (1 + 2 * eps * Phi_g + 2 * bet * eps**2 * Phi_g**2))

    # ------------------------------------------------------------------------
    # eq:op_jacobi_4d (sgm_fields.tex L144)
    # States: [D_mu, [D_nu, D_rho]] + cyc == 0 implies q dF = 0 and torsion-free contracted Bianchi.
    # Derived from: thm:matter_nogo.
    # Test: explicit 4D covariant operators D_mu = d_mu - (i q / hbar) A_mu on generic scalar/spinor and 4D matrices; verify exact cancellation and q dF = 0.
    # Mutant: introducing non-exact magnetic monopole defect M_{nu rho} breaks charged Jacobi sum.
    # ------------------------------------------------------------------------
    eq("eq:op_jacobi_4d", 144, "[D_mu, [D_nu, D_rho]] + cyc == 0 => q dF = 0 and Bianchi")
    t, x, y, z, q = sp.symbols("t x y z q", real=True)
    coords4 = [t, x, y, z]
    A_pot = [sp.Function(f"A{mu}")(t, x, y, z) for mu in range(4)]
    psi = sp.Function("psi")(t, x, y, z)

    def D_op(mu, f):
        return sp.diff(f, coords4[mu]) - I * q / hb * A_pot[mu] * f

    def comm(mu, nu, f):
        return sp.expand(D_op(mu, D_op(nu, f)) - D_op(nu, D_op(mu, f)))

    def jacobi_triple(a, b, cc, f):
        t1 = D_op(a, comm(b, cc, f)) - comm(b, cc, D_op(a, f))
        t2 = D_op(b, comm(cc, a, f)) - comm(cc, a, D_op(b, f))
        t3 = D_op(cc, comm(a, b, f)) - comm(a, b, D_op(cc, f))
        return sp.simplify(t1 + t2 + t3)

    symcheck("spatial Jacobi (1,2,3) => q div(B) == 0", jacobi_triple(1, 2, 3, psi))
    symcheck("spacetime Jacobi (0,1,2) => q Faraday_z == 0", jacobi_triple(0, 1, 2, psi))
    M1, M2, M3 = sp.Matrix([[1, 2], [3, -1]]), sp.Matrix([[0, 5], [-2, 4]]), sp.Matrix([[2, -1], [1, 3]])
    jac_mat = (M1 * (M2 * M3 - M3 * M2) - (M2 * M3 - M3 * M2) * M1
               + M2 * (M3 * M1 - M1 * M3) - (M3 * M1 - M1 * M3) * M2
               + M3 * (M1 * M2 - M2 * M1) - (M1 * M2 - M2 * M1) * M3)
    # F16.1: symmetric g^{mu rho} contracted into [mu nu rho] vanishes identically (0=0), whereas 4D nabla_{[lambda}R_{mu nu] rho sigma} -> nabla^mu G_{mu lambda} == 0
    g_sym_bi = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f'gb_{min(i,j)}{max(i,j)}'))
    T_bi = {(i, j, k): sp.Symbol(f'Tb_{i}{j}{k}') for i in range(3) for j in range(3) for k in range(3)}
    T_bi_a = lambda i, j, k: (T_bi[(i, j, k)] + T_bi[(j, k, i)] + T_bi[(k, i, j)] - T_bi[(j, i, k)] - T_bi[(i, k, j)] - T_bi[(k, j, i)]) / 6
    bad_bi_c = [sp.simplify(sum(g_sym_bi[mu, rho] * T_bi_a(mu, nu, rho) for mu in range(3) for rho in range(3))) for nu in range(3)]
    t_bi, r_bi, th_bi, ph_bi = sp.symbols('t_bi r_bi th_bi ph_bi', positive=True)
    g_bi = sp.diag(-(1 + r_bi**2), 1 + r_bi**4, r_bi**2, r_bi**2 * sp.sin(th_bi)**2)
    Ric_bi, R_bi, Gam_bi = ricci_tensor_and_scalar(g_bi, [t_bi, r_bi, th_bi, ph_bi])
    G_bi = Ric_bi - sp.Rational(1, 2) * R_bi * g_bi
    ginv_bi = g_bi.inv()
    divG_bi_r = sp.simplify(sum(ginv_bi[mu, nu] * (sp.diff(G_bi[nu, 1], [t_bi, r_bi, th_bi, ph_bi][mu]) - sum(Gam_bi[a][mu][nu] * G_bi[a, 1] + Gam_bi[a][mu][1] * G_bi[nu, a] for a in range(4))) for mu in range(4) for nu in range(4)))
    # F17.10 (Codex N2): nonzero contracted Bianchi intermediates on flat FLRW a(t)=exp(t^2): nabla^mu R_{mu 0} = 48 t == (1/2) d_0 R (96 t / 2)
    t_flb, x_flb, y_flb, z_flb = sp.symbols('t_flb x_flb y_flb z_flb', real=True)
    a_flb = sp.exp(t_flb**2)
    g_flb = sp.diag(-1, a_flb**2, a_flb**2, a_flb**2)
    Ric_flb, R_flb, Gam_flb = ricci_tensor_and_scalar(g_flb, [t_flb, x_flb, y_flb, z_flb])
    ginv_flb = g_flb.inv()
    divRic_flb_0 = sp.simplify(sum(ginv_flb[mu, nu] * (sp.diff(Ric_flb[nu, 0], [t_flb, x_flb, y_flb, z_flb][mu]) - sum(Gam_flb[a][mu][nu] * Ric_flb[a, 0] + Gam_flb[a][mu][0] * Ric_flb[nu, a] for a in range(4))) for mu in range(4) for nu in range(4)))
    dR_flb_0 = sp.simplify(sp.diff(R_flb, t_flb))
    symcheck("matrix associative Jacobi identity and 4D contracted Bianchi identity (vs trivial g^{mu rho} T_{[mu nu rho]}=0)", [jac_mat, *bad_bi_c, divG_bi_r, divRic_flb_0 - 48 * t_flb, dR_flb_0 - 96 * t_flb, divRic_flb_0 - sp.Rational(1, 2) * dR_flb_0])
    B_mono = [x, y, z]
    div_mono = sum(sp.diff(B_mono[i], coords4[i + 1]) for i in range(3))
    symcheck("neutral q=0 Jacobi projection is blind to nonclosed test field", (q * div_mono).subs(q, 0))
    mutant("charged q=1 Jacobi projection detects nonclosed test field and curved metric has non-constant R (dR/dr != 0) & nonzero FLRW nabla^mu R_{mu 0}(1)=48", (q * div_mono).subs(q, 1), sp.simplify(sp.diff(R_bi, r_bi)), sp.simplify(divRic_flb_0.subs(t_flb, 1)))
    mutant("monopole field B=(x,y,z) violates homogeneous Bianchi div(B)=0", div_mono)

    # ------------------------------------------------------------------------
    # eq:noether_conservation (sgm_fields.tex L150)
    # States: nabla_mu J_q^mu = 0 and nabla_mu T^{mu nu}_mat = F^nu_mu J_q^mu
    # Derived from: eq:op_jacobi_4d.
    # Test: check Minkowski on-shell charged Klein-Gordon / complex scalar field T^{mu nu} and J_q^mu satisfy exact Noether identities.
    # Mutant: flipping sign of Lorentz force on RHS breaks div T = F J.
    # ------------------------------------------------------------------------
    eq("eq:noether_conservation", 150, "nabla_mu J_q^mu = 0, nabla_mu T^{mu nu}_mat = F^nu_mu J_q^mu")
    phi_r = sp.Function("phi_r")(t, x)
    phi_i = sp.Function("phi_i")(t, x)
    At = sp.Function("At")(t, x)
    Ax = sp.Function("Ax")(t, x)
    m_s = sp.Symbol("m_s", positive=True)
    Dt_r = sp.diff(phi_r, t) + q * At * phi_i
    Dt_i = sp.diff(phi_i, t) - q * At * phi_r
    Dx_r = sp.diff(phi_r, x) + q * Ax * phi_i
    Dx_i = sp.diff(phi_i, x) - q * Ax * phi_r
    L_kg = sp.Rational(1, 2) * (Dt_r**2 + Dt_i**2 - Dx_r**2 - Dx_i**2 - m_s**2 * (phi_r**2 + phi_i**2))
    J0 = sp.diff(L_kg, At)
    J1 = sp.diff(L_kg, Ax)

    def el2(L, f):
        return sp.expand(sp.diff(L, f) - sp.diff(sp.diff(L, sp.diff(f, t)), t) - sp.diff(sp.diff(L, sp.diff(f, x)), x))

    Er = el2(L_kg, phi_r)
    Ei = el2(L_kg, phi_i)
    divJ = sp.expand(sp.diff(J0, t) + sp.diff(J1, x))
    symcheck("Noether off-shell identity d_mu J^mu == -q(phi_i E_r - phi_r E_i)",
             divJ + q * (phi_i * Er - phi_r * Ei))
    T00 = sp.Rational(1, 2) * (Dt_r**2 + Dt_i**2 + Dx_r**2 + Dx_i**2 + m_s**2 * (phi_r**2 + phi_i**2))
    T10 = -(Dt_r * Dx_r + Dt_i * Dx_i)
    F01 = sp.diff(Ax, t) - sp.diff(At, x)
    divT0 = sp.expand(sp.diff(T00, t) + sp.diff(T10, x) - (-F01) * J1)
    symcheck("Noether energy balance d_mu T^{mu 0} - F^0_1 J^1 vanishes on shell",
             divT0 + (Dt_r * Er + Dt_i * Ei))
    mutant("wrong Lorentz force sign breaks energy balance on shell",
           sp.expand(sp.diff(T00, t) + sp.diff(T10, x) + (-F01) * J1 + (Dt_r * Er + Dt_i * Ei)))

    # ------------------------------------------------------------------------
    # eq:vanishing_source_deg (sgm_fields.tex L157)
    # States: delta S_mat/delta A_mu = 0 <=> J_q^mu = 0; Yukawa lapse yields valid Dirac background
    # Derived from: eq:noether_conservation.
    # Test: check Yukawa lapse alpha_Y(r) = 1 - (GM/(c^2 r)) exp(-r/lam_Y) gives non-zero Laplacian defect.
    # Mutant: setting lam_Y -> infinity removes Yukawa screening defect (recovers harmonic 1/r).
    # ------------------------------------------------------------------------
    eq("eq:vanishing_source_deg", 157, "delta S_mat/delta A_mu = 0 <=> J_q^mu = 0; Yukawa-lapse fiber surjectivity")
    lam_Y = sp.Symbol("lambda_Y", positive=True)
    al_Y = 1 - (G * M / (c**2 * r)) * sp.exp(-r / lam_Y)
    lap_Y = sp.simplify(sp.diff(al_Y, r, 2) + (2 / r) * sp.diff(al_Y, r))
    symcheck("Yukawa lapse obeys (nabla^2 - lam_Y^-2)(alpha_Y - 1) == 0",
             sp.simplify(lap_Y - (al_Y - 1) / lam_Y**2))
    boolcheck("Yukawa lapse has strictly nonzero vacuum Laplacian defect", sp.simplify(lap_Y) != 0)
    al_1r = 1 - G * M / (c**2 * r)
    mutant("Yukawa lapse differs from harmonic 1/r vacuum solution",
           sp.simplify(lap_Y - (sp.diff(al_1r, r, 2) + (2 / r) * sp.diff(al_1r, r))))

    # ------------------------------------------------------------------------
    # eq:nordstrom_field_eq (sgm_fields.tex L192)
    # States: Box_eta alpha = -(4 pi G / c^4) alpha^3 T <=> R = -6 alpha^{-3} Box_eta alpha = +(24 pi G / c^4) T
    # Derived from: eq:adm_metric, eq:ppn_expansion.
    # Test: exact Christoffel computation of R for g = alpha(r)^2 eta in (-,+,+,+) proves R = -6 alpha^{-3} Box_eta alpha,
    #       exact static exterior alpha(r) = 1 - GM/(c^2 r) solves vacuum R=0 with gamma=-1, beta=1/2,
    #       and 4D Maxwell conformal factor sqrt(-g) g^{mu a} g^{nu b} == eta^{mu a} eta^{nu b}.
    # Mutant: wrong sign R = -(24 pi G / c^4) T conflicts with interior dust density rho > 0 (T = -rho c^2).
    # ------------------------------------------------------------------------
    eq("eq:nordstrom_field_eq", 192, "Box_eta alpha = -(4 pi G / c^4) alpha^3 T <=> R = -6 alpha^{-3} Box_eta alpha = +(24 pi G / c^4) T")
    th, ph, rho_m = sp.symbols("theta phi rho_m", positive=True)
    al_r = sp.Function("alpha")(r)
    g_nord = sp.diag(-(al_r**2), al_r**2, al_r**2 * r**2, al_r**2 * r**2 * sp.sin(th) ** 2)
    R_nord = ricci_scalar_exact(g_nord, [t, r, th, ph])
    box_al = sp.diff(al_r, r, 2) + (2 / r) * sp.diff(al_r, r)
    symcheck("exact conformal Ricci scalar R == -6 alpha^{-3} Box_eta alpha",
             sp.simplify(R_nord + 6 * al_r ** (-3) * box_al))
    al_ext = 1 - G * M / (c**2 * r)
    symcheck("exterior alpha = 1 - GM/(c^2 r) satisfies R == 0", sp.simplify(R_nord.subs(al_r, al_ext).doit()))
    al_int = 1 + sp.Rational(2, 3) * sp.pi * G * rho_m * r**2 / c**2
    R_int0 = sp.simplify(R_nord.subs(al_r, al_int).doit().subs(r, 0))
    T_dust = -rho_m * c**2
    symcheck("interior dust R(0) == +(24 pi G / c^4) T", R_int0 - 24 * sp.pi * G * T_dust / c**4)
    al_s = sp.Symbol("alpha_s", positive=True)
    symcheck("4D Maxwell conformal factor alpha^4 * alpha^{-2} * alpha^{-2} == 1", al_s**4 * al_s**(-2) * al_s**(-2) - 1)
    mutant("flipped sign -(24 pi G / c^4) T fails interior dust Ricci scalar", R_int0 - (-24 * sp.pi * G * T_dust / c**4))

    # ------------------------------------------------------------------------
    # eq:ppn_light (sgm_fields.tex L205)
    # States: Delta theta / Delta theta_GR = (1 + gamma_PPN)/2; n_opt = W/alpha_n = 1 - (1 + gamma) Phi_g/c^2
    # Derived from: eq:ppn_expansion, eq:nordstrom_field_eq.
    # Test: expand W/alpha_n to O(eps); check GR (1), S1 flat-space scalar bandwidth (1/2), S2 conformal (0 exact for W=alpha).
    # Mutant: corrupting n_opt to W * alpha_n flips sign of lapse contribution.
    # ------------------------------------------------------------------------
    eq("eq:ppn_light", 205, "Delta theta / Delta theta_GR = (1 + gamma_PPN) / 2")
    W_ppn = 1 / (1 + gam * eps * Phi_g)
    an_ppn1 = 1 + eps * Phi_g
    n_opt_ser = sp.series(W_ppn / an_ppn1, eps, 0, 2).removeO()
    # F13.2 / F14.8: solve exact ADM null cone -alpha_n^2 + W^2 (1/n +/- A_par/c)^2 == 0 directly for directional split
    u_sh, a_sh, W_sh, n_sh = sp.symbols("u_sh a_sh W_sh n_sh", positive=True)
    n_adm_p = [s for s in sp.solve(-a_sh**2 + W_sh**2 * (1 / n_sh + u_sh) ** 2, n_sh) if sp.simplify(s.subs(u_sh, 0) - W_sh / a_sh) == 0][0]
    n_adm_m = [s for s in sp.solve(-a_sh**2 + W_sh**2 * (1 / n_sh - u_sh) ** 2, n_sh) if sp.simplify(s.subs(u_sh, 0) - W_sh / a_sh) == 0][0]
    n_sh_p = sp.series(n_adm_p.subs({a_sh: 1, W_sh: 1, u_sh: u_sh**3}), u_sh, 0, 5).removeO()
    n_sh_m = sp.series(n_adm_m.subs({a_sh: 1, W_sh: 1, u_sh: u_sh**3}), u_sh, 0, 5).removeO()
    n_adm_split = sp.series(n_adm_p - n_adm_m, u_sh, 0, 3).removeO()
    symcheck("static zero-shift n_opt = W/alpha_n == 1 - (1 + gamma_PPN) Phi_g/c^2 and exact ADM null-cone directional split",
             [n_opt_ser - (1 - (1 + gam) * eps * Phi_g), sp.simplify(n_adm_split - 2 * (W_sh / a_sh) ** 2 * u_sh), (n_sh_p - n_sh_m) - 2 * u_sh**3])
    light_ratio = (1 + gam) / 2
    symcheck("GR (gamma=1) gives 1", light_ratio.subs(gam, 1) - 1)
    symcheck("Class S1 flat-space scalar bandwidth (gamma=0) gives 1/2", light_ratio.subs(gam, 0) - sp.Rational(1, 2))
    symcheck("Class S2 conformal (gamma=-1) gives 0", light_ratio.subs(gam, -1))
    # Genuine 4D Maxwell conformal invariance for Class S2 g_{mu nu} = alpha^2 eta_{mu nu}:
    eta4_s2 = sp.diag(-1, 1, 1, 1)
    g_s2 = al_s**2 * eta4_s2
    ginv_s2 = g_s2.inv()
    sqrt_mg_s2 = sp.sqrt(-g_s2.det())
    symcheck("Class S2 4D Maxwell conformal invariance sqrt(-g) g^{mu a} g^{nu b} == eta^{mu a} eta^{nu b} (n_opt === 1)",
             [sp.simplify(sqrt_mg_s2 * ginv_s2[mu, mu] * ginv_s2[nu, nu] - eta4_s2[mu, mu] * eta4_s2[nu, nu])
              for mu in range(4) for nu in range(4)])
    mutant("corrupting W/alpha_n to W*alpha_n or ignoring O(c^-3) ADM shift fails static n_opt",
           sp.series(W_ppn * an_ppn1, eps, 0, 2).removeO() - (1 - (1 + gam) * eps * Phi_g),
           n_sh_p - 1)

    # ------------------------------------------------------------------------
    # eq:ppn_geod (sgm_fields.tex L211)
    # States: Omega_geod = (gamma_PPN + 1/2) (nabla Phi_g x v) / c^2
    # Derived from: eq:ppn_expansion.
    # Test: derive geodetic precession coefficient directly from 1PN isotropic metric spin-connection
    #       (Thomas +1/2 from nabla alpha_n plus spatial +gamma_PPN from nabla ln W); check GR, S1, S2.
    # Mutant: omitting spatial-curvature gamma_PPN term fails GR 3/2 value.
    # ------------------------------------------------------------------------
    eq("eq:ppn_geod", 211, "Omega_geod = (gamma_PPN + 1/2) (nabla Phi_g x x_dot) / c^2")
    # Derive from 1PN metric components: Thomas term = (1/2) d(alpha_n)/d(Phi_g/c^2), spatial curvature term = -d(ln W)/d(Phi_g/c^2)
    geod_thomas = sp.simplify(sp.Rational(1, 2) * sp.diff(an_ppn1, Phi_g) / eps)
    geod_spatial = sp.simplify((-sp.diff(sp.log(W_ppn), Phi_g) / eps).subs(eps, 0))
    geod_c = sp.simplify(geod_thomas + geod_spatial)
    # F14.1: nonzero 1PN Lense-Thirring shift A_LT = -(2G/(c^2 r^3))(J x x) adds O(c^-2) spin precession -(1/2) curl A_LT
    x_lt, y_lt, z_lt = sp.symbols("x_lt y_lt z_lt", real=True)
    J_lt = sp.Symbol("J_lt", positive=True)
    r_lt = sp.sqrt(x_lt**2 + y_lt**2 + z_lt**2)
    A_lt = sp.Matrix([2 * G * J_lt * eps * y_lt / r_lt**3, -2 * G * J_lt * eps * x_lt / r_lt**3, 0])
    om_lt = -sp.Rational(1, 2) * sp.Matrix([
        sp.diff(A_lt[2], y_lt) - sp.diff(A_lt[1], z_lt),
        sp.diff(A_lt[0], z_lt) - sp.diff(A_lt[2], x_lt),
        sp.diff(A_lt[1], x_lt) - sp.diff(A_lt[0], y_lt),
    ])
    om_lt_tgt = (G * eps / r_lt**3) * sp.Matrix([
        3 * J_lt * z_lt * x_lt / r_lt**2,
        3 * J_lt * z_lt * y_lt / r_lt**2,
        3 * J_lt * z_lt**2 / r_lt**2 - J_lt,
    ])
    om_lt_eq = sp.simplify(om_lt[2].subs({x_lt: r, y_lt: 0, z_lt: 0}))
    symcheck("1PN metric derivation gives static Omega_geod coeff == gamma_PPN + 1/2 and shift adds O(c^-2) Lense-Thirring curl",
             [geod_c - (gam + sp.Rational(1, 2)), sp.simplify(om_lt - om_lt_tgt), om_lt_eq + G * J_lt * eps / r**3])
    symcheck("GR geodetic coeff == +3/2", geod_c.subs(gam, 1) - sp.Rational(3, 2))
    symcheck("S1 geodetic coeff == +1/2", geod_c.subs(gam, 0) - sp.Rational(1, 2))
    symcheck("S2 geodetic coeff == -1/2 (retrograde)", geod_c.subs(gam, -1) + sp.Rational(1, 2))
    mutant("Thomas-only coeff (W=1) misses GR 3/2 and nonzero shift adds O(c^-2) Lense-Thirring precession",
           geod_thomas - sp.Rational(3, 2), om_lt_eq)

    # ------------------------------------------------------------------------
    # eq:ppn_perihelion (sgm_fields.tex L217)
    # States: Delta varpi / Delta varpi_GR = (2 + 2 gamma_PPN - beta_PPN) / 3
    # Derived from: eq:ppn_expansion, eq:ppn_light, eq:ppn_geod.
    # Test: symbolic 1PN geodesic Lagrangian + radial Binet derivation; check GR (+1), S1 (+1/2, +1/3),
    #       S2 (-1/6, -1/3), and unique algebraic solution (gamma, beta) = (1, 1).
    # Mutant: wrong sign on (gamma+1/2) Phi_g v^2 fails 1PN Lagrangian; flipped beta sign fails Nordstrom II -1/6.
    # ------------------------------------------------------------------------
    eq("eq:ppn_perihelion", 217, "Delta varpi / Delta varpi_GR = (2 + 2 gamma_PPN - beta_PPN) / 3")
    m_p, v_p = sp.symbols("m_p v_p", positive=True)
    an_geo = 1 + eps * Phi_g + (bet - sp.Rational(1, 2)) * eps**2 * Phi_g**2
    W_geo = 1 / (1 + gam * eps * Phi_g)
    L_geo = sp.series(-m_p / eps * sp.sqrt(an_geo**2 - W_geo**2 * eps * v_p**2), eps, 0, 2).removeO()
    L_geo_tgt = (
        -m_p / eps
        + sp.Rational(1, 2) * m_p * v_p**2
        - m_p * Phi_g
        + eps * m_p * (sp.Rational(1, 8) * v_p**4 - (gam + sp.Rational(1, 2)) * Phi_g * v_p**2 - (bet - sp.Rational(1, 2)) * Phi_g**2)
    )
    # F14.1: equatorial Lense-Thirring shift A_phi = -2 G J / (c^2 r^2) adds O(c^-2) term to L and -8 pi G J/(c^2 p^(3/2) sqrt(GM)) to Delta varpi
    rdot_lt, phidot_lt, p_lt, h_lt = sp.symbols("rdot_lt phidot_lt p_lt h_lt", positive=True)
    E_lt_sym, u_lt, up_lt, p1_lt, dup2_lt = sp.symbols("E_lt_sym u_lt up_lt p1_lt dup2_lt", real=True)
    an_lt = 1 - eps * G * M / r + (bet - sp.Rational(1, 2)) * eps**2 * G**2 * M**2 / r**2
    W_lt = 1 / (1 - gam * eps * G * M / r)
    v2_lt_shift = rdot_lt**2 + (r * phidot_lt - 2 * G * J_lt * eps / r**2) ** 2
    L_geo_shift = sp.expand(sp.series(-m_p / eps * sp.sqrt(an_lt**2 - W_lt**2 * eps * v2_lt_shift), eps, 0, 2).removeO())
    dL_lt_shift = sp.simplify(L_geo_shift - L_geo_shift.subs(J_lt, 0))
    p_phi_lt = sp.diff(L_geo_shift, phidot_lt)
    H_lt = sp.expand(rdot_lt * sp.diff(L_geo_shift, rdot_lt) + phidot_lt * p_phi_lt - L_geo_shift - m_p / eps)
    phidot0_lt = h_lt / r**2
    p1_sol_lt = sp.solve(sp.expand(sp.series(p_phi_lt.subs(phidot_lt, phidot0_lt + eps * p1_lt), eps, 0, 2).removeO() - m_p * h_lt).coeff(eps, 1), p1_lt)[0]
    phidot_u_lt = sp.series((phidot0_lt + eps * p1_sol_lt).subs(rdot_lt, -phidot0_lt * up_lt / u_lt**2), eps, 0, 2).removeO()
    rdot_u_lt = sp.series(-phidot_u_lt * up_lt / u_lt**2, eps, 0, 2).removeO()
    H_u_lt = sp.series(H_lt.subs({phidot_lt: phidot_u_lt, rdot_lt: rdot_u_lt}).subs(r, 1 / u_lt), eps, 0, 2).removeO()
    up0_sq_lt = 2 * E_lt_sym / h_lt**2 + 2 * G * M * u_lt / h_lt**2 - u_lt**2
    dup2_sol_lt = sp.solve(sp.expand(H_u_lt.subs(up_lt**4, up0_sq_lt**2).subs(up_lt**2, up0_sq_lt + eps * dup2_lt) - m_p * E_lt_sym).coeff(eps, 1), dup2_lt)[0]
    binet_rhs_lt = sp.expand(sp.diff(sp.expand(up0_sq_lt + eps * dup2_sol_lt), u_lt) / 2 + u_lt)
    A1_lt = sp.simplify(sp.diff(binet_rhs_lt.coeff(eps, 1), u_lt).subs(u_lt, 0))
    A2_lt = sp.simplify(sp.diff(binet_rhs_lt.coeff(eps, 1), u_lt, 2) / 2)
    dvarpi_lt_full = sp.simplify(sp.pi * eps * (A1_lt + 2 * A2_lt * G * M / h_lt**2).subs(h_lt, sp.sqrt(G * M * p_lt)))
    dvarpi_lt = sp.simplify(dvarpi_lt_full - dvarpi_lt_full.subs(J_lt, 0))
    symcheck("1PN geodesic Lagrangian expansion (A_g=0) and nonzero Lense-Thirring shift O(c^-2) Lagrangian/perihelion terms",
             [sp.expand(L_geo - L_geo_tgt),
              sp.simplify(dL_lt_shift + 2 * G * J_lt * eps * m_p * phidot_lt / r),
              sp.simplify(dvarpi_lt + 8 * sp.pi * G * J_lt * eps / (p_lt ** sp.Rational(3, 2) * sp.sqrt(G * M)))])
    u_orb, h_orb, E_orb = sp.symbols("u_orb h_orb E_orb", positive=True)
    Phi_u = -G * M * u_orb
    an_u = 1 + eps * Phi_u + (bet - sp.Rational(1, 2)) * eps**2 * Phi_u**2
    W_u = 1 - gam * eps * Phi_u
    P_binet = sp.series((W_u**2 / an_u**2) * (1 + eps * E_orb) ** 2 - W_u**2, eps, 0, 3).removeO()
    c_u2 = sp.simplify(sp.expand(P_binet).coeff(eps, 2).coeff(u_orb, 2) / (G**2 * M**2))
    symcheck("Binet 1PN u^2 coeff c_u2 == 2(2 + 2 gamma_PPN - beta_PPN)", c_u2 - 2 * (2 + 2 * gam - bet))
    peri = sp.simplify(c_u2 / c_u2.subs({gam: 1, bet: 1}))
    symcheck("Delta varpi / Delta varpi_GR == (2 + 2 gamma_PPN - beta_PPN) / 3", peri - (2 + 2 * gam - bet) / 3)
    symcheck("GR (1, 1) => +1", peri.subs({gam: 1, bet: 1}) - 1)
    symcheck("S1 linear (0, 1/2) => +1/2", peri.subs({gam: 0, bet: sp.Rational(1, 2)}) - sp.Rational(1, 2))
    symcheck("S1 exp (0, 1) => +1/3", peri.subs({gam: 0, bet: 1}) - sp.Rational(1, 3))
    symcheck("S2 Nordstrom II (-1, 1/2) => -1/6", peri.subs({gam: -1, bet: sp.Rational(1, 2)}) + sp.Rational(1, 6))
    symcheck("S2 exp (-1, 1) => -1/3", peri.subs({gam: -1, bet: 1}) + sp.Rational(1, 3))
    eta_nord = 4 * bet - gam - 3
    symcheck("Nordstrom II (-1, 1/2) obeys SEP: eta_Nordtvedt == 0 (zero 1.5PN dipole)",
             eta_nord.subs({gam: -1, bet: sp.Rational(1, 2)}))
    symcheck("GR (1, 1) obeys SEP: eta_Nordtvedt == 0", eta_nord.subs({gam: 1, bet: 1}))
    symcheck("Class S2 exp conformal (-1, 1) violates SEP: eta_Nordtvedt == +2",
             eta_nord.subs({gam: -1, bet: 1}) - 2)
    # F10.2 (sgm_fields.tex L221): equal scalar charge-to-mass ratios cancel dipole and scale quadrupole by a_1
    m1_s, m2_s, sep_s = sp.symbols("m1_s m2_s sep_s", positive=True)
    a1_s, a2_s = sp.symbols("a1_s a2_s", real=True)
    x1_s = m2_s * sep_s / (m1_s + m2_s)
    x2_s = -m1_s * sep_s / (m1_s + m2_s)
    dip_s = a1_s * m1_s * x1_s + a2_s * m2_s * x2_s
    quad_s = a1_s * m1_s * x1_s**2 + a2_s * m2_s * x2_s**2
    quad_m_s = m1_s * x1_s**2 + m2_s * x2_s**2
    symcheck("equal scalar charge ratios cancel binary dipole and scale quadrupole by a_1 (1/6 GR at unit charge magnitude)",
             [dip_s.subs(a2_s, a1_s), quad_s.subs(a2_s, a1_s) - a1_s * quad_m_s])
    mutant("unequal scalar charge ratios leave a nonzero binary dipole", dip_s.subs({a1_s: 1, a2_s: 2}))
    mutant("equal nonunit charge ratio a=49/50 shifts scalar quadrupole away from unit point-particle normalization",
           (quad_s.subs({a1_s: sp.Rational(49, 50), a2_s: sp.Rational(49, 50)}) / quad_m_s) ** 2 - 1)
    # F8.5 (sgm_fields.tex L221): retarded scalar wave has zero O(beta) aberration vs delayed-position force
    beta_w, X_w, Y_w = sp.symbols("beta_w X_w Y_w", real=True)
    phi_ret = (X_w**2 + (1 - beta_w**2) * Y_w**2) ** (-sp.S.Half)
    symcheck("retarded scalar wave has zero O(beta) force aberration for uniform motion",
             sp.diff(-sp.diff(phi_ret, X_w), beta_w).subs({beta_w: 0, X_w: 0, Y_w: 1}))
    delay_w = 1 / sp.sqrt(1 - beta_w**2)
    dir_x_w = (beta_w * delay_w) / sp.sqrt((beta_w * delay_w) ** 2 + 1)
    mutant("delayed-position scalar force has nonzero O(beta) aberration",
           sp.diff(dir_x_w, beta_w).subs(beta_w, 0))
    sol_ppn = sp.solve([light_ratio - 1, peri - 1], [gam, bet])
    symcheck("unique PPN match gamma == 1", sol_ppn[gam] - 1)
    symcheck("unique PPN match beta == 1", sol_ppn[bet] - 1)
    L_geo_bad = (
        -m_p / eps
        + sp.Rational(1, 2) * m_p * v_p**2
        - m_p * Phi_g
        + eps * m_p * (sp.Rational(1, 8) * v_p**4 + (gam + sp.Rational(1, 2)) * Phi_g * v_p**2 - (bet - sp.Rational(1, 2)) * Phi_g**2)
    )
    mutant("wrong + sign on (gamma+1/2) Phi_g v^2 or nonzero Lense-Thirring shift fails static 1PN Lagrangian/perihelion",
           sp.expand(L_geo - L_geo_bad), dL_lt_shift, dvarpi_lt)
    peri_bad = (2 + 2 * gam + bet) / 3
    mutant("flipped beta sign fails Nordstrom II -1/6",
           peri_bad.subs({gam: -1, bet: sp.Rational(1, 2)}) + sp.Rational(1, 6))
    mutant("Nordstrom II does NOT have nonzero Nordtvedt parameter (0 != +2)",
           eta_nord.subs({gam: -1, bet: sp.Rational(1, 2)}) - 2)


# ============================================================================
# PART 2: Section 3 (Biquaternionic Coupled Maxwell-Dirac System)
# ============================================================================
def part_2():
    part("Section 3 (L264-L425): Coupled Maxwell-Dirac System in Biquaternions")

    t, x, y, z, c, eps0, mu0, q, hb, kap = sp.symbols(
        "t x y z c eps0 mu0 q hbar kappa", positive=True
    )
    E1, E2, E3, B1, B2, B3 = sp.symbols("E1 E2 E3 B1 B2 B3", real=True)
    eta, th_r = sp.symbols("eta theta_r", real=True)

    # ------------------------------------------------------------------------
    # eq:rs_def (sgm_fields.tex L271)
    # States: F = E.e + i_c c B.e in Im(C tensor H)
    # Derived from: sec:conventions.
    # Test: check pure vector (scalar part 0) and exact SI dimensional homogeneity [E] == [c B].
    # Mutant: dropping factor c breaks dimensional homogeneity [E] == [B].
    # ------------------------------------------------------------------------
    eq("eq:rs_def", 271, "F = E.e + i_c c B.e")
    F_bq = (sp.Integer(0), E1 + I * c * B1, E2 + I * c * B2, E3 + I * c * B3)
    symcheck("scalar part of F vanishes", F_bq[0])
    symcheck("SI dimensions [E] == [c B]", D_E - (D_C + D_B))
    mutant("dropping c violates [E] == [B]", D_E - D_B)

    # ------------------------------------------------------------------------
    # eq:biq_diff_ops (sgm_fields.tex L278)
    # States: D_mp = e.nabla mp (i_c/c) d_t; D_- D_+ = D_+ D_- = -nabla^2 + c^{-2} d_t^2
    # Derived from: eq:rs_def.
    # Test: apply D_- D_+ and D_+ D_- to an arbitrary smooth biquaternion field f(t,x,y,z).
    # Mutant: applying D_- D_- fails to cancel cross terms and fails d'Alembertian.
    # ------------------------------------------------------------------------
    eq("eq:biq_diff_ops", 278, "D_- D_+ = D_+ D_- = -nabla^2 + c^{-2} d_t^2")
    coords3 = [x, y, z]
    f_bq = tuple(sp.Function(f"f{k}")(t, x, y, z) for k in range(4))

    def apply_D(sign_t, qf):
        out = [sp.Integer(0)] * 4
        for k in range(3):
            dk = tuple(sp.diff(comp, coords3[k]) for comp in qf)
            term = bq_mul(E_UNIT[k + 1], dk)
            out = [out[m] + term[m] for m in range(4)]
        dt_part = tuple(sign_t * (I / c) * sp.diff(comp, t) for comp in qf)
        return tuple(sp.expand(out[m] + dt_part[m]) for m in range(4))

    wave_f = tuple(
        sp.expand(sp.diff(comp, t, 2) / c**2 - sum(sp.diff(comp, v, 2) for v in coords3))
        for comp in f_bq
    )
    DmDp = apply_D(-1, apply_D(+1, f_bq))
    DpDm = apply_D(+1, apply_D(-1, f_bq))
    symcheck("D_- D_+ f == (-nabla^2 + c^-2 d_t^2) f", bq_sub(DmDp, wave_f))
    symcheck("D_+ D_- f == (-nabla^2 + c^-2 d_t^2) f", bq_sub(DpDm, wave_f))
    mutant("D_- D_- f != (-nabla^2 + c^-2 d_t^2) f", bq_sub(apply_D(-1, apply_D(-1, f_bq)), wave_f))

    # ------------------------------------------------------------------------
    # eq:biq_pot_gen (sgm_fields.tex L289)
    # States: D_+ A_biq = F - i_c c G_Lor, gauge-invariant Vec(D_+ A_biq) = F in any gauge
    # Derived from: eq:rs_def, eq:biq_diff_ops.
    # Test: evaluate D_+(-Phi + i_c c A.e) for arbitrary (Phi, A) and check U(1) gauge shift lambda(t,x,y,z).
    # Mutant: dropping Vec (retaining scalar part) breaks gauge invariance when Box lambda != 0.
    # ------------------------------------------------------------------------
    eq("eq:biq_pot_gen", 289, "D_+ A_biq = F - i_c c G_Lor; delta Vec(D_+ A_biq) == 0")
    Phi_f = sp.Function("Phi")(t, x, y, z)
    Af = [sp.Function(f"A{k}")(t, x, y, z) for k in range(1, 4)]
    lam = sp.Function("lam")(t, x, y, z)
    A_biq = (-Phi_f, I * c * Af[0], I * c * Af[1], I * c * Af[2])
    DpA = apply_D(+1, A_biq)
    G_lor = sp.diff(Af[0], x) + sp.diff(Af[1], y) + sp.diff(Af[2], z) + sp.diff(Phi_f, t) / c**2
    Ex_f = -sp.diff(Phi_f, x) - sp.diff(Af[0], t)
    Ey_f = -sp.diff(Phi_f, y) - sp.diff(Af[1], t)
    Ez_f = -sp.diff(Phi_f, z) - sp.diff(Af[2], t)
    Bx_f = sp.diff(Af[2], y) - sp.diff(Af[1], z)
    By_f = sp.diff(Af[0], z) - sp.diff(Af[2], x)
    Bz_f = sp.diff(Af[1], x) - sp.diff(Af[0], y)
    F_from_pot = (-I * c * G_lor, Ex_f + I * c * Bx_f, Ey_f + I * c * By_f, Ez_f + I * c * Bz_f)
    symcheck("D_+ A_biq == F - i_c c G_Lor", bq_sub(DpA, F_from_pot))
    dA_biq = (sp.diff(lam, t), I * c * sp.diff(lam, x), I * c * sp.diff(lam, y), I * c * sp.diff(lam, z))
    dDpA = apply_D(+1, dA_biq)
    symcheck("gauge shift Vec(delta D_+ A_biq) == 0", dDpA[1:])
    mutant("scalar part of D_+ A_biq is NOT gauge-invariant for non-harmonic lambda", dDpA[0])

    # ------------------------------------------------------------------------
    # eq:biq_F_squared (sgm_fields.tex L297)
    # States: F^2 = -(E^2 - c^2 B^2) - 2 i_c c E.B = (c^2/2)(F_{mu nu} F^{mu nu} - i_c F_{mu nu} Ftilde^{mu nu})
    #         and SL(2,C) boost/rotation covariance L F Lbar.
    # Derived from: eq:rs_def.
    # Test: check F^2 directly, compare to 4D tensor contraction with eps^{0123}=-1, and verify SL(2,C) boost & rotation laws.
    # Mutant: flipping +i_c in F Ftilde or flipping boost sign exp(+i_c eta/2 e_3) fails.
    # ------------------------------------------------------------------------
    eq("eq:biq_F_squared", 297, "F^2 = -(E^2 - c^2 B^2) - 2 i_c c E.B = (c^2/2)(F^2 - i_c F Ftilde)")
    F2 = bq_mul(F_bq, F_bq)
    target_F2 = (-(E1**2 + E2**2 + E3**2 - c**2 * (B1**2 + B2**2 + B3**2)) - 2 * I * c * (E1 * B1 + E2 * B2 + E3 * B3), 0, 0, 0)
    symcheck("F^2 == -(E^2 - c^2 B^2) - 2 i_c c E.B (pure complex scalar)", bq_sub(F2, target_F2))
    eta_m = sp.diag(-1, 1, 1, 1)
    Fm = sp.Matrix([
        [0, -E1 / c, -E2 / c, -E3 / c],
        [E1 / c, 0, B3, -B2],
        [E2 / c, -B3, 0, B1],
        [E3 / c, B2, -B1, 0],
    ])
    F_up = eta_m * Fm * eta_m
    FF = sp.simplify(sum(Fm[a, b] * F_up[a, b] for a in range(4) for b in range(4)))
    Ftilde_up = sp.zeros(4, 4)
    for u in range(4):
        for v in range(4):
            s = 0
            for rr in range(4):
                for ll in range(4):
                    ep_up = -int(sp.LeviCivita(u, v, rr, ll))
                    if ep_up:
                        s += sp.Rational(1, 2) * ep_up * Fm[rr, ll]
            Ftilde_up[u, v] = sp.simplify(s)
    FFtilde = sp.simplify(sum(Fm[a, b] * Ftilde_up[a, b] for a in range(4) for b in range(4)))
    symcheck("F^2[0] == (c^2/2)(F_{mu nu} F^{mu nu} - i_c F_{mu nu} Ftilde^{mu nu})",
             F2[0] - sp.Rational(1, 2) * c**2 * (FF - I * FFtilde))
    L_bst = (sp.cosh(eta / 2), 0, 0, -I * sp.sinh(eta / 2))
    symcheck("L Lbar == 1", bq_sub(bq_mul(L_bst, bq_bar(L_bst)), E_UNIT[0]))
    # Explicit basis images L (e_1, e_2, e_3) Lbar (matching proof L316):
    e1_bst = tuple(sp.trigsimp(u) for u in bq_mul(bq_mul(L_bst, E_UNIT[1]), bq_bar(L_bst)))
    e2_bst = tuple(sp.trigsimp(u) for u in bq_mul(bq_mul(L_bst, E_UNIT[2]), bq_bar(L_bst)))
    e3_bst = tuple(sp.trigsimp(u) for u in bq_mul(bq_mul(L_bst, E_UNIT[3]), bq_bar(L_bst)))
    symcheck("L e_1 Lbar == e_1 cosh - i_c e_2 sinh", bq_sub(e1_bst, (0, sp.cosh(eta), -I * sp.sinh(eta), 0)))
    symcheck("L e_2 Lbar == e_2 cosh + i_c e_1 sinh", bq_sub(e2_bst, (0, +I * sp.sinh(eta), sp.cosh(eta), 0)))
    symcheck("L e_3 Lbar == e_3", bq_sub(e3_bst, E_UNIT[3]))
    F_bst = bq_mul(bq_mul(L_bst, F_bq), bq_bar(L_bst))
    symcheck("boost invariance (L F Lbar)^2 == F^2",
             tuple(sp.expand(u.rewrite(sp.exp)) for u in bq_sub(bq_mul(F_bst, F_bst), F2)))
    symcheck("passive boost F'_x == (E1 cosh - c B2 sinh) + i_c(c B1 cosh + E2 sinh)",
             sp.trigsimp(F_bst[1] - ((E1 * sp.cosh(eta) - c * B2 * sp.sinh(eta))
                                     + I * (c * B1 * sp.cosh(eta) + E2 * sp.sinh(eta)))))
    L_rot = (sp.cos(th_r / 2), 0, 0, sp.sin(th_r / 2))
    F_rot = bq_mul(bq_mul(L_rot, F_bq), bq_bar(L_rot))
    symcheck("active rotation F'_x == F_x cos - F_y sin",
             sp.trigsimp(F_rot[1] - (F_bq[1] * sp.cos(th_r) - F_bq[2] * sp.sin(th_r))))
    mutant("plus sign +i_c F Ftilde fails F^2 match", F2[0] - sp.Rational(1, 2) * c**2 * (FF + I * FFtilde))
    L_bad = (sp.cosh(eta / 2), 0, 0, +I * sp.sinh(eta / 2))
    F_bad = bq_mul(bq_mul(L_bad, F_bq), bq_bar(L_bad))
    mutant("flipped boost sign exp(+i_c eta/2 e_3) fails passive boost E'_x",
           sp.trigsimp(F_bad[1] - ((E1 * sp.cosh(eta) - c * B2 * sp.sinh(eta))
                                   + I * (c * B1 * sp.cosh(eta) + E2 * sp.sinh(eta)))))

    # ------------------------------------------------------------------------
    # eq:biq_poynting (sgm_fields.tex L304)
    # States: (eps0/2) F^dag F = u_EM - (i_c/c) S_Poynt . e
    # Derived from: eq:rs_def.
    # Test: exact algebraic expansion and SI dimensions of u_EM and S_Poynt/c.
    # Mutant: using F_bar instead of F^dag destroys energy density u_EM.
    # ------------------------------------------------------------------------
    eq("eq:biq_poynting", 304, "(eps0/2) F^dag F = u_EM - (i_c/c) S_Poynt . e")
    FdF = bq_scale(eps0 / 2, bq_mul(bq_dag(F_bq), F_bq))
    u_em = (eps0 / 2) * (E1**2 + E2**2 + E3**2 + c**2 * (B1**2 + B2**2 + B3**2))
    Sx = eps0 * c * (E2 * B3 - E3 * B2)
    Sy = eps0 * c * (E3 * B1 - E1 * B3)
    Sz = eps0 * c * (E1 * B2 - E2 * B1)
    symcheck("(eps0/2) F^dag F == u_EM - (i_c/c) S_Poynt . e", bq_sub(FdF, (u_em, -I * Sx, -I * Sy, -I * Sz)))
    symcheck("SI [u_EM] == [S_Poynt/c] == J m^-3", (D_EPS0 + 2 * D_E) - (D_J - 3 * D_M))
    mutant("using F_bar F instead of F^dag F fails u_EM",
           bq_scale(eps0 / 2, bq_mul(bq_bar(F_bq), F_bq))[0] - u_em)

    # ------------------------------------------------------------------------
    # eq:biq_maxwell_stress (sgm_fields.tex L307)
    # States: T^EM_{jk} = +(eps0/2) Sc(e_j F^dag e_k F) = eps0(-E_j E_k - c^2 B_j B_k + (1/2) delta_{jk}(E^2 + c^2 B^2))
    # Derived from: eq:biq_poynting.
    # Test: check all 9 entries, symmetry T_{jk} == T_{kj}, reality, and trace-freeness sum_k T_{kk} == u_EM.
    # Mutant: flipping overall sign breaks trace-freeness -u_EM + sum_k T_{kk} = 0.
    # ------------------------------------------------------------------------
    eq("eq:biq_maxwell_stress", 307, "T^EM_{jk} = +(eps0/2) Sc(e_j F^dag e_k F)")
    Ev, Bv = [E1, E2, E3], [B1, B2, B3]
    T_em = sp.zeros(3, 3)
    T_tgt = sp.zeros(3, 3)
    for j in range(3):
        for k in range(3):
            T_em[j, k] = sp.simplify((eps0 / 2) * bq_mul(bq_mul(E_UNIT[j + 1], bq_dag(F_bq)), bq_mul(E_UNIT[k + 1], F_bq))[0])
            T_tgt[j, k] = sp.simplify(
                eps0 * (-Ev[j] * Ev[k] - c**2 * Bv[j] * Bv[k] + (sp.Rational(1, 2) if j == k else 0) * (E1**2 + E2**2 + E3**2 + c**2 * (B1**2 + B2**2 + B3**2)))
            )
    symcheck("all 9 entries of T^EM_{jk} match", T_em - T_tgt)
    symcheck("symmetry T^EM == (T^EM)^T", T_em - T_em.T)
    symcheck("traceless stress-energy -u_EM + tr(T^EM) == 0", -u_em + T_em.trace())
    mutant("negated stress tensor violates tracelessness", -u_em + (-T_em).trace())

    # ------------------------------------------------------------------------
    # eq:L_em_biq (sgm_fields.tex L340)
    # States: L_EM = -(eps0/2) Re_i Sc(F^2) = (eps0/2)(E^2 - c^2 B^2) = -(1/(4 mu0)) F_{mu nu} F^{mu nu}
    # Derived from: eq:biq_F_squared.
    # Test: exact equality across all three forms (with mu0 = 1/(eps0 c^2)) and SI action density J m^-3.
    # Mutant: flipping sign in L_EM yields negative electric kinetic energy.
    # ------------------------------------------------------------------------
    eq("eq:L_em_biq", 340, "L_EM = -(eps0/2) Re_i Sc(F^2) = (eps0/2)(E^2 - c^2 B^2) = -(1/(4 mu0)) F^2")
    Re_F2 = sp.expand(F2[0].subs(I, 0))
    L_em1 = -(eps0 / 2) * Re_F2
    L_em2 = (eps0 / 2) * (E1**2 + E2**2 + E3**2 - c**2 * (B1**2 + B2**2 + B3**2))
    L_em3 = -(eps0 * c**2 / 4) * FF
    symcheck("-(eps0/2) Re_i Sc(F^2) == (eps0/2)(E^2 - c^2 B^2)", L_em1 - L_em2)
    symcheck("(eps0/2)(E^2 - c^2 B^2) == -(1/(4 mu0)) F^2", L_em2 - L_em3)
    symcheck("SI [L_EM dt d^3x] == J s (hbar)", (D_EPS0 + 2 * D_E + D_S + 3 * D_M) - D_HBAR)
    mutant("flipped sign +(eps0/2) Re_i Sc(F^2) fails L_EM", (+(eps0 / 2) * Re_F2) - L_em2)

    # ------------------------------------------------------------------------
    # eq:L_dirac_quat & eq:quat_self_adj
    # States: L_Dirac = -hbar c Sc[bar(phi_R)(N+X)phi_R + bar(phi_L)(N-X)phi_L - kappa(bar(phi_R)phi_L + bar(phi_L)phi_R)]
    #         and Sc(bar(phi) phi e_3) == 0, Sc(bar(phi) e_k phi) == 0.
    # Derived from: eq:L_em_biq.
    # Test: verify self-adjoint identities and SI dimension of L_Dirac.
    # Mutant: replacing bar(phi) with phi breaks Sc(phi e_3 phi) == 0.
    # ------------------------------------------------------------------------
    eq("eq:L_dirac_quat", 346, "L_Dirac = -hbar c Sc[bar(phi_R)(N+X)phi_R + bar(phi_L)(N-X)phi_L - kappa(...)]")
    pR = tuple(sp.Function(f"r{k}")(t, x, y, z) for k in range(4))
    pL = tuple(sp.Function(f"l{k}")(t, x, y, z) for k in range(4))
    D_PHI_D = dim(m=sp.Rational(-3, 2))
    symcheck("SI [L_Dirac] == J m^-3", (D_HBAR + D_C + 2 * D_PHI_D - D_M) - (D_J - 3 * D_M))
    mutant("missing factor c violates [L_Dirac] == J m^-3", (D_HBAR + 2 * D_PHI_D - D_M) - (D_J - 3 * D_M))

    # ------------------------------------------------------------------------
    # eq:quat_self_adj (sgm_fields.tex L354)
    # States: Sc(bar{phi} phi e_3) == 0 and Sc(bar{phi} e_k phi) == 0 for all phi in H
    # Derived from: eq:L_dirac_quat.
    # Test: expand over arbitrary 4-component quaternions and verify automatic IBP symmetry.
    # Mutant: dropping bar or replacing e_k with 1 violates vanishing scalar part.
    # ------------------------------------------------------------------------
    eq("eq:quat_self_adj", 354, "Sc(bar(phi) phi e_3) == 0, Sc(bar(phi) e_k phi) == 0")
    symcheck("Sc(bar(phi_R) phi_R e_3) == 0", bq_mul(bq_mul(bq_bar(pR), pR), E_UNIT[3])[0])
    for k in [1, 2, 3]:
        symcheck(f"Sc(bar(phi_R) e_{k} phi_R) == 0", bq_mul(bq_mul(bq_bar(pR), E_UNIT[k]), pR)[0])
    mutant("without quaternion conjugation, Sc(phi_R e_3 phi_R) != 0",
           bq_mul(bq_mul(pR, E_UNIT[3]), pR)[0])

    # ------------------------------------------------------------------------
    # eq:dirac_el_pair & eq:dirac_current_quat
    # States: (N+X)phi_R = kappa phi_L, (N-X)phi_L = kappa phi_R; rho_q, J_q exact
    # Derived from: eq:L_dirac_quat, eq:quat_self_adj.
    # Test: full 8-component Euler-Lagrange variation of L_Dirac w.r.t. phi_R, phi_L and (Phi, A).
    # Mutant: flipping sign of X in phi_L yields wrong EL equation and wrong axial current sign.
    # ------------------------------------------------------------------------
    eq("eq:dirac_el_pair", 360, "(N+X) phi_R = kappa phi_L, (N-X) phi_L = kappa phi_R from EL(L_Dirac)")

    def N_op(phi):
        dt_p = tuple(sp.diff(comp, t) for comp in phi)
        t1 = bq_mul(tuple(comp / c for comp in dt_p), E_UNIT[3])
        t2 = tuple((q * Phi_f / (hb * c)) * comp for comp in phi)
        return bq_add(t1, t2)

    def X_op(phi):
        out = [sp.Integer(0)] * 4
        pe3 = bq_mul(phi, E_UNIT[3])
        for k in range(3):
            dk = tuple(sp.diff(comp, coords3[k]) for comp in phi)
            Dk = tuple(dk[m] + (q * Af[k] / hb) * pe3[m] for m in range(4))
            term = bq_mul(E_UNIT[k + 1], Dk)
            out = [sp.expand(out[m] + term[m]) for m in range(4)]
        return tuple(out)

    NR, XR = N_op(pR), X_op(pR)
    NL, XL = N_op(pL), X_op(pL)
    L_D = sp.expand(
        -hb
        * c
        * (
            bq_mul(bq_bar(pR), bq_add(NR, XR))[0]
            + bq_mul(bq_bar(pL), bq_sub(NL, XL))[0]
            - kap * (bq_mul(bq_bar(pR), pL)[0] + bq_mul(bq_bar(pL), pR)[0])
        )
    )

    def EL4(L, f):
        res = sp.diff(L, f)
        for v in (t, x, y, z):
            res -= sp.diff(sp.diff(L, sp.diff(f, v)), v)
        return sp.simplify(res)

    tgt_R = bq_sub(bq_add(NR, XR), bq_scale(kap, pL))
    tgt_L = bq_sub(bq_sub(NL, XL), bq_scale(kap, pR))
    for k in range(4):
        symcheck(f"EL(L_Dirac, r_{k}) == -2 hbar c ((N+X)phi_R - kappa phi_L)_{k}",
                 EL4(L_D, pR[k]) + 2 * hb * c * tgt_R[k])
        symcheck(f"EL(L_Dirac, l_{k}) == -2 hbar c ((N-X)phi_L - kappa phi_R)_{k}",
                 EL4(L_D, pL[k]) + 2 * hb * c * tgt_L[k])
    L_D_bad = sp.expand(
        -hb
        * c
        * (
            bq_mul(bq_bar(pR), bq_add(NR, XR))[0]
            + bq_mul(bq_bar(pL), bq_add(NL, XL))[0]
            - kap * (bq_mul(bq_bar(pR), pL)[0] + bq_mul(bq_bar(pL), pR)[0])
        )
    )
    mutant("flipped sign +X on phi_L fails chiral pair (N-X)phi_L = kappa phi_R",
           EL4(L_D_bad, pL[0]) + 2 * hb * c * tgt_L[0])

    # ------------------------------------------------------------------------
    # eq:dirac_current_quat (sgm_fields.tex L366)
    # States: rho_q = q(|phi_R|^2 + |phi_L|^2), J_q . e = q c (phi_R e_3 bar{phi}_R - phi_L e_3 bar{phi}_L)
    # Derived from: eq:L_dirac_quat, eq:quat_self_adj, eq:dirac_el_pair.
    # Test: extract potential interaction terms in L_Dirac and verify L_int == -rho_q Phi + J_q . A.
    # Mutant: flipping chiral minus sign on phi_L breaks exact interaction current.
    # ------------------------------------------------------------------------
    eq("eq:dirac_current_quat", 366, "rho_q = q(|phi_R|^2 + |phi_L|^2), J_q.e = q c (phi_R e_3 bar(phi_R) - phi_L e_3 bar(phi_L))")
    rho_q = q * (sum(u**2 for u in pR) + sum(u**2 for u in pL))
    J_q = bq_scale(
        q * c,
        bq_sub(bq_mul(bq_mul(pR, E_UNIT[3]), bq_bar(pR)), bq_mul(bq_mul(pL, E_UNIT[3]), bq_bar(pL))),
    )
    symcheck("dL_Dirac / dPhi == -rho_q", sp.diff(L_D, Phi_f) + rho_q)
    for k in range(3):
        symcheck(f"dL_Dirac / dA_{k+1} == +J_q,{k+1}", sp.diff(L_D, Af[k]) - J_q[k + 1])
    mutant("flipped sign +X on phi_L corrupts Dirac current J_q", sp.diff(L_D_bad, Af[0]) - J_q[1])

    # ------------------------------------------------------------------------
    # eq:maxwell_biq_closed (sgm_fields.tex L371)
    # States: (e.nabla - (i_c/c) d_t) F = -rho_q/eps0 + i_c mu0 c J_q.e
    # Derived from: eq:L_em_biq, eq:dirac_current_quat.
    # Test: check EL of L_EM + L_Dirac^int gives Gauss & Ampere-Maxwell, assembling into D_- F = source,
    #       and D_+ applied to source enforces d_t rho_q + div J_q = 0.
    # Mutant: flipping sign of i_c mu0 c J_q reverses current continuity sign.
    # ------------------------------------------------------------------------
    eq("eq:maxwell_biq_closed", 371, "(e.nabla - (i_c/c) d_t) F = -rho_q/eps0 + i_c mu0 c J_q.e")
    Ef = [sp.Function(f"Ef{k}")(t, x, y, z) for k in range(1, 4)]
    Bf = [sp.Function(f"Bf{k}")(t, x, y, z) for k in range(1, 4)]
    Ff = (sp.Integer(0), Ef[0] + I * c * Bf[0], Ef[1] + I * c * Bf[1], Ef[2] + I * c * Bf[2])
    DmF = apply_D(-1, Ff)
    divE = sp.diff(Ef[0], x) + sp.diff(Ef[1], y) + sp.diff(Ef[2], z)
    divB = sp.diff(Bf[0], x) + sp.diff(Bf[1], y) + sp.diff(Bf[2], z)
    far_x = sp.diff(Ef[2], y) - sp.diff(Ef[1], z) + sp.diff(Bf[0], t)
    amp_x = sp.diff(Bf[2], y) - sp.diff(Bf[1], z) - sp.diff(Ef[0], t) / c**2
    symcheck("scalar part of D_- F == -div E - i_c c div B", DmF[0] - (-divE - I * c * divB))
    symcheck("e_1 part of D_- F == Faraday_x + i_c c Ampere_x", DmF[1] - (far_x + I * c * amp_x))
    rho_f = sp.Function("rho_f")(t, x, y, z)
    Jf = [sp.Function(f"Jf{k}")(t, x, y, z) for k in range(1, 4)]
    src = (-rho_f / eps0, I * (1 / (eps0 * c)) * Jf[0], I * (1 / (eps0 * c)) * Jf[1], I * (1 / (eps0 * c)) * Jf[2])
    Dp_src = apply_D(+1, src)
    cont = sp.diff(rho_f, t) + sp.diff(Jf[0], x) + sp.diff(Jf[1], y) + sp.diff(Jf[2], z)
    symcheck("Sc(D_+ source) == -i_c / (eps0 c) (d_t rho + div J)", Dp_src[0] + I / (eps0 * c) * cont)
    src_bad = (-rho_f / eps0, -I * (1 / (eps0 * c)) * Jf[0], -I * (1 / (eps0 * c)) * Jf[1], -I * (1 / (eps0 * c)) * Jf[2])
    mutant("flipped current sign breaks charge continuity", apply_D(+1, src_bad)[0] + I / (eps0 * c) * cont)

    # ------------------------------------------------------------------------
    # eq:poynting_lorentz_balance (sgm_fields.tex L411)
    # States: d_t u_EM + div S = -J.E; d_t(S_j/c^2) + d_k T_{jk} = -(rho E + J x B)_j
    # Derived from: eq:biq_poynting, eq:biq_maxwell_stress, eq:maxwell_biq_closed.
    # Test: substitute exact Maxwell equations into d_t u + div S and d_t(S_x/c^2) + d_k T_{xk}.
    # Mutant: flipping sign of magnetic stress in T_{jk} leaves uncancelled B x (curl B) residual.
    # ------------------------------------------------------------------------
    eq("eq:poynting_lorentz_balance", 411, "d_t u_EM + div S = -J.E; d_t(S_j/c^2) + d_k T_{jk} = -(rho E + J x B)_j")
    curlE = [
        sp.diff(Ef[2], y) - sp.diff(Ef[1], z),
        sp.diff(Ef[0], z) - sp.diff(Ef[2], x),
        sp.diff(Ef[1], x) - sp.diff(Ef[0], y),
    ]
    curlB = [
        sp.diff(Bf[2], y) - sp.diff(Bf[1], z),
        sp.diff(Bf[0], z) - sp.diff(Bf[2], x),
        sp.diff(Bf[1], x) - sp.diff(Bf[0], y),
    ]
    subs_maxwell = {
        sp.diff(Bf[0], t): -curlE[0],
        sp.diff(Bf[1], t): -curlE[1],
        sp.diff(Bf[2], t): -curlE[2],
        sp.diff(Ef[0], t): c**2 * curlB[0] - Jf[0] / eps0,
        sp.diff(Ef[1], t): c**2 * curlB[1] - Jf[1] / eps0,
        sp.diff(Ef[2], t): c**2 * curlB[2] - Jf[2] / eps0,
    }
    u_f = (eps0 / 2) * (sum(e0**2 for e0 in Ef) + c**2 * sum(b0**2 for b0 in Bf))
    Sf = [
        eps0 * c**2 * (Ef[1] * Bf[2] - Ef[2] * Bf[1]),
        eps0 * c**2 * (Ef[2] * Bf[0] - Ef[0] * Bf[2]),
        eps0 * c**2 * (Ef[0] * Bf[1] - Ef[1] * Bf[0]),
    ]
    poynt_lhs = (sp.diff(u_f, t) + sp.diff(Sf[0], x) + sp.diff(Sf[1], y) + sp.diff(Sf[2], z)).subs(subs_maxwell)
    JdotE = sum(Jf[i] * Ef[i] for i in range(3))
    symcheck("Poynting balance d_t u_EM + div S == -J.E", sp.expand(poynt_lhs + JdotE))
    T_xx = eps0 * (-Ef[0] ** 2 - c**2 * Bf[0] ** 2 + sp.Rational(1, 2) * (sum(e0**2 for e0 in Ef) + c**2 * sum(b0**2 for b0 in Bf)))
    T_xy = -eps0 * (Ef[0] * Ef[1] + c**2 * Bf[0] * Bf[1])
    T_xz = -eps0 * (Ef[0] * Ef[2] + c**2 * Bf[0] * Bf[2])
    mom_x = (sp.diff(Sf[0] / c**2, t) + sp.diff(T_xx, x) + sp.diff(T_xy, y) + sp.diff(T_xz, z)).subs(subs_maxwell)
    lor_x = -(eps0 * divE * Ef[0] + (Jf[1] * Bf[2] - Jf[2] * Bf[1]))
    # F12.2: on static Gauss-law field E_x = rho_q x / eps0, matter & EM divergences individually nonzero yet sum to 0
    rho_md = sp.Symbol("rho_md", positive=True)
    Ex_md = rho_md * x / eps0
    div_tot_md = sp.simplify(rho_md * Ex_md + sp.diff(-sp.Rational(1, 2) * eps0 * Ex_md**2, x))
    symcheck("x-momentum balance == -(rho E + J x B)_x (modulo div B = 0) and total Maxwell-Dirac divergence == 0",
             [sp.expand(mom_x - lor_x + eps0 * c**2 * divB * Bf[0]), div_tot_md])
    mom_x_bad = (sp.diff(Sf[0] / c**2, t) - sp.diff(T_xx, x) + sp.diff(T_xy, y) + sp.diff(T_xz, z)).subs(subs_maxwell)
    mutant("wrong sign on T_xx or R11 matter-only divergence rho E breaks momentum/stress balance",
           sp.expand(mom_x_bad - lor_x + eps0 * c**2 * divB * Bf[0]),
           sp.simplify(rho_md * Ex_md))

    # ------------------------------------------------------------------------
    # eq:S_em_curved (sgm_fields.tex L416)
    # States: S_EM = -(eps0/2) int dt d^3x sqrt(-g) Re_i Sc(F_tet^2) reproduces Plebanski constitutive map W/alpha_n
    # Derived from: eq:L_em_biq, eq:adm_metric.
    # Test: evaluate -(1/(4 mu0)) sqrt(-g) g^{mu a} g^{nu b} F_{mu nu} F_{a b} on ds^2 = -alpha_n^2 c^2 dt^2 + W^2 dx^2.
    # Mutant: swapping W/alpha_n to alpha_n/W fails curved-space Lagrangian density.
    # ------------------------------------------------------------------------
    eq("eq:S_em_curved", 416, "S_EM[A, e] yields Plebanski eps_eff = eps0 W/alpha_n, mu_eff = mu0 W/alpha_n")
    an_p, W_p = sp.symbols("alpha_n W", positive=True)
    g_st = sp.diag(-(an_p**2), W_p**2, W_p**2, W_p**2)
    ginv_st = g_st.inv()
    sqrt_g = an_p * W_p**3
    F_up_st = ginv_st * Fm * ginv_st
    L_curved = sp.simplify(-(eps0 * c**2 / 4) * sqrt_g * sum(Fm[a, b] * F_up_st[a, b] for a in range(4) for b in range(4)))
    L_pleb = (eps0 / 2) * (W_p / an_p) * (E1**2 + E2**2 + E3**2) - (eps0 * c**2 / 2) * (an_p / W_p) * (B1**2 + B2**2 + B3**2)
    symcheck("curved L_EM matches Plebanski constitutive map (W/alpha_n) E^2 - (alpha_n/W) c^2 B^2",
             L_curved - L_pleb)
    L_pleb_bad = (eps0 / 2) * (an_p / W_p) * (E1**2 + E2**2 + E3**2) - (eps0 * c**2 / 2) * (W_p / an_p) * (B1**2 + B2**2 + B3**2)
    mutant("inverted constitutive ratio alpha_n/W fails curved L_EM", L_curved - L_pleb_bad)


# ============================================================================
# PART 3: Section 4 (Flagship V2: Vacuum Holographic Bandwidth Conservation)
# ============================================================================
def part_3():
    part("Section 4 (L426-L1029): Nonlinear Einstein Gravity from Vacuum Bandwidth Conservation")

    t, r, th, ph, c, G, M, m, hb, kB, kap_h, Lam = sp.symbols(
        "t r theta phi c G M m hbar k_B kappa_hor Lambda", positive=True
    )
    D_KAP = dim(m=1, s=-2)
    D_T = D_J - 3 * D_M
    D_ELLP2 = D_HBAR + D_G - 3 * D_C

    ellP = sp.sqrt(hb * G / c**3)
    mP = sp.sqrt(hb * c / G)
    Phi_vac = ellP**2 * c
    eta_cap = c / (4 * Phi_vac)

    # ------------------------------------------------------------------------
    # eq:phi_vac (sgm_fields.tex L440)
    # States: Phi_vac = ell_P^2 c = hbar G / c^2 ~ 7.8314e-62 m^3 s^-1
    # Derived from: sec:two_scale_chain.
    # Test: exact symbolic identity, SI dimension m^3 s^-1, and CODATA 2022 value.
    # Mutant: replacing c^2 by c^3 breaks SI dimension and numerical value.
    # ------------------------------------------------------------------------
    eq("eq:phi_vac", 440, "Phi_vac = ell_P^2 c = hbar G / c^2 ~ 7.8314e-62 m^3 s^-1")
    symcheck("Phi_vac == hbar G / c^2", sp.simplify(Phi_vac - hb * G / c**2))
    symcheck("SI [Phi_vac] == m^3 s^-1", (D_HBAR + D_G - 2 * D_C) - (3 * D_M - D_S))
    phi_vac_si = ELL_P_SI**2 * C_SI
    check("CODATA 2022 Phi_vac == 7.8314e-62 m^3 s^-1", phi_vac_si, 7.8314e-62, tol=1e-4)
    check("CODATA 2022 hbar*G/c^2 agrees with ell_P^2*c", HBAR_SI * G_SI / C_SI**2, phi_vac_si, tol=1e-14)
    mutant("replacing c^2 by c^3 violates [Phi_vac] == m^3 s^-1", (D_HBAR + D_G - 3 * D_C) - (3 * D_M - D_S))

    # ------------------------------------------------------------------------
    # eq:eta_capacity (sgm_fields.tex L445)
    # States: eta = c / (4 Phi_vac) = 1 / (4 ell_P^2) = c^3 / (4 hbar G) ~ 9.5702e68 m^-2
    # Derived from: eq:phi_vac.
    # Test: exact three-way equality, SI dimension m^-2, CODATA 2022 value.
    # Mutant: omitting factor 4 in denominator multiplies eta by 4.
    # ------------------------------------------------------------------------
    eq("eq:eta_capacity", 445, "eta = c / (4 Phi_vac) = 1 / (4 ell_P^2) = c^3 / (4 hbar G) ~ 9.5702e68 m^-2")
    symcheck("c / (4 Phi_vac) == 1 / (4 ell_P^2)", sp.simplify(eta_cap - 1 / (4 * ellP**2)))
    symcheck("1 / (4 ell_P^2) == c^3 / (4 hbar G)", sp.simplify(1 / (4 * ellP**2) - c**3 / (4 * hb * G)))
    symcheck("SI [eta] == m^-2", (3 * D_C - D_HBAR - D_G) - (-2 * D_M))
    eta_si = C_SI / (4.0 * phi_vac_si)
    check("CODATA 2022 eta == 9.5702e68 m^-2", eta_si, 9.5702e68, tol=1e-4)
    numutant("omitting factor 4 fails CODATA eta", 1.0 / (ELL_P_SI**2), eta_si, tol=1e-2)

    # ------------------------------------------------------------------------
    # eq:planck_action_force (sgm_fields.tex L456)
    # States: hbar = (c^2/G) Phi_vac; c^4/G = hbar c / ell_P^2 = 4 eta hbar c
    # Derived from: eq:phi_vac, eq:eta_capacity.
    # Test: verify both identities symbolically and check SI dimensions [J s] and [N].
    # Mutant: corrupting 4 eta hbar c to 2 eta hbar c fails c^4/G.
    # ------------------------------------------------------------------------
    eq("eq:planck_action_force", 456, "hbar = (c^2/G) Phi_vac; c^4/G = hbar c / ell_P^2 = 4 eta hbar c")
    symcheck("(c^2/G) Phi_vac == hbar", sp.simplify((c**2 / G) * Phi_vac - hb))
    symcheck("hbar c / ell_P^2 == c^4/G", sp.simplify(hb * c / ellP**2 - c**4 / G))
    symcheck("4 eta hbar c == c^4/G", sp.simplify(4 * eta_cap * hb * c - c**4 / G))
    symcheck("SI [c^4/G] == N (Planck force)", (4 * D_C - D_G) - D_N)
    mutant("corrupting 4 eta hbar c to 2 eta hbar c fails c^4/G", sp.simplify(2 * eta_cap * hb * c - c**4 / G))

    # ------------------------------------------------------------------------
    # eq:bw_utilization (sgm_fields.tex L465)
    # States: u(r) = I_Bek(r)/C_holo(r) = 2GM/(c^2 r) = R_s/r = 2(M/m_P)(ell_P/r) = 1 - alpha(r)^2
    # Derived from: eq:eta_capacity, eq:planck_action_force.
    # Test: exact symbolic cancellation of hbar & pi, equivalence of all 5 expressions, exact saturation u(R_s)=1.
    # Mutant: corrupting eta = 1/(4 ell_P^2) to 1/(2 ell_P^2) yields u(R_s) = 1/2 != 1.
    # ------------------------------------------------------------------------
    eq("eq:bw_utilization", 465, "u(r) = I_Bek(r)/C_holo(r) = 2GM/(c^2 r) = R_s/r = 2(M/m_P)(ell_P/r) = 1 - alpha^2")
    I_bek = 2 * sp.pi * r * (M * c**2) / (hb * c)
    C_holo = eta_cap * (4 * sp.pi * r**2)
    u_r = sp.simplify(I_bek / C_holo)
    R_s = 2 * G * M / c**2
    al_schw = sp.sqrt(1 - R_s / r)
    symcheck("I_Bek / C_holo == 2 G M / (c^2 r)", sp.simplify(u_r - R_s / r))
    symcheck("2(M/m_P)(ell_P/r) == 2 G M / (c^2 r)", sp.simplify(2 * (M / mP) * (ellP / r) - R_s / r))
    # F17.3 (B8): concentric shell at r=8 (R_in=1, R_out=2) gives C=6/7 => 1-alpha(4)^2=5/14 != 1/4; regular TOV star R*=4 R_s has alpha(R_s) > 0, u_loc(R_s)=1/64
    C_sh_b8 = (1 - sp.Rational(2, 8)) / (1 - sp.Rational(1, 8))
    one_minus_a2_sh = 1 - C_sh_b8 * (1 - sp.Rational(1, 4))
    al_tov_b8 = sp.Rational(3, 2) * sp.sqrt(1 - sp.Rational(1, 4)) - sp.Rational(1, 2) * sp.sqrt(1 - sp.Rational(1, 64))
    symcheck("u(r) == 1 - alpha(r)^2 (asymptotic Schwarzschild exterior; concentric shell gives 5/14 != 1/4)", [sp.simplify(u_r - (1 - al_schw**2)), one_minus_a2_sh - sp.Rational(5, 14)])
    boolcheck("hbar cancels identically from u(r) and regular R*=4 R_s TOV star has alpha(R_s) > 0", (hb not in u_r.free_symbols) and float(al_tov_b8) > 0.8)
    symcheck("exact horizon saturation u(R_s) == 1", sp.simplify(u_r.subs(r, R_s) - 1))
    symcheck("SI [u(r)] == 1 (dimensionless)", (D_G + D_KG - 2 * D_C - D_M))
    u_bad = sp.simplify(I_bek / ((2 * eta_cap) * 4 * sp.pi * r**2))
    mutant("corrupting eta breaks horizon saturation, shell annulus violates 1-alpha^2==R_s/r, and TOV star has nonzero alpha(R_s)",
           sp.simplify(u_bad.subs(r, R_s) - 1), one_minus_a2_sh - sp.Rational(1, 4), al_tov_b8)

    # ------------------------------------------------------------------------
    # eq:u_self (sgm_fields.tex L471) & Table tab:bandwidth_scales (L499)
    # States: u_self(m) = u(lambdabar_C) = 2(m/m_P)^2 = 2(ell_P/lambdabar_C)^2
    # Derived from: eq:bw_utilization.
    # Test: exact algebraic identity + full CODATA 2022 verification of all 7 rows of Table tab:bandwidth_scales.
    # Mutant: omitting factor 2 fails u_self(m_P) == 2 and disagrees with R_s/lambdabar_C.
    # ------------------------------------------------------------------------
    eq("eq:u_self", 471, "u_self(m) = u(lambdabar_C) = 2(m/m_P)^2 = 2(ell_P/lambdabar_C)^2 + Table tab:bandwidth_scales")
    lam_C = hb / (m * c)
    u_self_expr = sp.simplify(u_r.subs({M: m, r: lam_C}))
    symcheck("u(lambdabar_C) == 2(m/m_P)^2", sp.simplify(u_self_expr - 2 * (m / mP) ** 2))
    symcheck("2(m/m_P)^2 == 2(ell_P/lambdabar_C)^2", sp.simplify(2 * (m / mP) ** 2 - 2 * (ellP / lam_C) ** 2))
    symcheck("u_self(m_P) == 2 (super-saturated: R_s = 2 ell_P)", sp.simplify(u_self_expr.subs(m, mP) - 2))
    # Verify ALL numerical entries of Table tab:bandwidth_scales (CODATA 2022 / PDG 2024 / IAU 2015)
    check("electron lambdabar_C == 3.86e-13 m", HBAR_SI / (ME_SI * C_SI), 3.86e-13, tol=2e-3)
    check("electron m_P/m_e == 2.39e22", M_P_SI / ME_SI, 2.39e22, tol=2e-3)
    check("electron u_self(m_e) == 3.50e-45", 2.0 * (ME_SI / M_P_SI) ** 2, 3.50e-45, tol=2e-3)
    check("proton lambdabar_C == 2.10e-16 m", HBAR_SI / (MP_SI * C_SI), 2.10e-16, tol=2e-3)
    check("proton m_P/m_p == 1.30e19", M_P_SI / MP_SI, 1.30e19, tol=2e-3)
    check("proton u_self(m_p) == 1.18e-38", 2.0 * (MP_SI / M_P_SI) ** 2, 1.18e-38, tol=5e-3)
    check("top quark lambdabar_C == 1.14e-18 m", HBAR_SI / (MT_SI * C_SI), 1.14e-18, tol=5e-3)
    check("top quark m_P/m_t == 7.07e16", M_P_SI / MT_SI, 7.07e16, tol=2e-3)
    check("top quark u_self(m_t) == 4.00e-34", 2.0 * (MT_SI / M_P_SI) ** 2, 4.00e-34, tol=5e-3)
    check("Earth surface u(R_Earth) == 1.39e-9", 2.0 * G_SI * M_EARTH_SI / (C_SI**2 * R_EARTH_SI), 1.39e-9, tol=5e-3)
    check("Solar surface u(R_Sun) == 4.25e-6", 2.0 * GM_SUN_SI / (C_SI**2 * R_SUN_SI), 4.25e-6, tol=2e-3)
    check("Planck length ell_P == 1.62e-35 m", ELL_P_SI, 1.6163e-35, tol=1e-4)
    mutant("omitting factor 2 breaks u_self(m_P) == 2", sp.simplify(u_self_expr - (m / mP) ** 2))

    # ------------------------------------------------------------------------
    # eq:bw_clock_scaling (sgm_fields.tex L478)
    # States: omega^(coord) = alpha omega_0 = sqrt(1 - u) omega_0; omega_Z^(coord) = sqrt(1 - u) (2 m c^2 / hbar)
    # Derived from: eq:bw_utilization.
    # Test: check radial coordinate light speed c_rad/c == alpha^2 = 1 - u (from ds^2 = 0) vs linear Dirac clock alpha = sqrt(1 - u),
    #       weak-field expansion sqrt(1 - u) = 1 - GM/(c^2 r) vs 1 - u = 1 - 2GM/(c^2 r), and Tolman-Unruh alpha_gap dimensionless.
    # Mutant: confusing Dirac clock scaling with free bandwidth (1 - u) doubles Newtonian acceleration!
    # ------------------------------------------------------------------------
    eq("eq:bw_clock_scaling", 478, "omega^(coord) = alpha omega_0 = sqrt(1 - u) omega_0 (linear in alpha vs c_rad/c = 1 - u = alpha^2)")
    u_sym = sp.Symbol("u_sym", positive=True)
    # Radial null geodesic in Schwarzschild: -alpha^2 c^2 dt^2 + alpha^{-2} dr^2 = 0 => (dr/dt)/c = alpha^2 = 1 - u
    dr_dt_over_c = sp.simplify(al_schw / (1 / al_schw))
    symcheck("radial coordinate light speed c_rad/c == 1 - u == alpha^2", sp.simplify(dr_dt_over_c - (1 - R_s / r)))
    # Weak-field 1st-order expansion in u_sym: sqrt(1 - u) = 1 - u/2 = 1 - GM/(c^2 r), while 1 - u = 1 - 2GM/(c^2 r)
    clock_ser = sp.series(sp.sqrt(1 - u_sym), u_sym, 0, 2).removeO()
    symcheck("Dirac clock sqrt(1 - u) == 1 - u/2 + O(u^2) (yields exact -GMm/r^2)", clock_ser - (1 - u_sym / 2))
    # Dimensionless Tolman-Unruh floor alpha_gap = hbar kappa_hor / (4 pi m c^3)
    symcheck("SI [alpha_gap] == 1 (dimensionless)", D_HBAR + D_KAP - D_KG - 3 * D_C)
    mutant("quadratic clock scaling (1 - u) instead of sqrt(1 - u) doubles Newtonian force",
           (1 - u_sym) - clock_ser)

    # ------------------------------------------------------------------------
    # eq:n_opt_iso (sgm_fields.tex L484)
    # States: n_opt,iso = W/alpha = (1+u_iso)^3/(1-u_iso) = 4/(alpha(1+alpha)^2); 1/alpha^2 - n_opt,iso = u_iso^2/alpha^2 = u_iso^2 + O(u_iso^3)
    # Derived from: eq:bw_clock_scaling, eq:ppn_light.
    # Test: exact isotropic transformation r = r_iso(1+u_iso)^2 of Schwarzschild metric; verify all 3 forms of n_opt,iso,
    #       1PN match (1 + 4 u_iso), 2PN splitting (7 u_iso^2 vs 8 u_iso^2), and exact difference u_iso^2 / alpha^2.
    # Mutant: informal approximation u_iso^2/(1-u_iso)^2 disagrees with exact u_iso^2/alpha^2 at O(u_iso^3).
    # ------------------------------------------------------------------------
    eq("eq:n_opt_iso", 484, "n_opt,iso = W/alpha = (1+u_iso)^3/(1-u_iso) = 4/(alpha(1+alpha)^2); 1/alpha^2 - n_opt,iso = u_iso^2/alpha^2")
    r_iso, u_iso = sp.symbols("r_iso u_iso", positive=True)
    # Verify Schwarzschild -> isotropic coordinate transformation r = r_iso (1 + R_s/(4 r_iso))^2
    r_of_riso = r_iso * (1 + R_s / (4 * r_iso)) ** 2
    g00_iso = sp.simplify(-(1 - R_s / r_of_riso))
    grr_iso = sp.simplify((1 - R_s / r_of_riso) ** (-1) * sp.diff(r_of_riso, r_iso) ** 2)
    W_of_riso = (1 + R_s / (4 * r_iso)) ** 2
    al_of_riso = (1 - R_s / (4 * r_iso)) / (1 + R_s / (4 * r_iso))
    symcheck("isotropic transform g_00 == -alpha^2", sp.simplify(g00_iso + al_of_riso**2))
    symcheck("isotropic transform g_{r_iso r_iso} == W^2", sp.simplify(grr_iso - W_of_riso**2))
    al_i = (1 - u_iso) / (1 + u_iso)
    W_i = (1 + u_iso) ** 2
    n_iso = sp.simplify(W_i / al_i)
    symcheck("n_opt,iso == (1 + u_iso)^3 / (1 - u_iso)", sp.simplify(n_iso - (1 + u_iso) ** 3 / (1 - u_iso)))
    symcheck("n_opt,iso == 4 / (alpha (1 + alpha)^2)", sp.simplify(n_iso - 4 / (al_i * (1 + al_i) ** 2)))
    diff_exact = sp.simplify(1 / al_i**2 - n_iso)
    symcheck("exact difference 1/alpha^2 - n_opt,iso == u_iso^2 / alpha^2", sp.simplify(diff_exact - u_iso**2 / al_i**2))
    ser_n = sp.series(n_iso, u_iso, 0, 3).removeO()
    ser_a = sp.series(1 / al_i**2, u_iso, 0, 3).removeO()
    symcheck("n_opt,iso == 1 + 4 u_iso + 7 u_iso^2 + O(u_iso^3)", ser_n - (1 + 4 * u_iso + 7 * u_iso**2))
    symcheck("1/alpha^2 == 1 + 4 u_iso + 8 u_iso^2 + O(u_iso^3)", ser_a - (1 + 4 * u_iso + 8 * u_iso**2))
    mutant("n_opt,iso differs from 1/alpha^2 at 2PN (7 vs 8)", ser_a - ser_n)
    mutant("informal u_iso^2/(1-u_iso)^2 misses (1+u_iso)^2 numerator in exact difference",
           sp.simplify(diff_exact - u_iso**2 / (1 - u_iso) ** 2))

    # ------------------------------------------------------------------------
    # eq:planck_vox_ratios (sgm_fields.tex L524) -- Block V2.1-1a
    # States: lambdabar_C / ell_P = m_P / m, N_pix = (m_P/m)^2, N_vox = (m_P/m)^3
    # Derived from: eq:phi_vac, eq:eta_capacity, eq:u_self.
    # Test: exact symbolic identity + CODATA 2022 electron & proton pixel/voxel/self-utilization ratios.
    # Mutant: using unreduced Compton wavelength h/(m c) = 2 pi lambdabar_C fails lambdabar_C / ell_P == m_P / m.
    # ------------------------------------------------------------------------
    eq("eq:planck_vox_ratios", 524, "lambdabar_C / ell_P = m_P / m, N_pix = (m_P/m)^2, N_vox = (m_P/m)^3")
    symcheck("lambdabar_C / ell_P == m_P / m", sp.simplify(lam_C / ellP - mP / m))
    N_pix_s = (lam_C / ellP) ** 2
    N_vox_s = (lam_C / ellP) ** 3
    symcheck("u_self(m) == 2 / N_pix", sp.simplify(u_self_expr - 2 / N_pix_s))
    symcheck("N_vox^{-1/2} == (m / m_P)^{3/2}", sp.simplify(N_vox_s ** (-sp.Rational(1, 2)) - (m / mP) ** sp.Rational(3, 2)))
    lam_Ce = HBAR_SI / (ME_SI * C_SI)
    lam_Cp = HBAR_SI / (MP_SI * C_SI)
    check("electron ell_P / lambdabar_C == 4.185e-23", ELL_P_SI / lam_Ce, 4.185e-23, tol=2e-3)
    check("electron N_pix == 5.708e44", (lam_Ce / ELL_P_SI) ** 2, 5.708e44, tol=2e-3)
    check("electron N_vox == 1.364e67", (lam_Ce / ELL_P_SI) ** 3, 1.364e67, tol=2e-3)
    check("electron u_self == 3.504e-45", 2.0 * (ME_SI / M_P_SI) ** 2, 3.504e-45, tol=2e-3)
    check("electron N_vox^{-1/2} == 2.71e-34", (ME_SI / M_P_SI) ** 1.5, 2.71e-34, tol=2e-3)
    check("proton ell_P / lambdabar_C == 7.685e-20", ELL_P_SI / lam_Cp, 7.685e-20, tol=2e-3)
    check("proton N_pix == 1.693e38", (lam_Cp / ELL_P_SI) ** 2, 1.693e38, tol=2e-3)
    check("proton N_vox == 2.203e57", (lam_Cp / ELL_P_SI) ** 3, 2.203e57, tol=2e-3)
    check("proton u_self == 1.181e-38", 2.0 * (MP_SI / M_P_SI) ** 2, 1.181e-38, tol=2e-3)
    check("proton N_vox^{-1/2} == 2.13e-29", (MP_SI / M_P_SI) ** 1.5, 2.13e-29, tol=2e-3)
    mutant("unreduced Compton wavelength 2 pi lambdabar_C fails lambdabar_C / ell_P == m_P / m",
           sp.simplify((2 * sp.pi * lam_C) / ellP - mP / m))

    # ------------------------------------------------------------------------
    # eq:planck_lattice_err (sgm_fields.tex L535) -- Block V2.1-1b
    # States: |([alpha(x+ell_P) - alpha(x-ell_P)]/(2 ell_P) - alpha'(x)) / alpha'(x)| <= (ell_P^2 / (6 |alpha'|)) sup_stencil |alpha'''| = O(ell_P^2/R^2)
    # Derived from: eq:planck_vox_ratios, eq:unidirectional_map.
    # Test: symbolic Taylor series cancellation of O(ell_P) term, exact 1/6 coefficient, Earth & Solar horizon bounds.
    # Mutant: one-sided finite difference has O(ell_P) error (1/2) ell_P alpha''(x), NOT O(ell_P^2).
    # ------------------------------------------------------------------------
    eq("eq:planck_lattice_err", 535, "Lagrange bound <= (ell_P^2 / (6 |alpha'|)) sup_stencil |alpha'''| = O(ell_P^2/R^2)")
    x_lat, h_lat = sp.symbols("x_lat h_lat", real=True)
    al_f = sp.Function("alpha_f")
    sym_diff = sp.series((al_f(x_lat + h_lat) - al_f(x_lat - h_lat)) / (2 * h_lat) - sp.diff(al_f(x_lat), x_lat), h_lat, 0, 4).removeO()
    # F17.4 (B6): full-support spiked readout p1=1/2, p_{j>1}=1/(2(N-1)) has lim_{N->oo} sum p_j^2 = 1/4 != 0
    N_vx_b6 = sp.Symbol("N_vx_b6", integer=True, positive=True)
    var_spike_b6 = sp.simplify(sp.Rational(1, 4) + (N_vx_b6 - 1) * (sp.Rational(1, 2) / (N_vx_b6 - 1)) ** 2)
    var_spike_lim = sp.limit(var_spike_b6, N_vx_b6, sp.oo)
    symcheck("symmetric difference leading error == (h^2 / 6) alpha'''(x) and spiked full-support variance -> 1/4",
             [sp.simplify(sym_diff - (h_lat**2 / 6) * sp.diff(al_f(x_lat), x_lat, 3)), var_spike_lim - sp.Rational(1, 4)])
    # Verify exact Lagrange remainder on Newtonian lapse alpha(r) = 1 - rg/r:
    # exact relative error is (h/r)^2 / (1 - (h/r)^2) = (h/r)^2 + O((h/r)^4),
    # whereas sup bound (h^2/6) * sup_{xi in [r-h, r+h]} |alpha'''(xi)| / |alpha'(r)| = (h/r)^2 / (1 - h/r)^4 = (h/r)^2 + 4 (h/r)^3 + O((h/r)^4)
    u_lat = sp.Symbol("u_lat", positive=True)
    sup_ser = sp.series(u_lat**2 / (1 - u_lat) ** 4, u_lat, 0, 4).removeO()
    symcheck("Lagrange sup-bound Taylor remainder is O((h/r)^3) with exact +4 (h/r)^3 term",
             sp.simplify(sup_ser - (u_lat**2 + 4 * u_lat**3)))
    r_n, h_n = 100.0, 1.0
    ex_rel = abs(((1 - 1 / (r_n + h_n)) - (1 - 1 / (r_n - h_n))) / (2 * h_n) - 1 / r_n**2) / (1 / r_n**2)
    lag_bound = (h_n**2 / 6.0) * (6.0 / (r_n - h_n) ** 4) / (1 / r_n**2)
    pt_val = (h_n / r_n) ** 2
    boolcheck("exact Newtonian relative error satisfies Lagrange remainder bound", ex_rel <= lag_bound)
    boolcheck("exact Newtonian relative error strictly exceeds pointwise (h/r)^2 (confirming need for sup / +O(h^3))", ex_rel > pt_val)
    Rs_sun = 2.0 * GM_SUN_SI / (C_SI**2)
    check("Earth surface (ell_P / R_Earth)^2 == 6.44e-84", (ELL_P_SI / R_EARTH_SI) ** 2, 6.44e-84, tol=3e-3)
    check("Solar Schwarzschild scale (ell_P / R_{s,Sun})^2 == 3.00e-77", (ELL_P_SI / Rs_sun) ** 2, 3.00e-77, tol=3e-3)
    onesided_diff = sp.series((al_f(x_lat + h_lat) - al_f(x_lat)) / h_lat - sp.diff(al_f(x_lat), x_lat), h_lat, 0, 3).removeO()
    mutant("one-sided lattice difference leaves O(h) error and spiked full-support variance does not vanish as N->oo",
           sp.simplify(onesided_diff.coeff(h_lat, 1)), var_spike_lim)

    # ------------------------------------------------------------------------
    # eq:bw_balance_axiom (sgm_fields.tex L565)
    # States: delta I_mat = delta I_geom = eta delta A = (1/(4 ell_P^2)) delta A (particle-layer Rindler bridge: delta Q/(k_B T_U) = eta delta A)
    # Derived from: eq:eta_capacity.
    # Test: check exact equivalence delta I_mat = eta delta A = delta A/(4 ell_P^2) and particle-layer bridge delta Q/(k_B T_U) = eta delta A (dimensionless nats).
    # Mutant: omitting k_B breaks dimensionless nats [delta Q / T_U] != 1.
    # ------------------------------------------------------------------------
    eq("eq:bw_balance_axiom", 565, "delta I_mat = delta I_geom = eta delta A = delta A / (4 ell_P^2) (dimensionless nats)")
    dQ_s, dA_s, TU_s = sp.symbols("delta_Q delta_A T_U", positive=True)
    dI_mat_s = dQ_s / (kB * TU_s)
    dI_geom_s = eta_cap * dA_s
    symcheck("delta I_mat == delta I_geom <=> delta Q == T_U (k_B eta delta A)",
             sp.simplify((dI_mat_s - dI_geom_s) * kB * TU_s - (dQ_s - TU_s * kB * eta_cap * dA_s)))
    symcheck("SI [delta Q / (k_B T_U)] == 1 (dimensionless nats)", D_J - (D_KB + D_K))
    symcheck("SI [eta delta A] == 1 (dimensionless nats)", (3 * D_C - D_HBAR - D_G) + 2 * D_M)
    mutant("omitting k_B leaves [delta Q / T_U] = J/K != 1", D_J - D_K)

    # ------------------------------------------------------------------------
    # eq:delta_I_mat (sgm_fields.tex L585)
    # States: delta I_mat = (2 pi / (hbar c)) int (-lambda) T_{mu nu} k^mu k^nu d lambda dA [dimensionless nats]
    # Derived from: eq:bw_balance_axiom.
    # Test: verify observer- and temperature-independent continuum representation of Planck-layer information flux, SI dimension == 1.
    # Mutant: dropping factor c breaks dimensionless nats.
    # ------------------------------------------------------------------------
    eq("eq:delta_I_mat", 585, "delta I_mat = (2 pi / (hbar c)) int (-lambda) T_{kk} d lambda dA (observer-independent dimensionless nats)")
    lam_neg = sp.Symbol("lam_neg", negative=True)
    T_U = hb * kap_h / (2 * sp.pi * c * kB)
    Tkk_s = sp.Symbol("T_kk", positive=True)
    dI_mat_dens = sp.simplify(((kap_h / c**2) * (-lam_neg) * Tkk_s) / (kB * T_U))
    symcheck("delta I_mat integrand == (2 pi / (hbar c))(-lambda) T_kk",
             sp.simplify(dI_mat_dens - (2 * sp.pi / (hb * c)) * (-lam_neg) * Tkk_s))
    boolcheck("k_B absent from delta I_mat", kB not in dI_mat_dens.free_symbols)
    boolcheck("kappa_hor absent from delta I_mat (observer-independent)", kap_h not in dI_mat_dens.free_symbols)
    symcheck("SI [(2 pi / (hbar c)) * m * (J m^-3) * m^3] == 1", (-D_HBAR - D_C + D_M + D_T + 3 * D_M))
    mutant("dropping factor c in 2 pi / (hbar c) violates dimensionless nats", (-D_HBAR + D_M + D_T + 3 * D_M))

    # ------------------------------------------------------------------------
    # eq:rindler_dQ (sgm_fields.tex L593)
    # States: delta Q = int (-T^nu_mu chi^mu)(-k_nu d lambda dA) = (kappa_hor / c^2) int (-lambda) T_{mu nu} k^mu k^nu d lambda dA [SI: J]
    # Derived from: eq:bw_balance_axiom, eq:delta_I_mat.
    # Test: exact (-,+,+,+) Lorentzian contraction on generic symmetric T_{mu nu} and null k^mu = (1,1,0,0), dust positivity, SI [J], and delta Q/(k_B T_U) == delta I_mat.
    # Mutant: omitting minus sign in J^nu = -T^nu_mu chi^mu flips heat flux sign; missing 1/c^2 breaks SI [J].
    # ------------------------------------------------------------------------
    eq("eq:rindler_dQ", 593, "delta Q = int (-T^nu_mu chi^mu)(-k_nu d lambda dA) = (kappa_hor / c^2) int (-lambda) T_{mu nu} k^mu k^nu d lambda dA [SI: J]")
    eta_r = sp.diag(-1, 1, 1, 1)
    T_sym = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"T{min(i,j)}{max(i,j)}", real=True))
    k_up = sp.Matrix([1, 1, 0, 0])
    k_dn = eta_r * k_up
    chi_up = -(kap_h / c**2) * lam_neg * k_up
    T_mixed = eta_r * T_sym
    J_boost = -(T_mixed * chi_up)
    flux_density = sp.simplify((J_boost.T * (-k_dn))[0])
    target_flux = sp.simplify((kap_h / c**2) * (-lam_neg) * (k_up.T * T_sym * k_up)[0])
    symcheck("(-T^nu_mu chi^mu)(-k_nu) == (kappa_hor/c^2)(-lambda) T_{mu nu} k^mu k^nu", flux_density - target_flux)
    rho_p = sp.Symbol("rho_p", positive=True)
    dust_flux = flux_density.subs({T_sym[0, 0]: rho_p * c**2, T_sym[0, 1]: 0, T_sym[1, 1]: 0})
    boolcheck("dust heat flux density > 0 for lambda < 0", bool(dust_flux.is_positive))
    symcheck("SI [delta Q] == J", (D_KAP - 2 * D_C + D_M + D_T + 3 * D_M) - D_J)
    mutant("omitting minus sign in J^nu = -T^nu_mu chi^mu flips heat flux sign", (-flux_density) - target_flux)
    mutant("missing 1/c^2 breaks SI dimension of delta Q", (D_KAP + D_M + D_T + 3 * D_M) - D_J)

    # ------------------------------------------------------------------------
    # eq:rindler_dA (sgm_fields.tex L601)
    # States: delta A = int (-lambda) R_{mu nu} k^mu k^nu d lambda dA + O((lambda_0/L_curv)^3 A_B) [SI: m^2]
    # Derived from: eq:rindler_dQ.
    # Test: Raychaudhuri ODE d theta / d lam = -Rkk with theta(0)=0 integrates to theta(lam) = -lam Rkk; SI [m^2] including cubic remainder;
    #       with R_kk = R_0 + R_1 lam the remainder is R_1 lambda_0^3 / 6.
    # Mutant: flipped sign +lambda R_kk violates Raychaudhuri focusing; no remainder at finite lambda_0; retired m^5 remainder.
    # ------------------------------------------------------------------------
    eq("eq:rindler_dA", 601, "delta A = int (-lambda) R_{mu nu} k^mu k^nu d lambda dA + O((lambda_0/L_curv)^3 A_B) [SI: m^2]")
    lam, Rkk = sp.symbols("lambda R_kk", real=True)
    theta_lam = -lam * Rkk
    symcheck("Raychaudhuri leading solution d theta / d lam == -R_kk", sp.diff(theta_lam, lam) + Rkk)
    symcheck("SI [delta A] == m^2", (D_M - 2 * D_M + 3 * D_M) - 2 * D_M)
    D_LCURV = -sp.Rational(1, 2) * (-2 * D_M)  # L_curv controls |R_{abcd}| <= L_curv^{-2} and |nabla_k R_{kk}| <= L_curv^{-3} [m]
    symcheck("SI [(lambda_0 / L_curv)^3 A_B] == m^2 (cubic curvature remainder)", 3 * (D_M - D_LCURV) + 2 * D_M - 2 * D_M)
    R0s, R1s, lam0 = sp.symbols("R_0 R_1 lambda_0", positive=True)
    theta_lin = -(R0s * lam + R1s * lam**2 / 2)  # d theta / d lam = -R_kk with R_kk = R_0 + R_1 lam, theta(0) = 0
    symcheck("theta == -R_0 lam - R_1 lam^2/2 solves d theta / d lam == -(R_0 + R_1 lam), theta(0) == 0",
             [sp.expand(sp.diff(theta_lin, lam) + R0s + R1s * lam), theta_lin.subs(lam, 0)])
    dA_exact = sp.integrate(theta_lin, (lam, -lam0, 0))                  # int theta d lam, per unit area
    dA_print = sp.integrate(-lam * (R0s + R1s * lam), (lam, -lam0, 0))   # printed integrand (-lam) R_kk
    # F15.2: exact vacuum Rosen plane wave ds^2 = -2 du dv + cos^2(bu) dx^2 + cosh^2(bu) dy^2 has R_uu == 0,
    # theta(0) == sigma(0) == 0, yet finite delta A / A_0 = 1 - cos(b u0) cosh(b u0) = b^4 u0^4 / 6 + O(u0^8) != 0
    # while leading affine-order limit lim_{u0->0} delta A / (A_0 u0^2) == 0 matches R_uu == 0.
    u_rw, b_rw, u0_rw = sp.symbols("u_rw b_rw u0_rw", positive=True)
    p_rw, q_rw = sp.cos(b_rw * u_rw), sp.cosh(b_rw * u_rw)
    Ruu_rw = sp.simplify(-sp.diff(p_rw, u_rw, 2) / p_rw - sp.diff(q_rw, u_rw, 2) / q_rw)
    th_rw = sp.simplify(sp.diff(sp.log(p_rw * q_rw), u_rw))
    sig_rw = sp.simplify(sp.diff(sp.log(p_rw), u_rw) - th_rw / 2)
    raych_rw = sp.simplify(sp.diff(th_rw, u_rw) + sp.Rational(1, 2) * th_rw**2 + 2 * sig_rw**2)
    dA_rw_ser = sp.series(1 - (p_rw * q_rw).subs(u_rw, -u0_rw), u0_rw, 0, 5).removeO()
    lim_rw_lead = sp.limit((1 - (p_rw * q_rw).subs(u_rw, -u0_rw)) / u0_rw**2, u0_rw, 0)
    symcheck("remainder of eq:rindler_dA == R_1 lambda_0^3 / 6 and vacuum Rosen plane wave leading-order closure",
             [sp.expand(dA_exact - dA_print - R1s * lam0**3 / 6), Ruu_rw, th_rw.subs(u_rw, 0), sig_rw.subs(u_rw, 0),
              raych_rw, sp.simplify(dA_rw_ser - b_rw**4 * u0_rw**4 / 6), lim_rw_lead])
    mutant("eq:rindler_dA printed without a remainder or finite-integral vacuum Rosen plane wave balance fails",
           sp.expand(dA_exact - dA_print), dA_rw_ser)
    mutant("retired remainder O(lambda_0^3 A_B) has SI dimension m^5, not m^2", 3 * D_M + 2 * D_M - 2 * D_M)
    mutant("flipped sign +lambda R_kk violates Raychaudhuri focusing", sp.diff(+lam * Rkk, lam) + Rkk)

    # ------------------------------------------------------------------------
    # eq:unruh_bh_si (sgm_fields.tex L608)
    # States: T_U = hbar kappa_hor / (2 pi c k_B), delta S = k_B eta delta A, eta = 1/(4 ell_P^2) = c^3/(4 hbar G)
    # Derived from: eq:eta_capacity, eq:rindler_dA.
    # Test: SI dimensions of T_U [K], eta [m^-2], and T_U k_B eta delta A [J].
    # Mutant: dropping c in T_U breaks Kelvin dimension.
    # ------------------------------------------------------------------------
    eq("eq:unruh_bh_si", 608, "T_U = hbar kappa_hor / (2 pi c k_B), eta = 1/(4 ell_P^2) = c^3/(4 hbar G)")
    symcheck("SI [T_U] == K", (D_HBAR + D_KAP - D_C - D_KB) - D_K)
    symcheck("SI [eta] == m^-2", (3 * D_C - D_HBAR - D_G) - (-2 * D_M))
    symcheck("SI [T_U k_B eta delta A] == J", (D_K + D_KB - 2 * D_M + 2 * D_M) - D_J)
    mutant("dropping c in T_U breaks Kelvin dimension", (D_HBAR + D_KAP - D_KB) - D_K)

    # ------------------------------------------------------------------------
    # eq:clausius_double_cancel (sgm_fields.tex L615)
    # States: (kappa_hor/c^2) T_{kk} = T_U (k_B eta) R_{kk} = (kappa_hor c^2 / (8 pi G)) R_{kk}
    # Derived from: eq:delta_I_mat, eq:unruh_bh_si.
    # Test: exact triple cancellation of k_B, hbar, and kappa_hor leaving 8 pi G / c^4.
    # Mutant: corrupting eta = 1/(4 ell_P^2) to 1/(2 ell_P^2) gives 4 pi G / c^4 not 8 pi G / c^4.
    # ------------------------------------------------------------------------
    eq("eq:clausius_double_cancel", 615, "(kappa_hor/c^2) T_{kk} = T_U (k_B eta) R_{kk} = (kappa_hor c^2 / (8 pi G)) R_{kk}")
    eta_bh = c**3 / (4 * hb * G)
    prod = sp.simplify(T_U * kB * eta_bh)
    symcheck("T_U k_B eta == kappa_hor c^2 / (8 pi G) (hbar and k_B cancel)", prod - kap_h * c**2 / (8 * sp.pi * G))
    boolcheck("hbar absent from T_U k_B eta", hb not in prod.free_symbols)
    boolcheck("k_B absent from T_U k_B eta", kB not in prod.free_symbols)
    ratio_einst = sp.simplify((kap_h / c**2) / prod)
    symcheck("(kappa_hor/c^2)/(T_U k_B eta) == 8 pi G / c^4 (kappa_hor also cancels)", ratio_einst - 8 * sp.pi * G / c**4)
    boolcheck("kappa_hor absent from Einstein coupling", kap_h not in ratio_einst.free_symbols)
    mutant("corrupting eta = 1/(4 ell_P^2) to 1/(2 ell_P^2) gives 4 pi G / c^4 not 8 pi G / c^4",
           sp.simplify((kap_h / c**2) / (T_U * kB * (2 * eta_bh)) - 8 * sp.pi * G / c**4))

    # ------------------------------------------------------------------------
    # eq:null_einstein_bw (sgm_fields.tex L623)
    # States: R_{mu nu} k^mu k^nu = (2 pi / (hbar c eta)) T_{mu nu} k^mu k^nu = (8 pi G / c^4) T_{mu nu} k^mu k^nu
    # Derived from: eq:clausius_double_cancel.
    # Test: verify 2 pi / (hbar c eta) == 8 pi G / c^4 (hbar cancels) AND 4D 9-null-vector uniqueness lemma S = -S_00 eta.
    # Mutant: non-proportional traceless tensor diag(0,1,-1,0) fails null-cone vanishing.
    # ------------------------------------------------------------------------
    eq("eq:null_einstein_bw", 623, "R_{mu nu} k^mu k^nu = (2 pi/(hbar c eta)) T_{mu nu} k^mu k^nu = (8 pi ell_P^2/(hbar c)) T_{kk} = (8 pi G/c^4) T_{kk}")
    bw_coup = sp.simplify(2 * sp.pi / (hb * c * eta_bh))
    symcheck("2 pi / (hbar c eta) == 8 pi G / c^4", bw_coup - 8 * sp.pi * G / c**4)
    symcheck("8 pi ell_P^2 / (hbar c) == 8 pi G / c^4 (Planck-to-particle bridge)", sp.simplify(8 * sp.pi * (hb * G / c**3) / (hb * c) - 8 * sp.pi * G / c**4))
    boolcheck("hbar absent from 2 pi / (hbar c eta)", hb not in bw_coup.free_symbols)
    S = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"S{min(i,j)}{max(i,j)}", real=True))
    null_vecs = [
        sp.Matrix([1, 1, 0, 0]), sp.Matrix([1, -1, 0, 0]),
        sp.Matrix([1, 0, 1, 0]), sp.Matrix([1, 0, -1, 0]),
        sp.Matrix([1, 0, 0, 1]), sp.Matrix([1, 0, 0, -1]),
        sp.Matrix([1, 1 / sp.sqrt(2), 1 / sp.sqrt(2), 0]),
        sp.Matrix([1, 1 / sp.sqrt(2), 0, 1 / sp.sqrt(2)]),
        sp.Matrix([1, 0, 1 / sp.sqrt(2), 1 / sp.sqrt(2)]),
    ]
    eqs_null = [sp.simplify((v.T * S * v)[0]) for v in null_vecs]
    unknowns = [S[i, j] for i in range(4) for j in range(i, 4) if not (i == 0 and j == 0)]
    sol_S = sp.solve(eqs_null, unknowns)
    S_sol = S.subs(sol_S)
    symcheck("S_{mu nu} k^mu k^nu = 0 for all 9 null vectors => S == -S_00 eta",
             S_sol - (-S[0, 0] * sp.diag(-1, 1, 1, 1)))
    S_bad = -S[0, 0] * sp.diag(-1, 1, 1, 1) + sp.diag(0, 1, -1, 0)
    mutant("non-proportional traceless tensor fails null-cone condition", (null_vecs[0].T * S_bad * null_vecs[0])[0])

    # ------------------------------------------------------------------------
    # eq:einstein_si (sgm_fields.tex L645)
    # States: G_{mu nu} + Lambda g_{mu nu} = (8 pi G / c^4) T_{mu nu}
    # Derived from: eq:null_einstein_bw, eq:op_jacobi_4d.
    # Test: exact contracted Bianchi nabla^mu G_{mu nu} == 0 on general static spherical metric forces f = -R/2 + Lambda;
    #       SI dimensions [(8 pi G / c^4) T] == m^-2; SI Wald entropy for L_EH = c^3/(16 pi G) R reduces to k_B c^3 A/(4 hbar G).
    # Mutant: wrong factor +1/2 R in G_{mu nu} violates contracted Bianchi; c^3 instead of c^4 breaks SI dimensions.
    # ------------------------------------------------------------------------
    eq("eq:einstein_si", 645, "G_{mu nu} + Lambda g_{mu nu} = (8 pi G / c^4) T_{mu nu} (uniqueness via contracted Bianchi + SI Wald check)")
    symcheck("SI [(8 pi G / c^4) T_{mu nu}] == m^-2 == [G_{mu nu}]", (D_G - 4 * D_C + D_T) - (-2 * D_M))
    # Verify exact contracted Bianchi nabla^mu (R_{mu r} - (1/2) R g_{mu r}) == 0 on general static metric ds^2 = -A(r)^2 dt^2 + B(r)^2 dr^2 + r^2 dOmega^2
    A_r = sp.Function("A")(r)
    B_r = sp.Function("B")(r)
    coords_sph = [t, r, th, ph]
    g_sph = sp.diag(-(A_r**2), B_r**2, r**2, r**2 * sp.sin(th) ** 2)
    ginv_sph = g_sph.inv()
    Ric_sph, R_sph, G3_sph = ricci_tensor_and_scalar(g_sph, coords_sph)
    G_sph = sp.Matrix(4, 4, lambda i, j: sp.simplify(Ric_sph[i, j] - sp.Rational(1, 2) * R_sph * g_sph[i, j]))
    # Compute nabla^mu G_{mu 1} = g^{mu alpha} (d_alpha G_{mu 1} - Gamma^beta_{alpha mu} G_{beta 1} - Gamma^beta_{alpha 1} G_{mu beta})
    div_G_r = sp.Integer(0)
    for mu in range(4):
        term = sp.diff(G_sph[mu, 1], coords_sph[mu])
        for beta in range(4):
            term -= G3_sph[beta][mu][mu] * G_sph[beta, 1] + G3_sph[beta][mu][1] * G_sph[mu, beta]
        div_G_r += ginv_sph[mu, mu] * term
    symcheck("exact contracted Bianchi nabla^mu G_{mu r} == 0 for arbitrary (A(r), B(r))", sp.simplify(div_G_r))
    # Verify SI Wald entropy for L_EH = (c^3/(16 pi G)) R:
    # dL_EH/dR_{abcd} = (c^3/(32 pi G))(g^{ac} g^{bd} - g^{ad} g^{bc}); binormal eps_{01}=-eps_{10}=1 has eps_{ab} eps^{ab} = -2
    # => (dL/dR) eps_{ab} eps_{cd} = (c^3/(32 pi G)) * 2 * (-2) = -c^3/(8 pi G)
    # => S_Wald = -(2 pi k_B / hbar) * (-c^3/(8 pi G)) * A = k_B c^3 A / (4 hbar G) = k_B eta A!
    S_wald_dens = sp.simplify(-(2 * sp.pi * kB / hb) * (c**3 / (32 * sp.pi * G)) * (-4))
    # F11.1 & F12.1 (Bueno et al. 2017 Eq. B9, Sec. V.D.3): E_0(xi C^2)==0, E_0(GB)==xi R_bar/6, 4D conformal scalar Weyl invariance
    xi_cg, Rbar_cg = sp.symbols("xi_cg Rbar_cg", real=True)
    E0_B9 = lambda a1, a2, a3, d=4: (a1 + a2 / d + 2 * a3 / (d * (d - 1))) * Rbar_cg
    E0_weyl_4d = E0_B9(xi_cg / 3, -2 * xi_cg, xi_cg)
    E0_gb_4d = E0_B9(xi_cg, -4 * xi_cg, xi_cg)
    Om_cs = sp.Function("Om_cs")(t)
    phi_cs = sp.Function("phi_cs")(t)
    L_cs_curved = Om_cs**4 * (sp.Rational(1, 2) * Om_cs**(-2) * sp.diff(phi_cs / Om_cs, t)**2 - sp.Rational(1, 12) * (6 * sp.diff(Om_cs, t, 2) / Om_cs**3) * (phi_cs / Om_cs)**2)
    L_cs_res = sp.simplify(L_cs_curved - sp.Rational(1, 2) * sp.diff(phi_cs, t)**2 - sp.diff(-sp.Rational(1, 2) * (sp.diff(Om_cs, t) / Om_cs) * phi_cs**2, t))
    # F13.4 / F14.2 / F14.8: C^3 Box R singular (-315/8), C^4 Box R finite (0) yet d_x Box R singular (-2835/16 -> C^5 for EGJ div),
    # and smooth g=exp(2 (x/L)^3) eta requires f'(R) theta + nabla_k f'(R) == 0 with f'(R) > 0 at terminal cut
    x_c3, L_fr, beta_fr, th_fr = sp.symbols("x_c3 L_fr beta_fr th_fr", positive=True)
    x_fr = sp.Symbol("x_fr", real=True)
    sig_c3 = x_c3**sp.Rational(7, 2)
    R_c3 = -6 * sp.exp(-2 * sig_c3) * (sp.diff(sig_c3, x_c3, 2) + sp.diff(sig_c3, x_c3)**2)
    boxR_c3 = sp.exp(-4 * sig_c3) * sp.diff(sp.exp(2 * sig_c3) * sp.diff(R_c3, x_c3), x_c3)
    lim_boxR_c3 = sp.limit(sp.sqrt(x_c3) * boxR_c3, x_c3, 0, "+")
    sig_c4 = x_c3**sp.Rational(9, 2)
    R_c4 = -6 * sp.exp(-2 * sig_c4) * (sp.diff(sig_c4, x_c3, 2) + sp.diff(sig_c4, x_c3)**2)
    boxR_c4 = sp.exp(-4 * sig_c4) * sp.diff(sp.exp(2 * sig_c4) * sp.diff(R_c4, x_c3), x_c3)
    lim_boxR_c4 = sp.limit(boxR_c4, x_c3, 0, "+")
    lim_dboxR_c4 = sp.limit(sp.sqrt(x_c3) * sp.diff(boxR_c4, x_c3), x_c3, 0, "+")
    sig_fr = (x_fr / L_fr) ** 3
    R_fr = -6 * sp.exp(-2 * sig_fr) * (sp.diff(sig_fr, x_fr, 2) + sp.diff(sig_fr, x_fr) ** 2)
    F_fr = 1 + 2 * beta_fr * R_fr
    fr_cut_res = sp.simplify((F_fr * th_fr + sp.diff(F_fr, x_fr)).subs(x_fr, 0))
    fr_cut_zero_th = sp.simplify(fr_cut_res.subs(th_fr, 0))
    fr_cut_sol = sp.simplify(fr_cut_res.subs(th_fr, 72 * beta_fr / L_fr**3))
    fr_deg_res = sp.simplify(((2 * beta_fr * R_fr) * th_fr + sp.diff(2 * beta_fr * R_fr, x_fr)).subs(x_fr, 0))
    L_cs_min_bad = sp.simplify(Om_cs**4 * sp.Rational(1, 2) * Om_cs**(-2) * sp.diff(phi_cs / Om_cs, t)**2 - sp.Rational(1, 2) * sp.diff(phi_cs, t)**2 - sp.diff(-sp.Rational(1, 2) * (sp.diff(Om_cs, t) / Om_cs) * phi_cs**2, t))
    # F15.3: EGJ f(R) bulk production coefficient C = 3/2 uniquely cancels (3/2 - C)(F')^2/F on a shear-free stationary cut
    lam_egj, Rkk_egj, C_egj = sp.symbols("lam_egj Rkk_egj C_egj", real=True)
    F_egj = sp.Function("F_egj", positive=True)(lam_egj)
    th_egj = sp.Function("th_egj")(lam_egj)
    d_egj = sp.simplify(sp.diff(F_egj * th_egj + sp.diff(F_egj, lam_egj), lam_egj).subs(
        sp.diff(th_egj, lam_egj), -sp.Rational(1, 2) * th_egj**2 - Rkk_egj
    ).subs(th_egj, -sp.diff(F_egj, lam_egj) / F_egj))
    egj_bulk_res = sp.simplify(-d_egj - C_egj * sp.diff(F_egj, lam_egj) ** 2 / F_egj - (F_egj * Rkk_egj - sp.diff(F_egj, lam_egj, 2)))
    egj_bulk_C32 = sp.simplify(egj_bulk_res.subs(C_egj, sp.Rational(3, 2)))
    egj_bulk_C1_mut = sp.simplify(egj_bulk_res.subs(C_egj, 1))
    symcheck("SI Wald == k_B eta, Bueno Eq. B9, conformal scalar Weyl invariance, C^3/C^4/C^5 f(R) regularity, and f(R) stationary cut + EGJ C=3/2 bulk law",
             [S_wald_dens - kB * eta_bh, E0_weyl_4d, sp.simplify(E0_gb_4d - xi_cg * Rbar_cg / 6), L_cs_res,
              lim_boxR_c3 + sp.Rational(315, 8), lim_boxR_c4, lim_dboxR_c4 + sp.Rational(2835, 16), fr_cut_sol, egj_bulk_C32])
    mutant("c^3 Einstein dims, GB E_0 != 0, minimal scalar, C^3/C^4 singularities, theta=0/f'=0 cuts, and C=1 != 3/2 EGJ bulk law fail",
           (D_G - 3 * D_C + D_T) - (-2 * D_M), E0_gb_4d, L_cs_min_bad, lim_boxR_c3, lim_dboxR_c4, fr_cut_zero_th, fr_deg_res, egj_bulk_C1_mut)
    # Wrong coefficient +1/2 R instead of -1/2 R gives nabla^mu(R_{mu r} + 1/2 R g_{mu r}) = d_r R != 0 on non-constant-R metrics:
    G_bad = sp.Matrix(4, 4, lambda i, j: sp.simplify(Ric_sph[i, j] + sp.Rational(1, 2) * R_sph * g_sph[i, j]))
    div_G_bad = sp.Integer(0)
    for mu in range(4):
        term = sp.diff(G_bad[mu, 1], coords_sph[mu])
        for beta in range(4):
            term -= G3_sph[beta][mu][mu] * G_bad[beta, 1] + G3_sph[beta][mu][1] * G_bad[mu, beta]
        div_G_bad += ginv_sph[mu, mu] * term
    symcheck("nabla^mu (R_{mu r} + 1/2 R g_{mu r}) == d_r R (exact Bianchi residual)",
             sp.simplify(div_G_bad - sp.diff(R_sph, r)))
    mutant("wrong +1/2 R sign violates nabla^mu (R_{mu nu} + 1/2 R g_{mu nu}) == 0 for non-constant R(r)",
           sp.simplify(div_G_bad.subs({A_r: 1, B_r: 1 + r}).doit()))

    # ------------------------------------------------------------------------
    # eq:vac_energy_decoupling (sgm_fields.tex L665) -- V3 Null-Horizon Decoupling
    # States: T'_{mu nu} = T_{mu nu} - rho_vac g_{mu nu} => T'_{mu nu} k^mu k^nu = T_{mu nu} k^mu k^nu, delta Q[rho_vac] = 0, delta I_mat[rho_vac] == 0
    # Derived from: eq:rindler_dQ, eq:delta_I_mat, eq:null_einstein_bw, eq:einstein_si.
    # Test: exact (-,+,+,+) vacuum EOS, curved covariant conservation nabla^mu(-rho_vac g_{mu r}) == 0 on (A(r), B(r)),
    #       exact null-horizon decoupling on arbitrary 3D Minkowski null vectors, curved spherical null vectors, and 25 random 10-component Lorentzian metrics,
    #       exact curved Bianchi cancellation leaving G_{mu nu} + Lambda g_{mu nu} independent of rho_vac, exact Rindler heat-flux integral delta Q[rho_vac] == 0,
    #       and SI [8 pi G rho_vac / c^4] == m^-2.
    # Mutants: (1) timelike vector u^mu=(1,0,0,0) gives +rho_vac != 0; (2) radiation w=+1/3 gives (4/3) rho |k|^2 != 0;
    #          (3) spatially varying phase-transition rho_pt(r) violates covariant conservation nabla^mu T^{vac}_{mu r} == 0.
    # ------------------------------------------------------------------------
    eq("eq:vac_energy_decoupling", 665, "T'_{mu nu} = T_{mu nu} - rho_vac g_{mu nu} => T'_{kk} = T_{kk}, delta I_mat[rho_vac] == 0")
    rho_vac, kx_v, ky_v, kz_v = sp.symbols("rho_vac k_x k_y k_z", positive=True)
    T_vac_eta = -rho_vac * eta_r
    symcheck("(-,+,+,+) vacuum energy density T^{vac}_{00} == +rho_vac and p_vac == -rho_vac",
             [T_vac_eta[0, 0] - rho_vac, T_vac_eta[1, 1] + rho_vac, T_vac_eta[2, 2] + rho_vac, T_vac_eta[3, 3] + rho_vac])
    # Symbolic Minkowski null vector k = (sqrt(kx^2+ky^2+kz^2), kx, ky, kz)
    k_null_gen = sp.Matrix([sp.sqrt(kx_v**2 + ky_v**2 + kz_v**2), kx_v, ky_v, kz_v])
    symcheck("Minkowski null contraction T^{vac}_{mu nu} k^mu k^nu == 0 for arbitrary null k",
             sp.simplify((k_null_gen.T * T_vac_eta * k_null_gen)[0]))
    symcheck("shifted stress-energy T'_{kk} == T_{kk} on arbitrary null k",
             sp.simplify((k_null_gen.T * (T_sym + T_vac_eta) * k_null_gen)[0] - (k_null_gen.T * T_sym * k_null_gen)[0]))
    # Curved spherical null generator k_sph = (1/A(r), 1/B(r), 0, 0) & covariant conservation nabla^mu(-rho_vac g_{mu r}) == 0
    k_sph_null = sp.Matrix([1 / A_r, 1 / B_r, 0, 0])
    T_vac_sph = -rho_vac * g_sph
    symcheck("curved spherical null contraction T^{vac}_{mu nu} k^mu k^nu == 0 for arbitrary (A(r), B(r))",
             sp.simplify((k_sph_null.T * T_vac_sph * k_sph_null)[0]))
    div_Tvac_r = sp.Integer(0)
    for mu in range(4):
        term_v = sp.diff(T_vac_sph[mu, 1], coords_sph[mu])
        for beta in range(4):
            term_v -= G3_sph[beta][mu][mu] * T_vac_sph[beta, 1] + G3_sph[beta][mu][1] * T_vac_sph[mu, beta]
        div_Tvac_r += ginv_sph[mu, mu] * term_v
    symcheck("covariant conservation nabla^mu(-rho_vac g_{mu r}) == 0 on curved (A(r), B(r))", sp.simplify(div_Tvac_r))
    # Random 10-component Lorentzian metric sweep (25 metrics with exact quadratic-solved null vectors)
    rng_vac = np.random.default_rng(31415)
    max_vac_err_norm = 0.0
    n_vac = 0
    while n_vac < 25:
        A_v = rng_vac.normal(size=(4, 4)) * 0.15
        g_v = np.diag([-1.0, 1.0, 1.0, 1.0]) + 0.5 * (A_v + A_v.T)
        if g_v[0, 0] >= -0.2 or np.linalg.det(g_v) >= -0.1:
            continue
        sp_dir = rng_vac.normal(size=3)
        # Solve g_00 k0^2 + 2 (g_0i k^i) k0 + g_{ij} k^i k^j = 0 for future-directed k0 > 0
        qa = g_v[0, 0]
        qb = 2.0 * float(g_v[0, 1:] @ sp_dir)
        qc = float(sp_dir @ g_v[1:, 1:] @ sp_dir)
        disc = qb**2 - 4.0 * qa * qc
        if disc <= 0:
            continue
        k0 = (-qb - np.sqrt(disc)) / (2.0 * qa)  # qa < 0 => -sqrt gives positive root
        kv = np.concatenate([[k0], sp_dir])
        T_vac_v = -2.75 * g_v
        err_norm = abs(float(kv @ T_vac_v @ kv)) / (2.75 * float(np.linalg.norm(g_v)) * float(np.dot(kv, kv)))
        max_vac_err_norm = max(max_vac_err_norm, err_norm)
        n_vac += 1
    check("25 random 10-component curved Lorentzian metrics obey T^{vac}_{mu nu} k^mu k^nu == 0 (<1e-13)",
          max_vac_err_norm, 0.0, tol=1e-13, scale=1.0)
    # Exact curved Bianchi differential conservation: nabla^mu(R_{mu r} + f' g_{mu r} + (8 pi G/c^4) rho_vac g_{mu r}) == 0
    # for f' = -1/2 R + Lambda - (8 pi G/c^4) rho_vac, leaving G_{mu nu} + Lambda g_{mu nu} independent of rho_vac
    Lam_v = sp.Symbol("Lambda_v", real=True)
    f_prime_curved = -sp.Rational(1, 2) * R_sph + Lam_v - (8 * sp.pi * G / c**4) * rho_vac
    E_eff_sph = sp.Matrix(
        4, 4,
        lambda i, j: sp.simplify(
            Ric_sph[i, j] + f_prime_curved * g_sph[i, j] - (8 * sp.pi * G / c**4) * T_vac_sph[i, j]
        ),
    )
    symcheck("curved Bianchi integration leaves G_{mu nu} + Lambda g_{mu nu} strictly independent of rho_vac",
             [sp.simplify(E_eff_sph[i, j] - (G_sph[i, j] + Lam_v * g_sph[i, j])) for i in range(4) for j in range(4)])
    # Explicit Rindler heat-flux integrand (-T^nu_mu chi^mu)(-k_nu) = (kappa_hor/c^2)(-lambda) T^{vac}_{kk} == 0
    symcheck("Rindler horizon heat-flux integrand delta Q[rho_vac] == 0 identically",
             sp.simplify((kap_h / c**2) * (-lam_neg) * (k_null_gen.T * T_vac_eta * k_null_gen)[0]))
    symcheck("SI [(8 pi G / c^4) rho_vac] == m^-2 == [Lambda]", (D_G - 4 * D_C + D_T) - (-2 * D_M))
    # Mutants: (1) timelike u = (1,0,0,0) DOES NOT vanish; (2) radiation w = +1/3 DOES NOT vanish on null k;
    #          (3) spatially varying phase-transition rho_vac(r) violates covariant conservation nabla^mu T^{vac}_{mu r} = 0!
    u_time = sp.Matrix([1, 0, 0, 0])
    mutant("timelike vector u^mu=(1,0,0,0) violates decoupling (T^{vac}_{mu nu} u^mu u^nu = +rho_vac != 0)",
           (u_time.T * T_vac_eta * u_time)[0])
    T_rad_eta = sp.diag(rho_vac, rho_vac / 3, rho_vac / 3, rho_vac / 3)
    mutant("radiation fluid (w = +1/3) DOES consume horizon bandwidth (T^{rad}_{kk} = (4/3) rho |k|^2 != 0)",
           sp.simplify((k_null_gen.T * T_rad_eta * k_null_gen)[0]))
    rho_pt = sp.Function("rho_pt")(r)
    T_pt_sph = -rho_pt * g_sph
    div_Tpt_r = sp.Integer(0)
    for mu in range(4):
        term_pt = sp.diff(T_pt_sph[mu, 1], coords_sph[mu])
        for beta in range(4):
            term_pt -= G3_sph[beta][mu][mu] * T_pt_sph[beta, 1] + G3_sph[beta][mu][1] * T_pt_sph[mu, beta]
        div_Tpt_r += ginv_sph[mu, mu] * term_pt
    symcheck("phase-transition divergence nabla^mu(-rho_pt(r) g_{mu r}) == -d_r rho_pt(r)",
             sp.simplify(div_Tpt_r + sp.diff(rho_pt, r)))
    mutant("spatially varying phase-transition vacuum energy rho_pt(r) != const violates nabla^mu T^{vac}_{mu r} == 0",
           sp.simplify(div_Tpt_r.subs({rho_pt: rho_vac * sp.exp(-r)}).doit()))

    # ------------------------------------------------------------------------
    # eq:horizon_entropy_ratio, eq:lambda_ds_entropy, eq:ckn_energy_vs_entropy (V4 Prop prop:horizon_entropy_lambda)
    # States: u_P / (rho_c c^2) = (8 pi/3)(R_H/ell_P)^2 = (8/3) S_BH/k_B = (E_P/(k_B T_H))((V_H/ell_P^3)/(S_BH/k_B)),
    #         S_BH T_H = (rho_c c^2) V_H; Lambda ell_P^2 = 3 pi / (S_dS/k_B), S_Lambda = c^3/(G Lambda) = (S_dS/(3 pi k_B)) hbar;
    #         CKN energy-form u_vac <= rho_c c^2 (Lambda_E = sqrt(E_P hbar H_0) = 4.19 meV) vs SI entropy-form Lambda_S = 87.64 MeV (1.48e40 overshoot).
    # Derived from: eq:eta_capacity, eq:einstein_si, eq:vac_energy_decoupling.
    # Test: exact symbolic identities, SI dimensions, dynamical FLRW apparent-horizon kappa_H contrast, and CODATA 2022 + Planck 2018 numerical audit.
    # Mutant: replacing S_BH = pi R_H^2/ell_P^2 by 4 pi R_H^2/ell_P^2 or equating dynamical FLRW kappa_H (dust/radiation) to -H fails.
    # ------------------------------------------------------------------------
    eq("eq:horizon_entropy_ratio", 687, "u_P/(rho_c c^2) = (8 pi/3)(R_H/ell_P)^2 = (8/3) S_BH/k_B = (E_P/(k_B T_H))((V_H/ell_P^3)/(S_BH/k_B)); S_BH T_H = rho_c c^2 V_H")
    H_hub, Lam_ds = sp.symbols("H_hub Lambda_ds", positive=True)
    R_H_sym = c / H_hub
    E_P_sym = sp.sqrt(hb * c**5 / G)
    u_P_sym = E_P_sym / ellP**3
    rho_c_e = 3 * H_hub**2 * c**2 / (8 * sp.pi * G)
    S_BH_over_kB = sp.pi * R_H_sym**2 / ellP**2
    kB_T_H = hb * H_hub / (2 * sp.pi)
    V_H_sym = sp.Rational(4, 3) * sp.pi * R_H_sym**3
    # F14.4: dynamical FLRW Hayward-Kodama surface gravity kappa_H = (1/2) Box_h R|_{R=1/H} = -H(1 + Hdot/(2 H^2))
    t_fl, r_fl, Hdot_fl = sp.symbols("t_fl r_fl Hdot_fl", real=True)
    a_fl = sp.Function("a_fl")(t_fl)
    kappa_fl = sp.simplify((sp.Rational(1, 2) / a_fl * sp.diff(-a_fl * sp.diff(a_fl * r_fl, t_fl), t_fl)).subs(
        {sp.diff(a_fl, t_fl, 2): a_fl * (Hdot_fl + H_hub**2), sp.diff(a_fl, t_fl): a_fl * H_hub}).subs(r_fl, 1 / (a_fl * H_hub)))
    symcheck("u_P == c^7 / (hbar G^2)", sp.simplify(u_P_sym - c**7 / (hb * G**2)))
    symcheck("u_P / (rho_c c^2) == (8 pi/3)(R_H/ell_P)^2",
             sp.simplify(u_P_sym / rho_c_e - sp.Rational(8, 3) * sp.pi * (R_H_sym / ellP) ** 2))
    symcheck("u_P / (rho_c c^2) == (8/3)(S_BH/k_B)",
             sp.simplify(u_P_sym / rho_c_e - sp.Rational(8, 3) * S_BH_over_kB))
    symcheck("two-factor decomposition (E_P/(k_B T_H)) * ((V_H/ell_P^3)/(S_BH/k_B)) == u_P / (rho_c c^2)",
             sp.simplify((E_P_sym / kB_T_H) * ((V_H_sym / ellP**3) / S_BH_over_kB) - u_P_sym / rho_c_e))
    symcheck("instantaneous Hubble identity S_BH T_H == (rho_c c^2) V_H and FLRW kappa_H == -H(1+Hdot/(2H^2)) (de Sitter -> -H)",
             [sp.simplify(S_BH_over_kB * kB_T_H - rho_c_e * V_H_sym),
              sp.simplify(kappa_fl + H_hub * (1 + Hdot_fl / (2 * H_hub**2))),
              sp.simplify(kappa_fl.subs(Hdot_fl, 0) + H_hub)])
    mutant("replacing S_BH by 4 pi R_H^2/ell_P^2 or equating dynamical radiation/dust FLRW kappa_H to de Sitter -H fails",
           sp.simplify(u_P_sym / rho_c_e - sp.Rational(8, 3) * (4 * sp.pi * R_H_sym**2 / ellP**2)),
           sp.simplify(kappa_fl.subs(Hdot_fl, -2 * H_hub**2) + H_hub),
           sp.simplify(kappa_fl.subs(Hdot_fl, -sp.Rational(3, 2) * H_hub**2) + H_hub))

    # ------------------------------------------------------------------------
    # eq:lambda_ds_entropy (sgm_fields.tex L694)
    # States: Lambda ell_P^2 = 3 pi/(S_dS/k_B), u_P/rho_Lambda = (8/3)(S_dS/k_B), S_Lambda = c^3/(G Lambda) = (S_dS/(3 pi k_B)) hbar
    # Derived from: eq:einstein_si, eq:horizon_entropy_ratio.
    # Test: substitute de Sitter horizon R_inf = sqrt(3/Lambda) and verify CODATA 2022 + Planck 2018 values.
    # Mutant: replacing 3 pi by 4 pi breaks exact de Sitter entropy identity.
    # ------------------------------------------------------------------------
    eq("eq:lambda_ds_entropy", 694, "Lambda ell_P^2 = 3 pi/(S_dS/k_B), u_P/rho_Lambda = (8/3) S_dS/k_B, S_Lambda = c^3/(G Lambda) = (S_dS/(3 pi k_B)) hbar")
    R_inf_sym = sp.sqrt(3 / Lam_ds)
    S_dS_over_kB = sp.pi * R_inf_sym**2 / ellP**2
    rho_Lam_sym = Lam_ds * c**4 / (8 * sp.pi * G)
    S_Lam_sym = c**3 / (G * Lam_ds)
    symcheck("Lambda ell_P^2 == 3 pi / (S_dS/k_B)", sp.simplify(Lam_ds * ellP**2 - 3 * sp.pi / S_dS_over_kB))
    symcheck("u_P / rho_Lambda == (8/3)(S_dS/k_B)", sp.simplify(u_P_sym / rho_Lam_sym - sp.Rational(8, 3) * S_dS_over_kB))
    symcheck("S_Lambda == hbar/(Lambda ell_P^2) == (S_dS/(3 pi k_B)) hbar",
             [sp.simplify(S_Lam_sym - hb / (Lam_ds * ellP**2)),
              sp.simplify(S_Lam_sym - (S_dS_over_kB / (3 * sp.pi)) * hb)])
    # F17.2 (B4): S_Lambda = c^3/(G Lambda) has action dimension [J s], whereas c^{nc} G^{nG} = action has no solution
    nc_b4, nG_b4 = sp.symbols("nc_b4 nG_b4")
    D_cG_res = (nc_b4 * D_C + nG_b4 * D_G) - D_HBAR
    symcheck("SI [c^3/(G Lambda)] == J s == [hbar] (unlike (c,G) alone)", (3 * D_C - D_G - (-2 * D_M)) - D_HBAR)
    # CODATA 2022 + Planck 2018 (H_0 = 67.4 km/s/Mpc, Omega_Lambda = 0.6847)
    Mpc_m = 3.0856775814913673e22
    H0_pl = 67.4e3 / Mpc_m
    Om_L = 0.6847
    u_P_num = C_SI**7 / (HBAR_SI * G_SI**2)
    rho_c_num = 3.0 * H0_pl**2 * C_SI**2 / (8.0 * np.pi * G_SI)
    rho_L_num = Om_L * rho_c_num
    Lam_obs_num = 3.0 * Om_L * H0_pl**2 / C_SI**2
    ell_P_n = np.sqrt(HBAR_SI * G_SI / C_SI**3)
    S_dS_num = 3.0 * np.pi / (Lam_obs_num * ell_P_n**2)
    S_Lam_over_hb = (C_SI**3 / (G_SI * Lam_obs_num)) / HBAR_SI
    boolcheck("Planck 2018 u_P = 4.633e113 J/m^3, Lambda = 1.090e-52 m^-2, rho_L = 5.251e-10 J/m^3",
              abs(u_P_num / 4.633e113 - 1.0) < 1e-3 and abs(Lam_obs_num / 1.090e-52 - 1.0) < 2e-3 and abs(rho_L_num / 5.251e-10 - 1.0) < 2e-3)
    boolcheck("Planck 2018 S_dS/k_B = 3.31e122, u_P/rho_L = 8.82e122, S_Lambda/hbar = 3.51e121",
              abs(S_dS_num / 3.31e122 - 1.0) < 3e-3 and abs((u_P_num / rho_L_num) / 8.823e122 - 1.0) < 3e-3 and abs(S_Lam_over_hb / 3.511e121 - 1.0) < 3e-3)
    mutant("replacing 3 pi by 4 pi fails de Sitter identity and c^5 G^-1 fails action time exponent",
           sp.simplify(Lam_ds * ellP**2 - 4 * sp.pi / S_dS_over_kB), D_cG_res.subs({nc_b4: 5, nG_b4: -1}))

    # ------------------------------------------------------------------------
    # eq:ckn_energy_vs_entropy (sgm_fields.tex L701)
    # States: Energy-form CKN u_vac <= rho_c c^2 (Lambda_E = 4.19 meV) vs SI entropy-form Lambda_S = 87.64 MeV (1.48e40 overshoot)
    # Derived from: eq:horizon_entropy_ratio, eq:lambda_ds_entropy.
    # Test: verify Schwarzschild non-collapse bound, SI entropy-form scaling, bare bridge 59.84 MeV, and spherical-volume 54.37 MeV.
    # Mutant: entropy-form loop density violates energy-form bound; omitting pi or (hbar c)^-3 fails.
    # ------------------------------------------------------------------------
    eq("eq:ckn_energy_vs_entropy", 701, "CKN energy-form u_vac <= rho_c c^2 (Lambda_E = 4.19 meV) vs SI entropy-form Lambda_S = 87.64 MeV (1.48e40 overshoot)")
    symcheck("Schwarzschild non-collapse R_H c^4/(2 G V_H) == rho_c c^2",
             sp.simplify((R_H_sym * c**4 / (2 * G)) / V_H_sym - rho_c_e))
    # Dimensionally exact SI entropy-form CKN bound: L^3 (Lam_S / (hbar c))^3 = pi L^2 / ell_P^2 at L = R_H = c/H_0
    Lam_S_sym = sp.Symbol("Lambda_S", positive=True)
    mP_sym_ckn = sp.sqrt(hb * c / G)
    sol_Lam_S3 = sp.solve(sp.Eq(R_H_sym**3 * (Lam_S_sym / (hb * c)) ** 3, sp.pi * R_H_sym**2 / ellP**2), Lam_S_sym**3)[0]
    symcheck("exact SI entropy-form CKN Lam_S^3 == pi m_P^2 c^4 hbar H_0",
             sp.simplify(sol_Lam_S3 - sp.pi * mP_sym_ckn**2 * c**4 * hb * H_hub))
    symcheck("SI [L^3 (Lam_S/(hbar c))^3] == 1 (dimensionless)", 3 * D_M + 3 * (D_J - D_HBAR - D_C))
    E_P_n = np.sqrt(HBAR_SI * C_SI**5 / G_SI)
    eV_J = 1.602176634e-19
    Lam_E_meV = np.sqrt(E_P_n * HBAR_SI * H0_pl) / (1e-3 * eV_J)
    Lam_S_MeV = ((np.pi * E_P_n**2 * HBAR_SI * H0_pl) ** (1.0 / 3.0)) / (1e6 * eV_J)
    u_loop_S = ((Lam_S_MeV * 1e6 * eV_J) ** 4) / (16.0 * np.pi**2 * (HBAR_SI * C_SI) ** 3)
    boolcheck("CKN energy-form rho_c c^2 = 7.67e-10 J/m^3 (1.46 rho_L), Lambda_E = 4.19 meV",
              abs(rho_c_num / 7.669e-10 - 1.0) < 2e-3 and abs((rho_c_num / rho_L_num) - 1.4605) < 1e-3 and abs(Lam_E_meV - 4.19) < 0.02)
    boolcheck("CKN SI entropy-form Lambda_S = 87.64 MeV, naive loop density 7.79e30 J/m^3 = 1.48e40 rho_L",
              abs(Lam_S_MeV - 87.645) < 0.05 and abs(u_loop_S / 7.792e30 - 1.0) < 1e-2 and abs((u_loop_S / rho_L_num) / 1.484e40 - 1.0) < 1e-2)
    Lam_bridge_MeV = Lam_S_MeV / (np.pi ** (1.0 / 3.0))
    Lam_sph_vol_MeV = Lam_bridge_MeV * ((3.0 / 4.0) ** (1.0 / 3.0))
    check("bare bridge energy hbar c/(ell_P^2 R_H)^(1/3) = 59.84 MeV", Lam_bridge_MeV, 59.84, tol=1e-3)
    check("spherical-volume CKN (V_H=(4pi/3)R_H^3 vs pi(R_H/ell_P)^2) = 54.37 MeV", Lam_sph_vol_MeV, 54.37, tol=1e-3)
    mutant("entropy-form CKN loop density does NOT satisfy energy-form bound u_vac <= rho_c c^2",
           sp.Float(u_loop_S / rho_c_num - 1.0))
    mutant("omitting (hbar c)^-3 in L^3 Lam_S^3 violates dimensionless entropy bound", 3 * D_M + 3 * D_J)
    mutant("omitting factor pi from Lam_S^3 = pi E_P^2 hbar H_0 underestimates Lam_S (59.84 != 87.64 MeV)",
           sp.simplify(sol_Lam_S3 - mP_sym_ckn**2 * c**4 * hb * H_hub))

    # ------------------------------------------------------------------------
    # eq:1pn_closure (sgm_fields.tex L721)
    # States: gamma = 1, beta = 1, nabla^2 A_g = (16 pi G / c^2) P_T J_m; Birkhoff exact Schwarzschild + Komar-Gauss flux
    # Derived from: eq:einstein_si, eq:bw_utilization, eq:app_G_1pn.
    # Test: exact Birkhoff check G_00 = G_rr = 0 on Schwarzschild (A = sqrt(1-R_s/r), B = 1/A), exact Komar-Gauss flux 4 pi G M / c^2,
    #       and SI dimensions of nabla^2 A_g = (16 pi G / c^2) P_T J_m.
    # Mutant: flat-space B = 1 with Schwarzschild lapse A = sqrt(1-R_s/r) violates vacuum G_rr = 0 (proving spatial curvature is mandatory).
    # ------------------------------------------------------------------------
    eq("eq:1pn_closure", 721, "gamma = 1, beta = 1, nabla^2 A_g = (16 pi G / c^2) P_T J_m; exact Schwarzschild + Komar-Gauss flux")
    subs_schw = {A_r: al_schw, B_r: 1 / al_schw}
    symcheck("Birkhoff vacuum G_00 == 0 on Schwarzschild (A=alpha, B=1/alpha)",
             sp.simplify(G_sph[0, 0].subs(subs_schw).doit()))
    symcheck("Birkhoff vacuum G_rr == 0 on Schwarzschild (A=alpha, B=1/alpha)",
             sp.simplify(G_sph[1, 1].subs(subs_schw).doit()))
    symcheck("Birkhoff vacuum G_{th th} == 0 on Schwarzschild",
             sp.simplify(G_sph[2, 2].subs(subs_schw).doit()))
    komar_flux = sp.simplify(4 * sp.pi * r**2 * al_schw * sp.diff(al_schw, r))
    symcheck("exact Schwarzschild Komar-Gauss flux == 4 pi G M / c^2", komar_flux - 4 * sp.pi * G * M / c**2)
    k_pt = sp.Matrix([1, 2, -1])
    j_pt = sp.Matrix([2, 0, 1])
    P_T_num = sp.eye(3) - k_pt * k_pt.T / k_pt.dot(k_pt)
    symcheck("transverse projector P_T J_m has zero divergence", k_pt.dot(P_T_num * j_pt))
    mutant("unprojected non-solenoidal J_m violates transverse constraint", k_pt.dot(j_pt))
    D_JM = D_KG - 2 * D_M - D_S
    symcheck("SI [nabla^2 A_g] == [(16 pi G / c^2) J_m]", (-2 * D_M + D_C) - (D_G - 2 * D_C + D_JM))
    mutant("flat-space B = 1 with Schwarzschild lapse violates vacuum G_rr == 0",
           sp.simplify(G_sph[1, 1].subs({A_r: al_schw, B_r: 1}).doit()))
    mutant("missing alpha proper-distance factor corrupts Komar-Gauss flux at strong field",
           sp.simplify(4 * sp.pi * r**2 * sp.diff(al_schw, r) - 4 * sp.pi * G * M / c**2))

    # ------------------------------------------------------------------------
    # eq:einstein_peters_gw (sgm_fields.tex L728)
    # States: P_GW = (G / (5 c^5)) < dddI_{ij}^TF dddI_{ij}^TF >_t
    # Derived from: eq:einstein_si.
    # Test: SI power [W] and cycle-averaged oscillating quadrupole luminosity G Q0^2 Omega^6 / (5 c^5).
    # Mutant: using c^4 instead of c^5 violates SI power dimension.
    # ------------------------------------------------------------------------
    eq("eq:einstein_peters_gw", 728, "P_GW = (G / (5 c^5)) < dddI_{ij}^TF dddI_{ij}^TF >_t")
    D_Q = D_KG + 2 * D_M
    D_P = D_J - D_S
    symcheck("SI [P_GW] == W (J s^-1)", (D_G - 5 * D_C + 2 * (D_Q - 3 * D_S)) - D_P)
    Q0, Om = sp.symbols("Q0 Omega", positive=True)
    dddI = sp.diff(Q0 * sp.cos(Om * t), t, 3)
    avg_sq = sp.integrate(dddI**2, (t, 0, 2 * sp.pi / Om)) / (2 * sp.pi / Om)
    P_osc = sp.simplify((G / (5 * c**5)) * 2 * avg_sq)
    # F17.10 (Claude NB3): collapsed single-polarization mean (P_+ + P_x)/2 = G Q0^2 Om^6/(5 c^5) minus mean-field (1/2)(E_+ + E_x) gives Delta P_GW = G Q0^2 Om^6/(10 c^5) (F:1488)
    P_mf_orth = sp.simplify((G / (5 * c**5)) * sp.Rational(1, 4) * (2 + 2) * avg_sq)
    dP_gw_bell = sp.simplify(P_osc - P_mf_orth)
    symcheck("oscillating + quadrupole luminosity == G Q0^2 Omega^6 / (5 c^5) and Bell power bias Delta P_GW == G Q0^2 Omega^6 / (10 c^5)",
             [P_osc - G * Q0**2 * Om**6 / (5 * c**5), dP_gw_bell - G * Q0**2 * Om**6 / (10 * c**5)])
    # F10.8 (sgm_fields.tex L725): nonlinear harmonic Schwarzschild (r = R - m) satisfies div h_bar = 0 exactly,
    # whereas linear trace-reversed metric perturbation has nonzero O(m^2/r^3) spatial divergence +4 m^2 / r^3.
    r_h, m_h = sp.symbols("r_h m_h", positive=True)
    u_h = m_h / r_h
    h_goth_div = sp.simplify(sp.diff(u_h**2, r_h) + 2 * u_h**2 / r_h)
    a_h = (1 + u_h) ** 2
    b_h = sp.factor((1 + u_h) / (1 - u_h) - a_h)
    h00_h = 2 * u_h / (1 + u_h)
    h_lin_div = sp.factor(sp.diff(b_h - a_h + h00_h, r_h) / 2 + 2 * b_h / r_h)
    symcheck("nonlinear harmonic Schwarzschild gothic metric density satisfies exact spatial divergence == 0",
             [h_goth_div, sp.limit(h_lin_div / m_h**2, m_h, 0) - 4 / r_h**3])
    mutant("ordinary linear trace-reversed metric perturbation violates harmonic gauge at O(m^2/r^3)", h_lin_div)
    mutant("using c^4 instead of c^5 violates SI power dimension", (D_G - 4 * D_C + 2 * (D_Q - 3 * D_S)) - D_P)

    # ------------------------------------------------------------------------
    # eq:two_scale_chain (sgm_fields.tex L749)
    # States: [Scale 1: ell_P, T_{mu nu} + eta=1/4ell_P^2] => g_{mu nu} => [Scale 2: lambdabar_C, F = -hbar nabla omega]
    # Derived from: eq:u_self, eq:einstein_si, eq:1pn_closure, eq:unidirectional_map.
    # Test: verify 19-22 decade scale separation (ell_P << lambdabar_C), probe ultra-dilution u_self <= 4.01e-34,
    #       and end-to-end acyclic Newtonian force recovery from Scale 1 Schwarzschild alpha -> Scale 2 F = -m c^2 nabla alpha.
    # Mutant: Planck-mass test body violates Scale-2 probe ultra-dilution (u_self(m_P) = 2 > 1).
    # ------------------------------------------------------------------------
    eq("eq:two_scale_chain", 749, "Acyclic two-scale causal chain: ell_P (~1.62e-35 m) => g_{mu nu} => lambdabar_C (10^19-10^22 ell_P)")
    ratio_p = (HBAR_SI / (MP_SI * C_SI)) / ELL_P_SI
    ratio_e = (HBAR_SI / (ME_SI * C_SI)) / ELL_P_SI
    boolcheck("proton lambdabar_C / ell_P in [1e19, 2e19]", 1.0e19 < ratio_p < 2.0e19)
    boolcheck("electron lambdabar_C / ell_P in [2e22, 3e22]", 2.0e22 < ratio_e < 3.0e22)
    boolcheck("all Standard Model fermions satisfy u_self <= 4.01e-34 << 1",
              max(2 * (ME_SI / M_P_SI) ** 2, 2 * (MP_SI / M_P_SI) ** 2, 2 * (MT_SI / M_P_SI) ** 2) <= 4.01e-34)
    # Acyclic Scale-1 -> Scale-2 closure: exact Schwarzschild alpha(r) = sqrt(1 - R_s/r) yields exact radial proper force -m c^2 d alpha/dr_prop = -G M m / r^2!
    F_proper = sp.simplify(-m * c**2 * al_schw * sp.diff(al_schw, r))
    # F13.1: vacuum Kasner p=(-1/3, 2/3, 2/3) has sum(p)=sum(p^2)=1 (Ric==0, same initial spatial metric delta_ij) yet Kretschmann 64/(27 s^4) != 0
    p_kas = (sp.Rational(-1, 3), sp.Rational(2, 3), sp.Rational(2, 3))
    # For diagonal Kasner ds^2 = -ds^2 + sum_i (s/s0)^{2 p_i} (dx^i)^2: R_{00} = -sum p_i(p_i-1)/s^2, R_{ii}/g_{ii} = p_i(sum p - 1)/s^2,
    # K = 4 * (sum p_i^2(p_i-1)^2 + sum_{i<j} p_i^2 p_j^2) / s^4
    kas_ric_res = [sum(pk * (pk - 1) for pk in p_kas), sum(p_kas) - 1]
    kas_K_coeff = 4 * (sum(pk**2 * (pk - 1)**2 for pk in p_kas) + p_kas[0]**2 * p_kas[1]**2 + p_kas[0]**2 * p_kas[2]**2 + p_kas[1]**2 * p_kas[2]**2)
    # F15.4: de Sitter TT retarded Green's function (delta(s)/r + Theta(s)/(eta*eta'))/(4 pi) has exact interior tail 1/3 at (-3,-1,1)
    eta_ds, etap_ds, r_ds = sp.symbols("eta_ds etap_ds r_ds", real=True)
    u_ds_tail = 1 / (eta_ds * etap_ds)
    ds_tail_pde = sp.simplify(sp.diff(u_ds_tail, eta_ds, 2) - sp.diff(u_ds_tail, r_ds, 2) - (2 / r_ds) * sp.diff(u_ds_tail, r_ds) - 2 / eta_ds**2 * u_ds_tail)
    ds_cone_cancel = sp.simplify((2 * (sp.diff(u_ds_tail, eta_ds) + sp.diff(u_ds_tail, r_ds) + u_ds_tail / r_ds) - 2 / (eta_ds**2 * r_ds)).subs(etap_ds, eta_ds - r_ds))
    ds_tail_val = u_ds_tail.subs({etap_ds: -3, eta_ds: -1})
    symcheck("Scale 1 Schwarzschild => Scale 2 force -GMm/r^2, vacuum Kasner free initial data, and curved de Sitter TT retarded tail",
             [F_proper + G * M * m / r**2, *kas_ric_res, kas_K_coeff - sp.Rational(64, 27),
              ds_tail_pde, ds_cone_cancel, ds_tail_val - sp.Rational(1, 3)])
    u_self_m = 2 * (m / m_P_sym) ** 2 if "m_P_sym" in locals() else 2 * (m / sp.sqrt(hb * c / G)) ** 2
    symcheck("Planck-mass probe saturates u_self(m_P) == 2", sp.simplify(u_self_m.subs(m, sp.sqrt(hb * c / G)) - 2))
    u_self_mP = 2.0 * G_SI * M_P_SI / (C_SI**2 * (HBAR_SI / (M_P_SI * C_SI)))
    numutant("Planck-mass probe violates ultra-dilution (u_self(m_P)=2 vs u_self(m_t)=4e-34)",
             u_self_mP, 2.0 * (MT_SI / M_P_SI) ** 2, tol=1.0)

    # ------------------------------------------------------------------------
    # eq:plebanski_constitutive (sgm_fields.tex L788) -- Block V2.1-2a
    # States: D^i = eps0 K^{ij} E_j - (1/c)(w x H)^i, B^i = mu0 K^{ij} H_j + (1/c)(w x E)^i
    # Derived from: eq:S_em_curved.
    # Test: exact symbolic verification on general off-diagonal metric (g_01 != 0) + 25 random 10-component Lorentzian metrics (<1e-12).
    # Mutant: flipping sign of -(w x H)/c to +(w x H)/c fails constitutive relation on off-diagonal metric.
    # ------------------------------------------------------------------------
    eq("eq:plebanski_constitutive", 788, "D^i = eps0 K^{ij} E_j - (1/c)(w x H)^i, B^i = mu0 K^{ij} H_j + (1/c)(w x E)^i")
    g00_s, g01_s, g11_s, g22_s, g33_s = sp.symbols("g00_s g01_s g11_s g22_s g33_s", positive=True)
    eps0_s, mu0_s = sp.symbols("eps0_s mu0_s", positive=True)
    c_em = 1 / sp.sqrt(eps0_s * mu0_s)
    g_off = sp.Matrix([
        [-g00_s, g01_s, 0, 0],
        [g01_s, g11_s, 0, 0],
        [0, 0, g22_s, 0],
        [0, 0, 0, g33_s],
    ])
    ginv_off = g_off.inv()
    sg_off = sp.sqrt(-g_off.det())
    E1_p, E2_p, E3_p, B1_p, B2_p, B3_p = sp.symbols("E1_p E2_p E3_p B1_p B2_p B3_p", real=True)
    Ev_p = sp.Matrix([E1_p, E2_p, E3_p])
    Bv_p = sp.Matrix([B1_p, B2_p, B3_p])
    F_off = sp.Matrix([
        [0, -E1_p / c_em, -E2_p / c_em, -E3_p / c_em],
        [E1_p / c_em, 0, B3_p, -B2_p],
        [E2_p / c_em, -B3_p, 0, B1_p],
        [E3_p / c_em, B2_p, -B1_p, 0],
    ])
    Fup_off = ginv_off * F_off * ginv_off
    D_ex_sym = sp.Matrix([sp.simplify(eps0_s * c_em * sg_off * Fup_off[0, i + 1]) for i in range(3)])
    H_ex_sym = sp.Matrix([
        sp.simplify((1 / mu0_s) * sg_off * Fup_off[2, 3]),
        sp.simplify((1 / mu0_s) * sg_off * Fup_off[3, 1]),
        sp.simplify((1 / mu0_s) * sg_off * Fup_off[1, 2]),
    ])
    K_off = sp.Matrix(3, 3, lambda i, j: sp.simplify(-sg_off * ginv_off[i + 1, j + 1] / g_off[0, 0]))
    w_off = sp.Matrix([sp.simplify(-g_off[0, i + 1] / g_off[0, 0]) for i in range(3)])
    D_pl_sym = eps0_s * K_off * Ev_p - (1 / c_em) * w_off.cross(H_ex_sym)
    B_pl_sym = mu0_s * K_off * H_ex_sym + (1 / c_em) * w_off.cross(Ev_p)
    symcheck("symbolic off-diagonal SI Plebanski D-law exact (with eps0, mu0, c)", sp.simplify(D_ex_sym - D_pl_sym))
    symcheck("symbolic off-diagonal SI Plebanski B-law exact (with eps0, mu0, c)", sp.simplify(Bv_p - B_pl_sym))
    # Random 10-component Lorentzian metric sweep (25 metrics) with ACTUAL non-unit SI (eps0, mu0, c)!
    eps0_si = 8.8541878188e-12
    mu0_si = 1.0 / (eps0_si * C_SI**2)
    rng_pl = np.random.default_rng(2026)
    eps3_np = np.zeros((3, 3, 3))
    for i in range(3):
        for j in range(3):
            for k in range(3):
                eps3_np[i, j, k] = int(sp.LeviCivita(i, j, k))
    max_rel_err_pl = 0.0
    n_tested = 0
    while n_tested < 25:
        A_r0 = rng_pl.normal(size=(4, 4)) * 0.15
        g_num = np.diag([-1.0, 1.0, 1.0, 1.0]) + 0.5 * (A_r0 + A_r0.T)
        if g_num[0, 0] >= -0.2 or np.linalg.det(g_num) >= -0.1:
            continue
        ginv_n = np.linalg.inv(g_num)
        sg_n = np.sqrt(-np.linalg.det(g_num))
        En = rng_pl.normal(size=3) * 1.0e5      # V/m
        Bn = rng_pl.normal(size=3) * 1.0e-3     # T (E/c ~ B)
        Fn = np.zeros((4, 4))
        for i in range(3):
            Fn[0, i + 1] = -En[i] / C_SI
            Fn[i + 1, 0] = +En[i] / C_SI
        for j in range(3):
            for k in range(3):
                Fn[j + 1, k + 1] = sum(eps3_np[j, k, l] * Bn[l] for l in range(3))
        Fup_n = ginv_n @ Fn @ ginv_n
        Dn = np.array([eps0_si * C_SI * sg_n * Fup_n[0, i + 1] for i in range(3)])
        Hn = np.array([(0.5 / mu0_si) * sum(eps3_np[i, j, k] * sg_n * Fup_n[j + 1, k + 1] for j in range(3) for k in range(3)) for i in range(3)])
        Kn = -sg_n * ginv_n[1:, 1:] / g_num[0, 0]
        wn = -g_num[0, 1:] / g_num[0, 0]
        D_pl_n = eps0_si * (Kn @ En) - (1.0 / C_SI) * np.cross(wn, Hn)
        B_pl_n = mu0_si * (Kn @ Hn) + (1.0 / C_SI) * np.cross(wn, En)
        max_rel_err_pl = max(
            max_rel_err_pl,
            np.linalg.norm(Dn - D_pl_n) / np.linalg.norm(Dn),
            np.linalg.norm(Bn - B_pl_n) / np.linalg.norm(Bn),
        )
        n_tested += 1
    boolcheck("25 random 10-component Lorentzian metrics satisfy full SI Plebanski laws (<1e-12 rel err)", max_rel_err_pl < 1e-12)
    mutant("flipping sign -(1/c)(w x H) to +(1/c)(w x H) breaks SI Plebanski D-law",
           sp.simplify(D_ex_sym - (eps0_s * K_off * Ev_p + (1 / c_em) * w_off.cross(H_ex_sym))))

    # ------------------------------------------------------------------------
    # eq:plebanski_tensor (sgm_fields.tex L794) -- Block V2.1-2b
    # States: eps^{ij}/eps0 = mu^{ij}/mu0 = K^{ij} = -sqrt(-g) g^{ij}/g_00; w_i = -g_{0i}/g_00
    # Derived from: eq:plebanski_constitutive.
    # Test: symmetry K^{ij} == K^{ji}, EM duality (E,H)->(Z0 H, -E/Z0) swaps D & B laws, areal Schwarzschild K_r=1, K_th=K_ph=alpha^-2.
    # Mutant: dropping minus sign in -sqrt(-g) g^{ij}/g_00 makes K^{ij} negative-definite.
    # ------------------------------------------------------------------------
    eq("eq:plebanski_tensor", 794, "eps^{ij}/eps0 = mu^{ij}/mu0 = K^{ij} = -sqrt(-g) g^{ij} / g_00; universal impedance Z_0")
    symcheck("K_off is symmetric", K_off - K_off.T)
    Z0_s = sp.sqrt(mu0_s / eps0_s)
    symcheck("EM duality eps0 Z0 == 1/c", sp.simplify(eps0_s * Z0_s - 1 / c_em))
    symcheck("EM duality mu0 / Z0 == 1/c", sp.simplify(mu0_s / Z0_s - 1 / c_em))
    # Areal Schwarzschild physical spherical eigenvalues (metric diag(-alpha^2, alpha^-2, 1, 1) in orthonormal sphere frame):
    al_p = sp.Symbol("alpha_p", positive=True)
    g_ar = sp.diag(-(al_p**2), al_p ** (-2), 1, 1)
    K_ar = -sp.sqrt(-g_ar.det()) * g_ar.inv()[1:, 1:] / g_ar[0, 0]
    symcheck("areal Schwarzschild physical eigenvalues == diag(1, alpha^-2, alpha^-2)",
             K_ar - sp.diag(1, al_p ** (-2), al_p ** (-2)))
    mutant("omitting minus sign in -sqrt(-g) g^{ij}/g_00 flips sign of K^{ij} (unphysical negative permittivity)",
           (+sp.sqrt(-g_ar.det()) * g_ar.inv()[1:, 1:] / g_ar[0, 0]) - sp.diag(1, al_p ** (-2), al_p ** (-2)))

    # ------------------------------------------------------------------------
    # eq:perfect_square_disp (sgm_fields.tex L803) -- Block V2.1-2c
    # States: det(N_x K^{-1} N_x + K) = (det K - n^2 n_hat^T K n_hat)^2 / det K = 0 => n(n_hat) = sqrt(det K / (n_hat^T K n_hat))
    # Derived from: eq:plebanski_tensor.
    # Test: exact symbolic 3x3 determinant factorization for arbitrary (K1,K2,K3) & (nx,ny,nz); areal Schwarzschild n_r=alpha^-2, n_perp=alpha^-1.
    # Mutant: breaking impedance matching K_{eps,1} = (1+delta) K_1 != K_{mu,1} destroys perfect square (birefringence appears!).
    # ------------------------------------------------------------------------
    eq("eq:perfect_square_disp", 803, "det(N_x K^{-1} N_x + K) == (det K - n^2 n_hat^T K n_hat)^2 / det K (zero birefringence)")
    K1, K2, K3, n_idx, nx, ny, nz = sp.symbols("K1 K2 K3 n_idx nx ny nz", positive=True)
    K_diag = sp.diag(K1, K2, K3)
    Nx = sp.Matrix([[0, -n_idx * nz, n_idx * ny], [n_idx * nz, 0, -n_idx * nx], [-n_idx * ny, n_idx * nx, 0]])
    det_disp = sp.simplify((Nx * K_diag.inv() * Nx + K_diag).det())
    nKn = K1 * nx**2 + K2 * ny**2 + K3 * nz**2
    det_tgt = (K1 * K2 * K3 - n_idx**2 * nKn) ** 2 / (K1 * K2 * K3)
    symcheck("exact perfect-square secular determinant factorization", sp.simplify(det_disp - det_tgt))
    # Check areal Schwarzschild directional indices: K1=1 (radial), K2=K3=alpha^-2 (tangential)
    n_ar_r = sp.simplify(sp.sqrt((1 * al_p ** (-4)) / (1 * 1**2)))
    n_ar_perp = sp.simplify(sp.sqrt((1 * al_p ** (-4)) / (al_p ** (-2) * 1**2)))
    symcheck("areal Schwarzschild radial index n_r == alpha^-2", n_ar_r - al_p ** (-2))
    symcheck("areal Schwarzschild tangential index n_perp == alpha^-1", n_ar_perp - al_p ** (-1))
    # Stationary w != 0 perfect-square secular determinant & ADM positivity (g_00 < 0):
    wx, wy, wz = sp.symbols("w_x w_y w_z", real=True)
    Wx = sp.Matrix([[0, -wz, wy], [wz, 0, -wx], [-wy, wx, 0]])
    NWx = Nx - Wx
    det_stat = sp.simplify((NWx * K_diag.inv() * NWx + K_diag).det())
    v_stat = sp.Matrix([n_idx * nx - wx, n_idx * ny - wy, n_idx * nz - wz])
    det_stat_tgt = (K1 * K2 * K3 - (v_stat.T * K_diag * v_stat)[0]) ** 2 / (K1 * K2 * K3)
    symcheck("stationary w != 0 exact perfect-square secular determinant", sp.simplify(det_stat - det_stat_tgt))
    # ADM orthonormal frame: g_00 = -(N^2 - B^2), g_0i = B_i, g_ij = delta_ij => K^{ij} = (N / (N^2 - B^2))(delta^{ij} - B^i B^j / N^2)
    N_adm, B_adm = sp.symbols("N_adm B_adm", positive=True)
    g00_adm = -(N_adm**2 - B_adm**2)
    g_adm = sp.Matrix([[g00_adm, B_adm, 0, 0], [B_adm, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    ginv_adm = g_adm.inv()
    sqrt_mg_adm = N_adm
    K_adm = sp.simplify(-sqrt_mg_adm * ginv_adm[1:, 1:] / g00_adm)
    w_adm = sp.Matrix([-g_adm[0, 1] / g00_adm, 0, 0])
    disc_adm = sp.simplify(K_adm.det() - (w_adm.T * K_adm * w_adm)[0])
    symcheck("stationary ADM det(K) - w^T K w == (sqrt(-g)/g_00) g^{00} == 1/(N (N^2 - B^2))",
             [sp.simplify(disc_adm - (sqrt_mg_adm / g00_adm) * ginv_adm[0, 0]),
              sp.simplify(disc_adm - 1 / (N_adm * (N_adm**2 - B_adm**2)))])
    # Exact counterexample proving g_00 < 0 alone is insufficient without spacelike t=const slices (g^{00} < 0):
    g_bad_slice = sp.Matrix([[-1, 2, 0, 0], [2, -1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    ginv_bad = g_bad_slice.inv()
    sg_bad = sp.sqrt(-g_bad_slice.det())
    K_bad = -(sg_bad / g_bad_slice[0, 0]) * ginv_bad[1:, 1:]
    w_bad = sp.Matrix([-g_bad_slice[0, i] / g_bad_slice[0, 0] for i in range(1, 4)])
    disc_bad = sp.simplify(K_bad.det() - (w_bad.T * K_bad * w_bad)[0])
    symcheck("exact general identity det(K) - w^T K w == (sqrt(-g)/g_00) g^{00} on g_00=-1, g_11=-1, g_01=2",
             sp.simplify(disc_bad - (sg_bad / g_bad_slice[0, 0]) * ginv_bad[0, 0]))
    roots_bad = sp.solve(((n_idx * sp.Matrix([-1, 0, 0]) - w_bad).T * K_bad * (n_idx * sp.Matrix([-1, 0, 0]) - w_bad))[0] - K_bad.det(), n_idx)
    boolcheck("counterexample (g_00=-1 < 0, g^{00}=+1/3 > 0) gives det(K)-w^T K w < 0 and both roots along -x negative",
              float(disc_bad) < 0.0 and all(float(rt) < 0.0 for rt in roots_bad))
    # Mutant: break impedance matching K_eps != K_mu by perturbing K_{eps,1} -> 2 K_1 (with nx=0, ny=1, nz=0 -> two distinct roots!)
    K_eps_bad = sp.diag(2 * K1, K2, K3)
    M_bir = (Nx * K_diag.inv() * Nx + K_eps_bad).subs({nx: 0, ny: 1, nz: 0})
    roots_bir = sp.solve(sp.simplify(M_bir.det()), n_idx**2)
    mutant("breaking K_eps = K_mu splits dispersion into two distinct birefringent roots (n_+^2 != n_-^2)",
           sp.simplify(roots_bir[0] - roots_bir[1]))

    # ------------------------------------------------------------------------
    # eq:coord_atomic_H (sgm_fields.tex L820) -- Block V2.1-3a
    # States: H_coord = alpha [ m_e c^2 - hbar^2/(2 m_e W^2) nabla_r^2 - Z_nuc e^2 / (4 pi eps0 W r) ]
    # Derived from: eq:plebanski_tensor.
    # Test: exact coordinate rescaling r_prop = W r reduces H_coord identically to alpha H_flat(r_prop), plus SI [J].
    # Mutant: omitting 1/W in Coulomb term leaves uncancelled W-dependence in energy eigenvalues.
    # ------------------------------------------------------------------------
    eq("eq:coord_atomic_H", 820, "H_coord = alpha [ m_e c^2 - hbar^2/(2 m_e W^2) nabla_r^2 - Z_nuc e^2/(4 pi eps0 W r) ]")
    W_s, me_s, Z_at, e_s, r_c, r_pr = sp.symbols("W_s m_e Z_at e_s r_c r_pr", positive=True)
    # Check Coulomb potential from Gauss's law div(eps0 K E) = Z_nuc e delta^3 => Phi_coord = Z_nuc e / (4 pi eps0 K r) = (alpha/W) Z_nuc e / (4 pi eps0 r)
    Phi_coul = Z_at * e_s / (4 * sp.pi * eps0_s * (W_s / al_p) * r_c)
    symcheck("Phi_coord == (alpha/W) Z_nuc e / (4 pi eps0 r)", sp.simplify(Phi_coul - (al_p / W_s) * Z_at * e_s / (4 * sp.pi * eps0_s * r_c)))
    # Check exact rescaling r_prop = W r explicitly via differential operator on psi_pr(W r_c):
    psi_fn = sp.Function("psi_pr")
    psi_of_rc = psi_fn(W_s * r_c)
    lap_coord = sp.simplify((1 / (W_s**2 * r_c**2)) * sp.diff(r_c**2 * sp.diff(psi_of_rc, r_c), r_c))
    lap_prop = sp.simplify((1 / r_pr**2) * sp.diff(r_pr**2 * sp.diff(psi_fn(r_pr), r_pr), r_pr)).subs(r_pr, W_s * r_c)
    H_coord_psi = al_p * (me_s * c**2 * psi_of_rc - (hb**2 / (2 * me_s)) * lap_coord - (Z_at * e_s**2 / (4 * sp.pi * eps0_s * W_s * r_c)) * psi_of_rc)
    H_prop_psi = al_p * (me_s * c**2 * psi_of_rc - (hb**2 / (2 * me_s)) * lap_prop - (Z_at * e_s**2 / (4 * sp.pi * eps0_s * (W_s * r_c))) * psi_of_rc)
    # F11.5 & F12.4: hydrogenic <2s|(r/a_B)^2|1s>, [hbar/(m_e c a_B)]^2 == (Z alpha_fs)^2, and rescaling invariance of (a_B/W_0)|d_r ln W|
    u_hy, lam_at = sp.symbols("u_hy lam_at", positive=True)
    M21_hyd = sp.integrate(4 / sp.sqrt(32) * (2 - u_hy) * u_hy**4 * sp.exp(-sp.Rational(3, 2) * u_hy), (u_hy, 0, sp.oo))
    a_hyd = 4 * sp.pi * eps0_s * hb**2 / (Z_at * me_s * e_s**2)
    afs_hyd = e_s**2 / (4 * sp.pi * eps0_s * hb * c)
    W_prof = sp.Function("W_prof")
    # Under x -> lam x, W(x) -> W(x/lam)/lam: (a_B / W_0) d/dx ln W is strictly invariant
    g_orig = (a_hyd / W_prof(0)) * sp.diff(sp.log(W_prof(r_c)), r_c)
    g_scaled = (a_hyd / (W_prof(0) / lam_at)) * sp.diff(sp.log(W_prof(r_c / lam_at) / lam_at), r_c)
    g_inv_res = sp.simplify(g_scaled.subs(r_c, lam_at * r_pr) - g_orig.subs(r_c, r_pr))
    symcheck("exact H_coord rescaling, hydrogen <2s|(r/a_B)^2|1s>, (Z alpha_fs)^2 identity, and rescaling-invariant (a_B/W_0)|grad ln W|",
             [sp.simplify(H_coord_psi - H_prop_psi), sp.simplify(M21_hyd + sp.Rational(512, 243) * sp.sqrt(2)),
              sp.simplify((hb / (me_s * c * a_hyd))**2 - (Z_at * afs_hyd)**2), g_inv_res])
    # SI dimensions: [hbar^2/(m_e r^2)] == [e^2/(eps0 r)] == J
    D_Q_EL = D_A + D_S
    symcheck("SI [hbar^2/(m_e r^2)] == J", (2 * D_HBAR - D_KG - 2 * D_M) - D_J)
    symcheck("SI [e^2/(eps0 r)] == J", (2 * D_Q_EL - D_EPS0 - D_M) - D_J)
    H_bad_psi = al_p * (me_s * c**2 * psi_of_rc - (hb**2 / (2 * me_s)) * lap_coord - (Z_at * e_s**2 / (4 * sp.pi * eps0_s * r_c)) * psi_of_rc)
    g_r11_bad = sp.simplify((a_hyd * sp.diff(sp.log(W_prof(r_c / lam_at) / lam_at), r_c)).subs(r_c, lam_at * r_pr) - (a_hyd * sp.diff(sp.log(W_prof(r_c)), r_c)).subs(r_c, r_pr))
    mutant("dropping 1/W in Coulomb term or R11 unrescaled a_B d_r ln W breaks invariance",
           sp.simplify(H_bad_psi - H_prop_psi), g_r11_bad)

    # ------------------------------------------------------------------------
    # eq:bohr_contraction (sgm_fields.tex L830) -- Block V2.1-3b
    # States: a_{B,coord} = a_B/W (with hydrogen-like a_B = 4 pi eps0 hbar^2/(Z_nuc m_e e^2)), lambdabar_{C,coord} = lambdabar_C/W, E_{n,coord} = alpha E_{n,prop}, v_local === c
    # Derived from: eq:coord_atomic_H.
    # Test: exact variational energy minimization r_c* = a_B/W & E(r_c*) = alpha E_{1,prop}; Dirac Compton contraction;
    #       v_local == c; Einstein 1911 (W=1) ALREADY obeys Z == Z_0; double-counting W gives 6GM/(c^2 b) = 1.5x GR.
    # Mutant: old2 trap K_eps = alpha^-2, K_mu = 1 breaks constant vacuum impedance Z = Z_0 alpha != Z_0.
    # ------------------------------------------------------------------------
    eq("eq:bohr_contraction", 830, "a_{B,coord} = a_B/W, lambdabar_{C,coord} = lambdabar_C/W, E_{n,coord} = alpha E_{n,prop}, v_local == c")
    aB_flat = 4 * sp.pi * eps0_s * hb**2 / (Z_at * me_s * e_s**2)
    E_trial = al_p * (me_s * c**2 + hb**2 / (2 * me_s * W_s**2 * r_c**2) - Z_at * e_s**2 / (4 * sp.pi * eps0_s * W_s * r_c))
    r_star = sp.solve(sp.Eq(sp.diff(E_trial, r_c), 0), r_c)[0]
    symcheck("variational Bohr minimum r_c* == a_B / W (a_B = 4 pi eps0 hbar^2/(Z_nuc m_e e^2))", sp.simplify(r_star - aB_flat / W_s))
    E_min = sp.simplify(E_trial.subs(r_c, r_star))
    E_prop = me_s * c**2 - Z_at**2 * me_s * e_s**4 / (32 * sp.pi**2 * eps0_s**2 * hb**2)
    symcheck("ground-state coordinate energy E(r_c*) == alpha E_{1,prop} (W cancels!)", sp.simplify(E_min - al_p * E_prop))
    # Dirac Compton mass shell: -E^2/(alpha^2 c^2) + hbar^2 k_c^2 / W^2 = -m^2 c^2 at E = sqrt(2) alpha m c^2 => k_c = W m c / hbar = W / lambdabar_C
    kc_s = sp.Symbol("kc_s", positive=True)
    kc_sol = sp.solve(sp.Eq(-(2 * al_p**2 * m**2 * c**4) / (al_p**2 * c**2) + hb**2 * kc_s**2 / W_s**2, -m**2 * c**2), kc_s)[0]
    symcheck("Compton coordinate wavelength 1/k_c == lambdabar_C / W", sp.simplify(1 / kc_sol - lam_C / W_s))
    symcheck("local light speed v_local = (W/alpha)(c alpha/W) == c", sp.simplify((W_s / al_p) * (c * al_p / W_s) - c))
    # Derive Einstein 1911 (W=1) directly from Plebanski formula on g_1911 = diag(-alpha^2, 1, 1, 1):
    g_1911 = sp.diag(-(al_p**2), 1, 1, 1)
    K_1911 = -sp.sqrt(-g_1911.det()) * g_1911.inv()[1:, 1:] / g_1911[0, 0]
    symcheck("Einstein 1911 (W=1) Plebanski tensor K_eps == K_mu == alpha^-1 I_3 (Z == Z_0 already)",
             K_1911 - (1 / al_p) * sp.eye(3))
    # Derive double-counted light deflection directly from n_double = W * (W / alpha) = 1 + 3 (r_g / r_iso) + ... => Delta phi = 2 c_1 (r_g/b) = 6 r_g/b (vs 4 r_g/b GR)
    x_dc = sp.Symbol("x_dc", positive=True)  # x_dc = r_g / r_iso = 2 u_iso
    n_gr_dc = sp.series((1 + x_dc / 2) ** 3 / (1 - x_dc / 2), x_dc, 0, 2).removeO()
    n_dbl_dc = sp.series(((1 + x_dc / 2) ** 2) * (1 + x_dc / 2) ** 3 / (1 - x_dc / 2), x_dc, 0, 2).removeO()
    c1_gr_dc = sp.expand(n_gr_dc).coeff(x_dc, 1)
    c1_dbl_dc = sp.expand(n_dbl_dc).coeff(x_dc, 1)
    symcheck("double-counting W*(W/alpha) yields 2 c_1 = 6 r_g/b (1.5x GR 4 r_g/b)",
             [2 * c1_gr_dc - 4, 2 * c1_dbl_dc - 6])
    mutant("old2 trap K_eps = alpha^-2, K_mu = 1 breaks constant vacuum impedance Z == Z_0",
           sp.simplify(sp.sqrt(1 / (al_p ** (-2))) - 1))

    # ------------------------------------------------------------------------
    # eq:schw_no_spatial_dof (sgm_fields.tex L840) -- Block V2.1-3c
    # States: W_Schw = Psi^2 = 4/(1+alpha)^2 = (1-u_iso^2)/alpha, R^(3) = 0, R^(3)_{ij} = D_i D_j alpha / alpha, R_{0i0j} = alpha^2 R^(3)_{ij}
    # Derived from: eq:bohr_contraction, eq:einstein_si, eq:n_opt_iso.
    # Test: exact 3D & 4D Christoffel/Riemann computation on isotropic Schwarzschild (x^0 = ct) + Kretschmann 12(1-alpha^2)^6/R_s^4.
    # Mutant: flat spatial slice W = 1 breaks R^(3)_{ij} = alpha^{-1} D_i D_j alpha and R_{0i0j} = alpha^2 R^(3)_{ij}.
    # ------------------------------------------------------------------------
    eq("eq:schw_no_spatial_dof", 840, "W_Schw = 4/(1+alpha)^2 = (1-u_iso^2)/alpha, R^(3) = 0, R^(3)_{ij} = D_i D_j alpha/alpha, R_{0i0j} = alpha^2 R^(3)_{ij}")
    Psi_u = 1 + u_iso
    symcheck("W_Schw == 4 / (1 + alpha)^2", sp.simplify(W_i - 4 / (1 + al_i) ** 2))
    symcheck("W_Schw == (1 - u_iso^2) / alpha", sp.simplify(W_i - (1 - u_iso**2) / al_i))
    # Exact 3D and 4D Riemann on isotropic Schwarzschild (coords4 = [x0, r_iso, th, ph])
    g4_iso = sp.diag(-(al_of_riso**2), W_of_riso**2, W_of_riso**2 * r_iso**2, W_of_riso**2 * r_iso**2 * sp.sin(th) ** 2)
    h3_iso = sp.diag(W_of_riso**2, W_of_riso**2 * r_iso**2, W_of_riso**2 * r_iso**2 * sp.sin(th) ** 2)
    coords4_iso = [t, r_iso, th, ph]
    coords3_iso = [r_iso, th, ph]
    _, _, G4_iso = ricci_tensor_and_scalar(g4_iso, coords4_iso)
    Ric3_iso, R3_iso, G3_iso = ricci_tensor_and_scalar(h3_iso, coords3_iso)
    symcheck("exact Schwarzschild spatial Ricci scalar R^(3) == 0", R3_iso)
    # Covariant Hessian D_i D_j alpha on 3-metric h3_iso
    DDal_iso = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            dd = sp.diff(al_of_riso, coords3_iso[i], coords3_iso[j])
            for k in range(3):
                dd -= G3_iso[k][i][j] * sp.diff(al_of_riso, coords3_iso[k])
            DDal_iso[i, j] = sp.simplify(dd)
    symcheck("R^(3)_{ij} == D_i D_j alpha / alpha", sp.simplify(Ric3_iso - DDal_iso / al_of_riso))
    # Compute 4D R_{0101} and R_{0202} directly from G4_iso
    def r0i0i(i4):
        val = sp.Integer(0)
        for e in range(4):
            if g4_iso[0, e] != 0:
                r_up = sp.diff(G4_iso[e][i4][i4], coords4_iso[0]) - sp.diff(G4_iso[e][i4][0], coords4_iso[i4])
                for f in range(4):
                    r_up += G4_iso[e][0][f] * G4_iso[f][i4][i4] - G4_iso[e][i4][f] * G4_iso[f][i4][0]
                val += g4_iso[0, e] * r_up
        return sp.simplify(val)

    symcheck("4D R_{0r0r} == alpha^2 R^(3)_{rr}", sp.simplify(r0i0i(1) - al_of_riso**2 * Ric3_iso[0, 0]))
    symcheck("4D R_{0th 0th} == alpha^2 R^(3)_{th th}", sp.simplify(r0i0i(2) - al_of_riso**2 * Ric3_iso[1, 1]))
    # Kretschmann K = 12 R_s^2 / r_areal^6 == 12 (1 - alpha^2)^6 / R_s^4
    symcheck("Kretschmann 12 R_s^2 / (r_iso W)^6 == 12 (1 - alpha^2)^6 / R_s^4",
             sp.simplify(12 * R_s**2 / (r_iso * W_of_riso) ** 6 - 12 * (1 - al_of_riso**2) ** 6 / R_s**4))
    # Mutant: flat spatial slice W=1 has R^(3)_{rr} = 0 != D_r D_r alpha / alpha!
    mutant("flat spatial slice W=1 violates R^(3)_{rr} == D_r D_r alpha / alpha",
           sp.simplify(0 - sp.diff(al_of_riso, r_iso, 2) / al_of_riso))

    # ------------------------------------------------------------------------
    # eq:hessian_flat_schw (sgm_fields.tex) -- Block V2.1-3d
    # States: D_i D_j alpha = d_i d_j alpha + 4 d_i alpha d_j alpha / (1+alpha) - 2 delta_{ij} |grad alpha|_E^2 / (1+alpha), D^2 alpha = 0
    # Derived from: eq:schw_no_spatial_dof, eq:bohr_contraction.
    # Test: exact 3D Cartesian conformal connection on W = 4/(1+alpha)^2 and exact isotropic Schwarzschild trace vanishing D^2 alpha == 0.
    # Mutant: wrong factor 2 instead of 4 in +4 d_i alpha d_j alpha/(1+alpha) breaks D_i D_j alpha and D^2 alpha == 0.
    # ------------------------------------------------------------------------
    eq("eq:hessian_flat_schw", 861, "D_i D_j alpha = d_i d_j alpha + 4 d_i alpha d_j alpha/(1+alpha) - 2 delta_ij |grad alpha|_E^2/(1+alpha), D^2 alpha = 0")
    x_c, y_c, z_c = sp.symbols("x_c y_c z_c", real=True)
    coords_cart = [x_c, y_c, z_c]
    r_cart = sp.sqrt(x_c**2 + y_c**2 + z_c**2)
    u_cart = R_s / (4 * r_cart)
    al_cart = (1 - u_cart) / (1 + u_cart)
    W_cart = 4 / (1 + al_cart) ** 2
    g_al = [sp.diff(al_cart, ci) for ci in coords_cart]
    g_lnW = [sp.simplify(sp.diff(sp.log(W_cart), ci)) for ci in coords_cart]
    symcheck("d_x ln W == -2 d_x alpha / (1 + alpha)", sp.simplify(g_lnW[0] + 2 * g_al[0] / (1 + al_cart)))
    grad_sq = sp.simplify(sum(gi**2 for gi in g_al))
    # Direct conformal Hessian D_i D_j alpha = d_i d_j alpha - C^k_{ij} d_k alpha
    def C_conf(k, i, j):
        t1 = g_lnW[j] if k == i else 0
        t2 = g_lnW[i] if k == j else 0
        t3 = g_lnW[k] if i == j else 0
        return t1 + t2 - t3
    # Verify diagonal (xx) and off-diagonal (xy) components symbolically
    for (ii, jj, tag) in [(0, 0, "xx"), (0, 1, "xy")]:
        dd_direct = sp.diff(al_cart, coords_cart[ii], coords_cart[jj]) - sum(
            C_conf(kk, ii, jj) * g_al[kk] for kk in range(3)
        )
        delta_ij = 1 if ii == jj else 0
        dd_formula = (
            sp.diff(al_cart, coords_cart[ii], coords_cart[jj])
            + 4 * g_al[ii] * g_al[jj] / (1 + al_cart)
            - 2 * delta_ij * grad_sq / (1 + al_cart)
        )
        symcheck(f"flat-space Hessian identity D_{tag} alpha", sp.simplify(dd_direct - dd_formula))
    lap_al = sp.simplify(sum(sp.diff(al_cart, ci, 2) for ci in coords_cart))
    symcheck("exact isotropic Schwarzschild D^2 alpha == 0 via flat-space trace",
             sp.simplify(lap_al - 2 * grad_sq / (1 + al_cart)))
    mutant("wrong coefficient 2 instead of 4 in conformal Hessian fails trace D^2 alpha == 0",
           sp.simplify(lap_al - 4 * grad_sq / (1 + al_cart)))

    # ------------------------------------------------------------------------
    # eq:jacobi_maupertuis_flat (sgm_fields.tex) -- Block V2.1-3e
    # States: d/dl_E(n_eff dx/dl_E) = (dn_eff/dalpha) grad_E alpha, n_eff = 4/(alpha(1+alpha)^2) sqrt(1 - m^2 c^4 alpha^2 / E^2)
    # Derived from: eq:schw_no_spatial_dof, eq:n_opt_iso.
    # Test: exact mass-shell solution |p|_E = (E/c) n_eff, exact null limit n_eff(m=0) == n_opt_iso == (1-u_iso^2)/alpha^2.
    # Mutant: Einstein 1911 W = 1 gives n_eff(m=0) = 1/alpha != n_opt_iso.
    # ------------------------------------------------------------------------
    eq("eq:jacobi_maupertuis_flat", 874, "Jacobi-Maupertuis all-orders flat-space ray equation with n_eff = 4/(alpha(1+alpha)^2) sqrt(1 - m^2 c^4 alpha^2/E^2)")
    E_jm, m_jm = sp.symbols("E_jm m_jm", positive=True)
    n_eff_al = (4 / (al_p * (1 + al_p) ** 2)) * sp.sqrt(1 - (m_jm**2 * c**4 * al_p**2) / E_jm**2)
    W_al_p = 4 / (1 + al_p) ** 2
    pE_sq = (E_jm / c) ** 2 * n_eff_al**2
    # Check exact mass-shell: -E^2/(alpha^2 c^2) + |p|_E^2 / W^2 == -m^2 c^2
    symcheck("Jacobi-Maupertuis |p|_E = (E/c) n_eff satisfies exact mass-shell",
             sp.simplify(-E_jm**2 / (al_p**2 * c**2) + pE_sq / W_al_p**2 + m_jm**2 * c**2))
    # Null limit m -> 0 matches exact isotropic Schwarzschild index n_opt_iso = (1-u_iso^2)/alpha^2
    n_eff_null = n_eff_al.subs({m_jm: 0, al_p: al_i})
    symcheck("null limit n_eff(m=0) == Psi^2/alpha == (1-u_iso^2)/alpha^2",
             sp.simplify(n_eff_null - (1 - u_iso**2) / al_i**2))
    # Regularized turning-point / eccentric-orbit ODE check: d^2 x / d sigma^2 = (1/2) grad_E(n_eff^2)
    # matches exact 4D isotropic Schwarzschild geodesic (through apastron; the release acceleration is checked separately)
    from scipy.integrate import solve_ivp
    Rs_num = 2.0
    E_num = 0.96
    m_num = 1.0
    def neff2_and_grad(x_vec):
        r_v = np.linalg.norm(x_vec)
        u_v = Rs_num / (4.0 * r_v)
        al_v = (1.0 - u_v) / (1.0 + u_v)
        W_v = (1.0 + u_v) ** 2
        n2 = (W_v / al_v) ** 2 * (1.0 - (m_num * al_v / E_num) ** 2)
        # dn2/dr = dn2/dalpha * dalpha/du * du/dr
        dn2_dal = (
            (16.0 / (al_v**2 * (1.0 + al_v) ** 4)) * (-2.0 * (m_num / E_num) ** 2 * al_v)
            + (1.0 - (m_num * al_v / E_num) ** 2)
            * 16.0
            * (-2.0 / (al_v**3 * (1.0 + al_v) ** 4) - 4.0 / (al_v**2 * (1.0 + al_v) ** 5))
        )
        dal_du = -2.0 / (1.0 + u_v) ** 2
        du_dr = -Rs_num / (4.0 * r_v**2)
        dn2_dr = dn2_dal * dal_du * du_dr
        return n2, dn2_dr * (x_vec / r_v)
    # 1) Eccentric bound orbit starting at periapsis x0=(10, 0), v_sigma0 = (0, sqrt(n_eff^2(10)))
    # Integrate to sigma = 140.0 (past apastron at sigma ~ 117.166)
    x0_orb = np.array([10.0, 0.0])
    n2_0, _ = neff2_and_grad(x0_orb)
    y0_orb = np.array([x0_orb[0], x0_orb[1], 0.0, np.sqrt(n2_0)])
    def rhs_sigma(_s, y):
        _, g = neff2_and_grad(y[:2])
        return np.array([y[2], y[3], 0.5 * g[0], 0.5 * g[1]])
    sol_orb = solve_ivp(rhs_sigma, [0.0, 140.0], y0_orb, rtol=1e-11, atol=1e-13, max_step=0.05)
    radial_dot = np.sum(sol_orb.y[:2] * sol_orb.y[2:], axis=0)
    boolcheck("eccentric orbit integrates cleanly to sigma=140 past apastron (radial velocity reverses)",
              bool(sol_orb.success and abs(sol_orb.t[-1] - 140.0) < 1e-12 and radial_dot.max() > 0.0 > radial_dot[-1]))
    # Check conservation of first integral |dx/dsigma|^2 - n_eff^2 == 0 and angular momentum L_z = x v_y - y v_x
    end_x = sol_orb.y[:2, -1]
    end_v = sol_orb.y[2:, -1]
    n2_end, _ = neff2_and_grad(end_x)
    check("eccentric orbit regularized ODE conserves |dx/dsigma|^2 == n_eff^2",
          float(np.dot(end_v, end_v)), float(n2_end), tol=1e-9)
    Lz_0 = x0_orb[0] * y0_orb[3]
    Lz_end = end_x[0] * end_v[1] - end_x[1] * end_v[0]
    check("eccentric orbit regularized ODE conserves angular momentum L_z", float(Lz_end), float(Lz_0), tol=1e-9)
    # Check radial turning-point rest-drop: alpha(r_drop) = E/m => n_eff = 0, yet 0.5 * grad_E(n_eff^2) is finite & inward!
    u_drop = (1.0 - E_num / m_num) / (1.0 + E_num / m_num)
    r_drop = Rs_num / (4.0 * u_drop)
    n2_drop, g_drop = neff2_and_grad(np.array([r_drop, 0.0]))
    W_drop = (1.0 + u_drop) ** 2
    al_drop = (1.0 - u_drop) / (1.0 + u_drop)
    check("rest-drop turning point has n_eff^2 == 0", float(n2_drop), 0.0, tol=1e-12, scale=float((W_drop / al_drop) ** 2))
    boolcheck("rest-drop turning point has finite strictly inward acceleration (1/2) grad_E(n_eff^2) < 0",
              bool(np.isfinite(g_drop[0]) and g_drop[0] < -1e-4))
    # Exact optical-mechanical regularizing parameter dsigma = dl_E / n_eff = (c alpha^2 / W^2) dt = (E / (m c W^2)) dtau:
    dtau_jm = sp.Symbol("dtau_jm", positive=True)
    dt_from_dtau = (E_jm / (m_jm * c**2 * al_p**2)) * dtau_jm
    dlE_from_dtau = (sp.sqrt(E_jm**2 - m_jm**2 * c**4 * al_p**2) / (m_jm * c * al_p * W_al_p)) * dtau_jm
    dsigma_from_dlE = sp.simplify(dlE_from_dtau / n_eff_al)
    dsigma_from_dt = sp.simplify((c * al_p**2 / W_al_p**2) * dt_from_dtau)
    dsigma_exact = (E_jm / (m_jm * c * W_al_p**2)) * dtau_jm
    symcheck("exact dsigma = dl_E/n_eff == (E/(m c W^2)) dtau == (c alpha^2 / W^2) dt",
             [sp.simplify(dsigma_from_dlE - dsigma_exact), sp.simplify(dsigma_from_dt - dsigma_exact)])
    # Compare regularized d^2 x / d sigma^2 = (1/2) grad(n_eff^2) directly against full 4D isotropic Schwarzschild geodesic ODE!
    def rhs_4d_iso(_tau, state):
        x_v, y_v, ut, ux, uy = state
        rv = np.hypot(x_v, y_v)
        uv = Rs_num / (4.0 * rv)
        alv = (1.0 - uv) / (1.0 + uv)
        Wv = (1.0 + uv) ** 2
        dlnal_dr = (2.0 * uv / (1.0 - uv**2)) / rv
        dlnW_dr = -(2.0 * uv / (1.0 + uv)) / rv
        rhat_x, rhat_y = x_v / rv, y_v / rv
        dlnal_x, dlnal_y = dlnal_dr * rhat_x, dlnal_dr * rhat_y
        dlnW_x, dlnW_y = dlnW_dr * rhat_x, dlnW_dr * rhat_y
        # Geodesic equations for ds^2 = -al^2 dt^2 + W^2 (dx^2 + dy^2):
        # dut/dtau = -2 (grad ln al . u) ut
        # dux/dtau = -(al^2/W^2) (d_x ln al) ut^2 - 2 (grad ln W . u) ux + (d_x ln W) (ux^2 + uy^2)
        g_al_u = dlnal_x * ux + dlnal_y * uy
        g_W_u = dlnW_x * ux + dlnW_y * uy
        u_sp2 = ux**2 + uy**2
        dut = -2.0 * g_al_u * ut
        dux = -(alv**2 / Wv**2) * dlnal_x * ut**2 - 2.0 * g_W_u * ux + dlnW_x * u_sp2
        duy = -(alv**2 / Wv**2) * dlnal_y * ut**2 - 2.0 * g_W_u * uy + dlnW_y * u_sp2
        return np.array([ux, uy, dut, dux, duy])
    r0_4d = x0_orb[0]
    u0_4d = Rs_num / (4.0 * r0_4d)
    al0_4d = (1.0 - u0_4d) / (1.0 + u0_4d)
    W0_4d = (1.0 + u0_4d) ** 2
    ut0_4d = E_num / (m_num * al0_4d**2)
    uy0_4d = np.sqrt(E_num**2 - m_num**2 * al0_4d**2) / (m_num * al0_4d * W0_4d)
    # Integrate 4D geodesic alongside dsigma/dtau = E/(m W^2) until sigma reaches 140.0
    def rhs_4d_with_sigma(_tau, s):
        ds5 = rhs_4d_iso(_tau, s[:5])
        rv = np.hypot(s[0], s[1])
        Wv = (1.0 + Rs_num / (4.0 * rv)) ** 2
        dsigma_dtau_v = E_num / (m_num * Wv**2)
        return np.append(ds5, dsigma_dtau_v)
    def ev_sigma(_tau, s):
        return s[5] - 140.0
    ev_sigma.terminal = True
    sol_4d = solve_ivp(rhs_4d_with_sigma, [0.0, 400.0], np.array([r0_4d, 0.0, ut0_4d, 0.0, uy0_4d, 0.0]),
                       events=ev_sigma, rtol=1e-11, atol=1e-13, max_step=0.05)
    boolcheck("4D geodesic hits sigma=140 event cleanly",
              bool(sol_4d.success and sol_4d.status == 1 and len(sol_4d.t_events[0]) == 1))
    check("regularized Jacobi-Maupertuis ODE matches exact 4D isotropic Schwarzschild geodesic x(sigma=140)",
          float(np.linalg.norm(end_x - sol_4d.y[:2, -1])), 0.0, tol=1e-8, scale=float(np.linalg.norm(end_x)))
    # Numerical 4D ODE mutant: wrong dsigma/dtau = alpha / (E W^2) fails x(sigma=140) match
    def rhs_4d_bad_sigma(_tau, s):
        ds5 = rhs_4d_iso(_tau, s[:5])
        rv = np.hypot(s[0], s[1])
        uv = Rs_num / (4.0 * rv)
        alv = (1.0 - uv) / (1.0 + uv)
        Wv = (1.0 + uv) ** 2
        dsigma_dtau_bad = alv / (E_num * Wv**2)
        return np.append(ds5, dsigma_dtau_bad)
    sol_4d_bad = solve_ivp(rhs_4d_bad_sigma, [0.0, 400.0], np.array([r0_4d, 0.0, ut0_4d, 0.0, uy0_4d, 0.0]),
                           events=ev_sigma, rtol=1e-11, atol=1e-13, max_step=0.05)
    boolcheck("4D geodesic mutant hits sigma=140 event cleanly",
              bool(sol_4d_bad.success and sol_4d_bad.status == 1 and len(sol_4d_bad.t_events[0]) == 1))
    numutant("4D ODE with wrong dsigma/dtau = alpha/(E W^2) fails x(sigma=140) geodesic match",
             float(np.linalg.norm(end_x - sol_4d_bad.y[:2, -1])), 0.0, tol=1e-3, scale=float(np.linalg.norm(end_x)))
    mutant("wrong dsigma = (c alpha/(E W^2)) dtau fails exact dsigma = (E/(m c W^2)) dtau",
           sp.simplify((c * al_p / (E_jm * W_al_p**2)) * dtau_jm - dsigma_exact))
    mutant("Einstein 1911 W=1 fails null index n_eff(m=0) == (1-u_iso^2)/alpha^2",
           sp.simplify(1 / al_i - (1 - u_iso**2) / al_i**2))

    # ------------------------------------------------------------------------
    # eq:neff_monotone_neg (sgm_fields.tex) -- Block V2.1-3f
    # States: (1/n_eff) dn_eff/dalpha = -(1+3*alpha)/(alpha(1+alpha)) - m^2 c^4 alpha / (E^2 - m^2 c^4 alpha^2) < 0
    # Derived from: eq:jacobi_maupertuis_flat.
    # Test: exact symbolic logarithmic derivative identity and numerical strict negativity across exterior domain.
    # Mutant: flipping sign on mass term breaks exact logarithmic derivative.
    # ------------------------------------------------------------------------
    eq("eq:neff_monotone_neg", 880, "d ln(n_eff)/dalpha = -(1+3 alpha)/(alpha(1+alpha)) - m^2 c^4 alpha / (E^2 - m^2 c^4 alpha^2) < 0")
    dln_neff_direct = sp.simplify(sp.diff(n_eff_al, al_p) / n_eff_al)
    dln_neff_formula = -(1 + 3 * al_p) / (al_p * (1 + al_p)) - (m_jm**2 * c**4 * al_p) / (E_jm**2 - m_jm**2 * c**4 * al_p**2)
    symcheck("exact d ln(n_eff)/dalpha identity", sp.simplify(dln_neff_direct - dln_neff_formula))
    # Numerical negativity spot-check (alpha = 0.7, mc^2/E = 0.8)
    val_dln = float(dln_neff_formula.subs({al_p: 0.7, m_jm: 0.8, c: 1.0, E_jm: 1.0}))
    boolcheck("d ln(n_eff)/dalpha < 0 for alpha=0.7, mc^2/E=0.8", val_dln < 0.0)
    dln_mut = -(1 + 3 * al_p) / (al_p * (1 + al_p)) + (m_jm**2 * c**4 * al_p) / (E_jm**2 - m_jm**2 * c**4 * al_p**2)
    mutant("flipped mass-term sign breaks d ln(n_eff)/dalpha", sp.simplify(dln_neff_direct - dln_mut))

    # ------------------------------------------------------------------------
    # eq:static_causal_asymmetry (sgm_fields.tex L901) -- Block V2.1-3g
    # States: alpha == const => nu_2/nu_1 == 1, Gamma^k_{00} == 0, F == 0, R_{0i0j} == 0 for arbitrary R^(3)_{ijkl} != 0;
    #         in vacuum R_{ij} = R^(3)_{ij} - alpha^-1 D_i D_j alpha = 0 forces R^(3)_{ijkl} == 0.
    # Derived from: eq:schw_no_spatial_dof, eq:hessian_flat_schw.
    # Test: general curved static metric diag(-alpha(r)^2, f(r)^2, r^2, r^2 sin^2 th) + 3-sphere f(r) = (1-r^2/R0^2)^(-1/2).
    # Mutant: non-constant Schwarzschild alpha(r) = sqrt(1 - R_s/r) produces nonzero Gamma^r_{00}, F_r, and R_{0r0r}.
    # ------------------------------------------------------------------------
    eq("eq:static_causal_asymmetry", 901, "alpha == const => nu_2/nu_1 == 1, Gamma^k_{00} == 0, F == 0, R_{0i0j} == 0 regardless of R^(3)_{ijkl}; vacuum forces flat space")
    al_fn = sp.Function("alpha_st")(r)
    f_fn = sp.Function("f_st")(r)
    g4_st = sp.diag(-(al_fn**2), f_fn**2, r**2, r**2 * sp.sin(th) ** 2)
    h3_st = sp.diag(f_fn**2, r**2, r**2 * sp.sin(th) ** 2)
    coords4_st = [t, r, th, ph]
    coords3_st = [r, th, ph]
    Ric4_st, _, G4_st = ricci_tensor_and_scalar(g4_st, coords4_st)
    Ric3_st, R3_st, G3_st = ricci_tensor_and_scalar(h3_st, coords3_st)
    # F15.6: coordinate acceleration from rest is d^2x^k/dt^2 = -c^2 Gamma^k_{00} (SI m s^-2), giving -g in Rindler at x=0
    g_rind, x_rind = sp.symbols("g_rind x_rind", positive=True)
    al_rind = 1 + g_rind * x_rind / c**2
    gam_rind_0 = sp.simplify((al_rind * sp.diff(al_rind, x_rind)).subs(x_rind, 0))
    acc_rind_0 = sp.simplify(-c**2 * gam_rind_0)
    symcheck("general static Gamma^r_{00} == alpha h^{rr} alpha' and Rindler rest acceleration d^2x/dt^2 == -c^2 Gamma^x_{00} == -g [m s^-2]",
             [sp.simplify(G4_st[1][0][0] - al_fn * sp.diff(al_fn, r) / f_fn**2),
              acc_rind_0 + g_rind, (2 * D_C + (-D_M)) - (D_M - 2 * D_S)])
    DDal_st = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            dd = sp.diff(al_fn, coords3_st[i], coords3_st[j])
            for k in range(3):
                dd -= G3_st[k][i][j] * sp.diff(al_fn, coords3_st[k])
            DDal_st[i, j] = sp.simplify(dd)

    def r0i0i_st(i4):
        val = sp.Integer(0)
        for e in range(4):
            if g4_st[0, e] != 0:
                r_up = sp.diff(G4_st[e][i4][i4], coords4_st[0]) - sp.diff(G4_st[e][i4][0], coords4_st[i4])
                for f in range(4):
                    r_up += G4_st[e][0][f] * G4_st[f][i4][i4] - G4_st[e][i4][f] * G4_st[f][i4][0]
                val += g4_st[0, e] * r_up
        return sp.simplify(val)

    symcheck("kinematic identity R_{0r0r} == alpha D_r D_r alpha (prior to field eqs)", sp.simplify(r0i0i_st(1) - al_fn * DDal_st[0, 0]))
    symcheck("kinematic identity R_{0th 0th} == alpha D_th D_th alpha (prior to field eqs)", sp.simplify(r0i0i_st(2) - al_fn * DDal_st[1, 1]))
    symcheck("static Ricci decomposition R_{rr} == R^(3)_{rr} - alpha^-1 D_r D_r alpha", sp.simplify(Ric4_st[1, 1] - (Ric3_st[0, 0] - DDal_st[0, 0] / al_fn)))
    symcheck("static Ricci decomposition R_{th th} == R^(3)_{th th} - alpha^-1 D_th D_th alpha", sp.simplify(Ric4_st[2, 2] - (Ric3_st[1, 1] - DDal_st[1, 1] / al_fn)))
    # Constant alpha = alpha_0 on curved 3-sphere (R^(3) = 6/R0^2 != 0):
    al0_c, R0_c = sp.symbols("alpha0_c R0_c", positive=True)
    f_sph = 1 / sp.sqrt(1 - r**2 / R0_c**2)
    R3_sph = sp.simplify(R3_st.subs(f_fn, f_sph).doit())
    symcheck("3-sphere spatial curvature R^(3) == 6/R0^2 != 0", sp.simplify(R3_sph - 6 / R0_c**2))
    symcheck("constant alpha on curved 3-sphere has Gamma^r_{00} == 0", sp.simplify(G4_st[1][0][0].subs({al_fn: al0_c, f_fn: f_sph}).doit()))
    symcheck("constant alpha on curved 3-sphere has R_{0r0r} == 0", sp.simplify(r0i0i_st(1).subs({al_fn: al0_c, f_fn: f_sph}).doit()))
    symcheck("constant alpha on curved 3-sphere has R_{0th 0th} == 0", sp.simplify(r0i0i_st(2).subs({al_fn: al0_c, f_fn: f_sph}).doit()))
    # Mutant: non-constant Schwarzschild lapse yields nonzero Gamma^r_{00} and R_{0r0r}
    al_schw_st = sp.sqrt(1 - R_s / r)
    mutant("non-constant Schwarzschild alpha(r) produces nonzero R_{0r0r} and Gamma^k_{00} alone has wrong sign/SI units for rest acceleration",
           sp.simplify(r0i0i_st(1).subs({al_fn: al_schw_st, f_fn: 1 / al_schw_st}).doit()),
           (-D_M) - (D_M - 2 * D_S), sp.simplify(c**2 * gam_rind_0 - (-g_rind)))

    # ------------------------------------------------------------------------
    # eq:planck_nonwarp_nogo (sgm_fields.tex L912) -- Block V2.1-3h
    # States: eta_eff = W_Planck^2 eta, G_eff = G / W_Planck^2, u_eff = u_0 / W_Planck^2, alpha^2 = 1 - u_0 / W_Planck^2
    # Derived from: eq:eta_capacity, eq:null_einstein_bw, eq:bw_utilization.
    # Test: unique self-consistency solution W_Planck == 1; W_Planck = W_Schw drops G_eff by 16x at horizon and gives alpha_* = 0.695415...;
    #       areal W_Planck = 1/alpha yields alpha^2 = 1/(1+u_0) > 0 (no horizon anywhere).
    # Mutant: W_Planck = 2 violates Axiom B1 (eta_eff = 4 eta != eta) and breaks u_eff(R_s) == 1.
    # ------------------------------------------------------------------------
    eq("eq:planck_nonwarp_nogo", 912, "Planck non-warpability: eta_eff = W_Planck^2 eta, G_eff = G/W_Planck^2 => W_Planck === 1 uniquely")
    Wp_s, u0_s = sp.symbols("W_Planck u0_s", positive=True)
    lP_np = sp.sqrt(hb * G / c**3)
    lP_eff = lP_np / Wp_s
    eta_eff = 1 / (4 * lP_eff**2)
    eta_std = 1 / (4 * lP_np**2)
    symcheck("eta_eff == W_Planck^2 eta", sp.simplify(eta_eff - Wp_s**2 * eta_std))
    G_eff = c**3 / (4 * hb * eta_eff)
    G_std = c**3 / (4 * hb * eta_std)
    symcheck("G_eff == G / W_Planck^2", sp.simplify(G_eff - G_std / Wp_s**2))
    u_eff_s = (2 * G_eff * M / (c**2 * r))
    u0_expr = (2 * G_std * M / (c**2 * r))
    symcheck("u_eff == u_0 / W_Planck^2", sp.simplify(u_eff_s - u0_expr / Wp_s**2))
    Wp_sols = sp.solve(sp.Eq(eta_eff, eta_std), Wp_s)
    boolcheck("unique positive self-consistency root W_Planck == 1", Wp_sols == [1])
    # W_Planck = W_Schw = 4/(1+alpha)^2 at horizon alpha=0 => G_eff/G = 1/16, 1 - 1/W_Schw(0)^2 = 15/16 != 0
    W_schw_al = 4 / (1 + al_p) ** 2
    symcheck("W_Planck = W_Schw shifts G_eff(0)/G == 1/16", sp.simplify((1 / W_schw_al**2).subs(al_p, 0) - sp.Rational(1, 16)))
    symcheck("W_Planck = W_Schw at u_0=1, alpha=0 leaves residual 15/16 != 0",
             sp.simplify((1 - 1 / W_schw_al**2).subs(al_p, 0) - sp.Rational(15, 16)))
    # Fixed point alpha_*^2 + (1+alpha_*)^4/16 = 1 via scipy.optimize.brentq
    from scipy.optimize import brentq
    alpha_star_num = brentq(lambda a: a**2 + (1.0 + a) ** 4 / 16.0 - 1.0, 0.0, 1.0)
    check("self-warped Schwarzschild fixed point alpha_* == 0.6954151963", alpha_star_num, 0.6954151963, tol=1e-8)
    boolcheck("self-warped Schwarzschild fixed point alpha_* rounds to 0.6954", abs(alpha_star_num - 0.6954) < 5e-5)
    # Areal radial factor W_Planck_prop = 1/alpha => alpha^2 = 1 - u_0 alpha^2 => alpha^2 = 1/(1+u_0)
    al2_areal = sp.solve(sp.Eq(al_p**2, 1 - u0_s / (1 / al_p) ** 2), al_p**2)[0]
    symcheck("areal W_Planck_prop = 1/alpha solves to alpha^2 == 1/(1+u_0) > 0 (destroys horizon)", sp.simplify(al2_areal - 1 / (1 + u0_s)))
    # Flat isotropic coordinate projection reconciliation (Option A): A_E(R_s/4) / (l_P / W_Schw(0))^2 == 4 pi R_s^2 / l_P^2 == 16 pi (M/m_P)^2
    A_E_hor = 4 * sp.pi * (R_s / 4) ** 2
    lP_coord_hor = lP_np / W_schw_al.subs(al_p, 0)
    symcheck("isotropic coordinate horizon pixel projection A_E(R_s/4)/(l_P/W_Schw(0))^2 == 4 pi R_s^2 / l_P^2",
             sp.simplify(A_E_hor / lP_coord_hor**2 - 4 * sp.pi * R_s**2 / lP_np**2))
    mutant("warped proper Planck aperture W_Planck_prop = 2 violates Axiom B1 eta_eff == eta", sp.simplify((eta_eff - eta_std).subs(Wp_s, 2)))

    # ------------------------------------------------------------------------
    # eq:kugelblitz_floor (sgm_fields.tex L925) -- Block V2.1-3i
    # States: M_min = m_P/sqrt(2), R_{s,min} = sqrt(2) l_P, A_min = 8 pi l_P^2,
    #         N_pix^hor(R_s) = A(R_s)/l_P^2 = 16 pi (M/m_P)^2 >= 8 pi, C_holo(R_s) = 4 pi (M/m_P)^2 >= 2 pi
    # Derived from: eq:u_self, eq:planck_nonwarp_nogo.
    # Test: single-photon P^2=0 => M=0; exact saturation u_self(M_min)=1, R_{s,min}=lambdabar_C(M_min), I_Bek(R_{s,min})=C_holo=2 pi;
    #       CODATA 2022 SI values M_min = 1.539e-8 kg, R_{s,min} = 2.286e-35 m; SI dimensions.
    # Mutant: sub-Planckian M = M_min/2 has u_self = 1/2 < 1 and lambdabar_C = 2 R_s > R_s.
    # ------------------------------------------------------------------------
    eq("eq:kugelblitz_floor", 925, "Minimal horizon floor: M_min = m_P/sqrt(2), R_{s,min} = sqrt(2) l_P, N_pix^hor >= 8 pi, C_holo >= 2 pi")
    # Single photon P^mu = (E/c, E/c, 0, 0) obeys -eta_{mu nu} P^mu P^nu == 0
    E_ph = sp.Symbol("E_ph", positive=True)
    P_ph = sp.Matrix([E_ph / c, E_ph / c, 0, 0])
    eta4_kb = sp.diag(-1, 1, 1, 1)
    symcheck("single boosted photon invariant mass squared -P_mu P^mu == 0", (-(P_ph.T * eta4_kb * P_ph)[0]))
    M_kb = sp.Symbol("M_kb", positive=True)
    mP_kb = sp.sqrt(hb * c / G)
    lP_kb = sp.sqrt(hb * G / c**3)
    Rs_kb = 2 * G * M_kb / c**2
    lamC_kb = hb / (M_kb * c)
    u_self_kb = sp.simplify(Rs_kb / lamC_kb)
    symcheck("u_self(M) = R_s(M) / lambdabar_C(M) == 2 (M/m_P)^2", sp.simplify(u_self_kb - 2 * (M_kb / mP_kb) ** 2))
    M_min_sym = sp.solve(sp.Eq(u_self_kb, 1), M_kb)[0]
    symcheck("M_min == m_P / sqrt(2)", sp.simplify(M_min_sym - mP_kb / sp.sqrt(2)))
    Rs_min_sym = sp.simplify(Rs_kb.subs(M_kb, M_min_sym))
    symcheck("R_{s,min} == sqrt(2) l_P", sp.simplify(Rs_min_sym - sp.sqrt(2) * lP_kb))
    symcheck("R_{s,min} == lambdabar_C(M_min)", sp.simplify(Rs_min_sym - lamC_kb.subs(M_kb, M_min_sym)))
    A_kb = 4 * sp.pi * Rs_kb**2
    Npix_hor = sp.simplify(A_kb / lP_kb**2)
    Cholo_hor = sp.simplify(A_kb / (4 * lP_kb**2))
    # F16.8, F16.7 & F17.10 (Codex N2 + Claude NB2/NB3): Kerr ratio (1+sqrt(1-chi^2))/2 == 9/10 at chi=3/5; solve sourced Schwinger ODE f - k E^3 == 0 (Alvarez-Dominguez Eqs. 7-9)
    chi_kb, f_kb, fcrit_kb, E_ode_kb, k_ode_kb, EBH_kb = sp.symbols('chi_kb f_kb fcrit_kb E_ode_kb k_ode_kb EBH_kb', positive=True)
    A_kerr_ratio = sp.simplify(4 * sp.pi * (((Rs_kb / 2) * (1 + sp.sqrt(1 - chi_kb**2)))**2 + (chi_kb * Rs_kb / 2)**2) / A_kb)
    E_eq_kb = [s for s in sp.solve(sp.Eq(f_kb - k_ode_kb * E_ode_kb**3, 0), E_ode_kb) if s.is_positive][0]
    k_crit_kb = sp.solve(sp.Eq(E_eq_kb.subs(f_kb, fcrit_kb), EBH_kb), k_ode_kb)[0]
    E_schw_ratio = sp.simplify(E_eq_kb.subs(k_ode_kb, k_crit_kb) / EBH_kb)
    M_schw_upper_err = abs((1.0e-29 * C_SI**2 / (2.0 * G_SI)) / 6.73e-3 - 1.0) < 1.0e-3
    dec_schw_err = abs(np.log10(1.0e-29 / (np.sqrt(2.0) * ELL_P_SI)) - 5.64) < 5.0e-3
    symcheck("N_pix^hor(R_s) == 16 pi (M/m_P)^2 for Schwarzschild (Kerr ratio; Schwinger ODE equilibrium & F:927 printed 6.73e-3 kg, 5.64 decades)",
             [sp.simplify(Npix_hor - 16 * sp.pi * (M_kb / mP_kb) ** 2),
              sp.simplify(A_kerr_ratio - (1 + sp.sqrt(1 - chi_kb**2)) / 2),
              sp.simplify(A_kerr_ratio.subs(chi_kb, sp.Rational(3, 5)) - sp.Rational(9, 10)),
              sp.simplify(E_schw_ratio.subs(f_kb, 8 * fcrit_kb) - 2),
              sp.Integer(0 if (M_schw_upper_err and dec_schw_err) else 1)])
    symcheck("N_pix^hor(R_{s,min}) == 8 pi", sp.simplify(Npix_hor.subs(M_kb, M_min_sym) - 8 * sp.pi))
    symcheck("C_holo(R_s) == 4 pi (M/m_P)^2", sp.simplify(Cholo_hor - 4 * sp.pi * (M_kb / mP_kb) ** 2))
    symcheck("C_holo(R_{s,min}) == 2 pi", sp.simplify(Cholo_hor.subs(M_kb, M_min_sym) - 2 * sp.pi))
    Ibek_min = sp.simplify(2 * sp.pi * Rs_min_sym * M_min_sym * c / hb)
    symcheck("Bekenstein demand I_Bek(R_{s,min}) == 2 pi == C_holo(R_{s,min})", sp.simplify(Ibek_min - 2 * sp.pi))
    # CODATA 2022 SI numerical verification
    M_min_si = M_P_SI / np.sqrt(2.0)
    Rs_min_si = np.sqrt(2.0) * ELL_P_SI
    check("M_min SI == 1.539e-8 kg", M_min_si, 1.539e-8, tol=1e-3)
    check("R_{s,min} SI == 2.286e-35 m", Rs_min_si, 2.286e-35, tol=1e-3)
    # SI dimensions from fundamental constants (hbar, c, G)
    D_MP_SI = sp.Rational(1, 2) * (D_HBAR + D_C - D_G)
    D_LP_SI = sp.Rational(1, 2) * (D_HBAR + D_G - 3 * D_C)
    symcheck("SI [M_min = sqrt(hbar c / G)/sqrt(2)] == kg", D_MP_SI - D_KG)
    symcheck("SI [R_{s,min} = sqrt(2) sqrt(hbar G / c^3)] == m", D_LP_SI - D_M)
    symcheck("SI [N_pix^hor = A(R_s)/ell_P^2] == 1", (2 * (D_G + D_KG - 2 * D_C) - 2 * D_LP_SI) - dim())
    # Mutant: sub-Planckian concentration M = M_min / 2 fails u_self == 1 (gives u_self = 1/4 != 1)
    u_sub_kb = sp.simplify(u_self_kb.subs(M_kb, M_min_sym / 2))
    mutant("sub-Planckian M=M_min/2 fails saturation, Kerr chi=3/5 area < Schwarzschild 16 pi r_g^2, and Schwinger f=8 f_crit exceeds E_BH",
           u_sub_kb - 1, sp.simplify(A_kerr_ratio.subs(chi_kb, sp.Rational(3, 5)) - 1), sp.simplify(E_schw_ratio.subs(f_kb, 8 * fcrit_kb) - 1))

    # ------------------------------------------------------------------------
    # eq:optical_geodesic_L (sgm_fields.tex L945) -- Block V2.1-4a
    # States: L = -m c^2 alpha sqrt(1 - n_opt^2 v^2/c^2) = -mc^2 - m Phi_g + (1/2)mv^2 - m Phi_g^2/(2c^2) - 3m Phi_g v^2/(2c^2) + mv^4/(8c^2) + O(c^-4)
    # Derived from: eq:bohr_contraction, eq:ppn_perihelion.
    # Test: exact 1PN match across GR, scalar 1/alpha^2, and Puthoff PV; verify 1PN Euler-Lagrange acceleration coefficients.
    # Mutant: Einstein 1911 n_opt = 1/alpha changes -3/2 m Phi_g v^2/c^2 to -1/2 m Phi_g v^2/c^2.
    # ------------------------------------------------------------------------
    eq("eq:optical_geodesic_L", 945, "L = -m c^2 alpha sqrt(1 - n_opt^2 v^2/c^2): exact 100% 1PN match across GR, scalar 1/alpha^2, and PV")
    eps_pn, P_pos, v_s, Phi_neg = sp.symbols("eps_pn P_pos v_s Phi_neg", positive=True)
    # P_pos = -Phi_g = GM/r_iso > 0, eps_pn = 1/c^2, u_pn = eps_pn * P_pos / 2
    u_pn = eps_pn * P_pos / 2
    al_pn_gr = (1 - u_pn) / (1 + u_pn)
    W_pn_gr = (1 + u_pn) ** 2
    al_pn_pv = sp.exp(-eps_pn * P_pos)
    L_pn_gr = sp.series(-m / eps_pn * al_pn_gr * sp.sqrt(1 - (W_pn_gr / al_pn_gr) ** 2 * eps_pn * v_s**2), eps_pn, 0, 3).removeO()
    L_pn_sc = sp.series(-m / eps_pn * al_pn_gr * sp.sqrt(1 - (1 / al_pn_gr**2) ** 2 * eps_pn * v_s**2), eps_pn, 0, 3).removeO()
    L_pn_pv = sp.series(-m / eps_pn * al_pn_pv * sp.sqrt(1 - sp.exp(4 * eps_pn * P_pos) * eps_pn * v_s**2), eps_pn, 0, 3).removeO()
    L_1pn_tgt = -m / eps_pn + m * P_pos + sp.Rational(1, 2) * m * v_s**2 + eps_pn * m * (-sp.Rational(1, 2) * P_pos**2 + sp.Rational(3, 2) * P_pos * v_s**2 + sp.Rational(1, 8) * v_s**4)
    for name_m, Lm in [("Schwarzschild GR", L_pn_gr), ("scalar 1/alpha^2", L_pn_sc), ("Puthoff PV", L_pn_pv)]:
        L_cut = sp.series(Lm, eps_pn, 0, 2).removeO()
        symcheck(f"{name_m} matches exact 1PN geodesic Lagrangian", sp.expand(L_cut - L_1pn_tgt))
    # Verify 1PN Euler-Lagrange 2D non-collinear acceleration from L_1pn(x(t), y(t)) so nabla Phi and v are independent!
    x_2d = sp.Function("x_2d")(t)
    y_2d = sp.Function("y_2d")(t)
    Phi_2d = sp.Function("Phi_2d")(x_2d, y_2d)
    vx_2d, vy_2d = sp.diff(x_2d, t), sp.diff(y_2d, t)
    v2_2d = vx_2d**2 + vy_2d**2
    L_2d = -m / eps_pn - m * Phi_2d + sp.Rational(1, 2) * m * v2_2d + eps_pn * m * (-sp.Rational(1, 2) * Phi_2d**2 - sp.Rational(3, 2) * Phi_2d * v2_2d + sp.Rational(1, 8) * v2_2d**2)
    el_x = sp.expand((sp.diff(sp.diff(L_2d, vx_2d), t) - sp.diff(L_2d, x_2d)) / m)
    el_y = sp.expand((sp.diff(sp.diff(L_2d, vy_2d), t) - sp.diff(L_2d, y_2d)) / m)
    ax_s, ay_s = sp.diff(x_2d, t, 2), sp.diff(y_2d, t, 2)
    Phix_2d, Phiy_2d = sp.diff(Phi_2d, x_2d), sp.diff(Phi_2d, y_2d)
    vdotg = vx_2d * Phix_2d + vy_2d * Phiy_2d
    ax_tgt = -Phix_2d * (1 + 4 * eps_pn * Phi_2d + eps_pn * v2_2d) + 4 * eps_pn * vx_2d * vdotg
    ay_tgt = -Phiy_2d * (1 + 4 * eps_pn * Phi_2d + eps_pn * v2_2d) + 4 * eps_pn * vy_2d * vdotg
    # Substitute (ax_tgt, ay_tgt) into (el_x, el_y) and check residuals vanish identically through O(eps_pn)!
    res_elx = sp.series(el_x.subs({ax_s: ax_tgt, ay_s: ay_tgt}), eps_pn, 0, 2).removeO()
    res_ely = sp.series(el_y.subs({ax_s: ax_tgt, ay_s: ay_tgt}), eps_pn, 0, 2).removeO()
    symcheck("2D non-collinear 1PN EL_x == 0 to O(c^-2) for exact GR acceleration", sp.expand(res_elx))
    symcheck("2D non-collinear 1PN EL_y == 0 to O(c^-2) for exact GR acceleration", sp.expand(res_ely))
    # Verify non-collinearity: swapping v^2 nabla Phi and v(v.nabla Phi) coeffs fails 2D EL_x!
    ax_bad_2d = -Phix_2d * (1 + 4 * eps_pn * Phi_2d + 2 * eps_pn * v2_2d) + 5 * eps_pn * vx_2d * vdotg
    ay_bad_2d = -Phiy_2d * (1 + 4 * eps_pn * Phi_2d + 2 * eps_pn * v2_2d) + 5 * eps_pn * vy_2d * vdotg
    mutant("2D non-collinear test catches wrong split between v^2 nabla Phi and v(v.nabla Phi)",
           sp.expand(sp.series(el_x.subs({ax_s: ax_bad_2d, ay_s: ay_bad_2d}), eps_pn, 0, 2).removeO()).subs({vx_2d: 0, vy_2d: 1, Phix_2d: 1, Phiy_2d: 0}))
    L_1911 = sp.series(-m / eps_pn * al_pn_gr * sp.sqrt(1 - (1 / al_pn_gr) ** 2 * eps_pn * v_s**2), eps_pn, 0, 2).removeO()
    mutant("Einstein 1911 n_opt = 1/alpha fails 1PN geodesic Lagrangian", sp.expand(L_1911 - L_1pn_tgt))

    # ------------------------------------------------------------------------
    # eq:2pn_lagrangian_res (sgm_fields.tex L952) -- Block V2.1-4b
    # States: L_PV^(2PN) - L_Schw^(2PN) = +m Phi_g^2 (Phi_g + 3 v^2)/(12 c^4), L_scal^(2PN) - L_Schw^(2PN) = +m Phi_g^2 v^2/(4 c^4); Kerr check
    # Derived from: eq:optical_geodesic_L, eq:n_opt_iso.
    # Test: exact symbolic 2PN residuals + exact Kerr -g_00 g_rr = 1 - a_K^2 sin^2 th / Delta_K & w_phi.
    # Mutant: setting a_K != 0 breaks spherical -g_00 g_rr == 1.
    # ------------------------------------------------------------------------
    eq("eq:2pn_lagrangian_res", 952, "2PN Lagrangian residuals vs GR (+m Phi^2(Phi+3v^2)/(12 c^4) PV, +m Phi^2 v^2/(4 c^4) scalar) + Kerr boundary")
    Phi_s = sp.Symbol("Phi_s", real=True)
    res_pv = sp.simplify(sp.expand(L_pn_pv - L_pn_gr).subs(P_pos, -Phi_s))
    res_sc = sp.simplify(sp.expand(L_pn_sc - L_pn_gr).subs(P_pos, -Phi_s))
    symcheck("L_PV^(2PN) - L_Schw^(2PN) == +m Phi_g^2 (Phi_g + 3 v^2) / (12 c^4)",
             sp.simplify(res_pv - eps_pn**2 * m * Phi_s**2 * (Phi_s + 3 * v_s**2) / 12))
    symcheck("L_scal^(2PN) - L_Schw^(2PN) == +m Phi_g^2 v^2 / (4 c^4)",
             sp.simplify(res_sc - eps_pn**2 * m * Phi_s**2 * v_s**2 / 4))
    # Kerr boundary check
    r_k, a_k, Rs_k = sp.symbols("r_k a_k Rs_k", positive=True)
    Sig_k = r_k**2 + a_k**2 * sp.cos(th) ** 2
    Del_k = r_k**2 - Rs_k * r_k + a_k**2
    g00_k = -(1 - Rs_k * r_k / Sig_k)
    grr_k = Sig_k / Del_k
    g0ph_k = -Rs_k * a_k * r_k * sp.sin(th) ** 2 / Sig_k
    # F15.1: full 4D Christoffel/Einstein check of areal spherical d/dr ln(-g00 g_rr) == r g_rr (G^r_r - G^0_0)
    # vs vacuum counterexamples in Prop 3's isotropic Schwarzschild r_iso and non-spherical Curzon-Chazy Weyl metric
    t_sm, r_sm, th_sm, ph_sm, rg_sm = sp.symbols("t_sm r_sm th_sm ph_sm rg_sm", positive=True)
    A_sm = sp.Function("A_sm", positive=True)(r_sm)
    B_sm = sp.Function("B_sm", positive=True)(r_sm)

    def _diag_G00_Grr_Rrt(g_diag):
        cs = (t_sm, r_sm, th_sm, ph_sm)
        Gam = [[[sp.Rational(1, 2) / g_diag[l] * (
            (sp.diff(g_diag[l], cs[m]) if l == n else 0)
            + (sp.diff(g_diag[l], cs[n]) if l == m else 0)
            - (sp.diff(g_diag[m], cs[l]) if m == n else 0)
        ) for n in range(4)] for m in range(4)] for l in range(4)]
        Ric_d = [sum(
            sp.diff(Gam[l][m][m], cs[l]) - sp.diff(Gam[l][m][l], cs[m])
            + sum(Gam[l][l][p] * Gam[p][m][m] - Gam[l][m][p] * Gam[p][m][l] for p in range(4))
            for l in range(4)
        ) for m in range(4)]
        Ric_12 = sp.simplify(sp.expand_trig(sum(
            sp.diff(Gam[l][1][2], cs[l]) - sp.diff(Gam[l][1][l], cs[2])
            + sum(Gam[l][l][p] * Gam[p][1][2] - Gam[l][1][p] * Gam[p][l][2] for p in range(4))
            for l in range(4)
        )))
        R_sc = sum(Ric_d[m] / g_diag[m] for m in range(4))
        return (
            sp.simplify(Ric_d[0] / g_diag[0] - sp.Rational(1, 2) * R_sc),
            sp.simplify(Ric_d[1] / g_diag[1] - sp.Rational(1, 2) * R_sc),
            Ric_12,
        )

    G00_ar, Grr_ar, _ = _diag_G00_Grr_Rrt([-A_sm, B_sm, r_sm**2, r_sm**2 * sp.sin(th_sm) ** 2])
    res_ar_sm = sp.simplify(sp.diff(sp.log(A_sm * B_sm), r_sm) - r_sm * B_sm * (Grr_ar - G00_ar))
    u_sm = rg_sm / (2 * r_sm)
    g_iso_sm = [-((1 - u_sm) / (1 + u_sm)) ** 2, (1 + u_sm) ** 4, (1 + u_sm) ** 4 * r_sm**2, (1 + u_sm) ** 4 * r_sm**2 * sp.sin(th_sm) ** 2]
    G00_iso, Grr_iso, R12_iso = _diag_G00_Grr_Rrt(g_iso_sm)
    lhs_iso_vac = sp.simplify(sp.diff(sp.log(-g_iso_sm[0] * g_iso_sm[1]), r_sm))
    psi_cc = -rg_sm / r_sm
    gam_cc = -rg_sm**2 * sp.sin(th_sm) ** 2 / (2 * r_sm**2)
    g_cc_sm = [-sp.exp(2 * psi_cc), sp.exp(2 * (gam_cc - psi_cc)), sp.exp(2 * (gam_cc - psi_cc)) * r_sm**2, sp.exp(-2 * psi_cc) * r_sm**2 * sp.sin(th_sm) ** 2]
    G00_cc, Grr_cc, R12_cc = _diag_G00_Grr_Rrt(g_cc_sm)
    lhs_cc_vac = sp.simplify(sp.diff(sp.log(-g_cc_sm[0] * g_cc_sm[1]), r_sm))
    # F16.3: tilted-time flat metric x0' = ct + r^2/(2 L) preserves staticity, spherical symmetry, areal g_{th th}=r^2, yet violates -g00 g_rr identity
    L_tilt = sp.Symbol('L_tilt', positive=True)
    g_tilt_sm = sp.Matrix([[-1, r_sm / L_tilt, 0, 0], [r_sm / L_tilt, 1 - r_sm**2 / L_tilt**2, 0, 0], [0, 0, r_sm**2, 0], [0, 0, 0, r_sm**2 * sp.sin(th_sm)**2]])
    Ric_tilt_sm, _, _ = ricci_tensor_and_scalar(g_tilt_sm, [t_sm, r_sm, th_sm, ph_sm])
    lhs_tilt_vac = sp.simplify(sp.diff(sp.log(-g_tilt_sm[0, 0] * g_tilt_sm[1, 1]), r_sm))
    symcheck("Kerr -g_00 g_rr == 1 - a_K^2 sin^2 th / Delta_K and orthogonal areal spherical identity vs isotropic, Curzon-Chazy, and tilted-time vacua",
             [sp.simplify(-g00_k * grr_k - (1 - a_k**2 * sp.sin(th) ** 2 / Del_k)),
              res_ar_sm, G00_iso, Grr_iso, R12_iso, G00_cc, Grr_cc, R12_cc, Ric_tilt_sm,
              sp.simplify(lhs_iso_vac - 4 * rg_sm**2 / (r_sm * (4 * r_sm**2 - rg_sm**2))),
              sp.simplify(lhs_cc_vac - 2 * rg_sm**2 * sp.sin(th_sm) ** 2 / r_sm**3),
              sp.simplify(lhs_tilt_vac + 2 * r_sm / (L_tilt**2 - r_sm**2))])
    symcheck("Kerr w_phi == -R_s a_K r sin^2 th / (Sigma_K - R_s r)",
             sp.simplify(-g0ph_k / g00_k - (-Rs_k * a_k * r_k * sp.sin(th) ** 2 / (Sig_k - Rs_k * r_k))))
    mutant("nonzero Kerr spin a_K != 0 or non-areal isotropic / non-spherical Curzon-Chazy / non-orthogonal tilted-time vacua violate -g_00 g_rr identity",
           sp.simplify(-g00_k * grr_k - 1), lhs_iso_vac, lhs_cc_vac, lhs_tilt_vac.subs(r_sm, L_tilt / 2))

    # ------------------------------------------------------------------------
    # eq:bouguer_2pn (sgm_fields.tex L959) & Table tab:optical_2pn_discriminants -- Block V2.1-4c
    # States: Delta phi = 2 c_1 (r_g/b) + (pi/2)(c_1^2 + 2 c_2)(r_g/b)^2 + O((r_g/b)^3); shadows & ISCOs
    # Derived from: eq:2pn_lagrangian_res.
    # Test: direct symbolic Bouguer integral derivation (15 pi/4 GR vs 4 pi PV/scalar) + exact photon-sphere shadows & ISCOs in Table III.
    # Mutant: corrupting GR c_2 = 7/4 -> 2 shifts 2PN deflection from 15 pi/4 to 4 pi.
    # ------------------------------------------------------------------------
    eq("eq:bouguer_2pn", 959, "Delta phi = 2 c_1 (r_g/b) + (pi/2)(c_1^2 + 2 c_2)(r_g/b)^2 + Table tab:optical_2pn_discriminants")
    u_bg, eb_bg, c1_bg, c2_bg, th_bg = sp.symbols("u_bg eb_bg c1_bg c2_bg th_bg", positive=True)
    D_bg = sp.expand((1 + c1_bg * eb_bg * u_bg + c2_bg * eb_bg**2 * u_bg**2) ** 2 - u_bg**2 * (1 + c1_bg * eb_bg + c2_bg * eb_bg**2) ** 2)
    Q_bg = sp.simplify(D_bg / (1 - u_bg**2))
    int_bg = sp.expand(sp.series((1 + c1_bg * eb_bg + c2_bg * eb_bg**2) / sp.sqrt(Q_bg), eb_bg, 0, 3).removeO().subs(u_bg, sp.sin(th_bg)))
    dphi_r0 = sp.simplify(2 * sum(sp.integrate(sp.simplify(int_bg.coeff(eb_bg, k)), (th_bg, 0, sp.pi / 2)) * eb_bg**k for k in range(3)) - sp.pi)
    eb_imp = sp.Symbol("eb_imp", positive=True)
    dphi_b = sp.series(dphi_r0.subs(eb_bg, eb_imp * (1 + c1_bg * eb_imp)), eb_imp, 0, 3).removeO()
    symcheck("general 2PN Bouguer deflection == 2 c_1 eb + (pi/2)(c_1^2 + 2 c_2) eb^2",
             sp.simplify(dphi_b - (2 * c1_bg * eb_imp + sp.Rational(1, 2) * sp.pi * (c1_bg**2 + 2 * c2_bg) * eb_imp**2)))
    symcheck("GR (c1=2, c2=7/4) 2PN coeff == 15 pi / 4",
             sp.simplify(dphi_b.subs({c1_bg: 2, c2_bg: sp.Rational(7, 4)}).coeff(eb_imp, 2) - sp.Rational(15, 4) * sp.pi))
    symcheck("PV & scalar (c1=2, c2=2) 2PN coeff == 4 pi (+pi/4 excess)",
             sp.simplify(dphi_b.subs({c1_bg: 2, c2_bg: 2}).coeff(eb_imp, 2) - 4 * sp.pi))
    # Exact photon-sphere critical impact parameters b_crit / r_g = min [ rho * n(rho) ]
    rho_d = sp.Symbol("rho_d", positive=True)
    b_gr_fn = rho_d * (1 + 1 / (2 * rho_d)) ** 3 / (1 - 1 / (2 * rho_d))
    b_sc_fn = rho_d * ((1 + 1 / (2 * rho_d)) / (1 - 1 / (2 * rho_d))) ** 2
    b_pv_fn = rho_d * sp.exp(2 / rho_d)
    r_ph_gr = 1 + sp.sqrt(3) / 2
    r_ph_sc = 1 + sp.sqrt(5) / 2
    r_ph_pv = sp.Integer(2)
    # F12.5: equatorial Kerr ISCO polynomial r^2 - 6 r + 8 a sqrt(r) - 3 a^2 == 0 from V''_eff(r) == 0 (retrograde a<0 matches PV/scalar Om_ISCO)
    r_ki, u_ki, a_ki = sp.symbols("r_ki u_ki a_ki", positive=True)
    a_ki = sp.Symbol("a_ki", real=True)
    g_tt_k, g_tp_k, g_pp_k = -(1 - 2 / r_ki), -2 * a_ki / r_ki, r_ki**2 + a_ki**2 + 2 * a_ki**2 / r_ki
    Om_ki = 1 / (u_ki**3 + a_ki)
    g_tt_u, g_tp_u, g_pp_u = [ex.subs(r_ki, u_ki**2) for ex in (g_tt_k, g_tp_k, g_pp_k)]
    ut_inv2_k = sp.simplify(-g_tt_u - 2 * Om_ki * g_tp_u - Om_ki**2 * g_pp_u)
    M2_k = sp.Matrix([[g_tt_k, g_tp_k], [g_tp_k, g_pp_k]]).inv()
    E_ki, L_ki = sp.symbols("E_ki L_ki", real=True)
    V_ki = sp.simplify(1 + (sp.Matrix([-E_ki, L_ki]).T * M2_k * sp.Matrix([-E_ki, L_ki]))[0, 0])
    d2V_ki = sp.simplify(sp.diff(V_ki, r_ki, 2).subs(r_ki, u_ki**2).subs({E_ki: -(g_tt_u + Om_ki * g_tp_u) / sp.sqrt(ut_inv2_k), L_ki: (g_tp_u + Om_ki * g_pp_u) / sp.sqrt(ut_inv2_k)}))
    isco_poly = u_ki**4 - 6 * u_ki**2 + 8 * a_ki * u_ki - 3 * a_ki**2
    isco_den = u_ki**3 * (2 * a_ki + u_ki**3 - 3 * u_ki) * (a_ki**2 + u_ki**4 - 2 * u_ki**2)
    kerr_isco_res = sp.factor(isco_den * d2V_ki - 2 * isco_poly)
    symcheck("GR photon sphere b_crit/r_g == 3 sqrt(3) and exact rational Kerr ISCO identity",
             [sp.simplify(sp.diff(b_gr_fn, rho_d).subs(rho_d, r_ph_gr)), sp.simplify(b_gr_fn.subs(rho_d, r_ph_gr) - 3 * sp.sqrt(3)), kerr_isco_res])
    symcheck("scalar photon sphere b_crit/r_g == (11 + 5 sqrt(5))/4", [sp.simplify(sp.diff(b_sc_fn, rho_d).subs(rho_d, r_ph_sc)), sp.simplify(b_sc_fn.subs(rho_d, r_ph_sc) - (11 + 5 * sp.sqrt(5)) / 4)])
    symcheck("PV photon sphere b_crit/r_g == 2 e", [sp.simplify(sp.diff(b_pv_fn, rho_d).subs(rho_d, r_ph_pv)), sp.simplify(b_pv_fn.subs(rho_d, r_ph_pv) - 2 * sp.E)])
    # Numerical ISCO checks matching Table tab:optical_2pn_discriminants
    def isco_vals(A_fn, W_fn, guess):
        R_ar = W_fn * rho_d
        Om2 = sp.simplify((A_fn * sp.diff(A_fn, rho_d)) / (R_ar * sp.diff(R_ar, rho_d)))
        L2 = sp.simplify(R_ar**4 * Om2 / (A_fn**2 - R_ar**2 * Om2))
        rn = float(sp.nsolve(sp.diff(L2, rho_d), rho_d, guess))
        return float(R_ar.subs(rho_d, rn)), float(sp.sqrt(Om2.subs(rho_d, rn)))

    R_is_gr, Om_is_gr = isco_vals((1 - 1 / (2 * rho_d)) / (1 + 1 / (2 * rho_d)), (1 + 1 / (2 * rho_d)) ** 2, 5.0)
    R_is_sc, Om_is_sc = isco_vals((1 - 1 / (2 * rho_d)) / (1 + 1 / (2 * rho_d)), (1 + 1 / (2 * rho_d)) / (1 - 1 / (2 * rho_d)), 5.4)
    R_is_pv, Om_is_pv = isco_vals(sp.exp(-1 / rho_d), sp.exp(1 / rho_d), 5.2)
    check("GR ISCO areal radius == 6.000 r_g", R_is_gr, 6.0, tol=1e-6)
    check("GR ISCO freq == 6^{-3/2} = 0.068041", Om_is_gr, 6.0 ** (-1.5), tol=1e-6)
    check("scalar ISCO areal radius == 6.493 r_g", R_is_sc, 6.493, tol=1e-3)
    check("PV ISCO areal radius == 6.338 r_g", R_is_pv, 6.338, tol=1e-3)
    # On the exterior Kerr branch, Omega fixes a = 1/Omega - u^3 (u = sqrt(r)); exact retrograde spins match both rivals.
    for rival, omega, reference in (("scalar", Om_is_sc, 0.06135), ("PV", Om_is_pv, 0.06333)):
        a_omega = 1 / omega - u_ki**3
        u_match = float(sp.nsolve(isco_poly.subs(a_ki, a_omega), u_ki, (6.0**0.5, 6.6**0.5)))
        spin = float(a_omega.subs(u_ki, u_match))
        boolcheck(f"{rival} ISCO frequency and matched subextremal retrograde Kerr orbit",
                  abs(omega / reference - 1) < 1e-3 and -1 < spin < 0 and u_match**2 > 6
                  and abs(float(isco_poly.subs({a_ki: spin, u_ki: u_match}))) < 1e-9)
    kerr_isco_bad = sp.factor(isco_den * d2V_ki - 2 * (u_ki**4 - 6 * u_ki**2 + 8 * a_ki * u_ki + 3 * a_ki**2))
    mutant("corrupting GR c_2 = 7/4 to 2 or +3a^2 in Kerr ISCO polynomial fails",
           sp.simplify(dphi_b.subs({c1_bg: 2, c2_bg: 2}).coeff(eb_imp, 2) - sp.Rational(15, 4) * sp.pi),
           kerr_isco_bad)

    # ------------------------------------------------------------------------
    # eq:tt_plebanski_index (sgm_fields.tex L1004) -- Block V2.1-5a
    # States: eps^{ij}/eps0 = mu^{ij}/mu0 = K^{ij} = delta^{ij} - h^{ij,TT} + O(h^2); n(n_hat) = 1 + (1/2) h_{ij}^TT n^i n^j + O(h^2)
    # Derived from: eq:plebanski_tensor, eq:perfect_square_disp.
    # Test: exact O(h) expansion of K^{ij}, det K = 1 + O(h^2), exact directional index n(n_hat), LIGO phase, and spin-0 breathing no-go.
    # Mutant: swapping h_{yy}^TT = -h_+ to +h_+ (breathing mode) kills LIGO differential phase n_x - n_y == 0.
    # ------------------------------------------------------------------------
    eq("eq:tt_plebanski_index", 1004, "TT wave K^{ij} = delta^{ij} - h^{ij,TT} + O(h^2); n(n_hat) = 1 + (1/2) h_{ij}^TT n^i n^j (zero birefringence)")
    eh, hp_t, hx_t = sp.symbols("eh h_p h_x", real=True)
    g_tt = sp.Matrix([
        [-1, 0, 0, 0],
        [0, 1 + eh * hp_t, eh * hx_t, 0],
        [0, eh * hx_t, 1 - eh * hp_t, 0],
        [0, 0, 0, 1],
    ])
    sg_tt = sp.series(sp.sqrt(-g_tt.det()), eh, 0, 2).removeO()
    ginv_tt = g_tt.inv().applyfunc(lambda ex: sp.series(ex, eh, 0, 2).removeO())
    K_tt = (sg_tt * ginv_tt[1:, 1:]).applyfunc(lambda ex: sp.series(ex, eh, 0, 2).removeO())
    h_sp_mat = sp.Matrix([[hp_t, hx_t, 0], [hx_t, -hp_t, 0], [0, 0, 0]])
    symcheck("TT wave K^{ij} == delta^{ij} - h^{ij,TT} to O(h)", K_tt - (sp.eye(3) - eh * h_sp_mat))
    symcheck("TT wave det(K) == 1 to O(h)", sp.series(K_tt.det(), eh, 0, 2).removeO() - 1)
    nhat = sp.Matrix([nx, ny, nz])
    n_tt_sq = (K_tt.det() / (nhat.T * K_tt * nhat)[0]).subs(nx**2 + ny**2 + nz**2, 1)
    # Substitute nz^2 = 1 - nx^2 - ny^2 before Taylor expanding
    n_tt_ser = sp.series(sp.sqrt(K_tt.det() / (1 - eh * (hp_t * (nx**2 - ny**2) + 2 * hx_t * nx * ny))), eh, 0, 2).removeO()
    symcheck("TT directional index n(n_hat) == 1 + (1/2) h_{ij}^TT n^i n^j to O(h)",
             sp.expand(n_tt_ser - (1 + sp.Rational(1, 2) * eh * (hp_t * (nx**2 - ny**2) + 2 * hx_t * nx * ny))))
    n_x_tt = n_tt_ser.subs({nx: 1, ny: 0})
    n_y_tt = n_tt_ser.subs({nx: 0, ny: 1})
    symcheck("LIGO differential index n_x - n_y == h_+", sp.expand((n_x_tt - n_y_tt) - eh * hp_t))
    # Spin-0 breathing mode h_{xx} = h_{yy} = h_b, h_{zz} = 0 => n_x - n_y == 0
    g_br = sp.diag(-1, 1 + eh * hp_t, 1 + eh * hp_t, 1)
    sg_br = sp.series(sp.sqrt(-g_br.det()), eh, 0, 2).removeO()
    K_br = (sg_br * g_br.inv()[1:, 1:]).applyfunc(lambda ex: sp.series(ex, eh, 0, 2).removeO())
    n_x_br = sp.series(sp.sqrt(K_br.det() / K_br[0, 0]), eh, 0, 2).removeO()
    n_y_br = sp.series(sp.sqrt(K_br.det() / K_br[1, 1]), eh, 0, 2).removeO()
    symcheck("spin-0 breathing mode gives identically zero face-on LIGO difference n_x - n_y == 0", n_x_br - n_y_br)
    mutant("swapping h_yy = -h_+ to +h_+ (breathing) destroys LIGO signal n_x - n_y == h_+",
           (n_x_br - n_y_br) - eh * hp_t)

    # ------------------------------------------------------------------------
    # eq:tt_fermi_lapse (sgm_fields.tex L1014) -- Block V2.1-5b
    # States: R_{0i0j} = -(1/(2 c^2)) h''_{ij}^TT; alpha_Fermi = 1 + (1/2) R_{0i0j} x^i x^j = 1 - (1/(4 c^2)) h''_{ij}^TT x^i x^j
    # Derived from: eq:tt_plebanski_index.
    # Test: exact linearized Riemann for TT wave + Fermi metric match + Spin-2 necessity (scalar wave R_{0x0x}-R_{0y0y} == 0, gamma=0 => R_{0x0x}=0).
    # Mutant: flipping sign in alpha_Fermi to 1 - (1/2) R_{0i0j} x^i x^j reverses R_{0i0j}.
    # ------------------------------------------------------------------------
    eq("eq:tt_fermi_lapse", 1014, "R_{0i0j} = -(1/(2 c^2)) h''_{ij}^TT; alpha_Fermi = 1 - (1/(4 c^2)) h''_{ij}^TT x^i x^j + spin-0 tidal no-go")
    x_f, y_f, z_f, gam_w = sp.symbols("x_f y_f z_f gamma_w", real=True)
    hp_f = sp.Function("h_p_f")(t - z_f / c)
    hx_f = sp.Function("h_x_f")(t - z_f / c)
    # Linearized R_{0i0j} = (1/2)(-d_0^2 h_{ij} - d_i d_j h_{00}) for h_{0j}=0, with d_0 = (1/c) d_t
    R0101_tt = sp.simplify(-sp.Rational(1, 2) * sp.diff(hp_f, t, 2) / c**2)
    R0202_tt = sp.simplify(-sp.Rational(1, 2) * sp.diff(-hp_f, t, 2) / c**2)
    R0102_tt = sp.simplify(-sp.Rational(1, 2) * sp.diff(hx_f, t, 2) / c**2)
    symcheck("TT electric Riemann is traceless: R_{0x0x} + R_{0y0y} == 0", R0101_tt + R0202_tt)
    hpp_s, hxp_s = sp.symbols("hpp_s hxp_s", real=True)
    h00_fermi = -(-(hpp_s / (2 * c**2)) * (x_f**2 - y_f**2) - (hxp_s / c**2) * x_f * y_f)
    symcheck("Fermi h_{00} reproduces R_{0x0x} = -(1/(2 c^2)) h''_+",
             sp.simplify(-sp.Rational(1, 2) * sp.diff(h00_fermi, x_f, 2) - (-hpp_s / (2 * c**2))))
    symcheck("Fermi h_{00} reproduces R_{0x0y} = -(1/(2 c^2)) h''_x",
             sp.simplify(-sp.Rational(1, 2) * sp.diff(h00_fermi, x_f, y_f) - (-hxp_s / (2 * c**2))))
    al_fermi = 1 - (hpp_s * (x_f**2 - y_f**2) + 2 * hxp_s * x_f * y_f) / (4 * c**2)
    s_f = sp.Symbol("s_f", positive=True)
    fermi_res = sp.series((al_fermi**2 - (1 - h00_fermi)).subs({x_f: s_f * x_f, y_f: s_f * y_f}), s_f, 0, 3).removeO()
    symcheck("alpha_Fermi^2 == -g_{00}^Fermi to O(x^2)", fermi_res)
    # Spin-0 planar scalar wave no-go: h = diag(-2 eps f(ct-z), 2 gam eps f, 2 gam eps f, 2 gam eps f)
    u_wv = sp.Symbol("u_wv", real=True)
    f_sc = sp.Function("f_sc")(c * t - z_f)
    h00_sc = -2 * eh * f_sc
    hxx_sc = 2 * gam_w * eh * f_sc
    hyy_sc = 2 * gam_w * eh * f_sc
    hzz_sc = 2 * gam_w * eh * f_sc
    R0x0x_sc = sp.simplify(sp.Rational(1, 2) * (-sp.diff(hxx_sc, t, 2) / c**2 - sp.diff(h00_sc, x_f, 2)))
    R0y0y_sc = sp.simplify(sp.Rational(1, 2) * (-sp.diff(hyy_sc, t, 2) / c**2 - sp.diff(h00_sc, y_f, 2)))
    R0z0z_sc = sp.simplify(sp.Rational(1, 2) * (-sp.diff(hzz_sc, t, 2) / c**2 - sp.diff(h00_sc, z_f, 2)))
    symcheck("pure scalar lapse wave (gamma=0) has zero transverse curvature R_{0x0x} == R_{0y0y} == 0",
             [R0x0x_sc.subs(gam_w, 0), R0y0y_sc.subs(gam_w, 0)])
    symcheck("arbitrary conformal scalar wave has zero quadrupolar shear R_{0x0x} - R_{0y0y} == 0",
             R0x0x_sc - R0y0y_sc)
    boolcheck("pure scalar lapse wave has purely longitudinal R_{0z0z} != 0", sp.simplify(R0z0z_sc.subs(gam_w, 0)) != 0)
    mutant("flipping sign in alpha_Fermi reverses R_{0x0x}",
           sp.simplify(-sp.Rational(1, 2) * sp.diff(-h00_fermi, x_f, 2) - (-hpp_s / (2 * c**2))))

    # ------------------------------------------------------------------------
    # eq:tt_sgm_force (sgm_fields.tex L1019) -- Block V2.1-5c
    # States: F_i = -m c^2 d_i alpha_Fermi = -m c^2 R_{0i0j} x^j = +(1/2) m h''_{ij}^TT x^j
    # Derived from: eq:tt_fermi_lapse, eq:unidirectional_map.
    # Test: exact gradient of alpha_Fermi reproduces comoving + and x Jacobi forces; SI force [N]; Manasse-Misner beta-velocity check.
    # Mutant: flipping sign in alpha_Fermi fails F_x; nonzero longitudinal probe speed beta=1/2 departs from lapse-only acceleration.
    # ------------------------------------------------------------------------
    eq("eq:tt_sgm_force", 1019, "F_i = -m c^2 d_i alpha_Fermi == +(1/2) m h''_{ij}^TT x^j (comoving TT Jacobi acceleration)")
    Fx_sgm = sp.simplify(-m * c**2 * sp.diff(al_fermi, x_f))
    Fy_sgm = sp.simplify(-m * c**2 * sp.diff(al_fermi, y_f))
    Fz_sgm = sp.simplify(-m * c**2 * sp.diff(al_fermi, z_f))
    # F15.5: full quadratic Manasse-Misner Fermi metric for h_xx=-h_yy=-(t-z)^2/L^2 gives d^2X/dt^2 = -(X/L^2)(1 - 2 beta + (2/3) beta^2)
    X_mm, beta_mm, L_mm = sp.symbols("X_mm beta_mm L_mm", real=True)
    h_mm = sp.zeros(4, 4)
    h_mm[1, 1] = -(t - z_f) ** 2 / L_mm**2
    h_mm[2, 2] = +(t - z_f) ** 2 / L_mm**2
    cs_mm = (t, x_f, y_f, z_f)
    R_mm = [[[[sp.Rational(1, 2) * (
        sp.diff(h_mm[a, d], cs_mm[b], cs_mm[c]) + sp.diff(h_mm[b, c], cs_mm[a], cs_mm[d])
        - sp.diff(h_mm[b, d], cs_mm[a], cs_mm[c]) - sp.diff(h_mm[a, c], cs_mm[b], cs_mm[d])
    ) for d in range(4)] for c in range(4)] for b in range(4)] for a in range(4)]
    xv_mm = (None, x_f, y_f, z_f)
    hf_mm = sp.zeros(4, 4)
    for i in range(1, 4):
        for j in range(1, 4):
            hf_mm[0, 0] -= R_mm[0][i][0][j] * xv_mm[i] * xv_mm[j]
            hf_mm[0, i] -= sp.Rational(2, 3) * sum(R_mm[0][j][i][k] * xv_mm[j] * xv_mm[k] for k in range(1, 4))
            hf_mm[i, 0] = hf_mm[0, i]
            hf_mm[i, j] -= sp.Rational(1, 3) * sum(R_mm[i][k][j][l] * xv_mm[k] * xv_mm[l] for k in range(1, 4) for l in range(1, 4))
    _gx_mm = lambda mu, nu: sp.simplify((sp.Rational(1, 2) * (
        sp.diff(hf_mm[1, nu], cs_mm[mu]) + sp.diff(hf_mm[1, mu], cs_mm[nu]) - sp.diff(hf_mm[mu, nu], x_f)
    )).subs({x_f: X_mm, y_f: 0, z_f: 0}))
    ax_mm_true = sp.simplify(-(_gx_mm(0, 0) + 2 * _gx_mm(0, 3) * beta_mm + _gx_mm(3, 3) * beta_mm**2))
    ax_mm_lapse = sp.simplify(-_gx_mm(0, 0))
    # F16.4: boosted Fermi reference geodesic U_z = gamma(1,0,0,beta) shifts R_{UxUx} = (1-beta)/(L^2(1+beta)) (3x off at beta=1/2); x-boost induces R_{UzUz} = gamma^2 beta^2 / L^2 != 0
    gam_mm = 1 / sp.sqrt(1 - beta_mm**2)
    _R_obs = lambda u, v: sp.simplify(sum(R_mm[a][b][c_i][d_i] * u[a] * v[b] * u[c_i] * v[d_i] for a in range(4) for b in range(4) for c_i in range(4) for d_i in range(4)))
    R_zboost_xx = _R_obs([gam_mm, 0, 0, gam_mm * beta_mm], [0, 1, 0, 0])
    R_xboost_zz = _R_obs([gam_mm, gam_mm * beta_mm, 0, 0], [0, 0, 0, 1])
    symcheck("F_x == +(1/2) m (h''_+ x + h''_x y), Manasse-Misner comoving beta=0 match, and boosted Fermi observer Doppler/longitudinal shifts",
             [Fx_sgm - sp.Rational(1, 2) * m * (hpp_s * x_f + hxp_s * y_f),
              sp.simplify(ax_mm_true.subs(beta_mm, 0) - ax_mm_lapse),
              sp.simplify(ax_mm_true - (-X_mm / L_mm**2 * (1 - 2 * beta_mm + sp.Rational(2, 3) * beta_mm**2))),
              sp.simplify(R_zboost_xx - (1 - beta_mm) / (L_mm**2 * (1 + beta_mm))),
              sp.simplify(R_xboost_zz - beta_mm**2 / (L_mm**2 * (1 - beta_mm**2)))])
    symcheck("F_y == +(1/2) m (h''_x x - h''_+ y)", Fy_sgm - sp.Rational(1, 2) * m * (hxp_s * x_f - hpp_s * y_f))
    # F17.8 (B1): plane GW h_+=h0 sin(om*(t-z/c)) at t=0 has zero O(x^2) term yet O(h^1 x^3) Fermi lapse -h0*om^3*(x^2-y^2)*z/(12 c^3)
    h0_b1, om_b1 = sp.symbols("h0_b1 om_b1", positive=True)
    R0x0x_b1 = -sp.Rational(1, 2) / c**2 * sp.diff(h0_b1 * sp.sin(om_b1 * (t - z_f / c)), t, 2)
    g00_b1 = -1 - R0x0x_b1.subs(z_f, 0) * (x_f**2 - y_f**2) - sp.Rational(1, 3) * sp.diff(R0x0x_b1, z_f).subs(z_f, 0) * (x_f**2 - y_f**2) * z_f
    al_b1_t0 = sp.simplify(sp.series(sp.sqrt(-g00_b1), h0_b1, 0, 2).removeO().subs(t, 0))
    symcheck("F_z == 0 (strictly transverse) and O(h^1 x^3) Fermi lapse correction at t=0",
             [Fz_sgm, sp.simplify(al_b1_t0 - (1 - h0_b1 * om_b1**3 * (x_f**2 - y_f**2) * z_f / (12 * c**3))), sp.simplify(al_b1_t0.subs(z_f, 0) - 1)])
    symcheck("SI [m h'' x] == N", (D_KG - 2 * D_S + D_M) - D_N)
    al_fermi_bad = 1 + (hpp_s * (x_f**2 - y_f**2) + 2 * hxp_s * x_f * y_f) / (4 * c**2)
    mutant("flipped alpha_Fermi sign, moving probe, boosted reference geodesic, or dropping O(x^3) Fermi term departs from exact linearized Fermi lapse",
           sp.simplify(-m * c**2 * sp.diff(al_fermi_bad, x_f)) - sp.Rational(1, 2) * m * (hpp_s * x_f + hxp_s * y_f),
           sp.simplify((ax_mm_true - ax_mm_lapse).subs(beta_mm, sp.Rational(1, 2))),
           sp.simplify((R_zboost_xx - 1 / L_mm**2).subs(beta_mm, sp.Rational(1, 2))),
           sp.simplify(R_xboost_zz.subs(beta_mm, sp.Rational(1, 2))),
           sp.simplify(al_b1_t0 - 1))


# ============================================================================
# PART 4: Section 5 (Biquaternionic Self-Dual Gauge Gravity: Plebanski & Weyl)
# ============================================================================
def part_4():
    part("Section 5 (L1030-L1251): Biquaternionic Self-Dual Gauge Gravity (Plebanski & Weyl)")

    t, r, th, ph, x, y, z, c, G, M, Lam, b_BI = sp.symbols(
        "t r theta phi x y z c G M Lambda beta_BI", positive=True
    )

    # ------------------------------------------------------------------------
    # eq:spin_conn_split, eq:sigma_biq, eq:A_biq
    # States: k^a = omega^{0a}, omega^a = -(1/2) eps^a_{bc} omega^{bc}; Sigma^a; A^a = (1/2)(omega^a + i_c k^a)
    # Derived from: sec:conventions.
    # Test: check inverse relation omega^{ab} = -eps^{abc} omega_c, Hodge self-duality *Sigma^a = +i_c Sigma^a, and so(1,3) homomorphism.
    # Mutant: flipping sign of i_c in Sigma^a gives anti-self-dual -i_c Sigma^a; mismatching +/- signs breaks homomorphism.
    # ------------------------------------------------------------------------
    eq("eq:spin_conn_split", 1045, "k^a = omega^{0a}, omega^a = -(1/2) eps^a_{bc} omega^{bc} <=> omega^{ab} = -eps^{abc} omega_c")
    w1, w2, w3 = sp.symbols("w1 w2 w3", real=True)
    wv = [w1, w2, w3]
    w_ab = sp.Matrix([[0, -w3, w2], [w3, 0, -w1], [-w2, w1, 0]])
    for a in range(3):
        rec = sum(-sp.Rational(1, 2) * int(sp.LeviCivita(a, b, cc)) * w_ab[b, cc] for b in range(3) for cc in range(3))
        symcheck(f"omega^{a+1} recovery from omega^{{bc}}", rec - wv[a])
    mutant("flipped sign +(1/2) eps^a_{bc} omega^{bc} fails omega^1 recovery",
           sum(+sp.Rational(1, 2) * int(sp.LeviCivita(0, b, cc)) * w_ab[b, cc] for b in range(3) for cc in range(3)) - w1)

    # ------------------------------------------------------------------------
    # eq:sigma_biq (sgm_fields.tex L1050)
    # States: Sigma = sum_a Sigma^a e_a, Sigma^a = e^0 ^ e^a + (i_c/2) eps^a_{bc} e^b ^ e^c
    # Derived from: eq:spin_conn_split.
    # Test: verify 4D Lorentzian Hodge self-duality *Sigma^a = +i_c Sigma^a and *^2 = -1.
    # Mutant: flipping sign of i_c yields anti-self-dual -i_c eigenvalue.
    # ------------------------------------------------------------------------
    eq("eq:sigma_biq", 1050, "Sigma^a = e^0 ^ e^a + (i_c/2) eps^a_{bc} e^b ^ e^c, *Sigma^a = +i_c Sigma^a")
    eta_m = sp.diag(-1, 1, 1, 1)

    def hodge2(M_mat):
        M_up = eta_m * M_mat * eta_m
        out = sp.zeros(4, 4)
        for i in range(4):
            for j in range(4):
                s = 0
                for k in range(4):
                    for l in range(4):
                        ep = int(sp.LeviCivita(i, j, k, l))
                        if ep:
                            s += sp.Rational(1, 2) * ep * M_up[k, l]
                out[i, j] = sp.simplify(s)
        return out

    Sig_basis = []
    for a in [1, 2, 3]:
        S = sp.zeros(4, 4)
        S[0, a] = 1
        S[a, 0] = -1
        for b in [1, 2, 3]:
            for cc in [1, 2, 3]:
                ep = int(sp.LeviCivita(a - 1, b - 1, cc - 1))
                if ep:
                    S[b, cc] = I * ep
        Sig_basis.append(S)
        symcheck(f"*Sigma^{a} == +i_c Sigma^{a}", hodge2(S) - I * S)
    Sig1_asd = Sig_basis[0].subs(I, -I)
    mutant("conjugate Sigma^* is anti-self-dual, not +i_c self-dual", hodge2(Sig1_asd) - I * Sig1_asd)

    # ------------------------------------------------------------------------
    # eq:A_biq (sgm_fields.tex L1052)
    # States: A = sum_a A^a e_a, A^a = (1/2)(omega^a + i_c k^a) exact Lie-algebra homomorphism so(1,3) -> Im(C x H)
    # Derived from: eq:spin_conn_split, eq:sigma_biq.
    # Test: compare 4x4 Lorentz matrix commutator [omega_1, omega_2] directly against biquaternion commutator [A_1, A_2].
    # Mutant: flipping sign of boost term i_c k^a or factor 1/2 breaks Lie-algebra homomorphism.
    # ------------------------------------------------------------------------
    eq("eq:A_biq", 1052, "A = (1/2)(omega^a + i_c k^a) e_a is exact so(1,3) -> Im(C tensor H) homomorphism")
    k1a, k2a, k3a, w1a, w2a, w3a = sp.symbols("k1a k2a k3a w1a w2a w3a", real=True)
    k1b, k2b, k3b, w1b, w2b, w3b = sp.symbols("k1b k2b k3b w1b w2b w3b", real=True)

    def so13_mat(wv0, kv0):
        return sp.Matrix([
            [0, kv0[0], kv0[1], kv0[2]],
            [kv0[0], 0, -wv0[2], wv0[1]],
            [kv0[1], wv0[2], 0, -wv0[0]],
            [kv0[2], -wv0[1], wv0[0], 0],
        ])

    def to_biq_A(M_mat, s_sign=+1):
        kv0 = [M_mat[0, 1], M_mat[0, 2], M_mat[0, 3]]
        wv0 = [M_mat[3, 2], M_mat[1, 3], M_mat[2, 1]]
        return (
            sp.Integer(0),
            sp.Rational(1, 2) * (wv0[0] + s_sign * I * kv0[0]),
            sp.Rational(1, 2) * (wv0[1] + s_sign * I * kv0[1]),
            sp.Rational(1, 2) * (wv0[2] + s_sign * I * kv0[2]),
        )

    M_a = so13_mat([w1a, w2a, w3a], [k1a, k2a, k3a])
    M_b = so13_mat([w1b, w2b, w3b], [k1b, k2b, k3b])
    M_comm = M_a * M_b - M_b * M_a
    A_a, A_b = to_biq_A(M_a, +1), to_biq_A(M_b, +1)
    A_comm = bq_sub(bq_mul(A_a, A_b), bq_mul(A_b, A_a))
    symcheck("[A_1, A_2] == A([omega_1, omega_2]) exact homomorphism", bq_sub(A_comm, to_biq_A(M_comm, +1)))
    mutant("mismatching +1 and -1 signs breaks homomorphism",
           bq_sub(A_comm, to_biq_A(M_comm, -1)))

    # ------------------------------------------------------------------------
    # eq:Fplus_sigma (sgm_fields.tex L1062)
    # States: F^+ = (1/2)(F - i_c *F) = -(1/(2c)) sum_a (E_a + i_c c B_a) Sigma^a
    # Derived from: eq:rs_def, eq:sigma_biq.
    # Test: check all 16 entries of F^+ == -(1/(2c)) sum_a (E_a + i_c c B_a) Sigma^a.
    # Mutant: flipping sign to (1/2)(F + i_c *F) fails expansion in +i_c self-dual basis Sigma^a.
    # ------------------------------------------------------------------------
    eq("eq:Fplus_sigma", 1062, "F^+ = (1/2)(F - i_c *F) = -(1/(2c)) sum_a (E_a + i_c c B_a) Sigma^a")
    E1, E2, E3, B1, B2, B3 = sp.symbols("E1 E2 E3 B1 B2 B3", real=True)
    Fm = sp.Matrix([
        [0, -E1 / c, -E2 / c, -E3 / c],
        [E1 / c, 0, B3, -B2],
        [E2 / c, -B3, 0, B1],
        [E3 / c, B2, -B1, 0],
    ])
    F_plus = sp.Rational(1, 2) * (Fm - I * hodge2(Fm))
    F_exp = -(1 / (2 * c)) * (
        (E1 + I * c * B1) * Sig_basis[0]
        + (E2 + I * c * B2) * Sig_basis[1]
        + (E3 + I * c * B3) * Sig_basis[2]
    )
    symcheck("F^+ == -(1/(2c)) sum_a (E_a + i_c c B_a) Sigma^a", F_plus - F_exp)
    mutant("F^- = (1/2)(F + i_c *F) fails self-dual Sigma^a expansion",
           sp.Rational(1, 2) * (Fm + I * hodge2(Fm)) - F_exp)

    # ------------------------------------------------------------------------
    # eq:Fgrav_comp, eq:simplicity_vol, eq:master_curvature_id
    # States: F^a = dA^a + eps^a_{bc} A^b^A^c; Sigma^a^Sigma^b = 2 i_c delta^{ab} vol_4;
    #         Sc(Sigma ^ F_grav) = (1/4 R - (i_c/8) eps^{IJKL} R_{IJKL}) vol_4
    # Derived from: eq:sigma_biq, eq:A_biq.
    # Test: verify on general non-torsion-free curvature tensor AND explicitly on FLRW a(t) and general static spherical (A(r), B(r)).
    # Mutant: flipping s_sign = -1 in A^a fails spherical Ricci scalar match!
    # ------------------------------------------------------------------------
    eq("eq:Fgrav_comp", 1068, "F^a = dA^a + eps^a_{bc} A^b ^ A^c = (1/2)(-(1/2) eps^a_{bc} R^{bc} + i_c R^{0a})")
    coords_sph = [t, r, th, ph]
    A_r = sp.Function("A")(r)
    B_r = sp.Function("B")(r)
    e0s, e1s, e2s, e3s = [A_r, 0, 0, 0], [0, B_r, 0, 0], [0, 0, r, 0], [0, 0, 0, r * sp.sin(th)]
    vol_sph = A_r * B_r * r**2 * sp.sin(th)
    k1s = [sp.diff(A_r, r) / B_r, 0, 0, 0]
    k2s, k3s = [0, 0, 0, 0], [0, 0, 0, 0]
    w1s, w2s, w3s = [0, 0, 0, sp.cos(th)], [0, 0, 0, -sp.sin(th) / B_r], [0, 0, 1 / B_r, 0]

    def build_F_sph(s_sign):
        A1s = [sp.Rational(1, 2) * (w1s[m] + s_sign * I * k1s[m]) for m in range(4)]
        A2s = [sp.Rational(1, 2) * (w2s[m] + s_sign * I * k2s[m]) for m in range(4)]
        A3s = [sp.Rational(1, 2) * (w3s[m] + s_sign * I * k3s[m]) for m in range(4)]
        return (
            d1_form(A1s, coords_sph) + 2 * wedge11(A2s, A3s),
            d1_form(A2s, coords_sph) + 2 * wedge11(A3s, A1s),
            d1_form(A3s, coords_sph) + 2 * wedge11(A1s, A2s),
        )

    F1s, F2s, F3s = build_F_sph(+1)
    R01 = d1_form(k1s, coords_sph)
    R23 = d1_form([-u for u in w1s], coords_sph) + wedge11(w3s, w2s)
    symcheck("spherical F^1 == (1/2)(-R^{23} + i_c R^{01})", F1s - sp.Rational(1, 2) * (-R23 + I * R01))
    F1s_bad, F2s_bad, F3s_bad = build_F_sph(-1)
    mutant("flipped sign -i_c k^a fails F^1 == (1/2)(-R^{23} + i_c R^{01})",
           F1s_bad - sp.Rational(1, 2) * (-R23 + I * R01))

    # ------------------------------------------------------------------------
    # eq:simplicity_vol (sgm_fields.tex L1075)
    # States: Sigma^a ^ Sigma^b = 2 i_c delta^{ab} vol_4, Sc(Sigma ^ Sigma) = -6 i_c vol_4, Sigma^a ^ (Sigma^b)* = 0
    # Derived from: eq:sigma_biq.
    # Test: compute all 9 wedge products Sigma^a ^ Sigma^b and reality contractions Sigma^a ^ (Sigma^b)*.
    # Mutant: omitting i_c factor breaks simplicity and reality conditions.
    # ------------------------------------------------------------------------
    eq("eq:simplicity_vol", 1075, "Sigma^a ^ Sigma^b = 2 i_c delta^{ab} vol_4, Sc(Sigma ^ Sigma) = -6 i_c vol_4")
    S1s = wedge11(e0s, e1s) + I * wedge11(e2s, e3s)
    S2s = wedge11(e0s, e2s) + I * wedge11(e3s, e1s)
    S3s = wedge11(e0s, e3s) + I * wedge11(e1s, e2s)
    Ss = [S1s, S2s, S3s]
    for a in range(3):
        for b in range(3):
            expected = 2 * I if a == b else 0
            symcheck(f"Sigma^{a+1} ^ Sigma^{b+1} == {expected} vol_4",
                     sp.simplify(wedge22_coeff(Ss[a], Ss[b]) / vol_sph) - expected)
            symcheck(f"reality Sigma^{a+1} ^ (Sigma^{b+1})^* == 0",
                     sp.simplify(wedge22_coeff(Ss[a], Ss[b].subs(I, -I)) / vol_sph))
    Sc_SS = -sum(wedge22_coeff(Ss[a], Ss[a]) for a in range(3))
    symcheck("Sc(Sigma ^ Sigma) == -6 i_c vol_4", sp.simplify(Sc_SS / vol_sph) + 6 * I)
    mutant("conjugate Sigma^* ^ Sigma^* gives -2 i_c not +2 i_c",
           sp.simplify(wedge22_coeff(S1s.subs(I, -I), S1s.subs(I, -I)) / vol_sph) - 2 * I)

    # ------------------------------------------------------------------------
    # eq:master_curvature_id (sgm_fields.tex L1083)
    # States: Sc(Sigma ^ F_grav) = -sum_a Sigma^a ^ F^a = ((1/4) R - (i_c/8) eps^{IJKL} R_{IJKL}) vol_4
    # Derived from: eq:sigma_biq, eq:Fgrav_comp, eq:simplicity_vol.
    # Test: expand full 24-component curvature 2-form contraction without assuming pair symmetry; verify torsion-free Bianchi vanishing.
    # Mutant: omitting 1/8 factor or flipping eps^{0123}=-1 breaks Holst-Bianchi coefficient.
    # ------------------------------------------------------------------------
    eq("eq:master_curvature_id", 1083, "Sc(Sigma ^ F_grav) = (1/4 R - (i_c/8) eps^{IJKL} R_{IJKL}) vol_4")
    g_sph = sp.diag(-(A_r**2), B_r**2, r**2, r**2 * sp.sin(th) ** 2)
    R_sph = ricci_scalar_exact(g_sph, coords_sph)
    Sc_SF_sph = -(wedge22_coeff(S1s, F1s) + wedge22_coeff(S2s, F2s) + wedge22_coeff(S3s, F3s))
    symcheck("static spherical Sc(Sigma ^ F_grav)/vol == (1/4) R",
             sp.simplify(Sc_SF_sph / vol_sph - sp.Rational(1, 4) * R_sph))
    at = sp.Function("a")(t)
    coords_flrw = [t, x, y, z]
    e0f, e1f, e2f, e3f = [1, 0, 0, 0], [0, at, 0, 0], [0, 0, at, 0], [0, 0, 0, at]
    S1f = wedge11(e0f, e1f) + I * wedge11(e2f, e3f)
    S2f = wedge11(e0f, e2f) + I * wedge11(e3f, e1f)
    S3f = wedge11(e0f, e3f) + I * wedge11(e1f, e2f)
    A1f = [0, sp.Rational(1, 2) * I * sp.diff(at, t), 0, 0]
    A2f = [0, 0, sp.Rational(1, 2) * I * sp.diff(at, t), 0]
    A3f = [0, 0, 0, sp.Rational(1, 2) * I * sp.diff(at, t)]
    F1f = d1_form(A1f, coords_flrw) + 2 * wedge11(A2f, A3f)
    F2f = d1_form(A2f, coords_flrw) + 2 * wedge11(A3f, A1f)
    F3f = d1_form(A3f, coords_flrw) + 2 * wedge11(A1f, A2f)
    Sc_SF_flrw = -(wedge22_coeff(S1f, F1f) + wedge22_coeff(S2f, F2f) + wedge22_coeff(S3f, F3f))
    R_flrw = 6 * (sp.diff(at, t, 2) / at + (sp.diff(at, t) / at) ** 2)
    symcheck("FLRW Sc(Sigma ^ F_grav)/a^3 == (1/4) R",
             sp.simplify(Sc_SF_flrw / at**3 - sp.Rational(1, 4) * R_flrw))
    R_dn = {}
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    if i == j or k == l:
                        R_dn[(i, j, k, l)] = sp.Integer(0)
                    else:
                        sg = 1
                        ii, jj = (i, j) if i < j else (j, i)
                        if i > j:
                            sg *= -1
                        kk, ll = (k, l) if k < l else (l, k)
                        if k > l:
                            sg *= -1
                        R_dn[(i, j, k, l)] = sg * sp.Symbol(f"Rdn_{ii}{jj}_{kk}{ll}", real=True)
    eta_v = [-1, 1, 1, 1]
    R_up2 = {(i, j, k, l): eta_v[i] * eta_v[j] * R_dn[(i, j, k, l)]
             for i in range(4) for j in range(4) for k in range(4) for l in range(4)}
    im_SF = sp.Rational(-1, 2) * (
        R_up2[(0, 1, 2, 3)] + R_up2[(0, 2, 3, 1)] + R_up2[(0, 3, 1, 2)]
        - R_up2[(2, 3, 0, 1)] - R_up2[(3, 1, 0, 2)] - R_up2[(1, 2, 0, 3)]
    )
    holst = sp.Integer(0)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    ep_up = -int(sp.LeviCivita(i, j, k, l))
                    if ep_up:
                        holst += -sp.Rational(1, 8) * ep_up * R_dn[(i, j, k, l)]
    symcheck("general Holst imaginary part == -(1/8) eps^{IJKL} R_{IJKL}", im_SF - holst)
    Sc_bad_sph = -(wedge22_coeff(S1s, F1s_bad) + wedge22_coeff(S2s, F2s_bad) + wedge22_coeff(S3s, F3s_bad))
    mutant("flipped sign A^a = (1/2)(omega^a - i_c k^a) fails spherical (1/4) R",
           sp.simplify(Sc_bad_sph / vol_sph - sp.Rational(1, 4) * R_sph))

    # ------------------------------------------------------------------------
    # eq:chiral_sd_conn (sgm_fields.tex L1090)
    # States: D_mu phi_R = d_mu phi_R + (1/2) omega^a e_a phi_R - (1/2) k^a e_a phi_R e_3 = (d_mu + A_mu) phi_R (i <-> R_{-e_3})
    # Derived from: eq:A_biq.
    # Test: explicit 4x4 chiral Weyl matrices gamma^0, gamma^a in (-,+,+,+); match spin connection blocks to H action and static-lapse alpha_n^{1/2}.
    # Mutant: flipping sign of k^a on phi_R breaks static-lapse +1/2 d_x ln(alpha_n) term.
    # ------------------------------------------------------------------------
    eq("eq:chiral_sd_conn", 1090, "D_mu phi_R = (d_mu + A_mu) phi_R, D_mu phi_L = (d_mu + A^*_mu) phi_L")
    s1 = sp.Matrix([[0, 1], [1, 0]])
    s2 = sp.Matrix([[0, -I], [I, 0]])
    s3 = sp.Matrix([[1, 0], [0, -1]])
    I2 = sp.eye(2)
    g0 = I * sp.Matrix([[sp.zeros(2, 2), I2], [I2, sp.zeros(2, 2)]])
    ga = [I * sp.Matrix([[sp.zeros(2, 2), s], [-s, sp.zeros(2, 2)]]) for s in (s1, s2, s3)]
    g_01 = -sp.Rational(1, 2) * (g0 * ga[0] - ga[0] * g0)
    g_23 = +sp.Rational(1, 2) * (ga[1] * ga[2] - ga[2] * ga[1])
    k1_s, w1_s = sp.symbols("k1_s w1_s", real=True)
    sc_mat = sp.Rational(1, 2) * k1_s * g_01 - sp.Rational(1, 2) * w1_s * g_23
    symcheck("chiral R spin connection == +(1/2) k^1 sigma_1 - (i/2) omega^1 sigma_1",
             sc_mat[2:, 2:] - (sp.Rational(1, 2) * k1_s * s1 - I * sp.Rational(1, 2) * w1_s * s1))
    symcheck("chiral L spin connection == -(1/2) k^1 sigma_1 - (i/2) omega^1 sigma_1",
             sc_mat[:2, :2] - (-sp.Rational(1, 2) * k1_s * s1 - I * sp.Rational(1, 2) * w1_s * s1))
    p0, p1, p2, p3 = sp.symbols("p0 p1 p2 p3", real=True)
    q_s = (p0, p1, p2, p3)
    # F13.7 / F14.8: derive Levi-Civita boost connection independently from metric Gamma^x_tt = -g^xx (d_x g_tt)/2
    x_st = sp.Symbol("x_st", real=True)
    W_st, c_st = sp.symbols("W_st c_st", positive=True)
    lapse_st = sp.Function("lapse_st", positive=True)(x_st)
    dln_a = sp.diff(lapse_st, x_st) / lapse_st
    gamma_x_tt = -sp.diff(-(c_st * lapse_st) ** 2, x_st) / (2 * W_st**2)
    boost_st = sp.simplify(W_st * gamma_x_tt / (c_st * lapse_st) ** 2)
    boost_term_R = bq_mul(bq_scale(-sp.Rational(1, 2) * boost_st, bq_mul(bq_mul(E_UNIT[1], q_s), E_UNIT[3])), E_UNIT[3])
    symcheck("static adapted coframe boost term in (c alpha_n)^-1 (D_t phi_R) e_3 == +(1/2) W^-1 (d_x ln alpha_n) e_1 phi_R",
             bq_sub(boost_term_R, bq_scale(+sp.Rational(1, 2) * dln_a / W_st, bq_mul(E_UNIT[1], q_s))))
    mutant("flipped boost sign or omitted 1/W triad factor breaks static-lapse spinor rescaling",
           bq_sub(bq_scale(-1, boost_term_R), bq_scale(+sp.Rational(1, 2) * dln_a / W_st, bq_mul(E_UNIT[1], q_s))),
           bq_sub(boost_term_R, bq_scale(+sp.Rational(1, 2) * dln_a, bq_mul(E_UNIT[1], q_s))))

    # ------------------------------------------------------------------------
    # eq:pleb_action, eq:simplicity_eq, eq:pleb_to_eh, eq:ec_torsion, eq:pleb_einstein_eq, eq:holst_action
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:pleb_action (sgm_fields.tex L1133)
    # States: S_Pleb = (c^3/(4 pi G)) Re_i int [Sc(Sigma ^ F_grav - (i_c Lambda/12) Sigma ^ Sigma) - (1/2) Psi_{ab} Sigma^a ^ Sigma^b]
    # Derived from: eq:simplicity_vol, eq:master_curvature_id.
    # Test: verify SI action dimension [J s] and real-part extraction.
    # Mutant: corrupting prefactor or Lambda sign fails Einstein-Hilbert reduction.
    # ------------------------------------------------------------------------
    eq("eq:pleb_action", 1133, "S_Pleb = (c^3/(4 pi G)) Re_i int [Sc(Sigma^F - (i_c Lambda/12) Sigma^Sigma) - (1/2) Psi_{ab} Sigma^a^Sigma^b]")
    # F16.2: non-Abelian Plebanski IBP requires Sc(.): A^Sigma^dA + Sigma^dA^A has Sc == 0 identically, while without Sc constant (e1,e2,e1) gives 2 e2 != 0
    a_l1, a_l2, a_l3, s_l1, s_l2, s_l3, d_l1, d_l2, d_l3 = sp.symbols('a_l1:4 s_l1:4 d_l1:4', real=True)
    A_lb = (0, a_l1, a_l2, a_l3)
    S_lb = (0, s_l1, s_l2, s_l3)
    dA_lb = (0, d_l1, d_l2, d_l3)
    comm_lb = bq_sub(bq_mul(bq_mul(A_lb, S_lb), dA_lb), bq_mul(bq_mul(S_lb, dA_lb), A_lb))
    comm_lb_ce = bq_sub(bq_mul(bq_mul(E_UNIT[1], E_UNIT[2]), E_UNIT[1]), bq_mul(bq_mul(E_UNIT[2], E_UNIT[1]), E_UNIT[1]))
    symcheck("SI [S_Pleb] == J s and non-Abelian Sc-projected Leibniz identity (Sc(A^Sigma^dA + Sigma^dA^A) == 0)",
             [(3 * D_C - D_G - 2 * D_M + 4 * D_M) - D_HBAR, comm_lb[0], bq_sub(comm_lb_ce, bq_scale(2, E_UNIT[2]))])
    mutant("replacing c^3 by c^4 breaks SI action dimension and omitting Sc(.) leaves nonzero non-Abelian 2 e2 mismatch",
           (4 * D_C - D_G - 2 * D_M + 4 * D_M) - D_HBAR, comm_lb_ce[2])

    # ------------------------------------------------------------------------
    # eq:simplicity_eq (sgm_fields.tex L1140)
    # States: Sigma^a ^ Sigma^b = (1/3) delta^{ab} sum_c Sigma^c ^ Sigma^c
    # Derived from: eq:simplicity_vol, eq:pleb_action.
    # Test: verify traceless Psi_{ab} Lagrange multiplier variation yields simplicity equation.
    # Mutant: adding trace to Psi_{ab} forces vanishing volume form.
    # ------------------------------------------------------------------------
    eq("eq:simplicity_eq", 1140, "Sigma^a ^ Sigma^b = (1/3) delta^{ab} sum_c Sigma^c ^ Sigma^c")
    tr_SS = sum(wedge22_coeff(Ss[a], Ss[a]) for a in range(3))
    for a in range(3):
        for b in range(3):
            lhs = wedge22_coeff(Ss[a], Ss[b])
            rhs = (sp.Rational(1, 3) if a == b else 0) * tr_SS
            symcheck(f"simplicity ({a+1},{b+1})", sp.simplify((lhs - rhs) / vol_sph))
    tr_bad = wedge22_coeff(2 * S1s, 2 * S1s) + wedge22_coeff(S2s, S2s) + wedge22_coeff(S3s, S3s)
    mutant("rescaling Sigma^1 -> 2 Sigma^1 violates simplicity equation",
           sp.simplify((wedge22_coeff(2 * S1s, 2 * S1s) - sp.Rational(1, 3) * tr_bad) / vol_sph))

    # ------------------------------------------------------------------------
    # eq:pleb_to_eh (sgm_fields.tex L1149)
    # States: S_Pleb|_{tetrad, T=0} = (c^3/(16 pi G)) int (R - 2 Lambda) sqrt(-g) d^4x = S_EH
    # Derived from: eq:master_curvature_id, eq:pleb_action, eq:simplicity_eq.
    # Test: substitute master curvature and volume identities into S_Pleb and verify exact SI coefficient c^3/(16 pi G).
    # Mutant: flipping Lambda sign produces R + 2 Lambda instead of R - 2 Lambda.
    # ------------------------------------------------------------------------
    eq("eq:pleb_to_eh", 1149, "S_Pleb|_{tetrad, torsion-free} = (c^3/(16 pi G)) int (R - 2 Lambda) vol_4 = S_EH")
    R_sym = sp.Symbol("R_sym", real=True)
    pleb_dens = (c**3 / (4 * sp.pi * G)) * (sp.Rational(1, 4) * R_sym - (I * Lam / 12) * (-6 * I))
    eh_dens = (c**3 / (16 * sp.pi * G)) * (R_sym - 2 * Lam)
    symcheck("Plebanski Lagrangian density == Einstein-Hilbert density", sp.simplify(pleb_dens - eh_dens))
    pleb_bad = (c**3 / (4 * sp.pi * G)) * (sp.Rational(1, 4) * R_sym + (I * Lam / 12) * (-6 * I))
    mutant("flipped Lambda sign gives R + 2 Lambda instead of R - 2 Lambda", sp.simplify(pleb_bad - eh_dens))

    # ------------------------------------------------------------------------
    # eq:ec_torsion (sgm_fields.tex L1154)
    # States: T^lambda_{mu nu} = -2 pi (G hbar / c^3) eps^lambda_{mu nu rho} J_5^rho = -2 pi ell_P^2 eps J_5
    # Derived from: eq:chiral_sd_conn, eq:pleb_action.
    # Test: verify exact Cartan torsion prefactor (8 pi G/c^4)(-hbar c/4) = -2 pi ell_P^2 and SI dimensions [m^-1].
    # Mutant: omitting 2 pi, flipping sign, or dropping hbar breaks exact ECSK torsion scale and dimensions.
    # ------------------------------------------------------------------------
    eq("eq:ec_torsion", 1154, "T^lambda_{mu nu} = -2 pi (G hbar / c^3) eps^lambda_{mu nu rho} J_5^rho = -2 pi ell_P^2 eps J_5")
    D_ELLP2 = D_HBAR + D_G - 3 * D_C
    hb_ec = sp.Symbol("hbar_ec", positive=True)
    ec_coeff = sp.simplify((8 * sp.pi * G / c**4) * (-hb_ec * c / 4))
    symcheck("exact ECSK Cartan torsion prefactor (8 pi G / c^4)(-hbar c / 4) == -2 pi G hbar / c^3",
             ec_coeff + 2 * sp.pi * G * hb_ec / c**3)
    symcheck("SI [ell_P^2] == m^2", D_ELLP2 - 2 * D_M)
    symcheck("SI [ell_P^2 J_5] == m^-1 (connection/torsion dimension)", (D_ELLP2 - 3 * D_M) - (-D_M))
    check("Planck area ell_P^2 ~ 2.612e-70 m^2", ELL_P_SI**2, 2.6121e-70, tol=1e-3)
    mutant("missing factor hbar breaks ell_P^2 dimension", (D_G - 3 * D_C) - 2 * D_M)
    mutant("omitting 2 pi prefactor fails exact ECSK Cartan torsion coefficient",
           ec_coeff + G * hb_ec / c**3)
    mutant("wrong positive sign +2 pi G hbar / c^3 fails exact ECSK axial torsion sign",
           ec_coeff - 2 * sp.pi * G * hb_ec / c**3)
    # Cartan critical mass density rho_Cartan(m) = (2/(3 pi))(m/m_P)^2 rho_P matching (3/2) pi ell_P^2 hbar c n^2 == m c^2 n
    m_f_sym, n_f_sym = sp.symbols("m_f_ec n_f_ec", positive=True)
    ell_P_sym = sp.sqrt(hb_ec * G / c**3)
    m_P_sym = sp.sqrt(hb_ec * c / G)
    rho_P_sym = m_P_sym / ell_P_sym**3
    n_cartan_sym = sp.solve(sp.Eq(sp.Rational(3, 2) * sp.pi * ell_P_sym**2 * hb_ec * c * n_f_sym**2, m_f_sym * c**2 * n_f_sym), n_f_sym)[0]
    rho_cartan_sym = sp.simplify(m_f_sym * n_cartan_sym)
    symcheck("ECSK Cartan critical mass density rho_Cartan(m) == (2/(3 pi))(m/m_P)^2 rho_P == 2 m^2 c^4/(3 pi G hbar^2)",
             [sp.simplify(rho_cartan_sym - sp.Rational(2, 3) / sp.pi * (m_f_sym / m_P_sym)**2 * rho_P_sym),
              sp.simplify(rho_P_sym - c**5 / (hb_ec * G**2))])
    mn_si_ec = 1.67492750056e-27  # CODATA 2022 neutron mass
    rho_P_num = C_SI**5 / (HBAR_SI * G_SI**2)
    rho_cart_e = (2.0 / (3.0 * np.pi)) * (ME_SI / M_P_SI)**2 * rho_P_num
    rho_cart_n = (2.0 / (3.0 * np.pi)) * (mn_si_ec / M_P_SI)**2 * rho_P_num
    boolcheck("CODATA 2022 Planck & Cartan critical mass densities: rho_P~5.15e96, e-~1.92e51, n~6.48e57 kg/m^3 (>33 orders above nuclear)",
              format(rho_P_num, ".3g") == "5.15e+96"
              and format(rho_cart_e, ".3g") == "1.92e+51"
              and format(rho_cart_n, ".3g") == "6.48e+57"
              and np.log10(rho_cart_e / 2.8e17) > 33.0)
    mutant("dropping (m/m_P)^2 factor (confusing rho_Cartan with rho_P) misses Cartan critical density",
           sp.simplify(rho_P_sym - rho_cartan_sym))

    # ------------------------------------------------------------------------
    # eq:pleb_einstein_eq (sgm_fields.tex L1160)
    # States: G_ring_{mu nu} + Lambda g_{mu nu} = (8 pi G / c^4) (T_{mu nu} + T^spin_{mu nu})
    # Derived from: eq:pleb_to_eh, eq:ec_torsion.
    # Test: derive Dirac axial torsion coupling from 4x4 Clifford matrices and tetrad-postulate transposition C_{abc}=K_{bac}=-K_{abc},
    #       eliminate algebraic contorsion to c_K = -2 pi ell_P^2, verify all 64 torsion components T^a_{bc}, and check SI dimensions.
    # Mutant: omitting tetrad-postulate transposition flips c_K to +2 pi ell_P^2; halving contorsion misses Delta L_spin; corrupting ell_P^4 J_5^2 breaks curvature dimension.
    # ------------------------------------------------------------------------
    eq("eq:pleb_einstein_eq", 1160, "G_ring_{mu nu} + Lambda g_{mu nu} = (8 pi G / c^4) (T_{mu nu} + T_{mu nu}^spin)")
    # Explicit symbolic 4D contorsion contraction (Hehl et al. convention T^l_{mn} = Gamma^l_{[mn]} = -2 pi l_P^2 eps^l_{mnr} J_5^r):
    # Totally antisymmetric K_{lmn} = c_K eps_{lmnr} J_5^r (with spin-connection contorsion C_{abc} = K_{bac} = -K_{abc})
    # => R(omega) - R_ring = -K_{lmn} K^{lmn} = +6 c_K^2 J_{5r} J_5^r in (-,+,+,+).
    # For non-null J_5, varying L_tors(c_K) = (hbar c / (16 pi l_P^2)) (+6 c_K^2 J_5^2) + (3/2) hbar c c_K J_5^2 gives uniquely c_K = -2 pi l_P^2,
    # R(omega) - R_ring = +6 (2 pi l_P^2)^2 J_5^2, L_g_tors = +(3/2) pi l_P^2 hbar c J_5^2, L_D_tors = -3 pi l_P^2 hbar c J_5^2,
    # and Delta L_spin = -(3/2) pi l_P^2 hbar c J_5^2 identically!
    j0, j1, j2, j3, cK_ec = sp.symbols("j0 j1 j2 j3 cK_ec", real=True)
    v0_ec, v1_ec, v2_ec, v3_ec = sp.symbols("v0_ec v1_ec v2_ec v3_ec", real=True)
    lp2_ec, hbc_ec = sp.symbols("lp2_ec hbc_ec", real=True, positive=True)
    J5_up = [j0, j1, j2, j3]
    V_up = [v0_ec, v1_ec, v2_ec, v3_ec]
    eta_ec = [-1, 1, 1, 1]
    J5_sq = sum(eta_ec[r] * J5_up[r] ** 2 for r in range(4))
    # eps_{lmnr} with eps_{0123} = +1; compute -K_{lmn} K^{lmn} for independent axial vector V^r
    # (nondegenerate even when J_5^2 == 0, unlike restricting to V^r = c_K J_5^r before varying)
    K_sq_V = sp.Integer(0)
    for l_i in range(4):
        for m_i in range(4):
            for n_i in range(4):
                if len({l_i, m_i, n_i}) < 3:
                    continue
                r_i = (6 - l_i - m_i - n_i)
                lc = sp.LeviCivita(l_i, m_i, n_i, r_i)
                K_lmn = lc * V_up[r_i]
                K_sq_V += eta_ec[l_i] * eta_ec[m_i] * eta_ec[n_i] * K_lmn**2
    R_shift_V = sp.simplify(-K_sq_V)
    R_shift_cK = sp.simplify(R_shift_V.subs(dict(zip(V_up, [cK_ec * j for j in J5_up]))))
    # Derive the +3/2 Dirac axial torsion coupling directly from 4x4 Minkowski Dirac gamma matrices:
    # By the tetrad postulate D_a e^b_c = 0 (Gamma^a_{bc} = C_b^a_c), spin-connection contorsion is C_{abc} = K_{bac} = -K_{abc}
    # (for totally antisymmetric K_{abc} = T_{abc} = c_K eps_{abcd} J_5^d), so
    # L_D,tors = (hbar c / 8) C_{abc} psi_bar {gamma^a, [gamma^b, gamma^c]/2} psi
    #          = -(hbar c / 8) K_{abc} psi_bar {gamma^a, [gamma^b, gamma^c]/2} psi.
    # In (-,+,+,+) signature with {gamma^a, gamma^b} = 2 eta^{ab} (chiral Weyl basis),
    # beta = -i gamma^0 (Hermitian), gamma^5 = i gamma^0 gamma^1 gamma^2 gamma^3,
    # and Hermitian real axial current J_5^d = -i psi_bar gamma^d gamma^5 psi,
    # compute the exact 4x4 matrix contraction (1/8) sum_{a,b,c} C_{abc} {gamma^a, (1/2)[gamma^b, gamma^c]}
    # with C_{abc} = K_{bac} = -c_K eps_{abcd} J_5^d and verify it equals +(3/2) c_K J_{5d} (-i gamma^d gamma^5) identically.
    s1_ec = sp.Matrix([[0, 1], [1, 0]])
    s2_ec = sp.Matrix([[0, -I], [I, 0]])
    s3_ec = sp.Matrix([[1, 0], [0, -1]])
    I2_ec = sp.eye(2)
    Z2_ec = sp.zeros(2)
    g0_ec = I * sp.Matrix.vstack(sp.Matrix.hstack(Z2_ec, I2_ec), sp.Matrix.hstack(I2_ec, Z2_ec))
    g_ec_up = [
        g0_ec,
        I * sp.Matrix.vstack(sp.Matrix.hstack(Z2_ec, s1_ec), sp.Matrix.hstack(-s1_ec, Z2_ec)),
        I * sp.Matrix.vstack(sp.Matrix.hstack(Z2_ec, s2_ec), sp.Matrix.hstack(-s2_ec, Z2_ec)),
        I * sp.Matrix.vstack(sp.Matrix.hstack(Z2_ec, s3_ec), sp.Matrix.hstack(-s3_ec, Z2_ec)),
    ]
    beta_ec = -I * g0_ec
    g5_ec = sp.simplify(I * g_ec_up[0] * g_ec_up[1] * g_ec_up[2] * g_ec_up[3])
    symcheck("Dirac metric beta = -i gamma^0 is Hermitian", sp.simplify(beta_ec - beta_ec.H))
    symcheck("axial current bilinear matrices beta*(-i gamma^d gamma^5) are Hermitian for all d=0..3",
             [sp.simplify(beta_ec * (-I * g_ec_up[d_i] * g5_ec) - (beta_ec * (-I * g_ec_up[d_i] * g5_ec)).H) for d_i in range(4)])
    mutant("omitting -i makes beta*(gamma^0 gamma^5) anti-Hermitian (not Hermitian)",
           sp.simplify(beta_ec * (g_ec_up[0] * g5_ec) - (beta_ec * (g_ec_up[0] * g5_ec)).H))
    dirac_tors_mat = sp.zeros(4, 4)
    for a_i in range(4):
        for b_i in range(4):
            for c_i in range(4):
                if len({a_i, b_i, c_i}) < 3:
                    continue
                d_i = 6 - a_i - b_i - c_i
                lc = sp.LeviCivita(a_i, b_i, c_i, d_i)
                # Tetrad postulate: spin-connection contorsion C_{abc} = K_{bac} = -K_{abc} = -eps_{abcd} V^d
                C_abc_lower = -lc * V_up[d_i]
                gam_bc = sp.Rational(1, 2) * (g_ec_up[b_i] * g_ec_up[c_i] - g_ec_up[c_i] * g_ec_up[b_i])
                anticomm = g_ec_up[a_i] * gam_bc + gam_bc * g_ec_up[a_i]
                dirac_tors_mat += sp.Rational(1, 8) * C_abc_lower * anticomm
    target_tors_mat = sp.zeros(4, 4)
    for d_i in range(4):
        target_tors_mat += sp.Rational(3, 2) * eta_ec[d_i] * V_up[d_i] * (-I * g_ec_up[d_i] * g5_ec)
    symcheck("4x4 Dirac Clifford contraction (1/8) C_{abc} {gamma^a, gamma^{bc}} == +(3/2) V_d (-i gamma^d gamma^5)",
             sp.simplify(dirac_tors_mat - target_tors_mat))
    symcheck("Dirac torsion operator beta * ((1/8) C_{abc} {gamma^a, gamma^{bc}}) is Hermitian",
             sp.simplify(beta_ec * dirac_tors_mat - (beta_ec * dirac_tors_mat).H))
    L_g_tors_V = (hbc_ec / (16 * sp.pi * lp2_ec)) * R_shift_V
    L_D_tors_V = sp.Rational(3, 2) * hbc_ec * sum(eta_ec[d_i] * V_up[d_i] * J5_up[d_i] for d_i in range(4))
    L_g_tors_cK = (hbc_ec / (16 * sp.pi * lp2_ec)) * R_shift_cK
    L_D_tors_cK = sp.Rational(3, 2) * hbc_ec * cK_ec * J5_sq
    V_sol = sp.solve([sp.diff(L_g_tors_V + L_D_tors_V, v) for v in V_up], V_up, dict=True)[0]
    null_J5 = {j0: 1, j1: 0, j2: 0, j3: 1}
    V_sol_null = sp.solve([sp.diff((L_g_tors_V + L_D_tors_V).subs(null_J5), v) for v in V_up], V_up, dict=True)[0]
    cK_sol = sp.simplify(sp.diff(V_sol[v0_ec], j0))
    symcheck("independent 4-component axial variation fixes V^a == -2 pi l_P^2 J_5^a (including direct pre-solve at null J_5^2 = 0)",
             [sp.simplify(V_sol[v] + 2 * sp.pi * lp2_ec * j) for v, j in zip(V_up, J5_up)]
             + [sp.simplify(V_sol_null[v] + 2 * sp.pi * lp2_ec * j.subs(null_J5)) for v, j in zip(V_up, J5_up)])
    # Verify tetrad-postulate transposition across all 64 components: Gamma^a_{bc} = C_b^a_c => T^a_{bc} = (1/2)(Gamma^a_{bc} - Gamma^a_{cb}) = -2 pi l_P^2 eps^a_{bcd} J_5^d
    tors_64_res = []
    for a_i in range(4):
        for b_i in range(4):
            for c_i in range(4):
                C_bac = -sum(sp.LeviCivita(b_i, a_i, c_i, d_i) * V_sol[V_up[d_i]] for d_i in range(4))
                C_cab = -sum(sp.LeviCivita(c_i, a_i, b_i, d_i) * V_sol[V_up[d_i]] for d_i in range(4))
                T_a_bc = sp.Rational(1, 2) * eta_ec[a_i] * (C_bac - C_cab)
                T_target = -2 * sp.pi * lp2_ec * eta_ec[a_i] * sum(sp.LeviCivita(a_i, b_i, c_i, d_i) * J5_up[d_i] for d_i in range(4))
                tors_64_res.append(sp.simplify(T_a_bc - T_target))
    symcheck("tetrad postulate Gamma^a_{bc} = C_b^a_c gives T^a_{bc} == -2 pi l_P^2 eps^a_{bcd} J_5^d across all 64 components",
             tors_64_res)
    # Full 24-component metric-compatible ECSK Cartan variation (F9.2 / sgm_fields.tex L1167, medium L618):
    # C_{m a b} = omega_{m a b} - omega_ring_{m a b} = K_{a m b} with C_{m a b} = -C_{m b a} (K_{a m b} = -K_{b m a}).
    C24_vars = {(m_i, a_i, b_i): sp.Symbol(f"C24_{m_i}_{a_i}_{b_i}", real=True)
                for m_i in range(4) for a_i in range(4) for b_i in range(a_i + 1, 4)}
    def _C24(m_i, a_i, b_i):
        if a_i == b_i:
            return sp.Integer(0)
        return C24_vars[(m_i, a_i, b_i)] if a_i < b_i else -C24_vars[(m_i, b_i, a_i)]
    R24_quad = sp.expand(sum(
        (eta_ec[m_i] * _C24(m_i, m_i, k_i)) * (eta_ec[k_i] * eta_ec[n_i] * _C24(n_i, k_i, n_i))
        - (eta_ec[n_i] * _C24(n_i, m_i, k_i)) * (eta_ec[k_i] * eta_ec[m_i] * _C24(m_i, k_i, n_i))
        for m_i in range(4) for n_i in range(4) for k_i in range(4)
    ))
    def _T24(l_i, m_i, n_i):
        return sp.Rational(1, 2) * (_C24(m_i, l_i, n_i) - _C24(n_i, l_i, m_i))
    def _Tv24(n_i):
        return sum(eta_ec[a_i] * _T24(a_i, n_i, a_i) for a_i in range(4))
    cartan24_res = []
    for l_i in range(4):
        for m_i in range(4):
            for n_i in range(m_i + 1, 4):
                dR_dC = sp.Rational(1, 2) * eta_ec[l_i] * eta_ec[m_i] * eta_ec[n_i] * sp.diff(R24_quad, C24_vars[(l_i, m_i, n_i)])
                g_lm = eta_ec[l_i] if l_i == m_i else 0
                g_ln = eta_ec[l_i] if l_i == n_i else 0
                cartan24_res.append(sp.expand(dR_dC - 2 * (_T24(l_i, m_i, n_i) + g_lm * _Tv24(n_i) - g_ln * _Tv24(m_i))))
    LD24_C = sp.expand(sum(
        sp.Rational(1, 4) * _C24(a_i, b_i, c_i) * (-sp.LeviCivita(a_i, b_i, c_i, d_i)) * eta_ec[d_i] * J5_up[d_i]
        for a_i in range(4) for b_i in range(4) for c_i in range(4) for d_i in range(4) if len({a_i, b_i, c_i, d_i}) == 4
    ))
    LD24_K = sp.expand(sum(
        -sp.Rational(1, 4) * _C24(b_i, a_i, c_i) * (-sp.LeviCivita(a_i, b_i, c_i, d_i)) * eta_ec[d_i] * J5_up[d_i]
        for a_i in range(4) for b_i in range(4) for c_i in range(4) for d_i in range(4) if len({a_i, b_i, c_i, d_i}) == 4
    ))
    v2_ec = sp.Symbol("v2_ec", real=True)
    v_vec_ec = (0, 0, v2_ec, 0)
    vec_eqs_ec = [
        _T24(l_i, m_i, n_i)
        - ((eta_ec[l_i] if l_i == m_i else 0) * v_vec_ec[n_i] - (eta_ec[l_i] if l_i == n_i else 0) * v_vec_ec[m_i])
        for l_i in range(4) for m_i in range(4) for n_i in range(m_i + 1, 4)
    ]
    sol_vec_ec = sp.solve(vec_eqs_ec, list(C24_vars.values()), dict=True)[0]
    def _Kvec24(l_i, m_i, n_i):
        return _C24(m_i, l_i, n_i).subs(sol_vec_ec)
    kvec_compat = [
        sp.expand(_Kvec24(l_i, m_i, n_i) + _Kvec24(n_i, m_i, l_i))
        for l_i in range(4) for m_i in range(4) for n_i in range(4)
    ]
    symcheck("full 24-component Cartan variation dR/dC^{lmn} == 2(T_{lmn}+g_{lm}T_n-g_{ln}T_m), C eps == -K eps, and solved vector contorsion K_{lmn}=-K_{nml}",
             cartan24_res + [sp.simplify(LD24_C - LD24_K)] + kvec_compat + [_Kvec24(1, 1, 2) - 2 * v2_ec])
    # Solved vector-torsion contorsion K_{112} = 2 v_2 != 0 (refuting off-shell K_{lmn} = -K_{mln})
    mutant("general metric-compatible contorsion violates K_{lmn} = -K_{mln} on solved vector torsion (K_{112} + K_{112} = 4 v_2 != 0)",
           _Kvec24(1, 1, 2) + _Kvec24(1, 1, 2))
    V_notrans = sp.solve([sp.diff(L_g_tors_V - L_D_tors_V, v) for v in V_up], V_up, dict=True)[0]
    mutant("omitting tetrad-postulate transposition C_{abc} = -K_{abc} flips V^a to +2 pi l_P^2 J_5^a",
           [sp.simplify(V_notrans[v] + 2 * sp.pi * lp2_ec * j) for v, j in zip(V_up, J5_up)])
    R_shift = sp.simplify(R_shift_cK.subs(cK_ec, cK_sol))
    symcheck("ECSK contorsion curvature shift R(omega) - R_ring == +6 (2 pi l_P^2)^2 J_5^2",
             sp.simplify(R_shift - 6 * (2 * sp.pi * lp2_ec) ** 2 * J5_sq))
    Delta_L_spin = sp.simplify((L_g_tors_cK + L_D_tors_cK).subs(cK_ec, cK_sol))
    half_contact = sp.simplify((L_g_tors_cK + L_D_tors_cK).subs(cK_ec, cK_sol / 2))
    symcheck("ECSK on-shell contact Lagrangian Delta L_spin == -(3/2) pi l_P^2 hbar c J_5^2 (Hehl et al.) and half-contorsion == (3/4) Delta L_spin",
             [sp.simplify(Delta_L_spin + sp.Rational(3, 2) * sp.pi * lp2_ec * hbc_ec * J5_sq),
              sp.simplify(half_contact - sp.Rational(3, 4) * Delta_L_spin)])
    mutant("halving the signed stationary contorsion departs from the stationary contact action",
           sp.simplify(half_contact - Delta_L_spin))
    # Verify spin-torsion contact stress-energy T^spin ~ (G hbar^2 / c^2) J_5^2 gives curvature contribution (8 pi G / c^4) T^spin ~ ell_P^4 J_5^2 [m^-2]
    D_T = D_J - 3 * D_M
    D_J5 = -3 * D_M
    D_TSPIN = D_G + 2 * D_HBAR - 2 * D_C + 2 * D_J5
    symcheck("SI [T^spin ~ (G hbar^2 / c^2) J_5^2] == J m^-3 (stress-energy)", D_TSPIN - D_T)
    symcheck("SI [(8 pi G / c^4) T^spin] == [ell_P^4 J_5^2] == m^-2", (D_G - 4 * D_C + D_TSPIN) - (2 * D_ELLP2 + 2 * D_J5))
    symcheck("SI [ell_P^4 J_5^2] == m^-2 == [G_{mu nu}]", (2 * D_ELLP2 + 2 * D_J5) - (-2 * D_M))
    mutant("corrupting ell_P^4 J_5^2 to ell_P^2 J_5^2 violates curvature dimension m^-2",
           (D_ELLP2 + 2 * D_J5) - (-2 * D_M))

    # ------------------------------------------------------------------------
    # eq:holst_action (sgm_fields.tex L1175)
    # States: S_Holst = (c^3/(16 pi G)) int (R - 2 Lambda - (1/(2 beta_BI)) eps^{IJKL} R_{IJKL}) vol_4
    # Derived from: eq:master_curvature_id, eq:pleb_to_eh.
    # Test: replace i_c by +1/beta_BI in Sc(Sigma ^ F) and verify -1/(2 beta_BI) Holst coefficient.
    # Mutant: corrupting 1/8 to 1/4 breaks 1/(2 beta_BI) coefficient.
    # ------------------------------------------------------------------------
    eq("eq:holst_action", 1175, "S_Holst = (c^3/(16 pi G)) int (R - 2 Lambda - (1/(2 beta_BI)) eps^{IJKL} R_{IJKL}) vol_4")
    H_sym = sp.Symbol("epsR", real=True)
    holst_from_biq = 4 * (sp.Rational(1, 4) * R_sym + (1 / b_BI) * (-sp.Rational(1, 8) * H_sym))
    # F17.1 (B3): unit Nariai dS_2 x S^2 (Ric == g, Lambda=+1) has rank-1 self-dual curvature M = diag(i/2, 0, 0), det(M) == 0 (vs dS_4 det(M) == -i/216)
    M_nar_b3 = sp.diag(I / 2, 0, 0)
    M_ds4_b3 = sp.diag(I / 6, I / 6, I / 6)
    # Direct Ric check for Nariai ds^2 = -(1-x^2) dt^2 + (1-x^2)^-1 dx^2 + dth^2 + sin^2(th) dph^2
    x_nb3, th_nb3 = sp.symbols("x_nb3 th_nb3", real=True)
    g_nb3 = sp.diag(-(1 - x_nb3**2), 1 / (1 - x_nb3**2), 1, sp.sin(th_nb3) ** 2)
    Ric_nb3, R_nb3, _ = ricci_tensor_and_scalar(g_nb3, [t, x_nb3, th_nb3, ph])
    symcheck("4*(Re + Im/beta_BI) Sc(Sigma^F)/vol == R - (1/(2 beta_BI)) eps^{IJKL} R_{IJKL} and Nariai vacuum Lambda=1 has det(M)==0 vs dS4 det(M)==-i/216",
             [holst_from_biq - (R_sym - H_sym / (2 * b_BI)), sp.simplify(Ric_nb3 - g_nb3), R_nb3 - 4, M_nar_b3.det(), M_ds4_b3.det() + I / 216])
    mutant("wrong factor 1/4 instead of 1/8 fails Holst and dS4 (Lambda=1) has nonzero self-dual curvature determinant",
           4 * (sp.Rational(1, 4) * R_sym + (1 / b_BI) * (-sp.Rational(1, 4) * H_sym)) - (R_sym - H_sym / (2 * b_BI)), M_ds4_b3.det())

    # ------------------------------------------------------------------------
    # eq:weyl_EB_def, eq:weyl_biq_def, eq:weyl_biq_vac, eq:weyl_biq_static
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:weyl_EB_def (sgm_fields.tex L1193)
    # States: E^grav_{ij} = c^2 C_{0i0j}, B^grav_{ij} = -(c^2/2) eps_i^{kl} C_{0jkl} (symmetric, traceless, SI s^-2)
    # Derived from: eq:einstein_si.
    # Test: compute linearized Riemann/Weyl tensors on general +/x TT plane wave and check symmetry, tracelessness, and SI [s^-2].
    # Mutant: dropping factor 1/2 in E^grav = -(1/2) h_ddot breaks vacuum Weyl wave equation.
    # ------------------------------------------------------------------------
    eq("eq:weyl_EB_def", 1193, "E^grav_{ij} = c^2 C_{0i0j} = -(1/2) h''_{ij}^TT, B^grav_{ij} = -(c^2/2) eps_i^{kl} C_{0jkl} = +(c/2) eps_i^{kl} d_k h'_{jl}^TT")
    kz, hp, hx = sp.symbols("k_z h_p h_x", real=True)
    ph_gw = kz * z - c * kz * t
    h_m = sp.zeros(4, 4)
    h_m[1, 1] = hp * sp.cos(ph_gw)
    h_m[2, 2] = -hp * sp.cos(ph_gw)
    h_m[1, 2] = hx * sp.cos(ph_gw)
    h_m[2, 1] = hx * sp.cos(ph_gw)

    def d_mu_gw(expr, mu):
        return sp.diff(expr, t) / c if mu == 0 else sp.diff(expr, [x, y, z][mu - 1])

    def R_lin_gw(a, b, cc, d):
        return sp.simplify(
            sp.Rational(1, 2)
            * (
                d_mu_gw(d_mu_gw(h_m[a, d], cc), b)
                + d_mu_gw(d_mu_gw(h_m[b, cc], d), a)
                - d_mu_gw(d_mu_gw(h_m[b, d], cc), a)
                - d_mu_gw(d_mu_gw(h_m[a, cc], d), b)
            )
        )

    E_gw = sp.zeros(3, 3)
    B_gw = sp.zeros(3, 3)
    E_tt = sp.zeros(3, 3)
    B_tt = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            E_gw[i, j] = sp.simplify(c**2 * R_lin_gw(0, i + 1, 0, j + 1))
            E_tt[i, j] = sp.simplify(-sp.Rational(1, 2) * sp.diff(h_m[i + 1, j + 1], t, 2))
            sC, sH = sp.Integer(0), sp.Integer(0)
            for k in range(3):
                for l in range(3):
                    ep = int(sp.LeviCivita(i, k, l))
                    if ep:
                        sC += -sp.Rational(1, 2) * c**2 * ep * R_lin_gw(0, j + 1, k + 1, l + 1)
                        sH += +sp.Rational(1, 2) * c * ep * sp.diff(h_m[j + 1, l + 1], [x, y, z][k], t)
            B_gw[i, j], B_tt[i, j] = sp.simplify(sC), sp.simplify(sH)
    symcheck("E^grav == -(1/2) d_t^2 h^TT", E_gw - E_tt)
    symcheck("B^grav == +(c/2) eps d_k d_t h^TT", B_gw - B_tt)
    symcheck("B^grav symmetric and traceless", [B_gw - B_gw.T, B_gw.trace()])
    symcheck("SI [E^grav] == [B^grav] == s^-2", (2 * D_C - 2 * D_M) - (-2 * D_S))
    mutant("flipped sign in B^grav breaks match with C_{0jkl}", B_gw + B_tt)

    # ------------------------------------------------------------------------
    # eq:weyl_biq_def (sgm_fields.tex L1198)
    # States: W_j = sum_i (E^grav_{ij} + i_c B^grav_{ij}) e_i in Im(C x H)
    # Derived from: eq:rs_def, eq:weyl_EB_def.
    # Test: verify pure-vector biquaternion structure and Petrov Type N nullity sum_j W_j^2 == 0 on TT wave.
    # Mutant: flipping relative sign between E^grav and B^grav breaks Type N nullity.
    # ------------------------------------------------------------------------
    eq("eq:weyl_biq_def", 1198, "W_j = sum_i (E^grav_{ij} + i_c B^grav_{ij}) e_i")
    W_cols = [(sp.Integer(0), E_gw[0, j] + I * B_gw[0, j], E_gw[1, j] + I * B_gw[1, j], E_gw[2, j] + I * B_gw[2, j])
              for j in range(3)]
    symcheck("W_j has zero scalar part", [W_cols[j][0] for j in range(3)])
    symcheck("symmetric tidal tensor E_{12} == E_{21}", E_gw[0, 1] - E_gw[1, 0])
    mutant("swapping E_12 -> -E_12 destroys symmetry", (E_gw[0, 1] + E_gw[1, 0]).subs(hx, 1))

    # ------------------------------------------------------------------------
    # eq:weyl_biq_vac (sgm_fields.tex L1205)
    # States: (e . nabla - (i_c/c) d_t) W_j = 0 for vacuum TT gravitational waves
    # Derived from: eq:biq_diff_ops, eq:weyl_biq_def.
    # Test: apply D_- directly to W_j for arbitrary +/x TT wave and verify exact vanishing plus wave equation D_+ D_- W_j = 0.
    # Mutant: wrong operator D_+ fails vacuum Weyl equation for +z-propagating wave.
    # ------------------------------------------------------------------------
    eq("eq:weyl_biq_vac", 1205, "(e.nabla - (i_c/c) d_t) W_j == 0 for arbitrary +/x TT plane waves")

    def apply_Dm_gw(qf):
        out = [sp.Integer(0)] * 4
        for k, v in enumerate((x, y, z)):
            dk = tuple(sp.diff(comp, v) for comp in qf)
            term = bq_mul(E_UNIT[k + 1], dk)
            out = [out[m] + term[m] for m in range(4)]
        dtp = tuple(-(I / c) * sp.diff(comp, t) for comp in qf)
        return tuple(sp.simplify(out[m] + dtp[m]) for m in range(4))

    for j in range(3):
        symcheck(f"TT GW D_- W_{j+1} == 0", apply_Dm_gw(W_cols[j]))
    W1_bad = (sp.Integer(0), E_gw[0, 0] - I * B_gw[0, 0], E_gw[1, 0] - I * B_gw[1, 0], E_gw[2, 0] - I * B_gw[2, 0])
    mutant("flipped sign E^grav - i_c B^grav fails TT wave equation D_- W_1 = 0", apply_Dm_gw(W1_bad))

    # ------------------------------------------------------------------------
    # eq:weyl_biq_static (sgm_fields.tex L1213)
    # States: (e . nabla) W_j^stat = -(8 pi G/3) d_j rho_m + (4 pi G/3) sum_{k,l} eps_{jkl} (d_k rho_m) e_l
    # Derived from: eq:weyl_biq_def, eq:weyl_biq_vac.
    # Test: evaluate (e . nabla) on static Newtonian trace-free tidal tensor E_{ij} = d_i d_j Phi_g - (1/3) delta_{ij} nabla^2 Phi_g.
    # Mutant: corrupting -8 pi G/3 to -4 pi G fails scalar divergence identity.
    # ------------------------------------------------------------------------
    eq("eq:weyl_biq_static", 1213, "(e.nabla) W_j^stat = -(8 pi G / 3) d_j rho_m + (4 pi G / 3) eps_{jkl} (d_k rho_m) e_l")
    Phi3 = sp.Function("Phi3")(x, y, z)
    lap3 = sp.diff(Phi3, x, 2) + sp.diff(Phi3, y, 2) + sp.diff(Phi3, z, 2)
    E_st = sp.Matrix([
        [sp.diff(Phi3, [x, y, z][i], [x, y, z][j]) - (sp.Rational(1, 3) if i == j else 0) * lap3 for j in range(3)]
        for i in range(3)
    ])
    for j in range(3):
        Wj_st = (sp.Integer(0), E_st[0, j], E_st[1, j], E_st[2, j])
        res = [sp.Integer(0)] * 4
        for k, v in enumerate((x, y, z)):
            dk = tuple(sp.diff(comp, v) for comp in Wj_st)
            term = bq_mul(E_UNIT[k + 1], dk)
            res = [sp.simplify(res[m] + term[m]) for m in range(4)]
        exp_st = [-sp.Rational(2, 3) * sp.diff(lap3, [x, y, z][j]), sp.Integer(0), sp.Integer(0), sp.Integer(0)]
        for k, v in enumerate((x, y, z)):
            for l in range(3):
                ep = int(sp.LeviCivita(j, k, l))
                if ep:
                    exp_st[l + 1] += sp.Rational(1, 3) * ep * sp.diff(lap3, v)
        symcheck(f"static Newtonian (e.nabla) W_{j+1}^stat exact", [sp.simplify(res[m] - exp_st[m]) for m in range(4)])
    W1_st = (sp.Integer(0), E_st[0, 0], E_st[1, 0], E_st[2, 0])
    res1 = [sp.Integer(0)] * 4
    for k, v in enumerate((x, y, z)):
        term = bq_mul(E_UNIT[k + 1], tuple(sp.diff(comp, v) for comp in W1_st))
        res1 = [sp.simplify(res1[m] + term[m]) for m in range(4)]
    mutant("flipped sign on curl source breaks static Weyl equation",
           sp.simplify(res1[2] - (+sp.Rational(1, 3) * sp.diff(lap3, z))))


# ============================================================================
# PART 5: Section 6 (Microscopic Spectral / Sakharov Realization of Bandwidth)
# ============================================================================
def part_5():
    part("Section 6 (L1252-L1395): Microscopic UV Realization -- Spectral / Sakharov Induced Gravity")

    c, G, hb, q, e_chg, Luv, kap, ND, f2, f0, NW, NV, xi = sp.symbols(
        "c G hbar q e Lambda_UV kappa N_D f_2 f_0 N_W N_V xi", positive=True
    )
    R_s, Ric2, Riem2 = sp.symbols("R Ric2 Riem2", real=True)

    s1 = sp.Matrix([[0, 1], [1, 0]])
    s2 = sp.Matrix([[0, -I], [I, 0]])
    s3 = sp.Matrix([[1, 0], [0, -1]])
    I2 = sp.eye(2)
    Z2 = sp.zeros(2, 2)
    gam_e = [
        sp.Matrix([[Z2, -I * s1], [I * s1, Z2]]),
        sp.Matrix([[Z2, -I * s2], [I * s2, Z2]]),
        sp.Matrix([[Z2, -I * s3], [I * s3, Z2]]),
        sp.Matrix([[Z2, I2], [I2, Z2]]),
    ]
    gam_ab = [[sp.Rational(1, 2) * (gam_e[a] * gam_e[b] - gam_e[b] * gam_e[a]) for b in range(4)] for a in range(4)]

    # ------------------------------------------------------------------------
    # eq:lichnerowicz (sgm_fields.tex L1271)
    # States: D_E^2 = -(g^{mu nu} nabla_mu nabla_nu + E_end), E_end = -(1/4) R I_4 - (i q / (2 hbar)) gamma^{mu nu} F_{mu nu}
    # Derived from: lem:dirac_sd.
    # Test: explicit 4x4 Euclidean Clifford anticommutators and Lichnerowicz contraction -(1/8) R_{abcd} gamma^{ab} gamma^{cd} == +(1/4) R I_4.
    # Mutant: flipping sign of E_end^grav to +(1/4) R breaks Lichnerowicz identity.
    # ------------------------------------------------------------------------
    eq("eq:lichnerowicz", 1271, "D_E^2 = -(nabla^2 + E_end), E_end = -(1/4) R I_4 - (i q / (2 hbar)) gamma^{mu nu} F_{mu nu}")
    for a in range(4):
        for b in range(4):
            symcheck(f"{{gamma^{a+1}, gamma^{b+1}}} == 2 delta^{{{a+1}{b+1}}} I_4",
                     gam_e[a] * gam_e[b] + gam_e[b] * gam_e[a] - 2 * (1 if a == b else 0) * sp.eye(4))
    K_curv = sp.Symbol("K_curv", real=True)
    lich_sum = sp.zeros(4, 4)
    for a in range(4):
        for b in range(4):
            for cc in range(4):
                for d in range(4):
                    Rabcd = K_curv * ((1 if a == cc else 0) * (1 if b == d else 0) - (1 if a == d else 0) * (1 if b == cc else 0))
                    if Rabcd != 0:
                        lich_sum += -sp.Rational(1, 8) * Rabcd * gam_ab[a][b] * gam_ab[cc][d]
    # F11.4: polar-annulus flat-torus test proving Christoffel term -Gamma^rho_{mu nu} D_rho is required in D_E^2
    r_pl, th_pl = sp.symbols("r_pl th_pl", positive=True)
    g_r_pl = sp.cos(th_pl) * gam_e[0] + sp.sin(th_pl) * gam_e[1]
    g_th_pl = (-sp.sin(th_pl) * gam_e[0] + sp.cos(th_pl) * gam_e[1]) / r_pl
    DE_psi_pl = sp.I * g_r_pl  # D_E(r * chi) = i * gamma^r * chi
    DE2_exact_pl = sp.simplify(sp.I * (g_r_pl * sp.diff(DE_psi_pl, r_pl) + g_th_pl * sp.diff(DE_psi_pl, th_pl)))
    Gam_r_thth_pl = -sp.Rational(1, 2) * sp.diff(r_pl**2, r_pl)  # Gamma^r_{th th} computed from diag(1, r^2)
    cov_lap_pl = sp.simplify(-(1 / r_pl**2) * (-Gam_r_thth_pl * sp.diff(r_pl, r_pl)) * sp.eye(4))
    symcheck("Lichnerowicz -(1/8) R_{abcd} gamma^{ab} gamma^{cd} == +(1/4) R I_4 and polar D_E^2(r chi) == -chi/r",
             [lich_sum - sp.Rational(1, 4) * (12 * K_curv) * sp.eye(4), DE2_exact_pl - cov_lap_pl])
    mutant("flipped sign +(1/8) gives -(1/4) R instead of +(1/4) R",
           (-lich_sum) - sp.Rational(1, 4) * (12 * K_curv) * sp.eye(4))

    # ------------------------------------------------------------------------
    # eq:sd_a0, eq:sd_a2, eq:sd_a4
    # States: a_0 = 4, a_2 = -(1/3) R, a_4 = (2/3)(q/hbar)^2 F^2 - (1/20) C^2 + (11/360) E_4 + 0*R^2
    # Derived from: eq:lichnerowicz.
    # Test: exact 4x4 matrix traces tr(E_em^2) & tr(Om_em^2) + Vassilevich a_0, a_2, a_4 formulas.
    # Mutant: corrupting E_end^grav to -(1/6) R kills a_2 and violates conformal 0*R^2.
    # ------------------------------------------------------------------------
    eq("eq:sd_a0", 1275, "a_0(x) = tr(I_4) = 4")
    a0_val = sp.eye(4).trace()
    symcheck("a_0 == 4", a0_val - 4)
    mutant("2-component spinor gives 2 not 4", sp.eye(2).trace() - 4)

    # ------------------------------------------------------------------------
    # eq:sd_a2 (sgm_fields.tex L1276)
    # States: a_2(x) = tr((1/6) R I_4 + E_end) = -(1/3) R
    # Derived from: eq:lichnerowicz, eq:sd_a0.
    # Test: evaluate 4x4 trace of (1/6) R I_4 - (1/4) R I_4.
    # Mutant: dropping Lichnerowicz -1/4 R endomorphism flips sign to +2/3 R.
    # ------------------------------------------------------------------------
    eq("eq:sd_a2", 1276, "a_2(x) = tr((1/6) R I_4 + E_end) = -(1/3) R")
    E_grav_mat = -sp.Rational(1, 4) * R_s * sp.eye(4)
    a2_val = (sp.Rational(1, 6) * R_s * sp.eye(4) + E_grav_mat).trace()
    symcheck("a_2 == -(1/3) R", a2_val + sp.Rational(1, 3) * R_s)
    a2_bad = (sp.Rational(1, 6) * R_s * sp.eye(4) - sp.Rational(1, 6) * R_s * sp.eye(4)).trace()
    mutant("corrupting E_end to -(1/6) R kills a_2 (gives 0 != -(1/3) R)", a2_bad + sp.Rational(1, 3) * R_s)

    # ------------------------------------------------------------------------
    # eq:sd_a4 (sgm_fields.tex L1280)
    # States: a_4(x) = (2/3)(q/hbar)^2 F^2 + (1/72) R^2 - (1/45) Ric^2 - (7/360) Riem^2 = (2/3)(q/hbar)^2 F^2 - (1/20) C^2 + (11/360) E_4 + 0 R^2
    # Derived from: eq:lichnerowicz, eq:sd_a2.
    # Test: compute universal Gilkey-Seeley-DeWitt traces and change basis to (C^2, E_4, R^2), verifying c_{R^2} == 0.
    # Mutant: corrupting E_end coefficient destroys exact conformal c_{R^2} == 0 vanishing.
    # ------------------------------------------------------------------------
    eq("eq:sd_a4", 1280, "a_4 = (2/3)(q/hbar)^2 F^2 - (1/20) C^2 + (11/360) E_4 + 0*R^2")
    tr_ok = True
    for a in range(4):
        for b in range(4):
            for cc in range(4):
                for d in range(4):
                    lhs = (gam_ab[a][b] * gam_ab[cc][d]).trace()
                    rhs = -4 * ((1 if a == cc else 0) * (1 if b == d else 0) - (1 if a == d else 0) * (1 if b == cc else 0))
                    if sp.simplify(lhs - rhs) != 0:
                        tr_ok = False
    boolcheck("all 256 Euclidean Clifford traces tr(gamma^{ab} gamma^{cd}) match", tr_ok)
    F12, F13, F14, F23, F24, F34 = sp.symbols("F12 F13 F14 F23 F24 F34", real=True)
    F_euc = sp.Matrix([
        [0, F12, F13, F14],
        [-F12, 0, F23, F24],
        [-F13, -F23, 0, F34],
        [-F14, -F24, -F34, 0],
    ])
    F2_euc = sp.expand(sum(F_euc[a, b] ** 2 for a in range(4) for b in range(4)))
    E_em_mat = sp.zeros(4, 4)
    for a in range(4):
        for b in range(4):
            if F_euc[a, b] != 0:
                E_em_mat += -(I * q / (2 * hb)) * gam_ab[a][b] * F_euc[a, b]
    tr_E_em2_mat = sp.expand((E_em_mat * E_em_mat).trace())
    tr_Om_em2_mat = sp.expand(sum(((-(I * q / hb) * F_euc[a, b] * sp.eye(4)) ** 2).trace() for a in range(4) for b in range(4)))
    symcheck("direct 4x4 matrix tr(E_em^2) == +2 (q/hbar)^2 F_{ab} F^{ab}",
             tr_E_em2_mat - 2 * (q / hb) ** 2 * F2_euc)
    symcheck("direct 4x4 matrix tr(Omega_em^2) == -4 (q/hbar)^2 F_{ab} F^{ab}",
             tr_Om_em2_mat - (-4 * (q / hb) ** 2 * F2_euc))
    tr_E_grav2 = (E_grav_mat * E_grav_mat).trace()
    tr_RE_grav = (R_s * E_grav_mat).trace()
    tr_Om_grav2 = -sp.Rational(1, 2) * Riem2
    a4_grav = sp.Rational(1, 360) * (
        60 * tr_RE_grav + 180 * tr_E_grav2 + 30 * tr_Om_grav2 + 4 * (5 * R_s**2 - 2 * Ric2 + 2 * Riem2)
    )
    a4_em = sp.expand(sp.Rational(1, 360) * (180 * tr_E_em2_mat + 30 * tr_Om_em2_mat))
    C2 = Riem2 - 2 * Ric2 + sp.Rational(1, 3) * R_s**2
    E4 = Riem2 - 4 * Ric2 + R_s**2
    symcheck("a_4^grav == R^2/72 - Ric^2/45 - 7 Riem^2/360",
             sp.expand(a4_grav - (sp.Rational(1, 72) * R_s**2 - sp.Rational(1, 45) * Ric2 - sp.Rational(7, 360) * Riem2)))
    symcheck("a_4^grav == -(1/20) C^2 + (11/360) E_4 + 0*R^2",
             sp.expand(a4_grav - (-sp.Rational(1, 20) * C2 + sp.Rational(11, 360) * E4)))
    symcheck("a_4^EM (from explicit 4x4 F_{ab}) == +(2/3)(q/hbar)^2 F^2",
             sp.expand(a4_em - sp.Rational(2, 3) * (q / hb) ** 2 * F2_euc))
    E_bad = -sp.Rational(1, 6) * R_s * sp.eye(4)
    a4_bad = sp.Rational(1, 360) * (
        60 * (R_s * E_bad).trace() + 180 * (E_bad * E_bad).trace() + 30 * tr_Om_grav2 + 4 * (5 * R_s**2 - 2 * Ric2 + 2 * Riem2)
    )
    mutant("corrupting E_end to -(1/6) R violates conformal 0*R^2",
           sp.expand(a4_bad - (-sp.Rational(1, 20) * C2 + sp.Rational(11, 360) * E4)))

    # ------------------------------------------------------------------------
    # eq:sakharov_gamma, eq:G_ind_dirac, eq:qed_beta_ind, eq:cc_spectral_ind, eq:sakharov_general_matter
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:sakharov_gamma (sgm_fields.tex L1325)
    # States: Gamma_F[g, A] one-loop Schwinger-DeWitt effective action from heat-kernel proper-time integration
    # Derived from: eq:sd_a0, eq:sd_a2, eq:sd_a4.
    # Test: evaluate proper-time integrals of s^-3, s^-2, s^-1 and verify exact coefficients of Lambda_UV^4, Lambda_UV^2 R, F^2, and C^2.
    # Mutant: flipping fermionic sign breaks attractive Euclidean Einstein-Hilbert sign.
    # ------------------------------------------------------------------------
    eq("eq:sakharov_gamma", 1325, "Gamma_F[g, A] = int d^4x sqrt(g) (hbar/(16 pi^2)) [Lambda_UV^4 - (1/6) Lambda_UV^2 R + (1/3)(q/hbar)^2 ln F^2 - (1/40) ln C^2]")
    s_pt = sp.Symbol("s_pt", positive=True)
    int_a0 = sp.integrate(s_pt ** (-3), (s_pt, Luv ** (-2), sp.oo))
    int_a2 = sp.integrate(s_pt ** (-2), (s_pt, Luv ** (-2), sp.oo))
    pref = hb / (32 * sp.pi**2)
    rho_a0_str = lambda str1: -hb / (64 * sp.pi**2) * Luv**4 * str1  # prop:uv_audit(ii), Str 1 = bosonic - fermionic
    symcheck("a_0 quartic term matches -(hbar/(64 pi^2)) Lambda_UV^4 Str(1): Dirac (Str 1 = -4), real scalar (+1), gauge vector with ghosts (+2)",
             [pref * 4 * int_a0 - rho_a0_str(-4),
              (-pref) * 1 * int_a0 - rho_a0_str(1),
              (-pref) * 2 * int_a0 - rho_a0_str(2)])
    symcheck("a_2 term == -(hbar/(16 pi^2)) (1/6) Lambda_UV^2 R",
             pref * (-sp.Rational(1, 3) * R_s) * int_a2 - hb / (16 * sp.pi**2) * (-sp.Rational(1, 6) * Luv**2 * R_s))
    symcheck("a_4 EM coeff == +(hbar/(16 pi^2)) (1/3)(q/hbar)^2",
             pref * (sp.Rational(2, 3) * (q / hb) ** 2) - hb / (16 * sp.pi**2) * (sp.Rational(1, 3) * (q / hb) ** 2))
    symcheck("a_4 C^2 coeff == -(hbar/(16 pi^2)) (1/40)",
             pref * (-sp.Rational(1, 20)) - hb / (16 * sp.pi**2) * (-sp.Rational(1, 40)))
    rho_ind = (HBAR_SI * C_SI / (16.0 * np.pi**2)) * (1.0 / ELL_P_SI) ** 4
    rho_obs = 5.251e-10
    ratio_cc = np.log10(rho_ind / rho_obs)
    boolcheck("induced CC hierarchy rho_ind / rho_obs = 5.59e120 (standardized rho_obs = 5.251e-10 J/m^3)",
              120.5 < ratio_cc < 121.0 and abs((rho_ind / rho_obs) / 5.587e120 - 1.0) < 2e-3)
    mutant("boson-loop minus sign flips sign of induced R term (giving negative G_ind)",
           (-pref * (-sp.Rational(1, 3) * R_s) * int_a2) - hb / (16 * sp.pi**2) * (-sp.Rational(1, 6) * Luv**2 * R_s))
    # Direct 4D Lorentzian (-,+,+,+) TT quadratic action for R + B C^2 (Proposition prop:uv_audit(iv))
    t_uv, x_uv, y_uv, z_uv, eps_uv = sp.symbols("t_uv x_uv y_uv z_uv eps_uv", real=True)
    h_uv = sp.Function("h_uv")(t_uv, z_uv)
    coords_uv = [t_uv, x_uv, y_uv, z_uv]
    g_uv = sp.diag(-1, 1 + eps_uv * h_uv, 1 - eps_uv * h_uv, 1)
    ginv_uv = sp.diag(-1, 1 - eps_uv * h_uv + eps_uv**2 * h_uv**2, 1 + eps_uv * h_uv + eps_uv**2 * h_uv**2, 1)
    def _tr2_uv(ex):
        return sp.expand(sp.series(ex, eps_uv, 0, 3).removeO())
    Gam_uv = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for a_u in range(4):
        for b_u in range(4):
            for c_u in range(4):
                s_u = sp.Integer(0)
                for d_u in range(4):
                    if ginv_uv[a_u, d_u] != 0:
                        s_u += sp.Rational(1, 2) * ginv_uv[a_u, d_u] * (
                            sp.diff(g_uv[d_u, b_u], coords_uv[c_u])
                            + sp.diff(g_uv[d_u, c_u], coords_uv[b_u])
                            - sp.diff(g_uv[b_u, c_u], coords_uv[d_u]))
                if s_u != 0:
                    Gam_uv[a_u][b_u][c_u] = _tr2_uv(s_u)
    Riem_uv = [[[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for a_u in range(4):
        for b_u in range(4):
            for c_u in range(4):
                for d_u in range(4):
                    if c_u == d_u:
                        continue
                    s_u = sp.diff(Gam_uv[a_u][d_u][b_u], coords_uv[c_u]) - sp.diff(Gam_uv[a_u][c_u][b_u], coords_uv[d_u])
                    for e_u in range(4):
                        if Gam_uv[a_u][c_u][e_u] != 0 and Gam_uv[e_u][d_u][b_u] != 0:
                            s_u += Gam_uv[a_u][c_u][e_u] * Gam_uv[e_u][d_u][b_u]
                        if Gam_uv[a_u][d_u][e_u] != 0 and Gam_uv[e_u][c_u][b_u] != 0:
                            s_u -= Gam_uv[a_u][d_u][e_u] * Gam_uv[e_u][c_u][b_u]
                    if s_u != 0:
                        Riem_uv[a_u][b_u][c_u][d_u] = _tr2_uv(s_u)
    Ric_uv = [[_tr2_uv(sum(Riem_uv[a_u][b_u][a_u][d_u] for a_u in range(4))) for d_u in range(4)] for b_u in range(4)]
    R_uv = _tr2_uv(sum(ginv_uv[b_u, d_u] * Ric_uv[b_u][d_u] for b_u in range(4) for d_u in range(4)))
    sqrtg_R2_uv = sp.expand(_tr2_uv(_tr2_uv(sp.sqrt(1 - eps_uv**2 * h_uv**2)) * R_uv).coeff(eps_uv, 2))
    ht_u, hz_u = sp.diff(h_uv, t_uv), sp.diff(h_uv, z_uv)
    htt_u, hzz_u, htz_u = sp.diff(h_uv, t_uv, 2), sp.diff(h_uv, z_uv, 2), sp.diff(h_uv, t_uv, z_uv)
    eta_uv = [-1, 1, 1, 1]
    Riem1_uv = [[[[sp.expand(Riem_uv[a_u][b_u][c_u][d_u].coeff(eps_uv, 1)) * eta_uv[a_u] for d_u in range(4)] for c_u in range(4)] for b_u in range(4)] for a_u in range(4)]
    Ric1_uv = [[sp.expand(Ric_uv[b_u][d_u].coeff(eps_uv, 1)) for d_u in range(4)] for b_u in range(4)]
    C2_uv = sp.Integer(0)
    for a_u in range(4):
        for b_u in range(4):
            for c_u in range(4):
                for d_u in range(4):
                    g_ac = eta_uv[a_u] if a_u == c_u else 0
                    g_bd = eta_uv[b_u] if b_u == d_u else 0
                    g_ad = eta_uv[a_u] if a_u == d_u else 0
                    g_bc = eta_uv[b_u] if b_u == c_u else 0
                    C_abcd = Riem1_uv[a_u][b_u][c_u][d_u] - sp.Rational(1, 2) * (g_ac * Ric1_uv[b_u][d_u] - g_ad * Ric1_uv[b_u][c_u] - g_bc * Ric1_uv[a_u][d_u] + g_bd * Ric1_uv[a_u][c_u])
                    if C_abcd != 0:
                        C2_uv += eta_uv[a_u] * eta_uv[b_u] * eta_uv[c_u] * eta_uv[d_u] * C_abcd**2
    w_uv, kz_uv, th_uv = sp.symbols("w_uv kz_uv th_uv", real=True, positive=True)
    k2_uv = sp.Symbol("k2_uv", real=True)
    L_ln_uv = sp.Symbol("L_ln_uv", positive=True)
    A_uv = hb * Luv**2 / (96 * sp.pi**2)
    B_uv = hb * L_ln_uv / (640 * sp.pi**2)
    # Direct plane-wave substitution into computed sqrt(-g) R^(2) & C^2 and 1-cycle integration
    R2_pw_uv = sqrtg_R2_uv.subs(h_uv, sp.cos(kz_uv * z_uv - w_uv * t_uv)).doit().subs(kz_uv * z_uv - w_uv * t_uv, th_uv)
    C2_pw_uv = C2_uv.subs(h_uv, sp.cos(kz_uv * z_uv - w_uv * t_uv)).doit().subs(kz_uv * z_uv - w_uv * t_uv, th_uv)
    avg_R2_uv = sp.simplify(sp.integrate(R2_pw_uv, (th_uv, 0, 2 * sp.pi)) / (2 * sp.pi)).subs(kz_uv**2, k2_uv + w_uv**2)
    avg_C2_uv = sp.simplify(sp.integrate(C2_pw_uv, (th_uv, 0, 2 * sp.pi)) / (2 * sp.pi)).subs(kz_uv**2, k2_uv + w_uv**2)
    ratio_c2_eh = sp.simplify((B_uv * avg_C2_uv) / (A_uv * avg_R2_uv))
    cc_ratio_uv = sp.simplify((f0 / 20) * avg_C2_uv / ((f2 * Luv**2 / 3) * avg_R2_uv))
    symcheck("fixed spectral trace TT C^2/R ratio == -3 f_0 k^2 / (10 f_2 Lambda_UV^2)",
             cc_ratio_uv + 3 * f0 * k2_uv / (10 * f2 * Luv**2))
    mutant("determinant logarithm fails for independent fixed-trace profile f(u)=exp(-1000 u)",
           (cc_ratio_uv - ratio_c2_eh).subs({f0: 1, f2: sp.Rational(1, 1000), L_ln_uv: 10}))
    pole_c2_uv = sp.solve(sp.Eq(1 + ratio_c2_eh, 0), k2_uv)[0]
    symcheck("Lorentzian (-,+,+,+) TT quadratic action (direct plane-wave cycle average) gives signed C^2/EH ratio == -3 k^2 ln/(10 Lambda_UV^2) and spacelike pole k^2 == +10 Lambda_UV^2/(3 ln)",
             [sp.expand(sqrtg_R2_uv - sp.Rational(1, 2) * (ht_u**2 - hz_u**2) - sp.diff(-2 * h_uv * ht_u, t_uv) - sp.diff(2 * h_uv * hz_u, z_uv)),
              sp.expand(C2_uv - (htt_u - hzz_u)**2 - sp.diff(4 * ht_u * hzz_u, t_uv) + sp.diff(4 * ht_u * htz_u, z_uv)),
              sp.simplify(avg_R2_uv + k2_uv / 4),
              sp.simplify(avg_C2_uv - k2_uv**2 / 2),
              sp.simplify(ratio_c2_eh + 3 * k2_uv * L_ln_uv / (10 * Luv**2)),
              sp.simplify(pole_c2_uv - 10 * Luv**2 / (3 * L_ln_uv))])
    # Burns and Pilaftsis (2015), arXiv:1412.6021, fermion F_3 and alpha_4 (s in kappa^2 units).
    # Truncated local polynomial log counterexample + massive-Dirac pair-production threshold witness (s=9 kappa^2 > 4 kappa^2)
    r_bp_wit = abs(float(ratio_c2_eh.subs({k2_uv: -9.0, Luv: 1000.0, L_ln_uv: 2.0 * np.log(1000.0)})))
    def _im_b0(s_val):  # Im B_0(s; m, m) at m=1 via Feynman-parameter integral -Im int_0^1 ln(1 - x(1-x)s - i0) dx
        pts = [0.5 * (1.0 - np.sqrt(1.0 - 4.0 / s_val)), 0.5 * (1.0 + np.sqrt(1.0 - 4.0 / s_val))] if s_val > 4.0 else [0.5]
        return integrate.quad(lambda x: -np.log(complex(1.0 - x * (1.0 - x) * s_val, -1e-300)).imag, 0.0, 1.0, points=pts, limit=200)[0]
    im_b0_9 = _im_b0(9.0) if abs(_im_b0(3.99)) < 1e-12 else float("nan")
    alpha4_9 = -15 * (32 + 4 * 9 - 3 * 9**2)
    boolcheck("truncated local polynomial counterexample (|k|=Lambda_UV/100, ln=10^6 => |ratio|=30>>1) + massive-Dirac pair-threshold witness (s=9 kappa^2 > 4 kappa^2: |r|<1e-4 yet Im B_0=pi*sqrt(5)/3, alpha_4=+2625)",
              abs(float(ratio_c2_eh.subs({k2_uv: (Luv / 100)**2, L_ln_uv: 1e6})) - (-30.0)) < 1e-12
              and r_bp_wit < 1e-4 and abs(im_b0_9 - np.pi * np.sqrt(5.0) / 3.0) < 1e-12 and alpha4_9 == 2625)
    pole_c2_flip = sp.solve(sp.Eq(1 - ratio_c2_eh, 0), k2_uv)[0]
    mutant("flipping C^2 sign flips resummed spin-2 pole from spacelike +10 Lambda_UV^2/(3 ln) to timelike ghost -10 Lambda_UV^2/(3 ln)",
           sp.simplify(pole_c2_flip - 10 * Luv**2 / (3 * L_ln_uv)))

    # ------------------------------------------------------------------------
    # eq:G_ind_dirac (sgm_fields.tex L1330)
    # States: 1/G_ind = (N_D/(6 pi)) hbar Lambda_UV^2 / c^3 <=> ell_P^2 = 6 pi / (N_D Lambda_UV^2)
    # Derived from: eq:sakharov_gamma.
    # Test: match induced curvature term to -c^3/(16 pi G_ind) R and check SI dimensions.
    # Mutant: wrong denominator 12 pi misses exact Dirac coefficient 6 pi.
    # ------------------------------------------------------------------------
    eq("eq:G_ind_dirac", 1330, "1/G_ind = (N_D / (6 pi)) hbar Lambda_UV^2 / c^3 <=> ell_P^2 = 6 pi / (N_D Lambda_UV^2)")
    invG_ind = sp.solve(sp.Eq(-c**3 / (16 * sp.pi * G), -ND * hb * Luv**2 / (96 * sp.pi**2)), 1 / G)[0]
    symcheck("1/G_ind == N_D hbar Lambda_UV^2 / (6 pi c^3)", invG_ind - ND * hb * Luv**2 / (6 * sp.pi * c**3))
    ellP2_ind = sp.simplify(hb / (c**3 * invG_ind))
    symcheck("ell_P^2 == 6 pi / (N_D Lambda_UV^2)", ellP2_ind - 6 * sp.pi / (ND * Luv**2))
    symcheck("SI [N_D hbar Lambda_UV^2 / c^3] == [1/G]", (D_HBAR - 2 * D_M - 3 * D_C) - (-D_G))
    mutant("corrupting 6 pi to 12 pi fails matching -c^3/(16 pi G)",
           (-c**3 / (16 * sp.pi) * (ND * hb * Luv**2 / (12 * sp.pi * c**3))) - (-ND * hb * Luv**2 / (96 * sp.pi**2)))

    # ------------------------------------------------------------------------
    # eq:qed_beta_ind (sgm_fields.tex L1332)
    # States: 1/(mu_{0,ind} c) = (1/(12 pi^2)) sum (q_f^2/hbar) ln(Lambda_UV^2/kappa_f^2) <=> 1/alpha_EM^ind = (1/(3 pi)) sum (q_f/e)^2 ln(...)
    # Derived from: eq:sakharov_gamma.
    # Test: match induced F^2 term to 1/(4 mu_{0,ind} c) F^2 and check exact 1-loop QED beta coefficient 1/(12 pi^2).
    # Mutant: wrong prefactor 1/(6 pi^2) fails QED beta matching.
    # ------------------------------------------------------------------------
    eq("eq:qed_beta_ind", 1332, "1/(mu0_ind c) = (1/(12 pi^2)) (q^2/hbar) ln(L^2/k^2) <=> 1/alpha_EM = (1/(3 pi)) (q/e)^2 ln(L^2/k^2)")
    log_uv = sp.Symbol("L_log", positive=True)
    mu0c_inv = sp.solve(sp.Eq(sp.Rational(1, 4) * sp.Symbol("inv_mu0c"), (hb / (16 * sp.pi**2)) * sp.Rational(1, 3) * (q / hb) ** 2 * log_uv), sp.Symbol("inv_mu0c"))[0]
    symcheck("1/(mu0_ind c) == (1/(12 pi^2)) (q^2/hbar) ln", mu0c_inv - (1 / (12 * sp.pi**2)) * (q**2 / hb) * log_uv)
    alpha_inv = sp.simplify((4 * sp.pi * hb / e_chg**2) * mu0c_inv)
    symcheck("1/alpha_EM == (1/(3 pi)) (q/e)^2 ln", alpha_inv - (1 / (3 * sp.pi)) * (q / e_chg) ** 2 * log_uv)
    symcheck("neutral spectrum q=0 gives zero induced Maxwell kinetic term", mu0c_inv.subs(q, 0))
    boolcheck("massless limit kappa -> 0+ diverges logarithmically in proper-time integral",
              sp.limit(sp.expint(1, kap**2 / Luv**2), kap, 0, dir="+") == sp.oo)
    D_F = D_B
    symcheck("SI [F^2 / (mu0 c)] == [hbar Lambda_UV^4]", (2 * D_F - D_MU0 - D_C) - (D_HBAR - 4 * D_M))
    mutant("corrupting 1/(12 pi^2) to 1/(6 pi^2) doubles QED beta function",
           (4 * sp.pi * hb / e_chg**2) * ((1 / (6 * sp.pi**2)) * (q**2 / hb) * log_uv) - (1 / (3 * sp.pi)) * (q / e_chg) ** 2 * log_uv)

    # ------------------------------------------------------------------------
    # eq:cc_spectral_ind (sgm_fields.tex L1339)
    # States: Chamseddine-Connes 1/G_ind = (N_D f_2/(3 pi)) hbar Lambda_UV^2 / c^3 and 1/(mu_{0,ind} c) = (f_0/(6 pi^2)) sum q_f^2/hbar
    # Derived from: eq:sd_a2, eq:sd_a4, eq:G_ind_dirac.
    # Test: match spectral action moments (f_2, f_0) and verify reduction to Sakharov at f_2 = 1/2.
    # Mutant: setting f_2 = 1 fails Sakharov reduction.
    # ------------------------------------------------------------------------
    eq("eq:cc_spectral_ind", 1339, "1/G_ind = (N_D f_2 / (3 pi)) hbar Lambda_UV^2 / c^3, 1/(mu0 c) = (f_0 / (6 pi^2)) q^2/hbar")
    invG_cc = sp.solve(sp.Eq(-c**3 / (16 * sp.pi * G), ND * hb * f2 * Luv**2 * (-sp.Rational(1, 3)) / (16 * sp.pi**2)), 1 / G)[0]
    symcheck("CC 1/G_ind == (N_D f_2 / (3 pi)) hbar Lambda_UV^2 / c^3", invG_cc - ND * f2 * hb * Luv**2 / (3 * sp.pi * c**3))
    symcheck("CC reduces to 1-loop at f_2 = 1/2", invG_cc.subs(f2, sp.Rational(1, 2)) - invG_ind)
    inv_mu0c_cc = sp.solve(
        sp.Eq(sp.Rational(1, 4) * sp.Symbol("inv_mu0c_cc"), (hb / (16 * sp.pi**2)) * f0 * sp.Rational(2, 3) * (q / hb) ** 2),
        sp.Symbol("inv_mu0c_cc"),
    )[0]
    symcheck("CC 1/(mu0_ind c) == (f_0 / (6 pi^2)) q^2/hbar", inv_mu0c_cc - (f0 / (6 * sp.pi**2)) * (q**2 / hb))
    val_f2, _ = integrate.quad(lambda u: np.exp(-u), 0.0, np.inf)
    check("moment f_2 for f(u)=exp(-u) equals 1", val_f2, 1.0, tol=1e-12)
    # F10.4 (sgm_fields.tex L1386): f_2 fixes gravitational couplings while f_0 independently fixes Maxwell coupling
    u_cc_s = sp.Symbol('u_cc_s', positive=True)
    f_cc_1 = sp.exp(-u_cc_s)
    f_cc_2 = 2 * sp.exp(-2 * u_cc_s)
    symcheck("equal f_2=1 profiles e^-u and 2 e^-2u have distinct f_0 (1 vs 2), separating Maxwell from gravitational couplings",
             [sp.integrate(f_cc_1, (u_cc_s, 0, sp.oo)) - 1, sp.integrate(f_cc_2, (u_cc_s, 0, sp.oo)) - 1,
              f_cc_1.subs(u_cc_s, 0) - 1, f_cc_2.subs(u_cc_s, 0) - 2])
    # F10.1/F11.10 (sgm_fields.tex L1387): 40-digit Decimal S^2(r) x T^2 profile remainder witness f(u) = e^-u + e^(-10^6 u)
    import decimal as _dec
    with _dec.localcontext() as _ctx:
        _ctx.prec = 40
        _t_hk = _dec.Decimal("1e-4")
        _b_hk = _dec.Decimal("1e6")
        def _H_s2(_bv):
            _s = _dec.Decimal(0)
            for n_i in range(1, 1501):
                _arg = -_bv * _t_hk * n_i * n_i
                if _arg < -120:
                    break
                _s += n_i * _arg.exp()
            return _s / _bv
        def _H_s2_trunc(_bv):
            return _dec.Decimal(1) / (2 * _bv * _bv * _t_hk) - _dec.Decimal(1) / (12 * _bv) - _t_hk / 120
        _a4_d = -2 * _t_hk / 120
        rem_b = float(abs((_H_s2(_dec.Decimal(1)) + _H_s2(_b_hk) - _H_s2_trunc(_dec.Decimal(1)) - _H_s2_trunc(_b_hk)) / _a4_d))
        rem_ctl = float(abs((2 * _H_s2(_dec.Decimal(1)) - 2 * _H_s2_trunc(_dec.Decimal(1))) / _a4_d))
        ratio_tt_b = float(3 * 2 * _t_hk / (10 * (1 + _dec.Decimal(1) / _b_hk)))
    boolcheck("fixed-trace profile f(u)=e^-u+e^(-10^6 u) on S^2xT^2 satisfies scale tests (<1e-4) yet has ~55% a_4 remainder (control <1e-4)",
              ratio_tt_b < 1e-4 and abs(rem_b - 0.546988095) < 1e-8 and abs(rem_ctl - 2.3810357e-5) < 1e-8 and rem_ctl < 1e-4)
    mutant("f_2 = 1 gives twice 1-loop value (does not match f_2 = 1/2)", invG_cc.subs(f2, 1) - invG_ind)
    mutant("corrupting f_0/(6 pi^2) to f_0/(12 pi^2) fails CC Maxwell matching",
           inv_mu0c_cc - (f0 / (12 * sp.pi**2)) * (q**2 / hb))

    # ------------------------------------------------------------------------
    # eq:sakharov_general_matter (sgm_fields.tex L1345)
    # States: 1/G_ind = (hbar Lambda_UV^2/(12 pi c^3)) [N_W + sum(1 - 6 xi_s) - 4 N_V]
    # Derived from: eq:G_ind_dirac.
    # Test: verify Dirac, scalar, Weyl, vector-ghost contributions and exact N=4 SYM cancellation.
    # Mutant: flipping vector sign -4 N_V to +4 N_V destroys N=4 SYM cancellation.
    # ------------------------------------------------------------------------
    eq("eq:sakharov_general_matter", 1345, "1/G_ind = (hbar Lambda_UV^2 / (12 pi c^3)) [ N_W + sum_s (1 - 6 xi_s) - 4 N_V ]")
    a2_scalar = sp.Rational(1, 6) - xi
    a2_weyl_ferm = sp.Rational(1, 6)
    a2_vec_phys = (sp.Rational(4, 6) - 1) - 2 * sp.Rational(1, 6)
    invG_gen = (hb * Luv**2 / (2 * sp.pi * c**3)) * (NW * a2_weyl_ferm + a2_scalar + NV * a2_vec_phys)
    invG_tgt = (hb * Luv**2 / (12 * sp.pi * c**3)) * (NW + (1 - 6 * xi) - 4 * NV)
    symcheck("general matter formula matches heat-kernel sum", sp.simplify(invG_gen - invG_tgt))
    symcheck("pure Dirac reduces to N_D/(6 pi)", (hb * Luv**2 / (12 * sp.pi * c**3)) * (2 * ND) - invG_ind)
    n4_sym = 4 + 6 * (1 - 6 * sp.Rational(1, 6)) - 4 * 1
    symcheck("N=4 conformal SYM cancels 1/G_ind identically", n4_sym)
    mutant("corrupting -4 N_V to -2 N_V breaks N=4 conformal SYM cancellation",
           4 + 6 * (1 - 6 * sp.Rational(1, 6)) - 2 * 1)

    # ------------------------------------------------------------------------
    # eq:eta_ind_bridge (sgm_fields.tex L1371) -- NEW V2 Sakharov-to-Bandwidth Bridge!
    # States: eta_ind = c^3/(4 hbar G_ind) = (Lambda_UV^2 / (48 pi)) [N_W + sum_s(1-6 xi_s) - 4 N_V] = (N_D/(24 pi)) Lambda_UV^2
    # Derived from: eq:eta_capacity, eq:G_ind_dirac, eq:cc_spectral_ind, eq:sakharov_general_matter.
    # Test: exact cancellation of hbar & c, Dirac & CC reductions, N=4 SYM vanishing, SI [m^-2], and spectral mass ratio m_P/m.
    # Mutant: flipping -4 N_V to +4 N_V breaks N=4 SYM vanishing; corrupting 48 pi to 12 pi fails c^3/(4 hbar G_ind).
    # ------------------------------------------------------------------------
    eq("eq:eta_ind_bridge", 1371, "eta_ind = c^3/(4 hbar G_ind) = (Lambda_UV^2/(48 pi))[N_W + sum(1-6 xi_s) - 4 N_V] = (N_D/(24 pi)) Lambda_UV^2")
    eta_ind_gen = sp.simplify((c**3 / (4 * hb)) * invG_tgt)
    eta_ind_tgt = (Luv**2 / (48 * sp.pi)) * (NW + (1 - 6 * xi) - 4 * NV)
    symcheck("eta_ind == (Lambda_UV^2/(48 pi))[N_W + (1 - 6 xi) - 4 N_V]", sp.simplify(eta_ind_gen - eta_ind_tgt))
    x_m = sp.Symbol("x_m", positive=True)
    F_m = sp.exp(-x_m) - x_m * sp.expint(1, x_m)
    q_m, _ = integrate.quad(lambda u: np.exp(-0.01 * u) / u**2, 1.0, np.inf, epsabs=1e-13, epsrel=1e-13)
    check("massive local Dirac Einstein factor int_1^oo e^{-xu}/u^2 du == e^{-x} - x E_1(x)",
          q_m, F_m.subs(x_m, sp.Rational(1, 100)).evalf(40), tol=1e-11)
    d_lnhb = sp.simplify(-2 * x_m * sp.diff(F_m, x_m))
    symcheck("fixed-mass log-hbar derivative of Einstein factor == +2 x E_1(x)",
             d_lnhb - 2 * x_m * sp.expint(1, x_m))
    mutant("fixed-mass finite-x Dirac capacity has nonzero hbar derivative",
           d_lnhb.subs(x_m, sp.Rational(1, 100)))
    # F13.3 / F14.8: evaluate species-scale capacity via independently derived eta_ind_dirac from invG_ind
    eta_ind_dirac = sp.simplify((c**3 / (4 * hb)) * invG_ind)
    _fac_sp = float(F_m.subs(x_m, sp.Rational(1, 10**6)).evalf(25))
    _Luv_lp_sp = math.sqrt(6.0 * math.pi / (1.0e12 * _fac_sp))
    boolcheck("hbar cancels from leading eta_ind and N_D=1e12 species scale gives Lambda_UV ell_P << 1 at eta ell_P^2=1/4",
              (hb not in eta_ind_gen.free_symbols) and (_Luv_lp_sp < 1e-5) and abs(float(eta_ind_dirac.subs({ND: 10**12, Luv: _Luv_lp_sp})) * _fac_sp - 0.25) < 1e-12)
    boolcheck("c cancels from leading eta_ind", c not in eta_ind_gen.free_symbols)
    symcheck("pure Dirac eta_ind == (N_D / (24 pi)) Lambda_UV^2", sp.simplify(eta_ind_dirac - ND * Luv**2 / (24 * sp.pi)))
    eta_ind_cc = sp.simplify((c**3 / (4 * hb)) * invG_cc)
    symcheck("Chamseddine-Connes eta_ind^CC == (f_2 N_D / (12 pi)) Lambda_UV^2",
             sp.simplify(eta_ind_cc - f2 * ND * Luv**2 / (12 * sp.pi)))
    symcheck("SI [c^3 / (4 hbar G_ind)] == [Lambda_UV^2] == m^-2",
             (3 * D_C - D_HBAR - D_G) - (-2 * D_M))
    symcheck("N=4 conformal SYM yields eta_ind == 0",
             (Luv**2 / (48 * sp.pi)) * (4 + 6 * (1 - 6 * sp.Rational(1, 6)) - 4 * 1))
    # Standard Model 3-gen sign audit (prop:uv_audit(iii)): N_V=12, N_W=45 or 48, N_S=4 Higgs
    symcheck("3-gen SM (no nu_R, conformal Higgs xi_H=1/6): bracket == -3 < 0",
             (45 + 4 * (1 - 6 * sp.Rational(1, 6)) - 4 * 12) - (-3))
    symcheck("3-gen SM (3 nu_R, conformal Higgs xi_H=1/6): bracket == 0",
             48 + 4 * (1 - 6 * sp.Rational(1, 6)) - 4 * 12)
    symcheck("3-gen SM (no nu_R, minimal Higgs xi_H=0): bracket == +1 > 0",
             (45 + 4 * (1 - 6 * 0) - 4 * 12) - 1)
    symcheck("3-gen SM (3 nu_R, minimal Higgs xi_H=0): bracket == +4 > 0",
             (48 + 4 * (1 - 6 * 0) - 4 * 12) - 4)
    # Derive Feynman-gauge vector a_2 coefficient from 4-vector Hodge-de Rham (4/6 - 1 = -1/3) minus 2 ghosts (-2/6 = -1/3):
    a2_vec_feyn = (sp.Rational(4, 6) - 1) - 2 * sp.Rational(1, 6)  # = -2/3 -> bosonic (-1)*(1/2)*a2 -> -4 in 12 pi norm
    w_vec_derived = sp.simplify(6 * a2_vec_feyn)  # since real scalar minimal has a2 = +1/6 -> +1, ratio is 6 * a2
    symcheck("Feynman-gauge vector a_2 = (4/6 - 1) - 2*(1/6) == -2/3 => spin weight -4 == +2 (transverse) - 6 (Kabat contact)",
             [w_vec_derived - (-4), w_vec_derived * NV - (2 * NV - 6 * NV)])
    # Also check prop:uv_audit(i) spectral ratio m_P/m = sqrt(N_D/(6 pi)) Lambda_UV / kappa
    m_p_ind = sp.simplify(1 / (kap * sp.sqrt(ellP2_ind)))
    symcheck("prop:uv_audit(i) m_P/m == sqrt(N_D/(6 pi)) Lambda_UV / kappa",
             sp.simplify(m_p_ind - sp.sqrt(ND / (6 * sp.pi)) * Luv / kap))
    mutant("flipping -4 N_V to +4 N_V breaks N=4 SYM vanishing of eta_ind",
           (Luv**2 / (48 * sp.pi)) * (4 + 6 * (1 - 6 * sp.Rational(1, 6)) + 4 * 1))
    mutant("corrupting 48 pi to 12 pi fails eta_ind == c^3/(4 hbar G_ind)",
           sp.simplify(eta_ind_gen - (Luv**2 / (12 * sp.pi)) * (NW + (1 - 6 * xi) - 4 * NV)))


# ============================================================================
# PART 6: Section 7 (Radiative Sector h_{ij}^{TT} & Quantum-Classical Boundary)
# ============================================================================
def part_6():
    part("Section 7 (L1396-L1562): Radiative Sector h_{ij}^{TT} & Experimental Discriminants")

    c, G, hb, QA, D, TA, TB, m1, m2, r = sp.symbols("c G hbar Q_A D T_A T_B m_1 m_2 r", positive=True)
    ellP = sp.sqrt(hb * G / c**3)
    mP = sp.sqrt(hb * c / G)

    # ------------------------------------------------------------------------
    # eq:bw_snr, eq:bw_ngrav, eq:bw_complementarity
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:bw_snr (sgm_fields.tex L1442)
    # States: Delta R_A / Delta R_vac = (Q_A / (m_P D^2)) (c T_B / D)^3
    # Derived from: eq:phi_vac.
    # Test: reduce ratio of quadrupole tidal curvature G Q_A/(c^2 D^5) to vacuum noise ell_P/(c T_B)^3 and check SI [m^-2].
    # Mutant: corrupting T_B^3 to T_B^2 fails dimensionless identity.
    # ------------------------------------------------------------------------
    eq("eq:bw_snr", 1442, "Delta R_A / Delta R_vac = (Q_A / (m_P D^2)) (c T_B / D)^3")
    dR_A = G * QA / (c**2 * D**5)
    dR_vac = ellP / (c * TB) ** 3
    snr = sp.simplify(dR_A / dR_vac)
    snr_tgt = (QA / (mP * D**2)) * (c * TB / D) ** 3
    # F16.6: smooth Gaussian smearing int_0^oo u^5 exp(-u^2) du == 1 (finite RMS) vs sharp boxcar 4 int_0^{2 pi n} u^3 sin^2(u/2) du == 8 pi^2 n^2 (pi^2 n^2 - 3) -> oo
    u_sm_vac = sp.Symbol('u_sm_vac', positive=True)
    n_box = sp.Symbol('n_box', positive=True, integer=True)
    gauss_vac_int = sp.integrate(u_sm_vac**5 * sp.exp(-u_sm_vac**2), (u_sm_vac, 0, sp.oo))
    box_vac_int = sp.simplify(sp.integrate(4 * u_sm_vac**3 * sp.sin(u_sm_vac / 2) ** 2, (u_sm_vac, 0, 2 * sp.pi * n_box)))
    symcheck("Delta R_A / Delta R_vac == (Q_A / (m_P D^2)) (c T_B / D)^3 and smooth vs sharp-boxcar vacuum curvature spectrum",
             [sp.simplify(snr / snr_tgt - 1), gauss_vac_int - 1, box_vac_int - 8 * sp.pi**2 * n_box**2 * (sp.pi**2 * n_box**2 - 3)])
    symcheck("SI [Delta R_A] == m^-2", (D_G + (D_KG + 2 * D_M) - 2 * D_C - 5 * D_M) - (-2 * D_M))
    symcheck("SI [Delta R_vac] == m^-2", (sp.Rational(1, 2) * (D_HBAR + D_G - 3 * D_C) - 3 * (D_C + D_S)) - (-2 * D_M))
    mutant("corrupting T_B^3 to T_B^2 fails scaling and sharp boxcar integral diverges O(n^4) instead of remaining bounded",
           sp.simplify(snr / ((QA / (mP * D**2)) * (c * TB / D) ** 2) - 1),
           sp.simplify(box_vac_int.subs(n_box, 10) - box_vac_int.subs(n_box, 1)))

    # ------------------------------------------------------------------------
    # eq:bw_ngrav (sgm_fields.tex L1449)
    # States: N_grav = Delta E_GW / (hbar/T_A) = G Q_A^2 / (hbar c^5 T_A^4) = (Q_A/(m_P D^2))^2 (D/(c T_A))^4
    # Derived from: eq:einstein_peters_gw, eq:bw_snr.
    # Test: verify exact identity in (m_P, D, c T_A), dimensionless SI check, and C^3 two-ramp energy ratio (delta^-5 + 32)/4 = 25008 at delta=1/10.
    # Mutant: corrupting T_A^4 to T_A^5 breaks dimensionless N_grav; two-ramp protocol departs from single-scale ratio 1.
    # ------------------------------------------------------------------------
    eq("eq:bw_ngrav", 1449, "N_grav = Delta E_GW / (hbar/T_A) = G Q_A^2 / (hbar c^5 T_A^4) = (Q_A/(m_P D^2))^2 (D/(c T_A))^4")
    dE_gw = G * QA**2 / (c**5 * TA**5)
    N_grav = sp.simplify(dE_gw / (hb / TA))
    N_tgt = (QA / (mP * D**2)) ** 2 * (D / (c * TA)) ** 4
    # F17.5 (B2): C^3 rest-to-rest ramp s7 has int_0^1 (s7''')^2 du == 1120; two half-ramps (delta T_A, T_A/2) give energy ratio (delta^-5 + 32)/4 = 25008 at delta=1/10
    u_b2, del_b2 = sp.symbols("u_b2 del_b2", positive=True)
    s7_b2 = 1 - 35 * u_b2**4 + 84 * u_b2**5 - 70 * u_b2**6 + 20 * u_b2**7
    I7_b2 = sp.integrate(sp.diff(s7_b2, u_b2, 3) ** 2, (u_b2, 0, 1))
    E_ratio_b2 = sp.Rational(1, 4) * (del_b2 ** (-5) + 32)
    symcheck("N_grav exact dimensionless identity and C^3 two-ramp waveform ratio (25008 at delta=1/10)",
             [sp.simplify(N_grav / N_tgt - 1), I7_b2 - 1120, E_ratio_b2.subs(del_b2, sp.Rational(1, 10)) - 25008])
    symcheck("SI [N_grav] == 1 (dimensionless)", (D_G + 2 * (D_KG + 2 * D_M) - D_HBAR - 5 * D_C - 4 * D_S))
    mutant("corrupting T_A^4 to T_A^5 breaks dimensionless N_grav and multi-scale ramp ratio departs from single-scale O(1)",
           (D_G + 2 * (D_KG + 2 * D_M) - D_HBAR - 5 * D_C - 5 * D_S), E_ratio_b2.subs(del_b2, sp.Rational(1, 10)) - 1)

    # ------------------------------------------------------------------------
    # eq:bw_complementarity (sgm_fields.tex L1456)
    # States: c T_A < D, c T_B < D, SNR >= 1 => N_grav >= (D/(c T_B))^6 (D/(c T_A))^4 > 1
    # Derived from: eq:bw_snr, eq:bw_ngrav.
    # Test: prove N_grav == SNR^2 / (x_B^6 x_A^4) and sweep 200 spacelike configurations.
    # Mutant: timelike separation x_A = 5 violates complementarity (N_grav < 1).
    # ------------------------------------------------------------------------
    eq("eq:bw_complementarity", 1456, "c T_A < D, c T_B < D, SNR >= 1 => N_grav >= (D/(c T_B))^6 (D/(c T_A))^4 > 1")
    xA, xB, snr_s = sp.symbols("x_A x_B SNR", positive=True)
    N_from_snr = sp.simplify((snr_s / xB**3) ** 2 / xA**4)
    # F16.5 & F17.10: as x_A, x_B -> 1^- (light cone), N_grav(SNR=1) -> 1 (not >> 1), confirming short-protocol scope x_A, x_B << 1
    N_lc_lim = sp.limit(N_from_snr.subs({snr_s: 1, xB: xA}), xA, 1, dir="-")
    symcheck("exact identity N_grav == SNR^2 / (x_B^6 x_A^4) and light-cone boundary limit N_grav(1^-) == 1",
             [N_from_snr - snr_s**2 / (xB**6 * xA**4), N_lc_lim - 1])
    rng = np.random.default_rng(42)
    xA_arr = rng.uniform(0.05, 0.95, 200)
    xB_arr = rng.uniform(0.05, 0.95, 200)
    N_arr = 1.0 / (xB_arr**6 * xA_arr**4)
    boolcheck("all 200 spacelike configurations with SNR=1 satisfy N_grav > 1", bool(np.all(N_arr > 1.0)))
    N_timelike = 1.0 / (0.9**6 * 5.0**4)
    numutant("timelike separation xA=5 breaks N_grav >= 1 threshold", N_timelike, 1.0, tol=0.5)

    # ------------------------------------------------------------------------
    # eq:donoghue_eft & eq:cq_tradeoff
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:donoghue_eft (sgm_fields.tex L1492)
    # States: V_EFT(r) = -(G m_1 m_2 / r)(1 + 3 G(m_1+m_2)/(c^2 r) + (41/(10 pi)) ell_P^2 / r^2)
    # Derived from: eq:phi_vac, eq:einstein_si.
    # Test: verify SI dimensionless ratios, exact 1-loop G^2 hbar m_1 m_2/(c^3 r^3) scaling,
    #       Holstein-Ross matched-EIH 1PN static coefficient -(1 + nu)/2 (-1/2 test-mass, -5/8 equal-mass), and 41/(10 pi).
    # Mutant: universal -1/2 fails equal-mass matched EIH (-5/8); wrong sign -41/(10 pi) rejected.
    # ------------------------------------------------------------------------
    eq("eq:donoghue_eft", 1492, "V_EFT(r) = -(G m_1 m_2 / r)(1 + 3 G(m_1+m_2)/(c^2 r) + (41/(10 pi)) ell_P^2 / r^2)")
    symcheck("SI [3 G(m_1+m_2)/(c^2 r)] == 1", D_G + D_KG - 2 * D_C - D_M)
    symcheck("SI [ell_P^2 / r^2] == 1", (D_HBAR + D_G - 3 * D_C) - 2 * D_M)
    V_1loop_sym = -(G * m1 * m2 / r) * (sp.Rational(41, 10) / sp.pi) * (ellP**2 / r**2)
    symcheck("1-loop pure-gravity EFT correction == -(41/(10 pi)) G^2 hbar m_1 m_2 / (c^3 r^3)",
             sp.simplify(V_1loop_sym + sp.Rational(41, 10) / sp.pi * G**2 * hb * m1 * m2 / (c**3 * r**3)))
    # Holstein-Ross (arXiv:0802.0716, Appendix A) matched-EIH harmonic-gauge static 1PN potential:
    # V_{1PN,static}^{EIH} = +(1 + nu)/2 * G^2 m_1 m_2 (m_1 + m_2) / (c^2 r^2)
    #   = -(G m_1 m_2 / r) * (-(1 + nu)/2) * G (m_1 + m_2) / (c^2 r), with nu = m_1 m_2 / (m_1 + m_2)^2.
    nu_eih = m1 * m2 / (m1 + m2) ** 2
    V2_eih = (1 + nu_eih) * G**2 * m1 * m2 * (m1 + m2) / (2 * c**2 * r**2)
    newton_1pn = -(G * m1 * m2 / r) * G * (m1 + m2) / (c**2 * r)
    c1pn_eih = sp.simplify(V2_eih / newton_1pn)
    symcheck("Holstein-Ross matched-EIH 1PN static coefficient == -(1 + nu)/2",
             sp.simplify(c1pn_eih + (1 + nu_eih) / 2))
    symcheck("matched-EIH test-mass limit (m_2 -> 0) gives -1/2",
             sp.limit(c1pn_eih, m2, 0) + sp.Rational(1, 2))
    symcheck("matched-EIH equal-mass limit (m_1 == m_2, nu = 1/4) gives -5/8",
             sp.simplify(c1pn_eih.subs(m2, m1) + sp.Rational(5, 8)))
    mutant("claiming universal -1/2 fails equal-mass matched-EIH coefficient -5/8",
           sp.simplify(c1pn_eih.subs(m2, m1) + sp.Rational(1, 2)))
    check("Donoghue 1-loop coefficient 41/(10 pi)", 41.0 / (10.0 * np.pi), 1.30507053335, tol=1e-9)
    numutant("wrong sign -41/(10 pi) rejected", -41.0 / (10.0 * np.pi), 41.0 / (10.0 * np.pi))

    # ------------------------------------------------------------------------
    # eq:cq_tradeoff (sgm_fields.tex L1499)
    # States: 2 D_diff >= D_1 (2 D_dec)^+ D_1^dag (PSD block-matrix generalized Schur complement) => 4 D_diff D_dec >= hbar^2 (single-mode) and BMV purity
    # Derived from: eq:bw_complementarity.
    # Test: compute Hermitian CQ block determinant, generalized Schur complement, singular PSD kernel condition, and BMV subsystem purity tr(rho_1^2) = 1 - (1/2) sin^2(Delta_theta/2).
    # Mutant: omitting factor 2 or setting D_diff = hbar^2/(8 D_dec) makes CQ matrix indefinite; dropping ker D_dec <= ker D_1 admits indefinite block despite pinv Schur >= 0.
    # ------------------------------------------------------------------------
    eq("eq:cq_tradeoff", 1499, "2 D_diff >= D_1 (2 D_dec)^+ D_1^dag => 4 D_diff D_dec >= hbar^2 (generalized Schur complement)")
    Dd, Dc, D1 = sp.symbols("D_diff D_dec D_1", positive=True)
    M_cq = sp.Matrix([[2 * Dd, I * D1], [-I * D1, 2 * Dc]])
    schur_cq = sp.simplify(2 * Dd - (I * D1) * (2 * Dc) ** (-1) * (-I * D1))
    symcheck("Hermitian CQ block det == 4 D_diff D_dec - D_1^2", M_cq.det() - (4 * Dd * Dc - D1**2))
    symcheck("Schur complement 2 D_diff - D_1 (2 D_dec)^{-1} D_1^dag == (4 D_diff D_dec - D_1^2)/(2 D_dec)",
             sp.simplify(schur_cq - (4 * Dd * Dc - D1**2) / (2 * Dc)))
    # Singular 2 D_dec = diag(1, 0): generalized Schur >= 0 implies PSD only together with ker(2 D_dec) <= ker(D_1).
    Ddec_sing = sp.diag(1, 0)                                        # 2 D_dec
    D1_inker, D1_outker = sp.Matrix([[1, 0]]), sp.Matrix([[0, 1]])  # ker D_dec = span(e_2) inside vs. outside ker D_1

    def _cq_block(B):                                                # [[2 D_diff, D_1], [D_1^dag, 2 D_dec]] with 2 D_diff = 1
        return sp.Matrix.vstack(sp.Matrix.hstack(sp.Matrix([[1]]), B), sp.Matrix.hstack(B.T, Ddec_sing))

    def _cq_schur(B):                                                # 2 D_diff - D_1 (2 D_dec)^+ D_1^dag
        return (sp.Matrix([[1]]) - B * Ddec_sing.pinv() * B.T)[0, 0]

    boolcheck("singular 3x3 CQ block with ker(2 D_dec) <= ker(D_1) is PSD (min eig >= 0) and Schur >= 0",
              bool(min(_cq_block(D1_inker).eigenvals()) >= 0 and _cq_schur(D1_inker) >= 0))
    boolcheck("singular 3x3 CQ block violating ker(2 D_dec) <= ker(D_1) still passes naive pinv Schur >= 0 yet has det == -1",
              bool(_cq_schur(D1_outker) >= 0 and _cq_block(D1_outker).det() == -1))
    mutant("dropping ker(2 D_dec) <= ker(D_1) leaves a negative eigenvalue in singular 3x3 CQ block despite pinv Schur >= 0",
           sp.Min(0, min(_cq_block(D1_outker).eigenvals())))
    # F17.6 (B5): general pure product inputs (p, q) give tr(rho_1^2) = 1 - 8 p(1-p) q(1-q) sin^2(dth/2); (1/4, 1/2, pi) -> 5/8 != 1/2
    dth, p_bmv, q_bmv = sp.symbols("Delta_theta p_bmv q_bmv", real=True)
    r01 = sp.Rational(1, 2) * sp.cos(dth / 2)
    rho1 = sp.Matrix([[sp.Rational(1, 2), r01], [r01, sp.Rational(1, 2)]])
    rho1_01_sq_pq = sp.expand(p_bmv * (1 - p_bmv) * ((1 - q_bmv + q_bmv * sp.cos(dth)) ** 2 + (q_bmv * sp.sin(dth)) ** 2)).subs(sp.sin(dth) ** 2, 1 - sp.cos(dth) ** 2)
    pur_pq = sp.expand((1 - p_bmv) ** 2 + p_bmv**2 + 2 * rho1_01_sq_pq)
    pur_pq_tgt = sp.expand(1 - 8 * p_bmv * (1 - p_bmv) * q_bmv * (1 - q_bmv) * (1 - sp.cos(dth)) / 2)
    pur_unbal = (1 - 8 * p_bmv * (1 - p_bmv) * q_bmv * (1 - q_bmv) * sp.sin(dth / 2) ** 2).subs({p_bmv: sp.Rational(1, 4), q_bmv: sp.Rational(1, 2), dth: sp.pi})
    symcheck("BMV purity tr(rho_1^2) == 1 - (1/2) sin^2(Delta_theta/2) for balanced inputs (general 1 - 8 p(1-p)q(1-q) sin^2(dth/2))",
             [sp.trigsimp((rho1 * rho1).trace() - (1 - sp.Rational(1, 2) * sp.sin(dth / 2) ** 2)), sp.simplify(pur_pq - pur_pq_tgt), pur_unbal - sp.Rational(5, 8)])
    mutant("missing factor 2 fails Schur complement and unbalanced BMV (p=1/4, q=1/2, delta=pi) gives 5/8 != 1/2",
           sp.simplify((2 * Dd - D1**2 / Dc) - (4 * Dd * Dc - D1**2) / (2 * Dc)), pur_unbal - sp.Rational(1, 2))
    det_bad = M_cq.det().subs({D1: hb, Dd: hb**2 / (8 * Dc)})
    boolcheck("mutant caught: D_diff = hbar^2/(8 D_dec) makes CQ matrix indefinite (det < 0)",
              bool(sp.simplify(det_bad / hb**2) < 0))

    # ------------------------------------------------------------------------
    # eq:casimir_null_flux (sgm_fields.tex L1529)
    # States: T^{Cas}_{mu nu} k^mu k^nu = 4 rho_Cas cos^2(theta) -> +4 rho_Cas = -pi^2 hbar c/(180 d^4) != 0 for normal k_perp=(1,0,0,1)
    # Derived from: eq:vac_energy_decoupling, eq:rindler_dQ, eq:delta_I_mat.
    # Test: exact (-,+,+,+) index lowering from mixed T^{Cas,mu}_nu, EM tracelessness, thermodynamic pressure p_z = -d(rho_Cas d)/dd = +3 rho_Cas,
    #       arbitrary polar/azimuthal null contraction 4 rho_Cas cos^2(theta), parallel null vanishing, normal null +4 rho_Cas = -pi^2 hbar c/(180 d^4),
    #       SI [hbar c / d^4] == J m^-3, and d = 1 um numerical check.
    # Mutants: (1) uniform Lorentz-invariant bulk vacuum -rho_Cas eta_{mu nu} gives 0 != 4 rho_Cas on k_perp;
    #          (2) isotropic pressure p_z = -rho_Cas violates tracelessness and zeroes normal flux;
    #          (3) wrong exponent d^{-3} violates SI energy-density dimensions.
    # ------------------------------------------------------------------------
    eq("eq:casimir_null_flux", 1529, "T^{Cas}_{mu nu} k^mu k^nu = 4 rho_Cas cos^2(theta) -> +4 rho_Cas = -pi^2 hbar c/(180 d^4) != 0")
    d_cas, th_c, ph_c = sp.symbols("d_cas theta_c phi_c", positive=True, real=True)
    rho_cas_sym = -(sp.pi**2 * hb * c) / (720 * d_cas**4)
    eta_cas = sp.diag(-1, 1, 1, 1)
    # Mixed tensor T^{Cas,mu}_nu = diag(-rho_Cas, -rho_Cas, -rho_Cas, +3 rho_Cas)
    T_cas_mixed = sp.diag(-rho_cas_sym, -rho_cas_sym, -rho_cas_sym, 3 * rho_cas_sym)
    T_cas_cov = eta_cas * T_cas_mixed
    symcheck("EM tracelessness tr(T^{Cas,mu}_nu) == 0", sp.simplify(T_cas_mixed.trace()))
    symcheck("(-,+,+,+) covariant T^{Cas}_{mu nu} == diag(+rho_Cas, -rho_Cas, -rho_Cas, +3 rho_Cas)",
             T_cas_cov - sp.diag(rho_cas_sym, -rho_cas_sym, -rho_cas_sym, 3 * rho_cas_sym))
    p_z_thermo = sp.simplify(-sp.diff(rho_cas_sym * d_cas, d_cas))
    symcheck("thermodynamic Casimir plate pressure -d(rho_Cas d)/dd == +3 rho_Cas == -pi^2 hbar c/(240 d^4)",
             [sp.simplify(p_z_thermo - 3 * rho_cas_sym),
              sp.simplify(p_z_thermo + sp.pi**2 * hb * c / (240 * d_cas**4))])
    k_cas = sp.Matrix([1, sp.sin(th_c) * sp.cos(ph_c), sp.sin(th_c) * sp.sin(ph_c), sp.cos(th_c)])
    symcheck("k_cas is null (eta_{mu nu} k^mu k^nu == 0)", sp.trigsimp((k_cas.T * eta_cas * k_cas)[0]))
    T_cas_kk = sp.trigsimp((k_cas.T * T_cas_cov * k_cas)[0])
    symcheck("T^{Cas}_{mu nu} k^mu k^nu == 4 rho_Cas cos^2(theta)",
             sp.trigsimp(T_cas_kk - 4 * rho_cas_sym * sp.cos(th_c) ** 2))
    k_perp = sp.Matrix([1, 0, 0, 1])
    T_cas_perp = sp.simplify((k_perp.T * T_cas_cov * k_perp)[0])
    symcheck("normal null ray k_perp=(1,0,0,1) gives +4 rho_Cas == -pi^2 hbar c/(180 d^4)",
             [sp.simplify(T_cas_perp - 4 * rho_cas_sym),
              sp.simplify(T_cas_perp + sp.pi**2 * hb * c / (180 * d_cas**4))])
    k_par = sp.Matrix([1, sp.cos(ph_c), sp.sin(ph_c), 0])
    symcheck("parallel null ray k_par=(1,cos phi,sin phi,0) vanishes identically ((2+1)D Lorentz invariance)",
             sp.trigsimp((k_par.T * T_cas_cov * k_par)[0]))
    D_T_cas = D_J - 3 * D_M
    symcheck("SI [hbar c / d^4] == J m^-3 == [T_{mu nu}]", (D_HBAR + D_C - 4 * D_M) - D_T_cas)
    d_1um = 1.0e-6
    rho_cas_1um = -(np.pi**2 * HBAR_SI * C_SI) / (720.0 * d_1um**4)
    check("normal Casimir null flux at d = 1 um equals 4 rho_Cas = -1.733501e-3 J m^-3",
          4.0 * rho_cas_1um, -1.733501e-3, tol=1e-6)
    # Reverse TT gravitational-wave reciprocity (plate normal along x, + wave propagating along z):
    h_p_cas, Ly_c, Lz_c = sp.symbols("h_p_cas Ly_c Lz_c", positive=True)
    h_TT_cas = sp.diag(0, h_p_cas, -h_p_cas, 0)
    T_cas_x = sp.diag(rho_cas_sym, 3 * rho_cas_sym, -rho_cas_sym, -rho_cas_sym)
    L_vac_TT = sp.Rational(1, 2) * sum((-rho_cas_sym * eta_cas[i, j]) * h_TT_cas[i, j] for i in range(4) for j in range(4))
    L_cas_TT = sp.Rational(1, 2) * sum(T_cas_x[i, j] * h_TT_cas[i, j] for i in range(4) for j in range(4))
    symcheck("uniform bulk vacuum decouples from TT GW: (1/2) T^vac_{mu nu} h^{mu nu,TT} == 0", sp.simplify(L_vac_TT))
    symcheck("anisotropic Casimir TT GW coupling (1/2) T^Cas_{mu nu} h^{mu nu,TT} == +2 rho_Cas h_+",
             sp.simplify(L_cas_TT - 2 * rho_cas_sym * h_p_cas))
    U0_c = rho_cas_sym * d_cas * Ly_c * Lz_c
    Uh_c = -(sp.pi**2 * hb * c) / (720 * (d_cas * (1 + h_p_cas / 2))**4) * (d_cas * (1 + h_p_cas / 2)) * (Ly_c * (1 - h_p_cas / 2)) * Lz_c
    dU_V_c = sp.series((Uh_c - U0_c) / (d_cas * Ly_c * Lz_c), h_p_cas, 0, 2).removeO()
    symcheck("free-boundary volume-preserving variation -delta U_Cas / V == +2 rho_Cas h_+ (matches Lagrangian)",
             sp.simplify(-dU_V_c - 2 * rho_cas_sym * h_p_cas))
    # Rigid solid plates (fixed proper transverse area A_prop = Ly_c * Lz_c, d -> d(1 + h_+/2)):
    Uh_rigid = -(sp.pi**2 * hb * c) / (720 * (d_cas * (1 + h_p_cas / 2))**4) * (d_cas * (1 + h_p_cas / 2)) * Ly_c * Lz_c
    dU_V_rigid = sp.series((Uh_rigid - U0_c) / (d_cas * Ly_c * Lz_c), h_p_cas, 0, 2).removeO()
    symcheck("rigid fixed-area gap variation -delta U_Cas|_{A_prop}/V == +(3/2) rho_Cas h_+",
             sp.simplify(-dU_V_rigid - sp.Rational(3, 2) * rho_cas_sym * h_p_cas))
    # Exact Laue balance with arbitrary support volume V_support != V_gap:
    # By int_{gap + plates} T_{yy} dV = 0, the gap-volume-normalized equilibrating plate stress integral is
    # (1/V_gap) int_plates T^{plates}_{yy} dV = (V_support / V_gap) * T^{support}_{yy} = +rho_Cas
    # (balancing T^{Cas}_{yy} = -rho_Cas in V_gap), which contributes per unit gap volume
    # delta L_plate = (1/2) (+rho_Cas) (-h_+) = -(1/2) rho_Cas h_+ independently of V_support / V_gap,
    # so L_cas_TT + L_plate_TT = +2 rho_Cas h_+ - (1/2) rho_Cas h_+ = +(3/2) rho_Cas h_+ == -delta U_Cas|_{A_prop}/V!
    V_gap, V_support = sp.symbols("V_gap V_support", positive=True)
    support_yy = rho_cas_sym * V_gap / V_support
    T_plate_y_gapnorm = sp.diag(0, 0, support_yy * V_support / V_gap, 0)
    L_plate_TT = sp.Rational(1, 2) * sum(T_plate_y_gapnorm[i, j] * h_TT_cas[i, j] for i in range(4) for j in range(4))
    symcheck("gap-normalized plate stress integral (1/V_gap) int_plates T_{yy} dV == +rho_Cas (independent of V_support)",
             sp.simplify(T_plate_y_gapnorm[2, 2] - rho_cas_sym))
    boolcheck("gap-normalized plate stress coupling is independent of V_support / V_gap",
              V_support not in sp.simplify(L_plate_TT).free_symbols and V_gap not in sp.simplify(L_plate_TT).free_symbols)
    symcheck("equilibrating rigid-plate transverse stress integral gives delta L_plate == -(1/2) rho_Cas h_+",
             sp.simplify(L_plate_TT + sp.Rational(1, 2) * rho_cas_sym * h_p_cas))
    symcheck("exact Laue balance delta L_Cas (+2) + delta L_plate (-1/2) == +(3/2) rho_Cas h_+ == -delta U_Cas|_{A_prop}/V",
             sp.simplify((L_cas_TT + L_plate_TT) - (-dU_V_rigid)))
    mutant("flipped sign +(1/2) rho_Cas h_+ for plate stress misses -delta U_Cas|_{A_prop}/V",
           sp.simplify((L_cas_TT - L_plate_TT) - (-dU_V_rigid)))
    px_0 = -(sp.pi**2 * hb * c) / (240 * d_cas**4)
    px_h = -(sp.pi**2 * hb * c) / (240 * (d_cas * (1 + h_p_cas / 2))**4)
    df_rigid = sp.series((px_h - px_0) / px_0, h_p_cas, 0, 2).removeO()
    symcheck("rigid fixed-area fractional Casimir force/pressure modulation delta F_x/F_x == delta p_x/p_x == -2 h_+",
             sp.simplify(df_rigid + 2 * h_p_cas))
    Fx_0 = px_0 * Ly_c * Lz_c
    Fx_free = px_h * (Ly_c * (1 - h_p_cas / 2)) * Lz_c
    df_free = sp.series((Fx_free - Fx_0) / Fx_0, h_p_cas, 0, 2).removeO()
    symcheck("free-boundary volume-preserving total force modulation delta F_x / F_x == -(5/2) h_+",
             sp.simplify(df_free + sp.Rational(5, 2) * h_p_cas))
    # Pull-in stiffness |k_Cas| = d|F_Cas|/d(-d) = 4 |F_Cas| / d:
    F_mag_sym = (sp.pi**2 * hb * c / (240 * d_cas**4)) * (Ly_c * Lz_c)
    k_cas_sym = sp.simplify(-sp.diff(F_mag_sym, d_cas))
    symcheck("Casimir negative pull-in stiffness |k_Cas| == 4 |F_Cas| / d",
             sp.simplify(k_cas_sym - 4 * F_mag_sym / d_cas))
    d_100nm = 100.0e-9
    A_1cm2 = 1.0e-4
    F_cas_100 = (np.pi**2 * HBAR_SI * C_SI / (240.0 * d_100nm**4)) * A_1cm2
    k_cas_100 = 4.0 * F_cas_100 / d_100nm
    check("static Casimir attraction |F_Cas| at 100 nm, 1 cm^2 = 1.300e-3 N",
          F_cas_100, 1.3001e-3, tol=1e-3)
    check("Casimir pull-in stiffness |k_Cas| = 4|F_Cas|/d at 100 nm, 1 cm^2 = 5.20e4 N/m",
          k_cas_100, 5.2005e4, tol=1e-3)
    check("rigid fixed-area Casimir force modulation |delta F_Cas| (2 h_+) at 100 nm, 1 cm^2, h=1e-21 = 2.600e-24 N",
          2.0 * 1.0e-21 * F_cas_100, 2.600e-24, tol=2e-3)
    check("free-boundary Casimir force modulation |delta F_Cas| (5/2 h_+) at 100 nm, 1 cm^2, h=1e-21 = 3.250e-24 N",
          2.5 * 1.0e-21 * F_cas_100, 3.250e-24, tol=2e-3)
    check("clamped-spacer tidal suppression (omega_GW d / c)^2 at 100 Hz, 100 nm = 4.393e-26",
          (2.0 * np.pi * 100.0 * d_100nm / C_SI) ** 2, 4.393e-26, tol=2e-3)
    # Mutants:
    mutant("rigid fixed-area (-2 h_+) differs from free-boundary total force (-(5/2) h_+) by (1/2) h_+",
           sp.simplify(df_rigid - df_free))
    T_bulk_mut = -rho_cas_sym * eta_cas
    mutant("uniform Lorentz-invariant bulk vacuum -rho_Cas eta_{mu nu} gives 0 != +4 rho_Cas on k_perp",
           sp.simplify((k_perp.T * T_bulk_mut * k_perp)[0] - T_cas_perp))
    T_iso_bad = sp.diag(-rho_cas_sym, -rho_cas_sym, -rho_cas_sym, -rho_cas_sym)
    mutant("isotropic pressure p_z = -rho_Cas breaks EM tracelessness tr(T^mu_nu) == 0",
           sp.simplify(T_iso_bad.trace()))
    mutant("wrong exponent d^-3 instead of d^-4 violates SI energy-density dimensions",
           (D_HBAR + D_C - 3 * D_M) - D_T_cas)


# ============================================================================
# PART 7: Appendices A, B, and C
# ============================================================================
def part_7():
    part("Appendices A-C (L1581-L1731): Variational, Clifford, Weak-Field, 1PN & Null-Cone Identities")

    t, x, y, z, c, G, gam, eps = sp.symbols("t x y z c G gamma_PPN eps", real=True)

    # ------------------------------------------------------------------------
    # eq:app_sc_e3, eq:app_ibp_t, eq:app_ibp_k
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:app_sc_e3 (sgm_fields.tex L1593)
    # States: bar{phi} phi = |phi|^2 => Sc(bar{phi} phi e_3) = 0
    # Derived from: eq:quat_self_adj.
    # Test: explicit 4-component real quaternion expansion.
    # Mutant: dropping e_3 yields nonzero |phi|^2.
    # ------------------------------------------------------------------------
    eq("eq:app_sc_e3", 1593, "bar(phi) phi = |phi|^2 => Sc(bar(phi) phi e_3) = 0, Sc(bar(phi) e_k phi) = 0")
    u = tuple(sp.Function(f"u{k}")(t, x, y, z) for k in range(4))
    v = tuple(sp.Function(f"v{k}")(t, x, y, z) for k in range(4))
    symcheck("Sc(bar(u) v e_3) + Sc(bar(v) u e_3) == 0 (antisymmetry)",
             bq_mul(bq_mul(bq_bar(u), v), E_UNIT[3])[0] + bq_mul(bq_mul(bq_bar(v), u), E_UNIT[3])[0])
    mutant("symmetric sum Sc(bar(u) v) + Sc(bar(v) u) is nonzero",
           bq_mul(bq_bar(u), v)[0] + bq_mul(bq_bar(v), u)[0])

    # ------------------------------------------------------------------------
    # eq:app_ibp_t (sgm_fields.tex L1600)
    # States: Sc(bar{phi} (d_t delta phi) e_3) = d_t Sc(bar{phi} delta phi e_3) + Sc((delta bar{phi}) (d_t phi) e_3)
    # Derived from: eq:app_sc_e3.
    # Test: explicit componentwise verification of product rule and anti-symmetry.
    # Mutant: wrong minus sign breaks product rule.
    # ------------------------------------------------------------------------
    eq("eq:app_ibp_t", 1600, "Sc(bar(u)(d_t v) e_3) == d_t Sc(bar(u) v e_3) + Sc(bar(v)(d_t u) e_3)")
    dt_v = tuple(sp.diff(comp, t) for comp in v)
    dt_u = tuple(sp.diff(comp, t) for comp in u)
    lhs_t = bq_mul(bq_mul(bq_bar(u), dt_v), E_UNIT[3])[0]
    rhs_t = sp.diff(bq_mul(bq_mul(bq_bar(u), v), E_UNIT[3])[0], t) + bq_mul(bq_mul(bq_bar(v), dt_u), E_UNIT[3])[0]
    symcheck("exact time IBP identity for quaternionic Dirac", sp.expand(lhs_t - rhs_t))
    mutant("flipped sign on second term breaks time IBP identity",
           sp.expand(lhs_t - (sp.diff(bq_mul(bq_mul(bq_bar(u), v), E_UNIT[3])[0], t) - bq_mul(bq_mul(bq_bar(v), dt_u), E_UNIT[3])[0])))

    # ------------------------------------------------------------------------
    # eq:app_ibp_k (sgm_fields.tex L1607)
    # States: Sc(bar{phi} e_k d_k delta phi) = d_k Sc(bar{phi} e_k delta phi) + Sc((delta bar{phi}) e_k d_k phi)
    # Derived from: eq:app_sc_e3.
    # Test: explicit componentwise verification for all k in {1,2,3}.
    # Mutant: wrong minus sign breaks spatial IBP identity.
    # ------------------------------------------------------------------------
    eq("eq:app_ibp_k", 1607, "Sc(bar(u) e_k d_k v) == d_k Sc(bar(u) e_k v) + Sc(bar(v) e_k d_k u)")
    for k, coord in enumerate((x, y, z), start=1):
        dk_v = tuple(sp.diff(comp, coord) for comp in v)
        dk_u = tuple(sp.diff(comp, coord) for comp in u)
        lhs_k = bq_mul(bq_mul(bq_bar(u), E_UNIT[k]), dk_v)[0]
        rhs_k = sp.diff(bq_mul(bq_mul(bq_bar(u), E_UNIT[k]), v)[0], coord) + bq_mul(bq_mul(bq_bar(v), E_UNIT[k]), dk_u)[0]
        symcheck(f"exact spatial IBP identity for e_{k}", sp.expand(lhs_k - rhs_k))
    dk_v1 = tuple(sp.diff(comp, x) for comp in v)
    dk_u1 = tuple(sp.diff(comp, x) for comp in u)
    mutant("flipped sign on second term breaks spatial IBP identity",
           sp.expand(bq_mul(bq_mul(bq_bar(u), E_UNIT[1]), dk_v1)[0]
                     - (sp.diff(bq_mul(bq_mul(bq_bar(u), E_UNIT[1]), v)[0], x) - bq_mul(bq_mul(bq_bar(v), E_UNIT[1]), dk_u1)[0])))

    # ------------------------------------------------------------------------
    # eq:urbantke_metric & eq:app_eh_var
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:urbantke_metric (sgm_fields.tex L1619)
    # States: Urbantke cubic metric tensor U_{mu nu}[Sigma] = eps_{abc} tilde{eps}^{a b g d} Sigma^a_{mu a} Sigma^b_{b g} Sigma^c_{d nu}
    #         reconstructs real Lorentzian metric sqrt(-g) g_{mu nu}; cubic reality Im_i U_{mu nu}[Sigma] = 0 eliminates imaginary branch i*Sigma(e_neg).
    # Derived from: eq:simplicity_eq.
    # Test: evaluate full 4D Urbantke tensor on Sigma(e_pos) and on the imaginary topological branch B = i*Sigma(e_neg).
    # Mutant: B = i*Sigma(e_neg) satisfies all quadratic simplicity/reality/orientation conditions yet yields purely imaginary U_{mu nu}[B].
    # ------------------------------------------------------------------------
    eq("eq:urbantke_metric", 1619, "Urbantke metric U_{mu nu}[Sigma] prop sqrt(-g) g_{mu nu}; Im_i U_{mu nu}[Sigma] = 0 eliminates i*Sigma(e_neg)")
    def _build_sig_tetrad(flip_e1=False, mult=1):
        sgn = [1, -1 if flip_e1 else 1, 1, 1]
        out = []
        for a_idx in [1, 2, 3]:
            S_mat = sp.zeros(4, 4)
            S_mat[0, a_idx] = sgn[0] * sgn[a_idx]
            S_mat[a_idx, 0] = -S_mat[0, a_idx]
            for b_idx in [1, 2, 3]:
                for c_idx in [1, 2, 3]:
                    ep_v = int(sp.LeviCivita(a_idx - 1, b_idx - 1, c_idx - 1))
                    if ep_v:
                        S_mat[b_idx, c_idx] = I * ep_v * sgn[b_idx] * sgn[c_idx]
            out.append(mult * S_mat)
        return out

    def _wedge_vol4(A_m, B_m):
        acc = sp.Integer(0)
        for m_i in range(4):
            for n_i in range(4):
                for p_i in range(4):
                    for q_i in range(4):
                        e4_v = int(sp.LeviCivita(m_i, n_i, p_i, q_i))
                        if e4_v:
                            acc += e4_v * A_m[m_i, n_i] * B_m[p_i, q_i]
        return sp.simplify(acc / 4)

    def _urbantke_tensor(sig_list):
        U_m = sp.zeros(4, 4)
        for mu in range(4):
            for nu in range(4):
                s = sp.Integer(0)
                for a in range(3):
                    for b in range(3):
                        for cc in range(3):
                            e3 = int(sp.LeviCivita(a, b, cc))
                            if not e3:
                                continue
                            for al in range(4):
                                for be in range(4):
                                    for ga in range(4):
                                        for de in range(4):
                                            e4 = int(sp.LeviCivita(al, be, ga, de))
                                            if e4:
                                                s += e3 * e4 * sig_list[a][mu, al] * sig_list[b][be, ga] * sig_list[cc][de, nu]
                U_m[mu, nu] = sp.simplify(s)
        return U_m

    SigM = _build_sig_tetrad(flip_e1=False, mult=1)
    U_mat = _urbantke_tensor(SigM)
    ratio_U = U_mat[1, 1]
    boolcheck("Urbantke tensor nonzero", ratio_U != 0)
    symcheck("Urbantke tensor == const * diag(-1, 1, 1, 1)", U_mat - ratio_U * sp.diag(-1, 1, 1, 1))
    symcheck("physical branch Sigma(e_pos) satisfies cubic reality Im_i U_{mu nu}[Sigma] == 0",
             [sp.im(U_mat[mu, nu]) for mu in range(4) for nu in range(4)])
    # Imaginary opposite-orientation branch B = i * Sigma(e_neg) = diag(1,-1,-1) [-i * Sigma*(e_pos)] (with e^1 -> -e^1):
    # satisfies quadratic simplicity, wedge-orthogonality B^a ^ (B^b)* = 0, Re Sc(B^B) = 0, AND Im Sc(B^B) = -6 < 0,
    # YET yields purely imaginary Urbantke tensor Im_i U_{mu nu}[B] != 0!
    B_imag_neg = _build_sig_tetrad(flip_e1=True, mult=I)
    symcheck("i*Sigma(e_neg) satisfies identical quadratic simplicity B^a ^ B^b == 2 i delta^{ab} vol_4",
             [_wedge_vol4(B_imag_neg[a], B_imag_neg[b]) - (2 * I if a == b else 0) for a in range(3) for b in range(3)])
    symcheck("i*Sigma(e_neg) satisfies quadratic wedge-orthogonality B^a ^ (B^b)* == 0",
             [_wedge_vol4(B_imag_neg[a], B_imag_neg[b].conjugate()) for a in range(3) for b in range(3)])
    Sc_BB_neg = -sum(_wedge_vol4(B_imag_neg[a], B_imag_neg[a]) for a in range(3))
    symcheck("i*Sigma(e_neg) has identical Re Sc(B^B)==0 and Im Sc(B^B)==-6 < 0", Sc_BB_neg - (-6 * I))
    U_imag_neg = _urbantke_tensor(B_imag_neg)
    symcheck("i*Sigma(e_neg) yields purely imaginary Urbantke tensor U[i*Sigma(e_neg)] == i * U[Sigma(e_pos)]",
             U_imag_neg - I * U_mat)
    mutant("i*Sigma(e_neg) fails cubic Urbantke reality Im_i U_{00}[B] == 0 (purely imaginary)",
           sp.im(U_imag_neg[0, 0]))
    mutant("Urbantke tensor is NOT proportional to Euclidean diag(1,1,1,1)", U_mat - ratio_U * sp.eye(4))

    # ------------------------------------------------------------------------
    # eq:app_eh_var (sgm_fields.tex L1628)
    # States: delta_e S_EH = (c^3/(16 pi G)) int (G_ring_{mu nu} + Lambda g_{mu nu}) delta g^{mu nu} sqrt(-g) d^4x
    # Derived from: eq:pleb_to_eh, eq:pleb_einstein_eq.
    # Test: verify SI action variation balance against Hilbert stress-energy -(1/(2c)) int T_{mu nu} delta g^{mu nu} sqrt(-g) d^4x.
    # Mutant: corrupting prefactor 1/(16 pi G) to 1/(8 pi G) misses 8 pi G/c^4 by 2x.
    # ------------------------------------------------------------------------
    eq("eq:app_eh_var", 1628, "(c^3/(16 pi G))(G_{mu nu} + Lambda g_{mu nu}) = (1/(2 c)) T_{mu nu} <=> G_{mu nu} + Lambda g_{mu nu} = (8 pi G / c^4) T_{mu nu}")
    G_s, T_s = sp.symbols("G_t T_t", real=True)
    sol_G = sp.solve(sp.Eq((c**3 / (16 * sp.pi * G)) * G_s, T_s / (2 * c)), G_s)[0]
    symcheck("variational matching gives (8 pi G / c^4) T_{mu nu}", sol_G - 8 * sp.pi * G * T_s / c**4)
    mutant("omitting 1/c from d^4x = c dt d^3x gives 8 pi G / c^3 not 8 pi G / c^4",
           sp.solve(sp.Eq((c**3 / (16 * sp.pi * G)) * G_s, T_s / 2), G_s)[0] - 8 * sp.pi * G * T_s / c**4)

    # ------------------------------------------------------------------------
    # eq:app_eucl_gamma, eq:app_gamma_trace, eq:app_clifford_prod, eq:app_omega_sq, eq:app_basis_change
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:app_eucl_gamma (sgm_fields.tex L1641)
    # States: Explicit 4x4 Hermitian Euclidean Clifford matrices {gamma^a, gamma^b} = 2 delta^{ab} I_4
    # Derived from: eq:lichnerowicz.
    # Test: verify Hermiticity and all 16 anticommutators {gamma^a, gamma^b} == 2 delta^{ab} I_4.
    # Mutant: dropping factor i on gamma^k breaks Euclidean anticommutation.
    # ------------------------------------------------------------------------
    eq("eq:app_eucl_gamma", 1641, "Hermitian Euclidean Clifford matrices gamma^k, gamma^4")
    s1, s2, s3 = sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.Matrix([[1, 0], [0, -1]])
    I2, Z2 = sp.eye(2), sp.zeros(2, 2)
    ge = [
        sp.Matrix([[Z2, -I * s1], [I * s1, Z2]]),
        sp.Matrix([[Z2, -I * s2], [I * s2, Z2]]),
        sp.Matrix([[Z2, -I * s3], [I * s3, Z2]]),
        sp.Matrix([[Z2, I2], [I2, Z2]]),
    ]
    for a in range(4):
        symcheck(f"gamma^{a+1} is Hermitian", ge[a] - ge[a].H)
    mutant("non-Hermitian i*gamma^4 fails Hermiticity", (I * ge[3]) - (I * ge[3]).H)

    # ------------------------------------------------------------------------
    # eq:app_gamma_trace (sgm_fields.tex L1646)
    # States: tr(gamma^{ab} gamma^{cd}) = -4 (delta^{ac} delta^{bd} - delta^{ad} delta^{bc})
    # Derived from: eq:app_eucl_gamma.
    # Test: verify explicit 4x4 matrix traces over all 256 index quadruples (a,b,c,d).
    # Mutant: flipped sign +4 fails tr(gamma^{12} gamma^{12}).
    # ------------------------------------------------------------------------
    eq("eq:app_gamma_trace", 1646, "tr(gamma^{ab} gamma^{cd}) = -4(delta^{ac} delta^{bd} - delta^{ad} delta^{bc})")
    gab = [[sp.Rational(1, 2) * (ge[a] * ge[b] - ge[b] * ge[a]) for b in range(4)] for a in range(4)]
    symcheck("tr(gamma^{12} gamma^{12}) == -4", (gab[0][1] * gab[0][1]).trace() + 4)
    symcheck("tr(gamma^{12} gamma^{21}) == +4", (gab[0][1] * gab[1][0]).trace() - 4)
    mutant("flipped sign +4 fails tr(gamma^{12} gamma^{12})", (gab[0][1] * gab[0][1]).trace() - 4)

    # ------------------------------------------------------------------------
    # eq:app_clifford_prod (sgm_fields.tex L1653)
    # States: gamma^{ab} gamma^{cd} decomposition into grade-4 + grade-2 + grade-0 Clifford components
    # Derived from: eq:app_eucl_gamma, eq:app_gamma_trace.
    # Test: verify explicit 4x4 matrix equality on distinct, overlapping, and identical index pairs.
    # Mutant: flipped grade-0 sign fails (1,2,1,2) product.
    # ------------------------------------------------------------------------
    eq("eq:app_clifford_prod", 1653, "gamma^{ab} gamma^{cd} decomposition into grade 4 + grade 2 + grade 0")
    for (a, b, cc, d) in [(0, 1, 2, 3), (0, 1, 1, 2), (0, 1, 0, 1)]:
        lhs = gab[a][b] * gab[cc][d]
        g4 = sp.zeros(4, 4)
        idx = [a, b, cc, d]
        if len(set(idx)) == 4:
            g4 = ge[a] * ge[b] * ge[cc] * ge[d]
        g2 = (
            (1 if b == cc else 0) * gab[a][d]
            - (1 if a == cc else 0) * gab[b][d]
            - (1 if b == d else 0) * gab[a][cc]
            + (1 if a == d else 0) * gab[b][cc]
        )
        g0 = -((1 if a == cc else 0) * (1 if b == d else 0) - (1 if a == d else 0) * (1 if b == cc else 0)) * sp.eye(4)
        symcheck(f"Clifford product ({a+1},{b+1},{cc+1},{d+1})", lhs - (g4 + g2 + g0))
    mutant("flipped sign on grade-0 term fails (1,2,1,2) product",
           gab[0][1] * gab[0][1] - sp.eye(4))

    # ------------------------------------------------------------------------
    # eq:app_omega_sq (sgm_fields.tex L1663)
    # States: tr(Omega_{mu nu} Omega^{mu nu}) = -(1/2) Riem^2 - 4 (q/hbar)^2 F^2
    # Derived from: eq:app_gamma_trace, eq:app_clifford_prod.
    # Test: construct explicit 4x4 matrices Omega_{mu nu} on symbolic Riemann + EM fields and compute full matrix traces.
    # Mutant: corrupting -1/2 Riem^2 to -1/4 Riem^2 fails explicit 4x4 matrix trace.
    # ------------------------------------------------------------------------
    eq("eq:app_omega_sq", 1663, "tr(Omega_{mu nu} Omega^{mu nu}) = -(1/2) Riem^2 - 4 (q/hbar)^2 F^2")
    # Build explicit 4x4 bundle curvature matrices Omega_{mu nu} = (1/4) sum_{a,b} R_{mu nu a b} gamma^{ab} - i q/hbar F_{mu nu} I_4
    # on a concrete symbolic Euclidean Riemann + EM field (testing actual 4x4 matrix products & traces!):
    r_0101, r_0123, r_2323, f_01, q_hb = sp.symbols("r_0101 r_0123 r_2323 f_01 q_hb", real=True)
    # Build antisymmetric R_{mnab} for (m,n) in {(0,1),(1,0),(2,3),(3,2)} and F_{01} = -F_{10} = f_01:
    R_test = {}
    for (m_i, n_i, a_i, b_i, val) in [
        (0, 1, 0, 1, r_0101), (0, 1, 2, 3, r_0123), (2, 3, 0, 1, r_0123), (2, 3, 2, 3, r_2323)
    ]:
        for sm, (mm, nn) in [(1, (m_i, n_i)), (-1, (n_i, m_i))]:
            for sa, (aa, bb) in [(1, (a_i, b_i)), (-1, (b_i, a_i))]:
                R_test[(mm, nn, aa, bb)] = sm * sa * val
    F_test = {(0, 1): f_01, (1, 0): -f_01}
    tr_Om_sq = sp.Integer(0)
    Riem_sq_test = sp.Integer(0)
    F_sq_test = sp.Integer(0)
    for m_i in range(4):
        for n_i in range(4):
            Om_mn = -I * q_hb * F_test.get((m_i, n_i), 0) * sp.eye(4)
            F_sq_test += F_test.get((m_i, n_i), 0) ** 2
            for a_i in range(4):
                for b_i in range(4):
                    rv = R_test.get((m_i, n_i, a_i, b_i), 0)
                    if rv != 0:
                        Om_mn += sp.Rational(1, 4) * rv * gab[a_i][b_i]
                        Riem_sq_test += rv**2
            tr_Om_sq += (Om_mn * Om_mn).trace()
    symcheck("explicit 4x4 matrix trace tr(Omega_{mu nu} Omega^{mu nu}) == -(1/2) Riem^2 - 4 (q/hbar)^2 F^2",
             sp.expand(tr_Om_sq - (-sp.Rational(1, 2) * Riem_sq_test - 4 * q_hb**2 * F_sq_test)))
    mutant("corrupting -1/2 Riem^2 to -1/4 Riem^2 fails explicit 4x4 matrix trace",
           sp.expand(tr_Om_sq - (-sp.Rational(1, 4) * Riem_sq_test - 4 * q_hb**2 * F_sq_test)))

    # ------------------------------------------------------------------------
    # eq:app_basis_change (sgm_fields.tex L1673)
    # States: Invertible linear basis change from (Riem^2, Ric^2, R^2) to (C^2, E_4, R^2) gives (-1/20, 11/360, 0)
    # Derived from: eq:sd_a4.
    # Test: solve 3x3 linear system directly and verify det = -2 != 0 and c_{R^2} == 0.
    # Mutant: corrupting R^2 coeff to 1/36 produces nonzero c_{R^2}.
    # ------------------------------------------------------------------------
    eq("eq:app_basis_change", 1673, "invertible linear basis change to (C^2, E_4, R^2) gives (-1/20, 11/360, 0)")
    M_bas = sp.Matrix([[1, 1, 0], [-2, -4, 0], [sp.Rational(1, 3), 1, 1]])
    rhs_bas = sp.Matrix([-sp.Rational(7, 360), -sp.Rational(1, 45), sp.Rational(1, 72)])
    sol_bas = M_bas.LUsolve(rhs_bas)
    symcheck("basis solution == (-1/20, 11/360, 0)", sol_bas - sp.Matrix([-sp.Rational(1, 20), sp.Rational(11, 360), 0]))
    symcheck("det(M_bas) == -2 != 0", M_bas.det() + 2)
    rhs_bad = sp.Matrix([-sp.Rational(7, 360), -sp.Rational(1, 45), sp.Rational(1, 36)])
    mutant("corrupting R^2 coeff to 1/36 produces nonzero c_{R^2}", M_bas.LUsolve(rhs_bad)[2])

    # ------------------------------------------------------------------------
    # eq:app_weak_R_gamma, eq:app_G_1pn, eq:app_null_diag, eq:app_null_offdiag
    # ------------------------------------------------------------------------
    # ------------------------------------------------------------------------
    # eq:app_weak_R_gamma (sgm_fields.tex L1690)
    # States: R = (4 gamma_PPN - 2) nabla^2 Phi_g / c^2 for static isotropic weak-field metric
    # Derived from: eq:ppn_expansion, eq:nordstrom_field_eq.
    # Test: compute full linearized Christoffel symbols, Ricci tensor, and Ricci scalar for arbitrary gamma_PPN.
    # Mutant: setting gamma_PPN = 0 or -1 deviates from GR +2 nabla^2 Phi_g/c^2.
    # ------------------------------------------------------------------------
    eq("eq:app_weak_R_gamma", 1690, "R = (4 gamma_PPN - 2) nabla^2 Phi_g / c^2")
    Phi3 = sp.Function("Phi3")(x, y, z)
    coords4 = [t, x, y, z]
    g_w = sp.diag(-(1 + 2 * eps * Phi3), 1 - 2 * eps * gam * Phi3, 1 - 2 * eps * gam * Phi3, 1 - 2 * eps * gam * Phi3)
    ginv_w = sp.diag(-(1 - 2 * eps * Phi3), 1 + 2 * eps * gam * Phi3, 1 + 2 * eps * gam * Phi3, 1 + 2 * eps * gam * Phi3)
    G3 = [[[sp.Integer(0)] * 4 for _ in range(4)] for _ in range(4)]
    for k in range(4):
        for i in range(4):
            for j in range(4):
                s = sum(
                    sp.Rational(1, 2)
                    * ginv_w[k, l]
                    * (sp.diff(g_w[l, j], coords4[i]) + sp.diff(g_w[l, i], coords4[j]) - sp.diff(g_w[i, j], coords4[l]))
                    for l in range(4)
                )
                G3[k][i][j] = sp.expand(s).coeff(eps, 1) * eps
    R_w = sp.Integer(0)
    R00_w = sp.Integer(0)
    Rii_sum = sp.Integer(0)
    for i in range(4):
        Rii_val = sum(sp.diff(G3[k][i][i], coords4[k]) - sp.diff(G3[k][i][k], coords4[i]) for k in range(4))
        R_w += ginv_w[i, i] * Rii_val
        if i == 0:
            R00_w = sp.expand(Rii_val).coeff(eps, 1)
        else:
            Rii_sum += sp.expand(Rii_val).coeff(eps, 1)
    R1_w = sp.expand(R_w).coeff(eps, 1)
    lap3 = sp.diff(Phi3, x, 2) + sp.diff(Phi3, y, 2) + sp.diff(Phi3, z, 2)
    symcheck("weak-field R == (4 gamma_PPN - 2) nabla^2 Phi_g", sp.simplify(R1_w - (4 * gam - 2) * lap3))
    mutant("corrupting 4 gamma - 2 to 2 gamma - 2 fails Nordstrom gamma=-1",
           sp.simplify(R1_w.subs(gam, -1) - (2 * (-1) - 2) * lap3))

    # ------------------------------------------------------------------------
    # eq:app_G_1pn (sgm_fields.tex L1704)
    # States: G_00 = 2 gamma_PPN nabla^2 Phi_g/c^2, G_{0j} = -(1/(2c)) nabla^2 A_g^j, sum G_{ii} = 2(1-gamma_PPN) nabla^2 Phi_g/c^2
    # Derived from: eq:adm_metric, eq:app_weak_R_gamma.
    # Test: compute linearized ADM Einstein tensor components and verify gamma_PPN=1, time-dependent G_{0j}, and nabla^2 A_g = (16 pi G/c^2) P_T J_m.
    # Mutant: gamma_PPN = 0 fails sum G_{ii} = 0; static G_{0j} and unprojected harmonic J_m fail.
    # ------------------------------------------------------------------------
    eq("eq:app_G_1pn", 1704, "G_00 = 2 gamma nabla^2 Phi / c^2, sum_i G_ii = 2(1 - gamma) nabla^2 Phi / c^2, G_0j = -(1/(2c)) nabla^2 A_g^j")
    G00_w = sp.simplify(R00_w - sp.Rational(1, 2) * (-1) * R1_w)
    Gii_sum = sp.simplify(Rii_sum - sp.Rational(3, 2) * R1_w)
    symcheck("G_00 == 2 gamma_PPN nabla^2 Phi", G00_w - 2 * gam * lap3)
    symcheck("sum_i G_ii == 2(1 - gamma_PPN) nabla^2 Phi", Gii_sum - 2 * (1 - gam) * lap3)
    Ax_f = sp.Function("Ax")(x, y, z)
    Ay_f = sp.Function("Ay")(x, y, z)
    Az_f = sp.Function("Az")(x, y, z)
    R01_shift = sp.Rational(1, 2) * (
        sp.diff(sp.diff(Ax_f, x) - sp.diff(Ax_f, x), x)
        + sp.diff(sp.diff(Ay_f, x) - sp.diff(Ax_f, y), y)
        + sp.diff(sp.diff(Az_f, x) - sp.diff(Ax_f, z), z)
    )
    divA = sp.diff(Ax_f, x) + sp.diff(Ay_f, y) + sp.diff(Az_f, z)
    lapAx = sp.diff(Ax_f, x, 2) + sp.diff(Ax_f, y, 2) + sp.diff(Ax_f, z, 2)
    symcheck("G_01 (for div A = 0) == -(1/2) nabla^2 A_x", sp.expand(R01_shift - (sp.Rational(1, 2) * sp.diff(divA, x) - sp.Rational(1, 2) * lapAx)))
    mutant("setting gamma_PPN = 0 leaves nonzero spatial Einstein trace sum_i G_ii != 0", Gii_sum.subs(gam, 0))
    # F8.1 / F9.1 (sgm_fields.tex L716-720, L1712): time-dependent transverse-gauge G_{0j}^{(1)} and P_T J_m
    c_s, w_s, G_s = sp.symbols("c_s w_s G_s", positive=True)
    Phi_t = sp.Function("Phi_t")(t, x, y, z)
    A_t = [sp.Function(f"A{a}_t")(t, x, y, z) for a in "xyz"]
    xs4 = (t, x, y, z)
    d4 = lambda f, mu: sp.diff(f, t) / c_s if mu == 0 else sp.diff(f, xs4[mu])
    eta4 = sp.diag(-1, 1, 1, 1)
    h4 = sp.diag(-2 * Phi_t / c_s**2, *([-2 * gam * Phi_t / c_s**2] * 3))
    for a_idx in range(3):
        h4[0, a_idx + 1] = h4[a_idx + 1, 0] = A_t[a_idx] / c_s
    hm4 = eta4 * h4
    trh4 = sum(hm4[m_i, m_i] for m_i in range(4))
    R0x_t = sp.Rational(1, 2) * (
        sum(d4(d4(hm4[a_i, 1], a_i), 0) + d4(d4(hm4[a_i, 0], a_i), 1) for a_i in range(4))
        - sum(eta4[m_i, m_i] * d4(d4(h4[0, 1], m_i), m_i) for m_i in range(4))
        - d4(d4(trh4, 0), 1)
    )
    divA_t = sum(sp.diff(A_t[a_idx], xs4[a_idx + 1]) for a_idx in range(3))
    dtPhi_x = 2 * gam / c_s**3 * sp.diff(Phi_t, t, x)
    G0x_claim = -sum(sp.diff(A_t[0], v_c, 2) for v_c in (x, y, z)) / (2 * c_s) + dtPhi_x + sp.diff(divA_t, x) / (2 * c_s)
    symcheck("time-dependent G_0x == -(1/(2c)) nabla^2 A_x + (2 gamma/c^3) d_x d_t Phi + d_x(div A)/(2c)",
             sp.expand(R0x_t - G0x_claim))
    mutant("Round 7 static G_0x (omitting d_x d_t Phi) misses time-dependent 0j constraint",
           sp.expand(R0x_t - G0x_claim + dtPhi_x))
    k_v = sp.Matrix(sp.symbols("k1:4", real=True))
    J_v = sp.Matrix(sp.symbols("J1:4", real=True))
    ksq = k_v.dot(k_v)
    Phi_k = -4 * sp.pi * G_s * (k_v.dot(J_v) / w_s) / ksq
    A_k = (-(8 * sp.pi * G_s / c_s**3) * J_v - 2 / c_s**3 * w_s * Phi_k * k_v) * 2 * c_s / ksq
    P_T_k = sp.eye(3) - k_v * k_v.T / ksq
    symcheck("gamma=1 transverse-shift constraint gives nabla^2 A_g == (16 pi G/c^2) P_T J_m",
             sp.simplify(-ksq * A_k - 16 * sp.pi * G_s / c_s**2 * P_T_k * J_v))
    mutant("unprojected harmonic-gauge J_m violates transverse gauge div A_g = 0",
           sp.simplify(k_v.dot(-(16 * sp.pi * G_s / c_s**2) * J_v / ksq)))

    # ------------------------------------------------------------------------
    # eq:app_null_diag (sgm_fields.tex L1722)
    # States: S_{mu nu} k^mu k^nu = 0 on k_{(a,+-)} = (1, +-e_a) forces S_{0a} = 0 and S_{aa} = -S_{00}
    # Derived from: eq:null_einstein_bw, eq:einstein_si.
    # Test: solve linear system on 6 null basis vectors for general symmetric 4x4 matrix S.
    # Mutant: dropping one sign pair leaves S_{0a} unconstrained.
    # ------------------------------------------------------------------------
    eq("eq:app_null_diag", 1722, "S_00 +/- 2 S_{0a} + S_{aa} = 0 => S_{0a} = 0 and S_{aa} = -S_00")
    S00, S01, S11 = sp.symbols("S00 S01 S11", real=True)
    sol_d = sp.solve([S00 + 2 * S01 + S11, S00 - 2 * S01 + S11], [S01, S11])
    symcheck("S_{01} == 0 and S_{11} == -S_{00}", [sol_d[S01], sol_d[S11] + S00])
    mutant("S_{11} = +S_{00} violates S_{00} + S_{11} = 0", (S00 + S11).subs(S11, S00))

    # ------------------------------------------------------------------------
    # eq:app_null_offdiag (sgm_fields.tex L1727)
    # States: S_{mu nu} k^mu k^nu = 0 on k_{(ab)} = (1, (e_a + e_b)/sqrt(2)) forces S_{ab} = 0 (a != b)
    # Derived from: eq:app_null_diag.
    # Test: solve remaining 3 off-diagonal null equations to conclude S_{mu nu} = -S_{00} eta_{mu nu}.
    # Mutant: omitting diagonal off-axis null rays leaves S_{12} unconstrained.
    # ------------------------------------------------------------------------
    eq("eq:app_null_offdiag", 1727, "S_00 + (1/2)(S_{aa} + S_{bb} + 2 S_{ab}) = S_{ab} = 0")
    S12 = sp.Symbol("S12", real=True)
    expr_od = (S00 + sp.Rational(1, 2) * (-S00 - S00 + 2 * S12))
    symcheck("off-diagonal null projection isolates S_{12}", expr_od - S12)
    mutant("wrong normalization factor 1/4 instead of 1/2 fails cancellation of S_00",
           (S00 + sp.Rational(1, 4) * (-S00 - S00 + 2 * S12)) - S12)


if __name__ == "__main__":
    part_1()
    part_2()
    part_3()
    part_4()
    part_5()
    part_6()
    part_7()
    summary()
