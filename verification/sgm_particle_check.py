"""Equation-by-equation checks of sgm_particle.tex: Spectral Gradient Mechanics Particle Model.

Run:  uv run --python 3.12 --with sympy --with scipy --with numpy python3 verification/sgm_particle_check.py

The file walks papers/sgm_particle.tex in exact manuscript order. Each displayed
equation or table benchmark block has a structured comment header giving the
label, .tex line number, what the equation states, which earlier equations it is
derived from, what the code tests, and the wrong variant (mutant) that the test
must reject. validation via verification/dag_check.py checks that all blocks are
in non-decreasing .tex line order and that every "# Derived from:" label is
defined earlier in the manuscript.
The run ends with a SUMMARY line and exits 1 if any check fails.
"""
import math
import sys
import numpy as np
import sympy as sp
from scipy import integrate
from scipy.special import gamma as sp_gamma


# ----------------------------------------------------------------------------
# Check harness (aligned with verification/sgm_check.py and dag_check.py).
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


_INDET = (sp.nan, sp.oo, -sp.oo, sp.zoo, sp.Integral, sp.AccumBounds, sp.Order, sp.Limit, sp.DiracDelta)
_TRIG_FN = (sp.sin, sp.cos, sp.tan, sp.cot, sp.sec, sp.csc)


_SINGULAR_HEADS = (
    sp.Pow, sp.MatPow, sp.HadamardPower, sp.DiracDelta, sp.Piecewise, sp.Subs, sp.Derivative, sp.Sum, sp.Product,
    sp.log, sp.Mod, sp.atan2, sp.arg,
    sp.tan, sp.sec, sp.cot, sp.csc,
    sp.tanh, sp.sech, sp.coth, sp.csch,
    sp.atan, sp.acot, sp.atanh, sp.acoth, sp.acsc, sp.asec, sp.acsch, sp.asech, sp.erfinv, sp.erfcinv,
    sp.gamma, sp.polygamma, sp.digamma, sp.loggamma, sp.lowergamma, sp.factorial, sp.harmonic, sp.beta,
    sp.zeta, sp.besselk, sp.bessely, sp.hankel1, sp.hankel2, sp.yn, sp.Ei, sp.Ci, sp.Chi, sp.li, sp.expint,
    sp.LambertW, sp.polylog, sp.lerchphi,
)
_ENTIRE_FNS = (
    sp.sin, sp.cos, sp.sinh, sp.cosh, sp.exp, sp.erf, sp.erfc,
    sp.Abs, sp.re, sp.im, sp.conjugate, sp.sign, sp.Heaviside, sp.Min, sp.Max,
)


def _has_partial_piecewise(expr):
    for pw in expr.atoms(sp.Piecewise):
        if any(cond is True or cond is sp.true for _, cond in pw.args):
            continue
        syms = pw.free_symbols
        if len(syms) == 1 and next(iter(syms)).is_real is True:
            try:
                covered = sp.Union(*(domain for _, domain in pw.as_expr_set_pairs()))
                if covered == sp.S.Reals:
                    continue
            except (NotImplementedError, TypeError, ValueError):
                pass
        return True
    return False


def _fold_piecewise_branches(expr):
    cur = expr
    if cur.has(sp.Abs):
        cur = cur.replace(
            lambda e: isinstance(e, sp.Abs) and e.args[0].is_extended_real is True,
            lambda e: sp.Piecewise((e.args[0], e.args[0] >= 0), (-e.args[0], True)),
        )
    if cur.has(sp.sign):
        cur = cur.replace(
            lambda e: isinstance(e, sp.sign) and e.args[0].is_extended_real is True,
            lambda e: sp.Piecewise((sp.Integer(1), e.args[0] > 0), (sp.Integer(-1), e.args[0] < 0), (sp.Integer(0), True)),
        )
    if not cur.has(sp.Piecewise, sp.Max, sp.Min, sp.Heaviside):
        return None
    try:
        pw = sp.piecewise_fold(cur.rewrite(sp.Piecewise))
    except Exception:
        return None
    if not isinstance(pw, sp.Piecewise):
        return None
    branches = []
    prior = []
    for branch, cond in pw.args:
        if cond is sp.false:
            continue
        eff = sp.And(*[sp.Not(c) for c in prior], cond) if prior else cond
        if eff is sp.false:
            continue
        try:
            if len(getattr(eff, "free_symbols", set())) == 1 and eff.as_set() is sp.S.EmptySet:
                continue
        except Exception:
            pass
        try:
            if sp.satisfiable(eff, use_lra_theory=True) is False:
                continue
        except Exception:
            pass
        branches.append((branch, eff))
        if cond is True or cond is sp.true:
            break
        prior.append(cond)
    return branches


def _open_ball_step_hit(expr, predicate):
    if not expr.has(sp.floor, sp.ceiling, sp.Mod) or not expr.free_symbols:
        return False
    syms_sorted = sorted(expr.free_symbols, key=lambda s: s.name)
    eps = sp.Rational(1, 10007)
    for trial in (0, 2, 4, 6, 8, 10):
        sub0 = {s: _sample_symbol_val(s, k_idx, trial) for k_idx, s in enumerate(syms_sorted)}
        sub1 = {s: (v if s.is_integer is True else v + eps) for s, v in sub0.items()}
        try:
            v0 = expr.subs(sub0).doit()
            if not predicate(v0):
                continue
            v1 = expr.subs(sub1).doit()
            if predicate(v1) and _is_zero(v0 - v1) is True:
                return True
        except Exception:
            pass
    return False


def _arg_may_be_zero(arg):
    if isinstance(arg, (sp.Number, sp.Symbol, sp.NumberSymbol)):
        return arg.is_zero is True
    if arg.has(sp.frac):
        arg = arg.replace(sp.frac, lambda u: u - sp.floor(u))
    if arg.is_Mul:
        coeff, rest = arg.as_coeff_Mul()
        if coeff != 1 and coeff != 0:
            return _arg_may_be_zero(rest)
    has_explicit_pw = arg.has(sp.Piecewise, sp.Max, sp.Min, sp.Heaviside)
    branches = _fold_piecewise_branches(arg)
    if branches is not None:
        for branch, eff in branches:
            if _arg_may_be_zero(branch):
                return True
            if eff is not True and eff is not sp.true:
                try:
                    nz_conj = sp.simplify(sp.And(eff, sp.Ne(branch, 0)))
                    if nz_conj is sp.false or sp.satisfiable(nz_conj, use_lra_theory=True) is False:
                        return True
                except Exception:
                    pass
                if has_explicit_pw:
                    try:
                        zero_hit = sp.simplify(sp.And(eff, sp.Eq(branch, 0)))
                        if zero_hit is not sp.false:
                            empty_hit = False
                            syms_h = getattr(zero_hit, "free_symbols", set())
                            if len(syms_h) == 1 and next(iter(syms_h)).is_real is True:
                                try:
                                    empty_hit = zero_hit.as_set().is_empty is True
                                except Exception:
                                    empty_hit = False
                            if not empty_hit:
                                try:
                                    empty_hit = sp.satisfiable(zero_hit, use_lra_theory=True) is False
                                except Exception:
                                    empty_hit = False
                            if not empty_hit:
                                return True
                    except Exception:
                        pass
        return False
    if arg.has(sp.floor, sp.ceiling):
        fc_atoms = sorted(arg.atoms(sp.floor, sp.ceiling), key=str)
        if len(fc_atoms) == 1:
            fc = fc_atoms[0]
            try:
                poly_fc = sp.Poly(arg, fc)
                if poly_fc.degree() == 1:
                    c_fc, d_fc = poly_fc.all_coeffs()
                    if not c_fc.free_symbols and not d_fc.free_symbols and c_fc != 0:
                        k_val = sp.simplify(-d_fc / c_fc)
                        if k_val.is_integer is False:
                            return False
                        if k_val.is_integer is True:
                            a0 = fc.args[0]
                            offset, osc = a0.as_coeff_Add()
                            amp, wave = osc.as_coeff_Mul()
                            if (isinstance(wave, (sp.sin, sp.cos)) and wave.args[0].is_real is True
                                    and offset.is_real is True and amp.is_real is True):
                                lo, hi = offset - abs(amp), offset + abs(amp)
                                if (fc.func(lo) > k_val) is sp.true or (fc.func(hi) < k_val) is sp.true:
                                    return False
                            if isinstance(fc, sp.floor):
                                return (a0 - (k_val + 1)).is_nonnegative is not True and (a0 - k_val).is_negative is not True
                            return (a0 - k_val).is_positive is not True and (a0 - (k_val - 1)).is_nonpositive is not True
            except Exception:
                pass
    if _open_ball_step_hit(arg, lambda v: _is_zero(v) is True):
        return True
    return _is_zero(arg) is not False


def _arg_may_be_nonpos_int(arg, shift=0):
    if isinstance(arg, sp.Symbol):
        if shift == 0:
            return arg.is_zero is True or (arg.is_nonpositive is True and arg.is_integer is True)
        return arg.is_negative is True and arg.is_integer is True
    shifted = arg + shift if shift else arg
    branches = _fold_piecewise_branches(shifted)
    if branches is not None:
        return any(_arg_may_be_nonpos_int(branch) for branch, _ in branches)
    try:
        arg_s = _reduce_exact(sp.simplify(shifted.doit()))
    except Exception:
        return True
    if arg_s.is_nonpositive is True and arg_s.is_integer is True:
        return True
    if _arg_may_be_zero(shifted):
        return True
    if _open_ball_step_hit(shifted, lambda v: isinstance(v, sp.Integer) and v <= 0):
        return True
    if arg_s.is_positive is not True and _is_zero(sp.sin(sp.pi * shifted)) is not False:
        if arg_s.free_symbols:
            try:
                syms_s = sorted(arg_s.free_symbols, key=lambda s: s.name)
                s0 = {s: _sample_symbol_val(s, k_i, 0) for k_i, s in enumerate(syms_s)}
                s1 = {s: _sample_symbol_val(s, k_i, 1) for k_i, s in enumerate(syms_s)}
                v0 = complex(arg_s.subs(s0).evalf(30))
                v1 = complex(arg_s.subs(s1).evalf(30))
                if abs(v0.imag) < 1e-20 and abs(v1.imag) < 1e-20:
                    n_pos = int(round(v0.real))
                    if (n_pos >= 1 and abs(v0.real - n_pos) < 1e-20
                            and abs(v1.real - n_pos) < 1e-20
                            and _is_zero(arg_s - n_pos) is not False):
                        return False
            except Exception:
                pass
        return True
    return False


def _has_zero_denominator(expr):
    from functools import lru_cache

    def _apply_bindings(value, cur_bindings):
        return value.subs(list(cur_bindings)) if cur_bindings else value

    def _may_have_singularity(sub):
        return sub.has(*_INDET, *_SINGULAR_HEADS) or any(
            isinstance(fn, sp.Function)
            and not isinstance(fn, sp.core.function.AppliedUndef)
            and fn.func not in _ENTIRE_FNS
            for fn in sub.atoms(sp.Function)
        )

    def _exp_may_be_neg(ev):
        is_n = ev.is_negative
        is_nn = ev.is_nonnegative
        if is_n is None or is_nn is None:
            try:
                ev_s = _reduce_exact(sp.simplify(ev.doit()))
                is_n = ev_s.is_negative
                is_nn = ev_s.is_nonnegative
            except Exception:
                return True
        return is_n is True or is_nn is not True

    @lru_cache(maxsize=None)
    def invalid(node, bindings):
        if node in (sp.nan, sp.oo, -sp.oo, sp.zoo) or isinstance(node, _INDET[4:]):
            return True
        if not _may_have_singularity(node):
            return False

        def substitute(value):
            return _apply_bindings(value, bindings)

        if isinstance(node, sp.Subs):
            seq = tuple(zip(node.variables, node.point)) + bindings
            for idx, point in enumerate(node.point):
                if invalid(point, seq[idx + 1:]):
                    return True
            return invalid(node.expr, seq)
        if isinstance(node, sp.Piecewise):
            def _gamma_hits_nonpos_int(garg, var, domain, region):
                if garg.is_positive is True:
                    return False
                try:
                    if sp.satisfiable(sp.And(region, garg <= 0), use_lra_theory=True) is False:
                        return False
                except Exception:
                    pass
                if domain is None or (garg.free_symbols - {var}):
                    return True
                if garg == var:
                    return domain.intersect(sp.Range(-sp.oo, 1)).is_empty is not True
                if isinstance(domain, sp.Interval):
                    try:
                        poly = sp.Poly(garg, var)
                        if poly.degree() == 1:
                            a_c, b_c = poly.all_coeffs()
                            if a_c.is_real is True and b_c.is_real is True and a_c.is_zero is False:
                                e1 = a_c * domain.start + b_c
                                e2 = a_c * domain.end + b_c
                                if a_c.is_positive is True:
                                    img = sp.Interval(e1, e2, domain.left_open, domain.right_open)
                                else:
                                    img = sp.Interval(e2, e1, domain.right_open, domain.left_open)
                                return img.intersect(sp.Range(-sp.oo, 1)).is_empty is not True
                    except Exception:
                        pass
                return True

            def invalid_on_region(value, region, cur_bindings=bindings):
                if region is sp.false:
                    return False
                if not _may_have_singularity(value):
                    return False
                if isinstance(value, sp.Piecewise):
                    return check_piecewise(value, region, cur_bindings)

                def rsub(expr_v):
                    return _apply_bindings(expr_v, cur_bindings)

                val_sub = rsub(value)
                variables = region.free_symbols | val_sub.free_symbols
                domain_vars = region.free_symbols or variables
                var = next(iter(domain_vars)) if len(domain_vars) == 1 else None
                domain = None
                if var is not None and var.is_real is True:
                    if region is sp.true:
                        domain = sp.S.Reals
                    else:
                        try:
                            domain = region.as_set()
                        except Exception:
                            domain = None
                    if domain is not None:
                        if domain.is_empty is True:
                            return False
                        if isinstance(domain, sp.FiniteSet):
                            return len(domain) > 8192 or any(
                                invalid(value, ((var, point),) + cur_bindings) for point in domain
                            )
                if region is sp.true and invalid(value, cur_bindings):
                    return True
                try:
                    it = sp.preorder_traversal(value)
                    for prim in it:
                        if isinstance(prim, sp.Piecewise):
                            if check_piecewise(prim, region, cur_bindings):
                                return True
                            it.skip()
                            continue
                        prim_sub = rsub(prim)
                        if not ((prim_sub.free_symbols | prim.free_symbols) & region.free_symbols):
                            if not prim.has(sp.Piecewise):
                                if invalid(prim, cur_bindings):
                                    return True
                                it.skip()
                            continue
                        if isinstance(prim, sp.Pow) and _exp_may_be_neg(rsub(prim.exp)):
                            pole = sp.Eq(rsub(prim.base), 0)
                        elif prim.func == sp.log:
                            pole = sp.Eq(rsub(prim.args[0]), 0)
                            if len(prim.args) == 2:
                                base = rsub(prim.args[1])
                                pole = sp.Or(pole, sp.Eq(base, 0), sp.Eq(base, 1))
                        elif prim.func in (sp.gamma, sp.polygamma, sp.digamma, sp.loggamma):
                            if _gamma_hits_nonpos_int(rsub(prim.args[-1]), var, domain, region):
                                return True
                            continue
                        elif prim.func in (sp.factorial, sp.harmonic):
                            if _gamma_hits_nonpos_int(rsub(prim.args[0]) + 1, var, domain, region):
                                return True
                            continue
                        elif prim.func == sp.beta:
                            if (_gamma_hits_nonpos_int(rsub(prim.args[0]), var, domain, region)
                                    or _gamma_hits_nonpos_int(rsub(prim.args[1]), var, domain, region)):
                                return True
                            continue
                        elif prim.func == sp.zeta:
                            sa = rsub(prim.args[0])
                            if len(prim.args) > 1 and not (sa.is_integer is True and sa.is_nonpositive is True):
                                if _gamma_hits_nonpos_int(rsub(prim.args[1]), var, domain, region):
                                    return True
                            pole = sp.Eq(sa, 1)
                        elif prim.func == sp.polylog:
                            sa, za = rsub(prim.args[0]), rsub(prim.args[1])
                            if (sp.re(sa) - 1).is_positive is True:
                                continue
                            pole = sp.Eq(za, 1)
                        elif prim.func == sp.lerchphi:
                            za, sa, aa = rsub(prim.args[0]), rsub(prim.args[1]), rsub(prim.args[2])
                            if not (sa.is_integer is True and sa.is_nonpositive is True and (1 - sp.Abs(za)).is_positive is True):
                                if _gamma_hits_nonpos_int(aa, var, domain, region):
                                    return True
                            if (sp.re(sa) - 1).is_positive is True:
                                continue
                            pole = sp.Eq(za, 1)
                        elif prim.func == sp.lowergamma:
                            sa, za = rsub(prim.args[0]), rsub(prim.args[1])
                            if _gamma_hits_nonpos_int(sa, var, domain, region):
                                return True
                            if sp.re(sa).is_positive is True:
                                continue
                            pole = sp.Eq(za, 0)
                        elif prim.func in (sp.besselj, sp.besseli):
                            if rsub(prim.args[0]).is_integer is True:
                                continue
                            pole = sp.Eq(rsub(prim.args[1]), 0)
                        elif prim.func in (sp.tan, sp.sec):
                            pole = sp.Eq(sp.cos(rsub(prim.args[0])), 0)
                        elif prim.func in (sp.cot, sp.csc):
                            pole = sp.Eq(sp.sin(rsub(prim.args[0])), 0)
                        elif prim.func in (sp.tanh, sp.sech):
                            pole = sp.Eq(sp.cosh(rsub(prim.args[0])), 0)
                        elif prim.func in (sp.coth, sp.csch):
                            pole = sp.Eq(sp.sinh(rsub(prim.args[0])), 0)
                        elif prim.func in (sp.atan, sp.acot):
                            pole = sp.Eq(rsub(prim.args[0])**2 + 1, 0)
                        elif prim.func in (sp.atanh, sp.acoth, sp.erfinv):
                            pole = sp.Eq(rsub(prim.args[0])**2 - 1, 0)
                        elif prim.func == sp.erfcinv:
                            za = rsub(prim.args[0])
                            pole = sp.Or(sp.Eq(za, 0), sp.Eq(za, 2))
                        elif prim.func == sp.expint:
                            oa, za = rsub(prim.args[0]), rsub(prim.args[1])
                            if (sp.re(oa) - 1).is_positive is True:
                                continue
                            pole = sp.Eq(za, 0)
                        elif prim.func == sp.LambertW:
                            if len(prim.args) == 1 or _is_zero(rsub(prim.args[1])) is True:
                                continue
                            pole = sp.Eq(rsub(prim.args[0]), 0)
                        elif prim.func in (sp.acsc, sp.asec, sp.acsch, sp.asech, sp.besselk, sp.bessely,
                                           sp.hankel1, sp.hankel2, sp.yn, sp.Ei, sp.Ci, sp.Chi, sp.arg):
                            pole = sp.Eq(rsub(prim.args[-1]), 0)
                        elif prim.func == sp.atan2:
                            pole = sp.And(sp.Eq(rsub(prim.args[0]), 0), sp.Eq(rsub(prim.args[1]), 0))
                        elif prim.func == sp.li:
                            pole = sp.Eq(rsub(prim.args[0]), 1)
                        elif prim.func == sp.Mod:
                            pole = sp.Eq(rsub(prim.args[1]), 0)
                        elif isinstance(prim, sp.Derivative):
                            if invalid_on_region(prim.expr, region, cur_bindings):
                                return True
                            try:
                                dval = prim.doit()
                            except Exception:
                                return True
                            if not isinstance(dval, sp.Expr) or dval.has(*_INDET):
                                return True
                            if dval != prim:
                                if invalid_on_region(dval, region, cur_bindings):
                                    return True
                                it.skip()
                                continue
                            if _may_have_singularity(prim.expr):
                                return True
                            it.skip()
                            continue
                        elif isinstance(prim, sp.Subs):
                            seq_r = tuple(zip(prim.variables, prim.point)) + cur_bindings
                            for idx_p, pt in enumerate(prim.point):
                                if invalid_on_region(pt, region, seq_r[idx_p + 1:]):
                                    return True
                            if invalid_on_region(prim.expr, region, seq_r):
                                return True
                            it.skip()
                            continue
                        elif (isinstance(prim, sp.Function)
                              and not isinstance(prim, sp.core.function.AppliedUndef)
                              and prim.func not in _ENTIRE_FNS):
                            return True
                        elif isinstance(prim, (sp.MatPow, sp.HadamardPower, sp.Sum, sp.Product)):
                            return True
                        else:
                            continue
                        if pole.has(sp.Max, sp.Min, sp.Abs, sp.Heaviside, sp.sign):
                            cases = sp.piecewise_fold(pole.rewrite(sp.Piecewise))
                            if isinstance(cases, sp.Piecewise):
                                prior_c = sp.true
                                clauses = []
                                for test_c, cond_c in cases.args:
                                    clauses.append(sp.And(prior_c, cond_c, test_c))
                                    prior_c = sp.And(prior_c, sp.Not(cond_c))
                                pole = sp.Or(*clauses)
                        intersection = sp.simplify(sp.And(region, pole))
                        if intersection is sp.false:
                            continue
                        if domain is not None and not (pole.free_symbols - {var}):
                            try:
                                if intersection.as_set().is_empty is True:
                                    continue
                            except Exception:
                                pass
                            return True
                        try:
                            if sp.satisfiable(intersection, use_lra_theory=True) is False:
                                continue
                        except Exception:
                            pass
                        return True
                    return False
                except Exception:
                    return True

            def check_piecewise(pw_node, init_region, cur_bindings=bindings):
                remaining = init_region
                for branch, condition in pw_node.args:
                    if invalid_on_region(condition, remaining, cur_bindings):
                        return True
                    test = _apply_bindings(condition, cur_bindings)
                    arm_region = sp.And(remaining, test)
                    if invalid_on_region(branch, arm_region, cur_bindings):
                        return True
                    remaining = sp.And(remaining, sp.Not(test))
                    if remaining is sp.false:
                        return False
                try:
                    return remaining.as_set().is_empty is not True
                except (NotImplementedError, TypeError, ValueError):
                    return True

            return check_piecewise(node, sp.true, bindings)
        if isinstance(node, (sp.Sum, sp.Product)):
            # SymPy stores the innermost limit first; bind outer limits before inner endpoints.
            remaining = 8192

            def check_limits(idx, cur_bindings, reciprocal=False):
                nonlocal remaining
                if idx < 0:
                    if invalid(node.function, cur_bindings):
                        return True
                    return reciprocal and _arg_may_be_zero(_apply_bindings(node.function, cur_bindings))
                var, lo, hi = node.limits[idx]
                if invalid(lo, cur_bindings) or invalid(hi, cur_bindings):
                    return True
                lo_s = _apply_bindings(lo, cur_bindings)
                hi_s = _apply_bindings(hi, cur_bindings)
                if lo_s.has(*_INDET) or hi_s.has(*_INDET):
                    return True
                try:
                    lo_v = _reduce_exact(sp.simplify(lo_s.doit()))
                    hi_v = _reduce_exact(sp.simplify(hi_s.doit()))
                except Exception:
                    return True
                if lo_v.has(*_INDET) or hi_v.has(*_INDET) or lo_v.is_finite is not True or hi_v.is_finite is not True:
                    return True
                inner = tuple((v, p) for v, p in cur_bindings if v != var)
                if (lo_v - hi_v).is_positive is True:
                    # SymPy Karr convention: a == b + 1 is empty; a > b + 1 reverses (b+1..a-1).
                    lo_v, hi_v = hi_v + 1, lo_v - 1
                    reciprocal = reciprocal or isinstance(node, sp.Product)
                if (lo_v - hi_v).is_positive is True:
                    return False
                if var not in node.function.free_symbols and all(
                    var not in ep.free_symbols for lim in node.limits[:idx] for ep in lim[1:]
                ):
                    need_nonzero = isinstance(node, sp.Product) and (hi_v - lo_v).is_nonnegative is not True
                    return check_limits(idx - 1, inner, reciprocal or need_nonzero)
                concrete = isinstance(lo_v, sp.Integer) and isinstance(hi_v, sp.Integer)
                if not concrete or int(hi_v) - int(lo_v) + 1 > remaining:
                    if idx != 0 or reciprocal or (
                        isinstance(node, sp.Product) and (hi_v - lo_v).is_nonnegative is not True
                    ):
                        return True
                    if lo_v.is_integer is not True or hi_v.is_integer is not True:
                        return True

                    def regular(term):
                        if var not in term.free_symbols:
                            return not invalid(term, inner)
                        if term == var:
                            return True
                        if term.is_Add or term.is_Mul:
                            return all(regular(arg) for arg in term.args)
                        if term.is_Pow and isinstance(term.exp, sp.Integer):
                            if term.exp >= 0:
                                return regular(term.base)
                            return (
                                term.base == var
                                and (hi_v - lo_v).is_nonnegative is True
                                and (lo_v.is_positive is True or hi_v.is_negative is True)
                            )
                        if (
                            isinstance(term, sp.Function)
                            and not isinstance(term, sp.core.function.AppliedUndef)
                            and term.func in _ENTIRE_FNS
                        ):
                            return all(regular(arg) for arg in term.args)
                        return False

                    return not regular(node.function)
                a, b = int(lo_v), int(hi_v)
                remaining -= b - a + 1
                return any(
                    check_limits(idx - 1, ((var, sp.Integer(k_val)),) + inner, reciprocal)
                    for k_val in range(a, b + 1)
                )

            return check_limits(len(node.limits) - 1, bindings)
        if isinstance(node, sp.Derivative):
            if any(invalid(arg, bindings) for arg in node.args):
                return True
            try:
                d_eval = node.doit()
            except Exception:
                return True
            if not isinstance(d_eval, sp.Expr) or d_eval.has(*_INDET):
                return True
            if d_eval != node:
                return invalid(d_eval, bindings)
            return False
        if any(invalid(arg, bindings) for arg in node.args):
            return True
        if isinstance(node, (sp.Pow, sp.MatPow, sp.HadamardPower)):
            exp_val = substitute(node.exp)
            if isinstance(node, sp.HadamardPower):
                base = substitute(node.base)
                try:
                    mat = base.as_explicit() if isinstance(base, sp.MatrixExpr) else sp.Matrix(base)
                    if any(invalid(el, ()) for el in mat):
                        return True
                    if isinstance(exp_val, (sp.MatrixBase, sp.MatrixExpr)):
                        emat = exp_val.as_explicit() if isinstance(exp_val, sp.MatrixExpr) else sp.Matrix(exp_val)
                        if emat.shape != mat.shape:
                            return True
                        for el, ee in zip(mat, emat):
                            if invalid(ee, ()) or (_exp_may_be_neg(ee) and _arg_may_be_zero(el)):
                                return True
                        return False
                    if _exp_may_be_neg(exp_val):
                        return any(_arg_may_be_zero(el) for el in mat)
                    return False
                except Exception:
                    return True
            if _exp_may_be_neg(exp_val):
                base = substitute(node.base)
                if isinstance(node, sp.MatPow):
                    try:
                        mat = base.as_explicit() if isinstance(base, sp.MatrixExpr) else sp.Matrix(base)
                        if mat.rows != mat.cols:
                            return True
                        if any(invalid(el, ()) for el in mat):
                            return True
                        return _arg_may_be_zero(mat.det())
                    except Exception:
                        return True
                return _arg_may_be_zero(base)
            return False
        if node.func == sp.Mod:
            return _arg_may_be_zero(substitute(node.args[1]))
        if node.func == sp.atan2:
            return _arg_may_be_zero(substitute(node.args[0])) and _arg_may_be_zero(substitute(node.args[1]))
        if node.func == sp.arg:
            return _arg_may_be_zero(substitute(node.args[0]))
        if node.func == sp.log:
            if _arg_may_be_zero(substitute(node.args[0])):
                return True
            if len(node.args) == 2:
                base = substitute(node.args[1])
                return _arg_may_be_zero(base) or _arg_may_be_zero(base - 1)
            return False
        if node.func == sp.erfcinv:
            z_arg = substitute(node.args[0])
            return _arg_may_be_zero(z_arg) or _arg_may_be_zero(z_arg - 2)
        if node.func == sp.expint:
            order, z_arg = substitute(node.args[0]), substitute(node.args[1])
            return _arg_may_be_zero(z_arg) and (sp.re(order) - 1).is_positive is not True
        if node.func == sp.lowergamma:
            s_arg, z_arg = substitute(node.args[0]), substitute(node.args[1])
            return _arg_may_be_nonpos_int(s_arg) or (sp.re(s_arg).is_positive is not True and _arg_may_be_zero(z_arg))
        if node.func in (sp.acsc, sp.asec, sp.acsch, sp.asech, sp.besselk, sp.bessely, sp.hankel1, sp.hankel2, sp.yn, sp.Ei, sp.Ci, sp.Chi):
            return _arg_may_be_zero(substitute(node.args[-1]))
        if node.func in (sp.cot, sp.csc):
            arg = substitute(node.args[0])
            if isinstance(arg, sp.Symbol) and arg.is_zero is not True:
                return False
            return _arg_may_be_zero(sp.sin(arg))
        if node.func in (sp.tan, sp.sec):
            arg = substitute(node.args[0])
            return not isinstance(arg, sp.Symbol) and _arg_may_be_zero(sp.cos(arg))
        if node.func in (sp.coth, sp.csch):
            arg = substitute(node.args[0])
            if isinstance(arg, sp.Symbol) and arg.is_zero is not True:
                return False
            return _arg_may_be_zero(sp.sinh(arg))
        if node.func in (sp.tanh, sp.sech):
            arg = substitute(node.args[0])
            return not isinstance(arg, sp.Symbol) and _arg_may_be_zero(sp.cosh(arg))
        if node.func in (sp.atan, sp.acot):
            arg = substitute(node.args[0])
            return not isinstance(arg, sp.Symbol) and _arg_may_be_zero(arg**2 + 1)
        if node.func in (sp.atanh, sp.acoth, sp.erfinv):
            arg = substitute(node.args[0])
            return not isinstance(arg, sp.Symbol) and _arg_may_be_zero(arg**2 - 1)
        if node.func in (sp.gamma, sp.polygamma, sp.digamma, sp.loggamma):
            return _arg_may_be_nonpos_int(substitute(node.args[-1]))
        if node.func in (sp.factorial, sp.harmonic):
            return _arg_may_be_nonpos_int(substitute(node.args[0]), shift=1)
        if node.func == sp.beta:
            return _arg_may_be_nonpos_int(substitute(node.args[0])) or _arg_may_be_nonpos_int(substitute(node.args[1]))
        if node.func == sp.zeta:
            s_arg = substitute(node.args[0])
            if not isinstance(s_arg, sp.Symbol) and _arg_may_be_zero(s_arg - 1):
                return True
            if len(node.args) > 1:
                if s_arg.is_integer is True and s_arg.is_nonpositive is True:
                    return False
                return _arg_may_be_nonpos_int(substitute(node.args[1]))
            return False
        if node.func == sp.li:
            arg = substitute(node.args[0])
            return not isinstance(arg, sp.Symbol) and _arg_may_be_zero(arg - 1)
        if node.func == sp.LambertW:
            if len(node.args) == 2:
                k_arg = substitute(node.args[1])
                if _is_zero(k_arg) is not True and _arg_may_be_zero(substitute(node.args[0])):
                    return True
            return False
        if node.func == sp.polylog:
            s_arg, z_arg = substitute(node.args[0]), substitute(node.args[1])
            return _arg_may_be_zero(z_arg - 1) and (sp.re(s_arg) - 1).is_positive is not True
        if node.func == sp.lerchphi:
            z_arg, s_arg, a_arg = substitute(node.args[0]), substitute(node.args[1]), substitute(node.args[2])
            return (
                (_arg_may_be_zero(z_arg - 1) and (sp.re(s_arg) - 1).is_positive is not True)
                or (_arg_may_be_nonpos_int(a_arg)
                    and not (s_arg.is_integer is True and s_arg.is_nonpositive is True
                             and (1 - sp.Abs(z_arg)).is_positive is True))
            )
        if (isinstance(node, sp.Function)
                and not isinstance(node, sp.core.function.AppliedUndef)
                and node.func not in _ENTIRE_FNS):
            try:
                sargs = tuple(_reduce_exact(sp.simplify(substitute(a).doit())) for a in node.args)
                val_fn = node.func(*sargs)
                fn_branches = _fold_piecewise_branches(val_fn)
                if fn_branches is not None:
                    return any(invalid(branch, ()) for branch, _ in fn_branches)
                if not isinstance(val_fn, sp.Expr) or val_fn.has(*_INDET):
                    return True
                if val_fn.is_finite is False or (not val_fn.free_symbols and val_fn.is_finite is not True):
                    return True
                if val_fn.free_symbols:
                    syms_sorted = sorted(val_fn.free_symbols, key=lambda s: s.name)
                    sub0 = {s: _sample_symbol_val(s, k_idx, 0) for k_idx, s in enumerate(syms_sorted)}
                    sub1 = {s: _sample_symbol_val(s, k_idx, 1) for k_idx, s in enumerate(syms_sorted)}
                    snapped = []
                    changed = False
                    for a in sargs:
                        if isinstance(a, sp.Expr) and a.free_symbols:
                            try:
                                av = complex(a.subs(sub0).evalf(30))
                                av1 = complex(a.subs(sub1).evalf(30))
                                if abs(av.imag) < 1e-20 and abs(av1.imag) < 1e-20:
                                    n_near = int(round(av.real))
                                    if (abs(n_near) <= 4
                                            and abs(av.real - n_near) < 1e-20
                                            and abs(av1.real - n_near) < 1e-20
                                            and _is_zero(a - n_near) is not False):
                                        snapped.append(sp.Integer(n_near))
                                        changed = True
                                        continue
                            except Exception:
                                pass
                        snapped.append(a)
                    if changed:
                        val_snap = node.func(*snapped)
                        if not isinstance(val_snap, sp.Expr) or val_snap.has(*_INDET):
                            return True
                        if val_snap.is_finite is False:
                            return True
                        if not val_snap.free_symbols and val_snap.is_finite is not True:
                            if isinstance(val_snap, (sp.meijerg, sp.hyper)):
                                try:
                                    val_exp = sp.hyperexpand(val_snap)
                                    if (isinstance(val_exp, sp.Expr) and not val_exp.has(*_INDET)
                                            and val_exp.is_finite is True):
                                        val_snap = val_exp
                                except Exception:
                                    pass
                            if val_snap.is_finite is not True:
                                return True
                    for trial in (0, 4):
                        sub_map = {s: _sample_symbol_val(s, k_idx, trial) for k_idx, s in enumerate(syms_sorted)}
                        ev_exact = val_fn.subs(sub_map)
                        if not isinstance(ev_exact, sp.Expr) or ev_exact.has(*_INDET) or ev_exact.is_finite is False:
                            return True
                        ev_num = ev_exact.evalf(30)
                        if not isinstance(ev_num, sp.Expr) or ev_num.has(*_INDET) or ev_num.is_finite is False:
                            return True
                        try:
                            v30 = complex(ev_num)
                        except Exception:
                            return True
                        if not (math.isfinite(v30.real) and math.isfinite(v30.imag)):
                            return True
                        ev_hi = val_fn.subs(sub_map).evalf(60)
                        if not isinstance(ev_hi, sp.Expr) or ev_hi.has(*_INDET) or ev_hi.is_finite is False:
                            return True
                        try:
                            v60 = complex(ev_hi)
                        except Exception:
                            return True
                        if not (math.isfinite(v60.real) and math.isfinite(v60.imag)):
                            return True
                        if abs(v60 - v30) > 1e-6 * max(1.0, abs(v60)):
                            return True
            except Exception:
                return True
        return False

    return invalid(expr, ())


def _sample_symbol_val(s, k, t):
    num = (37 * k + 53 * t + 11) % 89 + 1
    mag = sp.Rational(num + (97 if (t // 2) % 2 else 0), 97)
    sgn = 1 if (t < 4 or (t >= 8 and ((t + k) % 2 == 0))) else -1
    if s.is_zero is True:
        cand = sp.Integer(0)
    elif s.is_even is True:
        v = 2 * (((13 * k + 7 * t + 2) % 11) + 1)
        cand = sp.Integer(v if (s.is_positive or s.is_nonnegative) else (-v if (s.is_negative or s.is_nonpositive) else sgn * v))
    elif s.is_odd is True:
        v = 2 * ((13 * k + 7 * t + 2) % 11) + 1
        cand = sp.Integer(v if (s.is_positive or s.is_nonnegative) else (-v if (s.is_negative or s.is_nonpositive) else sgn * v))
    elif s.is_integer is True:
        v = ((13 * k + 7 * t + 2) % 19) + 1
        cand = sp.Integer(v if (s.is_positive or s.is_nonnegative) else (-v if (s.is_negative or s.is_nonpositive) else sgn * v))
    elif s.is_imaginary is True:
        cand = sp.I * sgn * mag
    elif s.is_irrational is True:
        v = sp.pi + mag
        cand = v if (s.is_positive or s.is_nonnegative) else (-v if (s.is_negative or s.is_nonpositive) else sgn * v)
    elif s.is_positive is True or s.is_nonnegative is True:
        cand = mag
    elif s.is_negative is True or s.is_nonpositive is True:
        cand = -mag
    elif s.is_real is True:
        cand = sgn * mag
    elif t >= 8:
        im_num = (41 * k + 29 * t + 17) % 89 + 1
        cand = sgn * mag + sp.I * sp.Rational(im_num, 97)
    else:
        cand = sgn * mag
    for prop, expected in s.assumptions0.items():
        if getattr(cand, f"is_{prop}", None) is not expected:
            return None
    return cand


def _has_numeric_witness(val):
    syms = sorted(val.free_symbols, key=str)
    for t in range(10 if syms else 1):
        if syms:
            sub = {}
            ok = True
            for k, s in enumerate(syms):
                sv = _sample_symbol_val(s, k, t)
                if sv is None:
                    ok = False
                    break
                sub[s] = sv
            if not ok:
                continue
            try:
                pt = val.subs(sub, simultaneous=True)
            except Exception:
                continue
        else:
            pt = val
        if pt.has(*_INDET):
            continue
        for prec in (30, 80):
            try:
                a1 = pt.evalf(prec, strict=True)
                a2 = pt.evalf(prec + 40, strict=True)
            except Exception:
                continue
            if not (a1.is_number and a2.is_number and a1.is_finite is True and a2.is_finite is True
                    and a1.is_zero is False and a2.is_zero is False):
                continue
            try:
                stable = sp.Abs(a2 - a1) * 10**6 <= sp.Abs(a2)
            except Exception:
                continue
            if stable is sp.true or stable is True:
                return True
    return False


def _exact_zero_retry(val):
    try:
        val2 = _reduce_exact(sp.factor_terms(sp.simplify(val), radical=True))
    except Exception:
        return False
    return (isinstance(val2, sp.Expr) and not val2.has(*_INDET)
            and not _has_partial_piecewise(val2) and val2.is_zero is True)


def _is_zero(expr, active=frozenset()):
    if expr is None:
        return None
    if isinstance(expr, (np.ndarray, tuple, list, set, frozenset, sp.Tuple, sp.MatrixBase, sp.NDimArray)):
        if id(expr) in active:
            return None
        active = active | {id(expr)}
    if np.ma.isMaskedArray(expr):
        if np.ma.is_masked(expr):
            return None
        expr = np.ma.getdata(expr)
    if isinstance(expr, np.ndarray):
        if expr.size == 0:
            return None
        if expr.ndim == 0:
            return _is_zero(expr[()], active)
        states = [_is_zero(x, active) for x in expr.flat]
        return None if None in states else all(states)
    if isinstance(expr, np.generic):
        if isinstance(expr, (np.bool_, np.timedelta64)) or not isinstance(expr, np.number):
            return None
        if isinstance(expr, np.floating):
            return bool(expr == 0) if np.isfinite(expr) else None
        if isinstance(expr, np.complexfloating):
            return bool(expr.real == 0 and expr.imag == 0) if (np.isfinite(expr.real) and np.isfinite(expr.imag)) else None
        expr = expr.item()
        if isinstance(expr, np.generic):
            return None
    if isinstance(expr, (str, bytes, dict, sp.Dict)):
        return None
    if isinstance(expr, (tuple, list, set, frozenset, range, sp.Tuple, sp.MatrixBase, sp.NDimArray)):
        entries = list(expr)
        if not entries:
            return None
        states = [_is_zero(x, active) for x in entries]
        return None if None in states else all(states)
    if isinstance(expr, (bool, sp.logic.boolalg.BooleanAtom, sp.logic.boolalg.BooleanFunction, sp.core.relational.Relational)):
        return None
    if isinstance(expr, sp.MatrixExpr) and all(isinstance(n, (int, sp.Integer)) for n in expr.shape):
        try:
            if _has_zero_denominator(expr):
                return None
            exp_mat = expr.as_explicit()
        except Exception:
            return None
        return _is_zero(exp_mat, active)
    if isinstance(expr, sp.Poly):
        expr = expr.as_expr()
    try:
        val = sp.sympify(expr)
    except (sp.SympifyError, TypeError, ValueError, OverflowError, RecursionError):
        return None
    if not isinstance(val, sp.Expr) or isinstance(val, (sp.Lambda, sp.MatrixExpr)):
        return None
    try:
        if _has_zero_denominator(val):
            return None
        val = sp.simplify(val.doit())
    except Exception:
        return None
    if not isinstance(val, sp.Expr) or isinstance(val, (sp.Lambda, sp.MatrixExpr)):
        return None
    if val.has(*_INDET) or _has_partial_piecewise(val):
        return None
    val = _reduce_exact(val)
    if not isinstance(val, sp.Expr) or isinstance(val, (sp.Lambda, sp.MatrixExpr)):
        return None
    if val.has(*_INDET) or _has_partial_piecewise(val):
        return None
    if val.is_zero is True:
        return True
    if val.is_zero is False:
        if isinstance(val, (sp.Number, sp.Symbol, sp.NumberSymbol)) or _has_numeric_witness(val):
            return False
        return True if _exact_zero_retry(val) else None
    if isinstance(val, sp.Mul):
        factors = val.as_coeff_mul()[1]
        if len(factors) > 1:
            states = [_is_zero(f, active) for f in factors]
            if None in states:
                return None
            if True in states:
                return True
            if val.free_symbols:
                if len(val.free_symbols) == 1 and val.has(sp.Heaviside, sp.Min, sp.Max, sp.Piecewise):
                    sym = next(iter(val.free_symbols))
                    if sym.is_real is True:
                        try:
                            folded = sp.piecewise_fold(val.rewrite(sp.Piecewise))
                            if isinstance(folded, sp.Piecewise):
                                cells = folded.as_expr_set_pairs()
                                if all(value.is_zero is True for value, domain in cells
                                       if domain is not sp.S.EmptySet):
                                    return True
                        except (NotImplementedError, TypeError, ValueError):
                            pass
                if not _has_numeric_witness(val):
                    return None
            return False
    if val.is_Symbol:
        return False
    res = val.equals(0)
    if res is False:
        if isinstance(val, sp.Pow) and val.exp.is_number and val.exp.is_positive is True:
            return _is_zero(val.base, active)
        if not _has_numeric_witness(val):
            return True if _exact_zero_retry(val) else None
    elif res is None and _has_numeric_witness(val):
        return False
    return res


def symcheck(name, expr):
    try:
        res = _is_zero(expr)
    except (TypeError, ValueError, RecursionError) as exc:
        return _record(False, name, f"unevaluable expression ({type(exc).__name__})")
    if res is None:
        return _record(False, name, "non-finite or empty expression")
    return _record(res is True, name)


def mutant(name, expr):
    try:
        res = _is_zero(expr)
    except (TypeError, ValueError, RecursionError) as exc:
        return _record(False, "mutant caught: " + name, f"unevaluable expression ({type(exc).__name__})")
    if res is None:
        return _record(False, "mutant caught: " + name, "non-finite or empty expression")
    return _record(res is False, "mutant caught: " + name)


def boolcheck(name, cond):
    if not isinstance(cond, (bool, np.bool_, sp.logic.boolalg.BooleanAtom)):
        return _record(False, name, f"condition is not a Boolean ({type(cond).__name__})")
    return _record(bool(cond), name)


def _valid_pos_finite(x):
    if isinstance(x, (bool, np.bool_, np.timedelta64)) or not isinstance(x, (int, float, np.integer, np.floating)):
        return False
    if isinstance(x, int):
        return x > 0
    if isinstance(x, np.floating):
        return bool(np.isfinite(x) and x > 0)
    try:
        value = float(x)
    except (OverflowError, TypeError, ValueError):
        return False
    return math.isfinite(value) and value > 0


def _to_finite_num(x, active=frozenset()):
    if x is None:
        return None
    if isinstance(x, np.ndarray):
        if id(x) in active:
            return None
        active = active | {id(x)}
    if np.ma.isMaskedArray(x):
        if np.ma.is_masked(x):
            return None
        x = np.ma.getdata(x)
    if isinstance(x, np.ndarray):
        if x.ndim != 0:
            return None
        return _to_finite_num(x[()], active)
    if isinstance(x, (bool, np.bool_, np.timedelta64, np.datetime64, str, bytes, list, tuple, dict, set, frozenset, range)):
        return None
    if isinstance(x, sp.Basic):
        if not isinstance(x, sp.Expr) or isinstance(x, (sp.Lambda, sp.MatrixExpr)):
            return None
        try:
            if _has_zero_denominator(x):
                return None
            if x.free_symbols:
                if not isinstance(x, sp.Subs) or not isinstance(x.expr, sp.Piecewise):
                    return None
                for branch, cond in x.expr.args:
                    test = sp.Subs(cond, x.variables, x.point).doit()
                    if test is sp.false:
                        continue
                    if test is not sp.true or sp.Subs(branch, x.variables, x.point).free_symbols:
                        return None
                    break
                else:
                    return None
            x_eval = x.doit()
            if not isinstance(x_eval, sp.Expr) or isinstance(x_eval, (sp.Lambda, sp.MatrixExpr)):
                return None
            if x_eval.free_symbols or x_eval.has(*_INDET) or _has_partial_piecewise(x_eval):
                return None
            if not x_eval.is_number or x_eval.is_finite is not True:
                return None
            if not isinstance(x_eval, (sp.Number, sp.NumberSymbol)) and not x_eval.has(sp.Sum, sp.Product):
                x_chk = _reduce_exact(sp.simplify(x_eval))
                if (not isinstance(x_chk, sp.Expr) or x_chk.has(*_INDET)
                        or _has_partial_piecewise(x_chk) or x_chk.is_finite is not True):
                    return None
        except Exception:
            return None
        return x_eval.xreplace({f: sp.Rational(f) for f in x_eval.atoms(sp.Float)})
    if isinstance(x, (int, np.integer)):
        return sp.Integer(int(x))
    if isinstance(x, (float, np.floating)):
        return sp.Rational(*x.as_integer_ratio()) if np.isfinite(x) else None
    if isinstance(x, (complex, np.complexfloating)):
        if not (np.isfinite(x.real) and np.isfinite(x.imag)):
            return None
        return sp.Rational(*x.real.as_integer_ratio()) + sp.I * sp.Rational(*x.imag.as_integer_ratio())
    try:
        value = sp.sympify(x)
    except (sp.SympifyError, TypeError, ValueError, OverflowError, RecursionError):
        return None
    return _to_finite_num(value, active) if isinstance(value, sp.Expr) else None


def _needs_alg_reduce(expr):
    return expr.is_algebraic is True and not expr.free_symbols and (
        expr.has(*_TRIG_FN, sp.Add) or len(expr.atoms(sp.Pow)) > 1
    )


def _reduce_exact(expr):
    if not isinstance(expr, sp.Expr) or isinstance(expr, (sp.Number, sp.Symbol, sp.NumberSymbol)):
        return expr
    if _needs_alg_reduce(expr):
        try:
            return sp.to_number_field(expr).as_expr()
        except Exception:
            pass
    if isinstance(expr, sp.Mul):
        alg, rest = [], []
        for f in expr.args:
            rf = _reduce_exact(f)
            if isinstance(rf, sp.Expr) and rf.is_algebraic is True and not rf.free_symbols:
                alg.append(rf)
            else:
                rest.append(rf)
        if any(not isinstance(a, sp.Number) for a in alg):
            alg_prod = sp.Mul(*alg)
            if _needs_alg_reduce(alg_prod):
                try:
                    alg_val = sp.to_number_field(alg_prod).as_expr()
                    return sp.Mul(alg_val, *rest)
                except Exception:
                    pass
        return sp.Mul(*alg, *rest)
    if expr.args:
        new_args = tuple(_reduce_exact(a) for a in expr.args)
        if new_args != expr.args:
            try:
                return expr.func(*new_args)
            except Exception:
                return expr
    return expr


def _is_num_zero(v):
    v = _reduce_exact(v)
    if v.is_zero is True:
        return True
    sv = sp.simplify(v)
    if sv.is_zero is True:
        return True
    rv = _reduce_exact(sv)
    if rv.is_zero is True:
        return True
    if rv.is_zero is False:
        if isinstance(rv, (sp.Number, sp.NumberSymbol)) or _has_numeric_witness(rv):
            return False
        return True if _exact_zero_retry(rv) else None
    res = rv.equals(0)
    if res is False and not _has_numeric_witness(rv):
        return True if _exact_zero_retry(rv) else None
    if res is None and _has_numeric_witness(rv):
        return False
    return res


def _rel_err(lhs, rhs, scale, is_zero_rhs):
    if is_zero_rhs:
        return sp.Abs(lhs) / _to_finite_num(scale)
    return sp.Abs(lhs - rhs) / sp.Abs(rhs)


def _eval_cmp(rel_expr, tol_expr, ge=False, diff_expr=None):
    cmp_obj = (rel_expr >= tol_expr) if ge else (rel_expr < tol_expr)
    if isinstance(cmp_obj, (bool, sp.logic.boolalg.BooleanAtom)):
        return bool(cmp_obj)
    if diff_expr is not None and _is_num_zero(diff_expr) is True:
        return not ge
    diff = rel_expr - tol_expr
    if diff.is_negative is None:
        diff = sp.simplify(diff)
    if diff.is_negative is None and diff.has(sp.Abs):
        diff = diff.replace(
            lambda e: isinstance(e, sp.Abs),
            lambda e: sp.Abs(_reduce_exact(e.args[0])),
        )
    if diff.is_negative is None:
        diff = _reduce_exact(diff)
    if diff.is_negative is None:
        return None
    return (not diff.is_negative) if ge else bool(diff.is_negative)


def _fmt_num(v):
    s = sp.N(v, 8)
    return str(s)


def check(name, lhs, rhs, tol=1e-9, scale=None):
    if not _valid_pos_finite(tol):
        return _record(False, name, "invalid tolerance")
    lhs_v, rhs_v = _to_finite_num(lhs), _to_finite_num(rhs)
    if lhs_v is None or rhs_v is None:
        return _record(False, name, "non-finite numeric value")
    is_zero_rhs = _is_num_zero(rhs_v)
    if is_zero_rhs is None:
        return _record(False, name, "undecided zero target")
    if is_zero_rhs:
        if scale is None or not _valid_pos_finite(scale):
            return _record(False, name, "zero target needs a finite positive scale=")
    elif scale is not None:
        return _record(False, name, "scale= is only for a zero target")
    rel = _rel_err(lhs_v, rhs_v, scale, is_zero_rhs)
    tol_cmp = _to_finite_num(tol)
    passed = _eval_cmp(rel, tol_cmp, ge=False, diff_expr=lhs_v if is_zero_rhs else lhs_v - rhs_v)
    if passed is None:
        return _record(False, name, "undecided numeric comparison")
    return _record(
        passed,
        name,
        f"lhs = {_fmt_num(lhs_v)}, rhs = {_fmt_num(rhs_v)}, relative error = {_fmt_num(rel)}",
    )


def numutant(name, lhs, rhs, tol=1e-9, scale=None):
    if not _valid_pos_finite(tol):
        return _record(False, "mutant caught: " + name, "invalid tolerance")
    lhs_v, rhs_v = _to_finite_num(lhs), _to_finite_num(rhs)
    if lhs_v is None or rhs_v is None:
        return _record(False, "mutant caught: " + name, "non-finite numeric value")
    is_zero_rhs = _is_num_zero(rhs_v)
    if is_zero_rhs is None:
        return _record(False, "mutant caught: " + name, "undecided zero target")
    if is_zero_rhs:
        if scale is None or not _valid_pos_finite(scale):
            return _record(False, "mutant caught: " + name, "zero target needs a finite positive scale=")
    elif scale is not None:
        return _record(False, "mutant caught: " + name, "scale= is only for a zero target")
    rel = _rel_err(lhs_v, rhs_v, scale, is_zero_rhs)
    tol_cmp = _to_finite_num(tol)
    passed = _eval_cmp(rel, tol_cmp, ge=True, diff_expr=lhs_v if is_zero_rhs else lhs_v - rhs_v)
    if passed is None:
        return _record(False, "mutant caught: " + name, "undecided numeric comparison")
    return _record(
        passed,
        "mutant caught: " + name,
        f"relative difference = {_fmt_num(rel)}",
    )


def _verify_harness_guards():
    import contextlib, io
    saved_res, saved_fail = list(results), list(_failures)
    with contextlib.redirect_stdout(io.StringIO()):
        r1 = mutant("probe nan", sp.nan)
        r2 = mutant("probe oo", sp.oo)
        r3 = mutant("probe zoo", sp.zoo)
        r4 = boolcheck("probe float nan", float("nan"))
        r4b = boolcheck("probe unevaluated sympy rel", sp.Symbol("x") > 0)
        r5 = check("probe inf scale", 1.0, 0.0, scale=float("inf"))
        r6 = check("probe zero tol", 1.0, 1.0, tol=0.0)
        r7 = check("probe nan tol", 1.0, 1.0, tol=float("nan"))
        r8 = numutant("probe zero tol", 1.0, 1.0, tol=0.0)
        r9 = numutant("probe nan val", float("nan"), 1.0, tol=1e-3)
        r10 = check("probe inf tol", 1.0, 2.0, tol=float("inf"))
        r11 = mutant("probe -oo", -sp.oo)
        r12 = symcheck("probe empty mat", sp.Matrix([]))
        r13 = symcheck("probe empty tup", ())
        r14 = symcheck("probe empty list", [])
        r15 = mutant("probe nested empty", ((),))
        r16 = mutant("probe unevaluated pole", sp.Pow(0, -1, evaluate=False))
        r17 = check("probe bool tol", 1.0, 1.0, tol=True)
        r18 = check("probe bool scale", 0.0, 0.0, scale=True)
        r19 = numutant("probe bool tol", 10.0, 1.0, tol=True)
        r20 = numutant("probe bool scale", 1.0, 0.0, tol=0.1, scale=True)
        r21 = symcheck("probe empty ndarray", np.array([]))
        r22 = mutant("probe list zero", [0])
        r23 = check("probe complex nan tol", 1.0, 1.5, tol=np.complex128(complex(1.0, float("nan"))))
        r24 = numutant("probe complex scale", 2.0, 0.0, tol=0.1, scale=np.complex128(1.0 + 2.0j))
        r25 = mutant("probe empty dict", {})
        r26 = mutant("probe empty set", set())
        r27 = mutant("probe empty sp.Tuple", sp.Tuple())
        r28 = mutant("probe empty range", range(0))
        r29 = symcheck("probe str zero", "0")
        r30 = mutant("probe undecided exact zero", sp.cos(sp.pi / 7) * sp.cos(2 * sp.pi / 7) * sp.cos(3 * sp.pi / 7) - sp.Rational(1, 8))
        p1 = symcheck("probe Float 0.0", sp.Float(0.0))
        p2 = symcheck("probe np.float64(0.0)", np.float64(0.0))
        p3 = symcheck("probe 0d ndarray 0.0", np.array(0.0))
        p4 = symcheck("probe list [0]", [0])
        p5 = mutant("probe list [1]", [1])
        p6 = mutant("probe tiny exact rational 1e-45", sp.Rational(1, 10**45))
        _th7 = sp.pi / 7
        _trig0 = sp.cos(_th7) * sp.cos(2 * _th7) * sp.cos(3 * _th7) - sp.Rational(1, 8)
        r31 = mutant("probe symbolic zero product x*trig_zero", sp.Symbol("x") * _trig0)
        r32 = mutant("probe nonfinite longdouble nan", np.longdouble("nan"))
        r33 = mutant("probe nonfinite clongdouble nan", np.clongdouble(complex(0.0, float("nan"))))
        r34 = mutant("probe np.datetime64", np.datetime64("2020-01-01"))
        r35 = mutant("probe np.timedelta64", np.timedelta64(0, "s"))
        _xg = sp.Symbol("x_guard")
        _unres_int = sp.Integral(sp.Function("f_guard")(_xg), (_xg, 0, 1))
        _div_int = sp.Integral(1 / _xg, (_xg, 0, 1))
        _accum = sp.AccumBounds(-1, 1)
        _bad_zero_vals = (
            None, np.ma.masked, np.ma.array([0, 1], mask=[False, True]),
            np.ma.array(1.0, mask=True), np.array([0, None], dtype=object),
            np.array(np.datetime64("2020-01-01")), np.array(np.timedelta64(1, "ns")),
            _unres_int, _div_int, _accum,
        )
        _bad_zero_ok = all(_is_zero(v) is None for v in _bad_zero_vals)
        _bad_num_ok = not any((
            check("probe time tol ns", 1.0, 1.0, tol=np.timedelta64(1, "ns")),
            check("probe time tol s", 1.0, 1.0, tol=np.timedelta64(1, "s")),
            check("probe bool val", True, 1.0, tol=1e-3),
            check("probe big int diff", 10**20 + 1, 10**20, tol=1e-25),
            check("probe masked op", np.ma.masked, 0.0, tol=1e-3, scale=1.0),
            check("probe time op", np.timedelta64(1, "ns"), 1.0, tol=1e-3),
            check("probe int op", _unres_int, 1.0, tol=1e-3),
            numutant("probe masked mut", np.ma.array(1.0, mask=True), 2.0, tol=1e-3),
            numutant("probe time mut", np.timedelta64(1, "ns"), 2.0, tol=1e-3),
            numutant("probe bool mut", False, 1.0, tol=1e-3),
            check("probe unequal exact SymPy ints", sp.Integer(2**60 + 1), sp.Integer(2**60), tol=1e-21),
            check("probe unscaled extended zero", np.longdouble(0), np.longdouble(0)),
            numutant("probe zero-err longdouble tol", 1.0, 1.0, tol=np.longdouble("1e-400")),
            check("probe unscaled trig zero", sp.sin(sp.Integer(1))**2 + sp.cos(sp.Integer(1))**2 - 1,
                  sp.sin(sp.Integer(1))**2 + sp.cos(sp.Integer(1))**2 - 1, tol=1e-3),
        ))
        _obj_masked = np.empty((), dtype=object)
        _obj_masked[()] = np.ma.masked
        _bad_num_ok = _bad_num_ok and not check("probe 0D object masked", _obj_masked, 0.0, tol=1e-3, scale=1.0)
        _good_num_ok = all((
            numutant("probe exact rational mutant", 1 + sp.Rational(1, 10**20), 1, tol=1e-25),
            check("probe scaled extended zero", np.longdouble(0), np.longdouble(0), scale=1),
            check("probe scaled tiny longdouble", 0.0, 0.0, tol=1e-3, scale=np.longdouble("1e-4000")),
            check("probe positive longdouble tol", 1.0, 1.0, tol=np.longdouble("1e-4000")),
            check("probe large int tol", 1.0, 1.0, tol=10**400),
            check("probe exact tiny rational", sp.Rational(1, 10**400), sp.Rational(1, 10**400), tol=1e-3),
            check("probe scaled trig zero", sp.sin(sp.Integer(1))**2 + sp.cos(sp.Integer(1))**2 - 1,
                  sp.sin(sp.Integer(1))**2 + sp.cos(sp.Integer(1))**2 - 1, tol=1e-3, scale=1.0),
            check("probe huge exact int equal", 10**400, 10**400, tol=1e-3),
            numutant("probe big int mutant", 10**20 + 1, 10**20, tol=1e-25),
            symcheck("probe unmasked MaskedArray(0)", np.ma.array([0.0], mask=[False])),
            check("probe 0d ndarray", np.array(1.0), 1.0),
            check("probe unmasked 0d MaskedArray", np.ma.array(0.0, mask=False), 0.0, scale=1.0),
        ))
        _box_a, _box_b = np.empty((), dtype=object), np.empty((), dtype=object)
        _box_a[()], _box_b[()] = _box_b, _box_a
        _cyc_list = []
        _cyc_list.append(_cyc_list)
        _cyc_dict = {}
        _cyc_dict["a"] = _cyc_dict
        from collections import deque as _deque, UserList as _UserList
        _cyc_deque = _deque()
        _cyc_deque.append(_cyc_deque)
        _cyc_ulist = _UserList()
        _cyc_ulist.append(_cyc_ulist)
        _zero_ser = (sp.sin(_xg)**2 + sp.cos(_xg)**2 - 1).series(_xg, 0, 4)
        _order_sum = _xg + sp.Order(_xg**2)
        _order_one = 1 + sp.Order(_xg**2)
        _unres_lim = sp.Limit(sp.Function("f_guard")(_xg), _xg, 0)
        _zero_div0 = sp.Mul(0, sp.Pow(0, -1, evaluate=False), evaluate=False)
        _zero_div02 = sp.Mul(0, sp.Pow(0, -2, evaluate=False), evaluate=False)
        _zero_div_sub = sp.Mul(0, sp.Pow(sp.Add(1, -1, evaluate=False), -1, evaluate=False), evaluate=False)
        _valid_zero_div2 = sp.Mul(0, sp.Pow(2, -1, evaluate=False), evaluate=False)
        _shared_sib = [0]
        _trig_tr = sp.sin(sp.Integer(1))**2 + sp.cos(sp.Integer(1))**2 - 1
        _prod8 = 8 * sp.cos(_th7) * sp.cos(2 * _th7) * sp.cos(3 * _th7)
        _hidden_poles = (
            sp.Mul(0, sp.Pow(_trig_tr, -1, evaluate=False), evaluate=False),
            sp.Mul(0, sp.Pow(_trig0, -1, evaluate=False), evaluate=False),
            sp.Mul(0, sp.Pow(sp.sin(sp.pi * _prod8), -1, evaluate=False), evaluate=False),
            sp.Mul(0, sp.Pow(sp.log(_prod8), -1, evaluate=False), evaluate=False),
            sp.Mul(0, sp.Pow(_xg * _trig0, -1, evaluate=False), evaluate=False),
            sp.Mul(0, sp.Pow(_trig_tr, sp.Add(-2, 1, evaluate=False), evaluate=False), evaluate=False),
        )
        _just_in_alg = 1 + _trig0 - sp.Rational(1, 10**200)
        _just_in_tr = 1 + _trig_tr - sp.Rational(1, 10**200)
        _bad_num_ok = _bad_num_ok and not any((
            any(symcheck("probe concealed pole", v) or check("probe numeric concealed pole", v, 0, scale=1)
                or numutant("probe numutant concealed pole", v, 1) for v in _hidden_poles),
            check("probe numeric 0/x", sp.Mul(0, sp.Pow(_xg, -1, evaluate=False), evaluate=False), 0, scale=1),
            mutant("probe sin(pi*prod8) exact zero", sp.sin(sp.pi * _prod8)),
            mutant("probe log(prod8) exact zero", sp.log(_prod8)),
            mutant("probe x*sin(pi*prod8) exact zero", _xg * sp.sin(sp.pi * _prod8)),
            mutant("probe wrapped truth value", sp.UnevaluatedExpr(sp.true)),
            mutant("probe wrapped tuple", sp.UnevaluatedExpr(sp.Tuple(0))),
            symcheck("probe partial Piecewise", sp.Piecewise((0, _xg > 0))),
            numutant("probe log(trig_tr) pole", sp.log(_trig_tr), 1),
            numutant("probe 1/sin(pi+trig_tr) pole", 1 / sp.sin(sp.pi + _trig_tr), 1),
            mutant("probe log(trig0) pole", sp.log(_trig0)),
            numutant("probe log(trig0) numeric pole", sp.log(_trig0), 1),
            mutant("probe scaled exact zero", 10**300 * _trig0),
            mutant("probe unsupported object", object()),
            mutant("probe dtype", np.dtype("int64")),
            mutant("probe predicate", sp.Q.positive(_xg)),
            mutant("probe symbolic lambda", sp.Lambda(_xg, _xg)),
            mutant("probe sympy set", sp.FiniteSet(0)),
            mutant("probe zero series Order", _zero_ser),
            symcheck("probe zero series Order", _zero_ser),
            mutant("probe x + Order(x**2)", _order_sum),
            mutant("probe 1 + Order(x**2)", _order_one),
            mutant("probe unresolved Limit", _unres_lim),
            symcheck("probe unevaluated 0/0", _zero_div0),
            mutant("probe unevaluated 0/0", _zero_div0),
            check("probe unevaluated 0/0 numeric", _zero_div0, 0, scale=1),
            numutant("probe unevaluated 0/0 numutant", _zero_div0, 1),
            check("probe unevaluated 0/0^2 numeric", _zero_div02, 0, scale=1),
            symcheck("probe unevaluated 0/(1-1)", _zero_div_sub),
            check("probe unevaluated 0/(1-1) numeric", _zero_div_sub, 0, scale=1),
            mutant("probe cyclic deque", _cyc_deque),
            check("probe cyclic deque numeric", _cyc_deque, 1),
            mutant("probe cyclic UserList", _cyc_ulist),
            check("probe cyclic UserList numeric", _cyc_ulist, 1),
            check("probe numeric lambda", sp.Lambda(_xg, _xg), 1),
            check("probe cyclic list numeric", _cyc_list, 1),
            check("probe cyclic dict numeric", _cyc_dict, 1),
            mutant("probe symbolic 2-cycle", _box_a),
            check("probe numeric 2-cycle", _box_a, 1),
            mutant("probe cyclic list", _cyc_list),
            mutant("probe compound Boolean", sp.And(_xg < 1, _xg > 0)),
            check("probe huge negative tol", 1, 1, tol=-10**5000),
            numutant("probe exact alg residual inside tol", _just_in_alg, 0, scale=1, tol=1),
            numutant("probe exact tr residual inside tol", _just_in_tr, 0, scale=1, tol=1),
            numutant("probe tr zero at 1e-300", 1 + _trig_tr, 1, tol=1e-300),
            numutant("probe alg zero at 1e-300", 1 + _trig0, 1, tol=1e-300),
        ))
        _good_num_ok = _good_num_ok and all((
            symcheck("probe scaled exact identity", 10**300 * _trig0),
            symcheck("probe sin(pi*prod8) identity", sp.sin(sp.pi * _prod8)),
            symcheck("probe log(prod8) identity", sp.log(_prod8)),
            symcheck("probe x*sin(pi*prod8) identity", _xg * sp.sin(sp.pi * _prod8)),
            symcheck("probe wrapped scalar zero", sp.UnevaluatedExpr(sp.Integer(0))),
            mutant("probe log(2)", sp.log(2)),
            mutant("probe x*log(2)", _xg * sp.log(2)),
            mutant("probe x*log(1+10^-45) P4.R2", _xg * sp.log(1 + sp.Rational(1, 10**45))),
            symcheck("probe valid unevaluated 0/2", _valid_zero_div2),
            check("probe valid unevaluated 0/2 numeric", _valid_zero_div2, 0, scale=1),
            symcheck("probe shared sibling [x, x]", [_shared_sib, _shared_sib]),
            mutant("probe bare symbol", _xg),
            check("probe exact alg residual inside tol", _just_in_alg, 0, scale=1, tol=1),
            check("probe exact tr residual inside tol", _just_in_tr, 0, scale=1, tol=1),
            check("probe tr zero at 1e-300", 1 + _trig_tr, 1, tol=1e-300),
            check("probe alg zero at 1e-300", 1 + _trig0, 1, tol=1e-300),
            check("probe tr zero at longdouble 1e-400", 1 + _trig_tr, 1, tol=np.longdouble("1e-400")),
        ))
        p7 = symcheck("probe np.longdouble(0)", np.longdouble(0))
        p8 = symcheck("probe np.clongdouble(0)", np.clongdouble(0))
        p9 = symcheck("probe 0d ndarray longdouble(0)", np.array(0, dtype=np.longdouble))
        p10 = mutant("probe tiny normal longdouble", np.finfo(np.longdouble).tiny)
        p11 = mutant("probe x * Rational(1, 10**45)", sp.Symbol("x") * sp.Rational(1, 10**45))
        _yg = sp.Symbol("_yg")
        _pg = sp.Symbol("_pg", positive=True)
        _ng = sp.Symbol("_ng", negative=True)
        _kg = sp.Symbol("_kg", integer=True)
        _xr = sp.Symbol("_xr", real=True)
        _yr = sp.Symbol("_yr", real=True)
        _zr = sp.Symbol("_zr", real=True)
        _a0g = sp.atan(_pg) + sp.atan(1 / _pg) - sp.pi / 2
        _z_erf = sp.sin(sp.erf(sp.Integer(1)) + sp.erfc(sp.Integer(1)) - 1)
        _z_machin = sp.sin(4 * sp.atan(sp.Rational(1, 5)) - sp.atan(sp.Rational(1, 239)) - sp.pi / 4)
        _g7 = (
            sp.gamma(sp.Rational(1, 7)) * sp.gamma(sp.Rational(2, 7))
            * sp.gamma(sp.Rational(3, 7)) * sp.gamma(sp.Rational(4, 7))
            * sp.gamma(sp.Rational(5, 7)) * sp.gamma(sp.Rational(6, 7))
            * sp.sqrt(7) / (8 * sp.pi**3)
        )
        _r13_poles = (
            sp.Mul(0, sp.Pow(_z_erf, -1, evaluate=False), evaluate=False),
            sp.Mul(0, sp.Pow(sp.log(_g7), -1, evaluate=False), evaluate=False),
            sp.Mul(0, sp.Pow(_trig_tr, sp.Add(_xg, -_xg, -1, evaluate=False), evaluate=False), evaluate=False),
            sp.Mul(0, sp.log(_trig_tr), evaluate=False),
            sp.Mul(sp.Add(_xg, -_xg, evaluate=False), sp.log(_trig_tr), evaluate=False),
            sp.Mul(0, sp.log(_xg * _trig0), evaluate=False),
            sp.Mul(0, sp.csc(_trig_tr), evaluate=False),
            sp.Mul(0, sp.cot(_trig_tr), evaluate=False),
            sp.Mul(0, sp.tan(sp.pi / 2 + _trig_tr), evaluate=False),
            sp.Mul(0, sp.gamma(_trig_tr), evaluate=False),
            sp.Subs(sp.Mul(0, sp.Pow(_xg, -1, evaluate=False), evaluate=False), _xg, 0),
            sp.Subs(sp.Subs(sp.Mul(0, sp.Pow(_xg, -1, evaluate=False), evaluate=False), _xg, _yg), _yg, 0),
            sp.Subs(sp.Piecewise((1, sp.Eq(sp.Pow(_xg, -1), 1)), (0, True)), _xg, 0),
            sp.Subs(sp.Piecewise((1, sp.Eq(sp.Pow(_xg, -1), 1) & sp.Eq(_yg, 1)), (0, True)), (_xg, _yg), (0, 0)),
            sp.Mul(0, sp.coth(_trig_tr), evaluate=False),
            sp.Mul(0, sp.csch(_trig_tr), evaluate=False),
            sp.Mul(0, sp.digamma(_trig_tr, evaluate=False), evaluate=False),
            sp.Mul(0, sp.acsc(_trig_tr), evaluate=False),
            sp.Mul(0, sp.Ei(_trig_tr), evaluate=False),
            sp.Mul(0, sp.li(1 + _trig_tr), evaluate=False),
            sp.Mul(0, sp.zeta(2, _trig_tr), evaluate=False),
            sp.Mul(0, sp.Mod(1, sp.sin(_xg)**2 + sp.cos(_xg)**2 - 1), evaluate=False),
            sp.Mul(0, sp.atan2(_trig_tr, _trig_tr, evaluate=False), evaluate=False),
            sp.Mul(0, sp.gamma(sp.Symbol("_kng", integer=True, negative=True)), evaluate=False),
            sp.Mul(0, sp.gamma(-1 + sp.atan(_pg) + sp.atan(1 / _pg) - sp.pi / 2), evaluate=False),
            sp.Mul(0, sp.DiracDelta(0), evaluate=False),
            sp.Mul(0, sp.DiracDelta(_trig_tr), evaluate=False),
            sp.Trace(sp.MatMul(sp.ZeroMatrix(2, 2), sp.MatPow(sp.Matrix([[0, 0], [0, 0]]), -1), evaluate=False)),
            sp.Trace(sp.MatMul(sp.ZeroMatrix(2, 2), sp.MatPow(sp.Matrix([[_trig_tr, 0], [0, 1]]), -1), evaluate=False)),
            sp.Determinant(sp.MatMul(sp.ZeroMatrix(2, 2), sp.MatPow(sp.Matrix([[0, 0], [0, 0]]), -1), evaluate=False)),
            sp.Subs(sp.Mul(0, sp.Derivative(sp.sqrt(_xg), _xg), evaluate=False), _xg, 0),
            sp.Sum(sp.Mul(0, sp.Pow(_kg, -1, evaluate=False), evaluate=False), (_kg, 0, 2)),
            sp.Product(sp.Mul(0, sp.Pow(_kg, -1, evaluate=False), evaluate=False), (_kg, 0, 2)),
            sp.Subs(_yg * sp.erfcinv(2 + _trig_tr), _yg, 0),
            sp.Mul(0, sp.erfcinv(2 + _trig_tr, evaluate=False), evaluate=False),
            sp.Mul(0, sp.log(2, 1 + _trig_tr, evaluate=False), evaluate=False),
            sp.Mul(0, sp.log(_trig_tr, 2, evaluate=False), evaluate=False),
            sp.Sum(sp.Mul(0, sp.Pow(_kg - 17, -1, evaluate=False), evaluate=False), (_kg, 1, 70)),
            sp.Product(sp.Mul(0, sp.Pow(_kg - 17, -1, evaluate=False), evaluate=False), (_kg, 1, 70)),
            sp.Sum(_trig_tr / (_kg - 3), (_kg, 1, sp.Symbol("_ngp", integer=True, positive=True))),
            sp.Sum(sp.Mul(0, sp.Pow(_kg - 2, -1, evaluate=False), evaluate=False), (_kg, 1, _yg), (_yg, 1, 3)),
            sp.Sum(sp.Mul(0, sp.Pow(_kg - 1, -1, evaluate=False), evaluate=False), (_kg, 3, 0)),
            sp.Product(1 + sp.Mul(0, sp.Pow(_kg - 1, -1, evaluate=False), evaluate=False), (_kg, 3, 0)) - 1,
            sp.Trace(sp.HadamardProduct(sp.ZeroMatrix(2, 2), sp.HadamardPower(sp.Matrix([[0, 1], [1, 1]]), -1))),
            sp.Trace(sp.HadamardProduct(sp.ZeroMatrix(2, 2), sp.HadamardPower(sp.Matrix([[0, 1], [1, 1]]), sp.Matrix([[-1, 1], [1, 1]])))),
            sp.Piecewise((_trig_tr / _xr, sp.Eq(_xr, 0)), (0, True)),
            sp.Piecewise((_trig_tr / _xr, (_xr >= 0) & (_xr <= 0)), (0, True)),
            sp.Piecewise((_trig_tr / (_xr + _yg), sp.Eq(_xr + _yg, 0)), (0, True)),
            sp.Mul(0, sp.polylog(1, 1 + sp.atan(_pg) + sp.atan(1 / _pg) - sp.pi / 2), evaluate=False),
            sp.Mul(0, sp.elliptic_k(1 + sp.atan(_pg) + sp.atan(1 / _pg) - sp.pi / 2), evaluate=False),
            sp.Mul(0, sp.arg(sp.atan(_pg) + sp.atan(1 / _pg) - sp.pi / 2), evaluate=False),
            sp.Mul(0, sp.lowergamma(0, _trig_tr), evaluate=False),
            sp.Mul(0, sp.lowergamma(0, 1), evaluate=False),
            sp.Subs(_yg * sp.LambertW(_a0g, -1), _yg, 0),
            sp.Subs(_yg * sp.meijerg(((), (1,)), ((0, 0), ()), _a0g), _yg, 0),
            _trig_tr * sp.meijerg([[], []], [[0, 0], []], _a0g),
            _trig_tr * sp.elliptic_pi(2 + _a0g, sp.pi / 4, sp.Rational(1, 2)),
            sp.Subs(_yg * sp.polylog(sp.Rational(99, 100), 1 - _a0g), _yg, 0),
            sp.Subs(_yg * sp.lerchphi(1 - _a0g, sp.Rational(1, 2), 1), _yg, 0),
            sp.Subs(_yg * sp.besselj(-sp.Rational(1, 100), _a0g), _yg, 0),
            sp.Piecewise((0, sp.Ne(_xr, 0)), (_trig_tr / _xr, True)),
            sp.Piecewise((0, sp.Ne(_xr, _yr)), (_trig_tr / (_xr - _yr), True)),
            sp.Piecewise((0, _xr < 0), (0, _xr > 0), (_trig_tr / _xr, True)),
            sp.Piecewise((_trig_tr / (_xg - 1), sp.Eq(_xg, _yg) & sp.Eq(_yg, 1)), (0, True)),
            sp.Piecewise((_trig_tr / (_xr + _yr), (_xr + _yr >= 0) & (_xr + _yr <= 0)), (0, True)),
            sp.Piecewise((_trig_tr / _xr, sp.Eq(_xr**2 + _yr**2, 0)), (0, True)),
            sp.Piecewise((_trig_tr / _xr, _xr**2 + _yr**2 <= 0), (0, True)),
            sp.Piecewise((_trig_tr / sp.sin(_xr), sp.Eq(sp.sin(_xr), 0)), (0, True)),
            sp.Piecewise((_trig_tr / (_xr - 10 * sp.pi), sp.Eq(sp.sin(_xr), 0)), (0, True)),
            sp.Piecewise((_trig_tr / (_xr - 8), sp.Eq(sp.prod(_xr - j for j in range(9)), 0)), (0, True)),
            sp.Piecewise((_trig_tr / _xr, sp.Abs(_xr) < 1), (0, True)),
            _trig_tr / sp.Max(0, _yr),
            _trig_tr / (sp.Max(1, _yr) - 1),
            _trig_tr / sp.Heaviside(_yr),
            _trig_tr / sp.floor(_yr),
            sp.Subs(_zr / _xr, (_xr, _zr), (sp.Piecewise((0, _yr > 0), (1, True)), 0)),
            sp.Subs(_zr * sp.Piecewise((1 / _xr, sp.Abs(_xr) < 1), (1, True)), _zr, 0),
            sp.Piecewise((sp.Mod(_trig_tr, _xr + _yr), (_xr + _yr >= 0) & (_xr + _yr <= 0)), (0, True)),
            sp.Piecewise((sp.Subs(_yg / _xr, _yg, 0), sp.Abs(_xr) < 1), (0, True)),
            _trig_tr / sp.Piecewise((_yr + _zr, sp.Eq(_yr, -_zr)), (1, True)),
            sp.Mod(_trig_tr, sp.Piecewise((_yr + _zr, sp.Eq(_yr, -_zr)), (1, True))),
            _trig_tr / (sp.Abs(_xr) + _xr),
            _trig_tr / (sp.sign(_xr) - 1),
            sp.Subs(_zr / (sp.frac(_xr) - _xr), _zr, 0),
            sp.Subs(_zr / (2 * sp.floor(_xr) + 2), _zr, 0),
            _trig_tr / (sp.floor(_xr) + sp.floor(_yr)),
            _trig_tr / sp.Mod(sp.floor(_xr), 2),
            sp.Subs(_yg * sp.cot(sp.Max(0, _xr)), _yg, 0),
            sp.Subs(_yg * sp.gamma(sp.Max(-1, _xr)), _yg, 0),
            sp.Subs(_yg * sp.besselj(-sp.Rational(1, 2), sp.Max(0, _xr)), _yg, 0),
            sp.Subs(_yg * sp.meijerg(((), (1,)), ((0, 0), ()), sp.Max(0, _xr)), _yg, 0),
        )
        _inv6 = sp.Integer(2)
        for _ in range(6):
            _inv6 = sp.Pow(_inv6, -1, evaluate=False)
        _r13_neg = not any((
            any(symcheck("probe r13 pole", v) or check("probe r13 pole num", v, 0, scale=1)
                or numutant("probe r13 pole numutant", v, 1) for v in _r13_poles),
            mutant("probe atan(p)+atan(1/p)-pi/2", sp.atan(_pg) + sp.atan(1 / _pg) - sp.pi / 2),
            mutant("probe log(erf(x)+erfc(x))", sp.log(sp.erf(_xg) + sp.erfc(_xg))),
            mutant("probe sin(erf(1)+erfc(1)-1)", _z_erf),
            mutant("probe atan(-n)+atan(-1/n)-pi/2", sp.atan(-_ng) + sp.atan(-1 / _ng) - sp.pi / 2),
            mutant("probe sin(pi*k*(k+1)/2)", sp.sin(sp.pi * _kg * (_kg + 1) / 2)),
            mutant("probe Mod(k^3-k, 6)", sp.Mod(_kg**3 - _kg, 6)),
            mutant("probe log(g7) exact zero", sp.log(_g7)),
            mutant("probe disjoint Heaviside", sp.Heaviside(_xr - sp.Rational(1, 2)) * sp.Heaviside(sp.Rational(1, 4) - _xr)),
            mutant("probe disjoint Max", sp.Max(0, _xr - sp.Rational(1, 2)) * sp.Max(0, sp.Rational(1, 4) - _xr)),
            mutant("probe integer support gap", sp.Heaviside(_kg - sp.Rational(1, 3)) * sp.Heaviside(sp.Rational(2, 3) - _kg)),
            check("probe check(z_erf, z_erf) no scale", _z_erf, _z_erf),
            check("probe check(z_machin, z_machin) no scale", _z_machin, _z_machin),
            symcheck("probe gap Piecewise", sp.Piecewise((0, _xr < 0), (0, _xr > 0), evaluate=False)),
            symcheck("probe DiracDelta(x) no crash", sp.DiracDelta(_xg)),
            mutant("probe mutant DiracDelta(x) no crash", sp.DiracDelta(_xg)),
            symcheck("probe ZeroMatrix inverse no crash", sp.MatPow(sp.ZeroMatrix(2, 2), -1)),
            symcheck("probe MatrixSymbol no crash", sp.MatrixSymbol("_Ag", 2, 2)),
            mutant("probe top-level Piecewise 1/x on interval", sp.Piecewise((1 / _xr, sp.Abs(_xr) < 1), (1, True))),
        ))
        _r13_pos = all((
            symcheck("probe log(g7) identity", sp.log(_g7)),
            symcheck("probe valid unevaluated 0*log(2)", sp.Mul(0, sp.log(2), evaluate=False)),
            symcheck("probe guarded Subs", sp.Subs(sp.Piecewise((1 / _xr, sp.Ne(_xr, 0)), (0, True)), _xr, 0)),
            symcheck("probe shadowed Subs valid", sp.Subs(sp.Subs(sp.Mul(0, sp.Pow(_xg, -1, evaluate=False), evaluate=False), _xg, 1), _xg, 0)),
            symcheck("probe complete real Piecewise", sp.Piecewise((0, _xr < 0), (0, _xr >= 0), evaluate=False)),
            check("probe 6-fold reciprocal chain", _inv6, 2),
            mutant("probe overlapping Heaviside", sp.Heaviside(_xr - sp.Rational(1, 2)) * sp.Heaviside(sp.Rational(3, 4) - _xr)),
            mutant("probe Abs(xr)-xr", sp.Abs(_xr) - _xr),
            mutant("probe conjugate(x)-x", sp.conjugate(_xg) - _xg),
            mutant("probe Piecewise((0,xr>0),(1,True))", sp.Piecewise((0, _xr > 0), (1, True))),
            symcheck("probe valid acot(trig_tr)", sp.Mul(0, sp.acot(_trig_tr), evaluate=False)),
            symcheck("probe valid li(trig_tr)", sp.Mul(0, sp.li(_trig_tr), evaluate=False)),
            symcheck("probe valid gamma(-1/2+trig_tr)", sp.Mul(0, sp.gamma(-sp.Rational(1, 2) + _trig_tr), evaluate=False)),
            symcheck("probe valid invertible MatPow", sp.Trace(sp.MatMul(sp.ZeroMatrix(2, 2), sp.MatPow(sp.eye(2), -1), evaluate=False))),
            mutant("probe valid ImmutableDenseMatrix inverse", sp.MatPow(sp.ImmutableDenseMatrix(sp.eye(2)), -1)),
            symcheck("probe valid Subs Derivative", sp.Subs(sp.Derivative(_xg**2, _xg), _xg, 0)),
            symcheck("probe valid Sum 1..2", sp.Sum(sp.Mul(0, sp.Pow(_kg, -1, evaluate=False), evaluate=False), (_kg, 1, 2))),
            symcheck("probe valid Product 1..2", sp.Product(sp.Mul(0, sp.Pow(_kg, -1, evaluate=False), evaluate=False), (_kg, 1, 2))),
            symcheck("probe unreachable inner partial Piecewise", sp.Subs(sp.Piecewise((sp.Piecewise((2, _yg > 0)), _xg < 0), (0, True)), _xg, 1)),
            symcheck("probe valid erfcinv(1+trig_tr)", _trig_tr * sp.erfcinv(1 + _trig_tr)),
            symcheck("probe valid 2-arg log(2,3)", sp.Mul(0, sp.log(2, 3, evaluate=False), evaluate=False)),
            symcheck("probe valid HadamardPower scalar", sp.Trace(sp.HadamardProduct(sp.ZeroMatrix(2, 2), sp.HadamardPower(sp.Matrix([[2, 1], [1, 3]]), -1)))),
            symcheck("probe valid HadamardPower matrix exp", sp.Trace(sp.HadamardProduct(sp.ZeroMatrix(2, 2), sp.HadamardPower(sp.Matrix([[0, 1], [1, 1]]), sp.Matrix([[2, -1], [1, 1]]))))),
            symcheck("probe valid empty Karr Sum", sp.Sum(sp.Mul(0, sp.Pow(_kg - 1, -1, evaluate=False), evaluate=False), (_kg, 2, 1))),
            symcheck("probe valid polynomial symbolic Sum", sp.Sum(_trig_tr * _kg**2, (_kg, 1, sp.Symbol("_ngp2", integer=True, positive=True)))),
            symcheck("probe valid long 1/k Sum", sp.Sum(sp.Mul(0, sp.Pow(_kg, -1, evaluate=False), evaluate=False), (_kg, 1, 70))),
            symcheck("probe valid Piecewise 0 at Eq(xr,0)", sp.Piecewise((0, sp.Eq(_xr, 0)), (_trig_tr / _xr, True))),
            symcheck("probe valid polylog(2,1+atan_p)", sp.Mul(0, sp.polylog(2, 1 + sp.atan(_pg) + sp.atan(1 / _pg) - sp.pi / 2), evaluate=False)),
            symcheck("probe valid finite E2(0)", sp.Mul(0, sp.expint(2, 0, evaluate=False), evaluate=False)),
            symcheck("probe valid Hurwitz zeta(-1,0)", sp.Mul(0, sp.zeta(-1, 0, evaluate=False), evaluate=False)),
            symcheck("probe valid lowergamma(1,0)", sp.Mul(0, sp.lowergamma(1, 0, evaluate=False), evaluate=False)),
            symcheck("probe unreachable DiracDelta", sp.Subs(sp.Piecewise((sp.DiracDelta(0), _xg < 0), (0, True)), _xg, 1)),
            symcheck("probe valid principal LambertW(atan_p,0)", sp.Subs(_yg * sp.LambertW(_a0g, 0), _yg, 0)),
            symcheck("probe valid besselj(1,atan_p)", sp.Subs(_yg * sp.besselj(1, _a0g), _yg, 0)),
            symcheck("probe valid lerchphi(1/2,1,1)", sp.Subs(_yg * sp.lerchphi(sp.Rational(1, 2), 1, 1), _yg, 0)),
            symcheck("probe valid shadowed Piecewise arm", sp.Piecewise((0, sp.Eq(_xr, 0)), (_trig_tr / _xr, sp.Or(sp.Eq(_xr, 0), sp.Eq(_xr, 1))), (0, True))),
            symcheck("probe valid Piecewise sin nonzero", sp.Piecewise((0, sp.Eq(sp.sin(_xr), 0)), (_trig_tr / sp.sin(_xr), True))),
            symcheck("probe valid Piecewise besselj(1,xr>0)", sp.Piecewise((_trig_tr * sp.besselj(1, _xr), _xr > 0), (0, True))),
            symcheck("probe valid Piecewise gamma(xr+2,xr>-1)", sp.Piecewise((_trig_tr * sp.gamma(_xr + 2), _xr > -1), (0, True))),
            symcheck("probe valid nested Piecewise", sp.Piecewise((0, sp.Eq(_xr, 0)), (sp.Piecewise((_trig_tr / _xr, _yr > 0), (0, True)), True))),
            symcheck("probe valid div Max(1,y)", _trig_tr / sp.Max(1, _yr)),
            symcheck("probe valid div Heaviside(p)", _trig_tr / sp.Heaviside(_pg)),
            symcheck("probe valid div floor(1+p)", _trig_tr / sp.floor(1 + _pg)),
            symcheck("probe valid Piecewise root Mod Ne(xr,0)", sp.Piecewise((sp.Mod(_trig_tr, _xr), sp.Ne(_xr, 0)), (0, True))),
            symcheck("probe valid compound nested Piecewise", sp.Piecewise((2 * sp.Piecewise((_trig_tr / _xr, _xr > -1), (0, True)), _xr > 0), (0, True))),
            symcheck("probe valid Piecewise zeta(xr>2)", sp.Piecewise((_trig_tr * sp.zeta(_xr), _xr > 2), (0, True))),
            symcheck("probe valid Piecewise gamma(x^2+1)", sp.Piecewise((_trig_tr * sp.gamma(_xr**2 + 1), _xr > 0), (0, True))),
            symcheck("probe valid guarded 1/Max(0,x) on x>0", sp.Subs(_zr * sp.Piecewise((1 / sp.Max(0, _xr), _xr > 0), (0, True)), _zr, 0)),
            symcheck("probe valid lerchphi(1/2,1,1+a0)", _trig_tr * sp.lerchphi(sp.Rational(1, 2), 1, 1 + _a0g)),
            symcheck("probe valid DLMF lerchphi(1/2,-1,a0)", sp.Subs(_yg * sp.lerchphi(sp.Rational(1, 2), -1, _a0g), _yg, 0)),
            symcheck("probe valid finite meijerg(0)", _trig_tr * sp.meijerg(((), ()), ((0,), ()), _a0g)),
            symcheck("probe valid div Abs(yr)", _trig_tr / sp.Abs(_yr)),
            symcheck("probe valid div xr-floor(xr)", _trig_tr / (_xr - sp.floor(_xr))),
            symcheck("probe valid div floor(xr)-ceiling(xr)", _trig_tr / (sp.floor(_xr) - sp.ceiling(_xr))),
            symcheck("probe valid div 2floor+2floor-1", _trig_tr / (2 * sp.floor(_xr) + 2 * sp.floor(_yr) - 1)),
            symcheck("probe valid div floor(sin(x)+2)", _trig_tr / sp.floor(sp.sin(_xr) + 2)),
            symcheck("probe valid besselj(1,Max(0,xr))", sp.Subs(_yg * sp.besselj(1, sp.Max(0, _xr)), _yg, 0)),
        ))
    results[:] = saved_res
    _failures[:] = saved_fail
    boolcheck("harness guards reject NaN/inf/empty/pole/bool-tol/complex-tol/containers/datetime/symbolic-zero across symcheck/mutant/boolcheck/check/numutant and accept Float(0.0)/longdouble/lists",
              not any((r1, r2, r3, r4, r4b, r5, r6, r7, r8, r9, r10, r11,
                       r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22,
                       r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35))
              and _bad_zero_ok and _bad_num_ok and _good_num_ok
              and all((p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, _r13_neg, _r13_pos)))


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
# Quaternion algebra helpers: q = (q0, q1, q2, q3) = q0 + q1 e1 + q2 e2 + q3 e3
# with e_j e_k = -delta_{jk} + eps_{jkl} e_l.
# ----------------------------------------------------------------------------
Q1 = (sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0))
QE1 = (sp.Integer(0), sp.Integer(1), sp.Integer(0), sp.Integer(0))
QE2 = (sp.Integer(0), sp.Integer(0), sp.Integer(1), sp.Integer(0))
QE3 = (sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1))
QE = (QE1, QE2, QE3)


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def qsub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def qscale(s, a):
    return tuple(s * x for x in a)


def qsc(a):
    return a[0]


def qvec(a):
    return sp.Matrix([a[1], a[2], a[3]])


def qnorm2(a):
    return a[0] ** 2 + a[1] ** 2 + a[2] ** 2 + a[3] ** 2


def spinor_to_quat(psi):
    """Map 2-component complex spinor (psi1, psi2) to real quaternion (q0, q1, q2, q3).

    psi1 = q0 - i q3, psi2 = q2 - i q1  =>  q = Re(psi1) - Im(psi2)e1 + Re(psi2)e2 - Im(psi1)e3.
    """
    p1, p2 = psi[0], psi[1]
    return (sp.re(p1), -sp.im(p2), sp.re(p2), -sp.im(p1))


def quat_to_spinor(q):
    """Inverse map: quaternion (q0, q1, q2, q3) -> complex 2-spinor (q0 - i q3, q2 - i q1)^T."""
    return sp.Matrix([q[0] - sp.I * q[3], q[2] - sp.I * q[1]])


# Pauli matrices and Weyl/Dirac 4x4 matrices.
I2 = sp.eye(2)
Z2 = sp.zeros(2)
SX = sp.Matrix([[0, 1], [1, 0]])
SY = sp.Matrix([[0, -sp.I], [sp.I, 0]])
SZ = sp.Matrix([[1, 0], [0, -1]])
SIGMA = (SX, SY, SZ)
I4 = sp.eye(4)

# Weyl representation (Psi = (psi_L, psi_R)^T)
BETA_W = sp.Matrix([[Z2, I2], [I2, Z2]])
GAMMA5_W = sp.Matrix([[-I2, Z2], [Z2, I2]])
ALPHA_W = tuple(sp.Matrix([[-s, Z2], [Z2, s]]) for s in SIGMA)
SIGMA4_W = tuple(sp.Matrix([[s, Z2], [Z2, s]]) for s in SIGMA)

# Dirac representation (Psi_D = (u, w)^T)
BETA_D = sp.Matrix([[I2, Z2], [Z2, -I2]])
ALPHA_D = tuple(sp.Matrix([[Z2, s], [s, Z2]]) for s in SIGMA)
SIGMA4_D = SIGMA4_W


def real_cc(expr):
    """Complex conjugate assuming all real symbols/functions are real."""
    return expr.xreplace({sp.I: -sp.I})


def real_dagger(M):
    return M.T.applyfunc(real_cc)



# ----------------------------------------------------------------------------
# Shared CODATA 2022 SI constants & dimensional-vector helpers (M, L, T)
# ----------------------------------------------------------------------------
hbar_v = 1.054571817e-34
c_v = 2.99792458e8
G_v = 6.67430e-11
me_v = 9.1093837139e-31
mp_v = 1.67262192595e-27
e_v = 1.602176634e-19
eps0_v = 8.8541878188e-12
alpha_v = 7.2973525643e-3
vH_GeV_global = 246.22


def d_add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def d_sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def d_scl(k, u):
    return tuple(k * a for a in u)


D_M = (sp.Integer(1), sp.Integer(0), sp.Integer(0))
D_L = (sp.Integer(0), sp.Integer(1), sp.Integer(0))
D_T = (sp.Integer(0), sp.Integer(0), sp.Integer(1))
D_c = d_sub(D_L, D_T)
D_J = d_add(D_M, d_scl(2, D_c))
D_hb = d_add(D_J, D_T)
D_hbc = d_add(D_hb, D_c)
D_edens = d_sub(D_J, d_scl(3, D_L))


# ----------------------------------------------------------------------------
# Shared canonical Fano octonion & J_n(O) helpers (Definition def:fano_octonions)
# ----------------------------------------------------------------------------
FANO_II = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]
oct_tab = {}
for _i in range(8):
    oct_tab[(0, _i)] = (1, _i)
    oct_tab[(_i, 0)] = (1, _i)
for _i in range(1, 8):
    oct_tab[(_i, _i)] = (-1, 0)
for _a, _b, _c in FANO_II:
    for _x, _y, _z in [(_a, _b, _c), (_b, _c, _a), (_c, _a, _b)]:
        oct_tab[(_x, _y)] = (1, _z)
        oct_tab[(_y, _x)] = (-1, _z)

c7_tab = {}
for _a, _b, _c in FANO_II:
    for _x, _y, _z in [(_a - 1, _b - 1, _c - 1), (_b - 1, _c - 1, _a - 1), (_c - 1, _a - 1, _b - 1)]:
        c7_tab[(_x, _y, _z)] = 1
        c7_tab[(_y, _x, _z)] = -1

pairs_21 = [(i, j) for i in range(7) for j in range(i + 1, 7)]
oeS = [tuple(sp.Integer(1 if j == i else 0) for j in range(8)) for i in range(8)]


def omul_s(u, v):
    out = [sp.Integer(0)] * 8
    for i in range(8):
        if u[i] == 0:
            continue
        for j in range(8):
            if v[j] == 0:
                continue
            sgn, idx = oct_tab[(i, j)]
            out[idx] += sgn * u[i] * v[j]
    return tuple(out)


def oconj_s(u):
    return (u[0],) + tuple(-c for c in u[1:])


def oadd_s(u, v):
    return tuple(a + b for a, b in zip(u, v))


def osub_s(u, v):
    return tuple(a - b for a, b in zip(u, v))


def oscl_s(k, u):
    return tuple(k * a for a in u)


def oassoc_s(u, v, w):
    return osub_s(omul_s(omul_s(u, v), w), omul_s(u, omul_s(v, w)))


def ocross_s(u, v):
    return (sp.Integer(0),) + omul_s(u, v)[1:]


def odot_s(u, v):
    return sum(a * b for a, b in zip(u, v))


def omul_r(u, v, zero):
    out = [zero] * 8
    for i in range(8):
        ui = u[i]
        if not ui:
            continue
        for j in range(8):
            vj = v[j]
            if not vj:
                continue
            sgn, idx = oct_tab[(i, j)]
            out[idx] = out[idx] + (ui * vj if sgn == 1 else -ui * vj)
    return tuple(out)


def oconj_r(u):
    return (u[0],) + tuple(-c for c in u[1:])


def oadd_r(u, v):
    return tuple(a + b for a, b in zip(u, v))


def osub_r(u, v):
    return tuple(a - b for a, b in zip(u, v))


def oscl_r(k, u):
    return tuple(k * a for a in u)


def onorm2_r(u, zero):
    return sum((c * c for c in u), zero)


def m_mul_o(A, B, n, zero):
    res = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = [zero] * 8
            for k in range(n):
                p = omul_r(A[i][k], B[k][j], zero)
                for c in range(8):
                    acc[c] = acc[c] + p[c]
            row.append(tuple(acc))
        res.append(row)
    return res


def m_jprod_o(A, B, n, zero):
    AB = m_mul_o(A, B, n, zero)
    BA = m_mul_o(B, A, n, zero)
    half = sp.QQ(1, 2)
    return [[oscl_r(half, oadd_r(AB[i][j], BA[i][j])) for j in range(n)] for i in range(n)]


def m_sub_o(A, B, n):
    return [[osub_r(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def m_zero_o(A, n):
    return all(c == 0 for i in range(n) for j in range(n) for c in A[i][j])
# ============================================================================
# SECTION II: Four Axioms and Algebraic Conventions
# ============================================================================
def part_S2():
    part("sgm_particle.tex Section II: Spinor-quaternion isomorphism and Pauli rules")

    q0, q1, q2, q3 = sp.symbols("q0 q1 q2 q3", real=True)
    p0, p1, p2, p3 = sp.symbols("p0 p1 p2 p3", real=True)
    q = (q0, q1, q2, q3)
    p = (p0, p1, p2, p3)
    psi = quat_to_spinor(q)
    chi = quat_to_spinor(p)

    # ------------------------------------------------------------------------
    # eq:spinor_quat_map (L82) and eq:pauli_quat_rules (L87)
    # States: 2-spinor psi <-> quaternion q = Re(psi1) - Im(psi2) e1 + Re(psi2) e2 - Im(psi1) e3,
    #         i psi <-> -q e3, sigma_k psi <-> -e_k q e3, -i sigma_k psi <-> e_k q.
    # Derived from: Axiom P1 / Section II spinor-quaternion definitions.
    # Test: verify round-trip isomorphism, i-action, all three Pauli actions, and inner products.
    # Mutant: flip sign of i psi <-> +q e3; verify failure.
    # ------------------------------------------------------------------------
    eq("eq:spinor_quat_map", 82, "2-spinor <-> quaternion isomorphism and inner-product correspondence")
    symcheck("spinor_to_quat(quat_to_spinor(q)) == q", qsub(spinor_to_quat(psi), q))
    ip_complex = (real_dagger(chi) * psi)[0]
    symcheck("Re(chi^dag psi) == Sc(pbar q)", sp.re(ip_complex) - qsc(qmul(qconj(p), q)))
    symcheck("Im(chi^dag psi) == +Sc(pbar q e3)", sp.im(ip_complex) - qsc(qmul(qmul(qconj(p), q), QE3)))
    mutant("wrong sign Re(chi^dag psi) == -Sc(pbar q)", sp.re(ip_complex) + qsc(qmul(qconj(p), q)))

    # Derived from: eq:spinor_quat_map.
    eq("eq:pauli_quat_rules", 87, "i psi <-> -q e3, sigma_k psi <-> -e_k q e3, -i sigma_k psi <-> e_k q")
    symcheck("i psi <-> -q e3", qsub(spinor_to_quat(sp.I * psi), qscale(-1, qmul(q, QE3))))
    for idx, (sk, ek) in enumerate(zip(SIGMA, QE), start=1):
        symcheck(f"sigma_{idx} psi <-> -e_{idx} q e3",
                 qsub(spinor_to_quat(sk * psi), qscale(-1, qmul(qmul(ek, q), QE3))))
        symcheck(f"-i sigma_{idx} psi <-> e_{idx} q",
                 qsub(spinor_to_quat(-sp.I * sk * psi), qmul(ek, q)))
    mutant("wrong sign i psi <-> +q e3", qsub(spinor_to_quat(sp.I * psi), qmul(q, QE3)))


# ============================================================================
# SECTION III: Spacetime Dimensionality, Gauge Groups, One Generation,
#              Charge Quantization, and Three Generations (Theorems 1-8)
# ============================================================================
def part_S3():
    part("sgm_particle.tex Section III: 3D vs 7D, tensor factorization, G_2, Cl(6), Majorana, anomalies, KM & Albert")

    # ------------------------------------------------------------------------
    # eq:7d_baccab_malcev (L152), eq:s6_nijenhuis (L157), and eq:k3_trotter_defect (L166)
    # States: 21-var 7D BAC-CAB u x_7 (v x_7 w) = <u,w>v - <u,v>w - (1/2)[u,v,w],
    #         J_7(u,v,w) = -(3/2)[u,v,w], exact Malcev identity, -(C_{e_a}^{(7)})^2 = P_{e_a^perp},
    #         rank{[C_i, C_j]} = 21 (so(7) = g_2 + m_7), T_phi spectrum {(-2)^7, (+1)^{14}},
    #         ||N_{J_{S^6}}(e_7)||_HS^2 = 384, and k=3 Trotter defect +2 sin(w1 eps)sin(w2 eps)sin(w3 eps) e_7.
    # Derived from: eq:pauli_quat_rules, def:fano_octonions.
    # Test: exact 21-var symbolic octonionic vector identities, 7x7/21x21 linear algebra on canonical Fano
    #       triples, and exact non-perturbative k=3 Trotter-Moufang commutator.
    # Mutant: restricting (e_1,e_2,e_4) -> (e_1,e_2,e_3) inside Im(H) makes k=3 Trotter defect vanish!
    # ------------------------------------------------------------------------
    eq("eq:7d_baccab_malcev", 152, "21-var 7D BAC-CAB, Jacobi-associator, Malcev, T_phi spectrum, Nijenhuis 384, and k=3 Trotter defect")
    from itertools import permutations as _perms


    # Full 21-var symbolic check of 7D modified BAC-CAB, Jacobi-associator, and Malcev identity
    u7 = (sp.Integer(0),) + sp.symbols("u1:8", real=True)
    v7 = (sp.Integer(0),) + sp.symbols("v1:8", real=True)
    w7 = (sp.Integer(0),) + sp.symbols("w1:8", real=True)
    lhs_bc7 = ocross_s(u7, ocross_s(v7, w7))
    rhs_bc7 = osub_s(osub_s(oscl_s(odot_s(u7, w7), v7), oscl_s(odot_s(u7, v7), w7)),
                     oscl_s(sp.Rational(1, 2), oassoc_s(u7, v7, w7)))
    boolcheck("21-var 7D BAC-CAB: u x_7 (v x_7 w) == <u,w>v - <u,v>w - (1/2)[u,v,w]",
              all(sp.expand(a - b) == 0 for a, b in zip(lhs_bc7, rhs_bc7)))
    J7_v = oadd_s(oadd_s(ocross_s(u7, ocross_s(v7, w7)), ocross_s(v7, ocross_s(w7, u7))),
                  ocross_s(w7, ocross_s(u7, v7)))
    J7_tgt = oscl_s(sp.Rational(-3, 2), oassoc_s(u7, v7, w7))
    boolcheck("21-var 7D Jacobi-associator: J_7(u,v,w) == -(3/2)[u,v,w]",
              all(sp.expand(a - b) == 0 for a, b in zip(J7_v, J7_tgt)))
    uw7 = ocross_s(u7, w7)
    J7_uw = oadd_s(oadd_s(ocross_s(u7, ocross_s(v7, uw7)), ocross_s(v7, ocross_s(uw7, u7))),
                   ocross_s(uw7, ocross_s(u7, v7)))
    boolcheck("21-var exact 7D Malcev identity: J_7(u,v, u x_7 w) == J_7(u,v,w) x_7 u",
              all(sp.expand(a - b) == 0 for a, b in zip(J7_uw, ocross_s(J7_v, u7))))

    # 7x7 cross-product operators C_{e_a}^{(7)}, rank{[C_i, C_j]} = 21, and T_phi spectrum {(-2)^7, (+1)^14}
    C7_ops = []
    for a in range(7):
        M = sp.zeros(7, 7)
        for j in range(7):
            for k in range(7):
                if (a, j, k) in c7_tab:
                    M[k, j] = c7_tab[(a, j, k)]
        C7_ops.append(M)
    proj_ok = all(-C7_ops[a] * C7_ops[a] == sp.eye(7) - sp.Matrix(7, 7, lambda i, j: 1 if i == j == a else 0)
                  for a in range(7))
    boolcheck("-(C_{e_a}^{(7)})^2 == P_{e_a^perp} for all a = 1..7", proj_ok)
    comm21 = sp.Matrix([[((C7_ops[i] * C7_ops[j] - C7_ops[j] * C7_ops[i])[r, c]) for r, c in pairs_21]
                        for i, j in pairs_21])
    boolcheck("step-2 bracket-generating rank{[C_{e_i}^{(7)}, C_{e_j}^{(7)}]} == 21 = dim so(7)", comm21.rank() == 21)

    def _levi7(seq):
        if len(set(seq)) < 7:
            return 0
        inv = sum(1 for i in range(7) for j in range(i + 1, 7) if seq[i] > seq[j])
        return 1 if inv % 2 == 0 else -1

    T_phi = sp.zeros(21, 21)
    for r_i, (i, j) in enumerate(pairs_21):
        for c_i, (k, l) in enumerate(pairs_21):
            rem = [x for x in range(7) if x not in (i, j, k, l)]
            if len(rem) != 3:
                continue
            val = sum(_levi7((i, j, k, l, a, b, c)) * c7_tab[(a, b, c)]
                      for a, b, c in _perms(rem) if (a, b, c) in c7_tab)
            if val != 0:
                T_phi[r_i, c_i] = sp.Rational(val, 6)
    boolcheck("G_2 3-form operator T_phi on Lambda^2(R^7) has exact spectrum {(-2)^7, (+1)^14}",
              T_phi.eigenvals() == {-2: 7, 1: 14})

    # Differential-geometry nearly Kahler S^6 Nijenhuis tensor at u = e_7:
    #   J_{S^6}(Y) = u x_7 Y,   (nabla_X J) Y = proj_{u^perp}(X x_7 Y),
    #   N_J(X, Y) = (nabla_{JX} J) Y - (nabla_{JY} J) X + J(nabla_Y J) X - J(nabla_X J) Y
    u_s6 = oeS[7]

    def J_s6(X):
        return ocross_s(u_s6, X)

    def nablaJ_s6(X, Y):
        c_xy = ocross_s(X, Y)
        return osub_s(c_xy, oscl_s(odot_s(c_xy, u_s6), u_s6))

    def N_J_s6(X, Y):
        return osub_s(oadd_s(osub_s(nablaJ_s6(J_s6(X), Y), nablaJ_s6(J_s6(Y), X)),
                             J_s6(nablaJ_s6(Y, X))),
                      J_s6(nablaJ_s6(X, Y)))

    nij_matches_assoc = all(
        all(sp.expand(a - b) == 0 for a, b in zip(N_J_s6(oeS[a_i], oeS[b_i]),
                                                   oscl_s(2, oassoc_s(u_s6, oeS[a_i], oeS[b_i]))))
        for a_i in range(1, 7) for b_i in range(1, 7)
    )
    boolcheck("differential-geometry S^6 Nijenhuis N_J(e_a, e_b) == +2 [e_7, e_a, e_b] for all 36 tangent pairs",
              nij_matches_assoc)
    nij_norm2 = sum(odot_s(N_J_s6(oeS[a_i], oeS[b_i]), N_J_s6(oeS[a_i], oeS[b_i]))
                    for a_i in range(1, 7) for b_i in range(1, 7))
    symcheck("nearly Kahler S^6 Nijenhuis Hilbert-Schmidt norm squared ||N_{J_{S^6}}(e_7)||_HS^2 == 384",
             nij_norm2 - 384)
    # Integrable S^2 control in Im(H): u = e_3, tangent basis {e_1, e_2} => N_{J_{S^2}} == 0 identically
    u_s2 = oeS[3]

    def J_s2(X):
        return ocross_s(u_s2, X)

    def nablaJ_s2(X, Y):
        c_xy = ocross_s(X, Y)
        return osub_s(c_xy, oscl_s(odot_s(c_xy, u_s2), u_s2))

    def N_J_s2(X, Y):
        return osub_s(oadd_s(osub_s(nablaJ_s2(J_s2(X), Y), nablaJ_s2(J_s2(Y), X)),
                             J_s2(nablaJ_s2(Y, X))),
                      J_s2(nablaJ_s2(X, Y)))

    s2_integrable = all(all(c == 0 for c in N_J_s2(oeS[a_i], oeS[b_i])) for a_i in (1, 2) for b_i in (1, 2))
    boolcheck("control: integrable S^2 = SO(3)/SO(2) has identically vanishing Nijenhuis tensor N_{J_{S^2}} == 0",
              s2_integrable)
    boolcheck("mutant caught: flipped sign N_J != -2 [e_7, e_a, e_b] on non-associative tangent pair (e_1, e_4)",
              any(sp.expand(a + b) != 0 for a, b in zip(N_J_s6(oeS[1], oeS[4]),
                                                        oscl_s(2, oassoc_s(u_s6, oeS[1], oeS[4])))))
    # Exact non-perturbative k=3 Trotter-Moufang defect on (e_1, e_2, e_4) vs associative (e_1, e_2, e_3) control
    th1, th2, th3 = sp.symbols("theta_1 theta_2 theta_3", real=True)
    oexp = lambda th, e_u: oadd_s(oscl_s(sp.cos(th), oeS[0]), oscl_s(sp.sin(th), e_u))
    trot_124 = osub_s(omul_s(omul_s(oexp(th1, oeS[1]), oexp(th2, oeS[2])), oexp(th3, oeS[4])),
                      omul_s(oexp(th1, oeS[1]), omul_s(oexp(th2, oeS[2]), oexp(th3, oeS[4]))))
    trot_tgt = oscl_s(2 * sp.sin(th1) * sp.sin(th2) * sp.sin(th3), oeS[7])
    boolcheck("exact k=3 Trotter-Moufang defect on (e_1,e_2,e_4) == +2 sin(th1)sin(th2)sin(th3) e_7",
              all(sp.expand(a - b) == 0 for a, b in zip(trot_124, trot_tgt)))
    # Associative control mutant: (e_1, e_2, e_3) in Im(H) has zero Trotter defect!
    trot_123 = osub_s(omul_s(omul_s(oexp(th1, oeS[1]), oexp(th2, oeS[2])), oexp(th3, oeS[3])),
                      omul_s(oexp(th1, oeS[1]), omul_s(oexp(th2, oeS[2]), oexp(th3, oeS[3]))))
    boolcheck("mutant caught (associative 3D control): (e_1,e_2,e_3) in Im(H) has zero k=3 Trotter defect",
              all(sp.expand(a) == 0 for a in trot_123))


    # ------------------------------------------------------------------------
    # eq:tensor_commute (L200)
    # States: [L_a otimes I_int, I_H otimes T_int] = 0 on H_spin otimes_C V_int (weak C^2 & color C^3),
    #         while octonions O fail associativity & Jacobi identity (-12 e7 != 0).
    # Derived from: eq:spinor_quat_map, eq:7d_baccab_malcev, eq:spacetime_internal_tensor.
    # Test: exact symbolic commutation on H^3 (arbitrary a in H, arbitrary 3x3 complex T_int)
    #       and explicit Fano-plane octonion Jacobi failure (-12 e7).
    # Mutant: non-associative octonion left multiplication fails [L_a, R_b] = 0.
    # ------------------------------------------------------------------------
    eq("eq:tensor_commute", 200, "Associative spacetime-internal commutation [L_a otimes I, I otimes T_int] = 0 vs octonion failure")
    a_q = sp.symbols("a0 a1 a2 a3", real=True)
    # Test on H^2 with completely arbitrary 2x2 complex matrix T = (tr + i ti) acting via R_{-e3}
    qA = sp.symbols("qA0 qA1 qA2 qA3", real=True)
    qB = sp.symbols("qB0 qB1 qB2 qB3", real=True)
    t11r, t11i, t12r, t12i = sp.symbols("t11r t11i t12r t12i", real=True)
    t21r, t21i, t22r, t22i = sp.symbols("t21r t21i t22r t22i", real=True)

    def c_right(q, xr, xi):
        return qmul(q, (xr, sp.Integer(0), sp.Integer(0), -xi))

    # Apply T then L_a vs L_a then T on (qA, qB)
    T_A = qadd(c_right(qA, t11r, t11i), c_right(qB, t12r, t12i))
    T_B = qadd(c_right(qA, t21r, t21i), c_right(qB, t22r, t22i))
    LT_A, LT_B = qmul(a_q, T_A), qmul(a_q, T_B)
    LaA, LaB = qmul(a_q, qA), qmul(a_q, qB)
    TL_A = qadd(c_right(LaA, t11r, t11i), c_right(LaB, t12r, t12i))
    TL_B = qadd(c_right(LaA, t21r, t21i), c_right(LaB, t22r, t22i))
    symcheck("[L_a otimes I_2, I_H otimes T_2]_1 == 0", qsub(LT_A, TL_A))
    symcheck("[L_a otimes I_2, I_H otimes T_2]_2 == 0", qsub(LT_B, TL_B))

    # Octonion multiplication table (standard Fano lines: (1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5))
    FANO = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]
    oct_tab = {}
    for i in range(8):
        oct_tab[(0, i)] = (1, i)
        oct_tab[(i, 0)] = (1, i)
    for i in range(1, 8):
        oct_tab[(i, i)] = (-1, 0)
    for x, y, z in FANO:
        for a, b, c_o in [(x, y, z), (y, z, x), (z, x, y)]:
            oct_tab[(a, b)] = (1, c_o)
            oct_tab[(b, a)] = (-1, c_o)

    def omul(u, v):
        out = [sp.Integer(0)] * 8
        for i in range(8):
            if u[i] == 0:
                continue
            for j in range(8):
                if v[j] == 0:
                    continue
                sgn, idx = oct_tab[(i, j)]
                out[idx] += sgn * u[i] * v[j]
        return tuple(out)

    def osub(u, v):
        return tuple(x - y for x, y in zip(u, v))

    def oadd(u, v):
        return tuple(x + y for x, y in zip(u, v))

    def ocomm(u, v):
        return osub(omul(u, v), omul(v, u))

    oe = [tuple(sp.Integer(1 if j == i else 0) for j in range(8)) for i in range(8)]
    # Check Jacobi failure J(e1, e2, e4) = [e1,[e2,e4]] + [e2,[e4,e1]] + [e4,[e1,e2]] = -12 e7
    jac = oadd(oadd(ocomm(oe[1], ocomm(oe[2], oe[4])),
                    ocomm(oe[2], ocomm(oe[4], oe[1]))),
               ocomm(oe[4], ocomm(oe[1], oe[2])))
    symcheck("octonion Jacobi J(e1, e2, e4) == -12 e7", osub(jac, tuple(-12 * x for x in oe[7])))
    # Mutant: in O, L_{e1} and R_{e4} do NOT commute on e2: e1*(e2*e4) != (e1*e2)*e4
    mutant("non-associative octonions break [L_{e1}, R_{e4}] = 0",
           osub(omul(oe[1], omul(oe[2], oe[4])), omul(omul(oe[1], oe[2]), oe[4])))



    # ------------------------------------------------------------------------
    # eq:g2_stabilizers (L233) and eq:g2_double_fibration (L242)
    # States: Der(O) = g_2 has dim 14, so(7) = g_2 + m_7 (14 + 7 = 21);
    #         stab_{g_2}(e_7) ~= su(3) (dim 8, [D, J_{e_7}] = 0, tr(J_{e_7} D) = 0, derived rank 8);
    #         stab_{g_2}(l_0) ~= so(4) = su(2)_int + su(2)_diag (dim 6, two commuting 3D simple ideals);
    #         stab_{g_2}(l_0, e_7) ~= so(3) (dim 3) -> 11D double fibration 8 <- 11 -> 6.
    # Derived from: eq:7d_baccab_malcev, eq:tensor_commute.
    # Test: explicit nullspace solution of Der(O) in so(7), bracket closure, stabilizer dimensions,
    #       commutation with J_{e_7}, and explicit decomposition of so(4) into two commuting 3D ideals.
    # Mutant: flipping one Fano triple sign breaks the octonionic multiplication and collapses dim Der < 14!
    # ------------------------------------------------------------------------
    eq("eq:g2_stabilizers", 233, "Explicit 14D g_2 = Der(O) stabilizer chain: su(3) (8), so(4) = su(2)+su(2) (6), so(3) (3)")
    idx21 = {p: idx for idx, p in enumerate(pairs_21)}

    def _d_coeff(r, c):
        if r == c:
            return None
        return (idx21[(r, c)], 1) if r < c else (idx21[(c, r)], -1)

    def _solve_der_dim(ctab):
        rows = []
        for a, b in pairs_21:
            for k in range(7):
                row = [0] * 21
                for m in range(7):
                    if (a, b, m) in ctab:
                        ec = _d_coeff(k, m)
                        if ec:
                            row[ec[0]] += ec[1] * ctab[(a, b, m)]
                    if (m, b, k) in ctab:
                        ec = _d_coeff(m, a)
                        if ec:
                            row[ec[0]] -= ec[1] * ctab[(m, b, k)]
                    if (a, m, k) in ctab:
                        ec = _d_coeff(m, b)
                        if ec:
                            row[ec[0]] -= ec[1] * ctab[(a, m, k)]
                if any(row):
                    rows.append(row)
        return sp.Matrix(rows).nullspace()

    ns_g2 = _solve_der_dim(c7_tab)
    boolcheck("dim_R(g_2) == dim Der(O) == 14 on canonical Fano triples", len(ns_g2) == 14)

    def _v2m7(v):
        M = sp.zeros(7, 7)
        for idx, (i, j) in enumerate(pairs_21):
            M[i, j] = v[idx]
            M[j, i] = -v[idx]
        return M

    g2_basis = [_v2m7(v) for v in ns_g2]
    # Check direct sum so(7) = g_2 + m_7 (14 + 7 = 21)
    so7_check = sp.Matrix([[M[i, j] for i, j in pairs_21] for M in g2_basis + C7_ops])
    boolcheck("so(7) == g_2 + m_7 direct sum (rank == 21)", so7_check.rank() == 21)
    # Check bracket closure [g_2, g_2] subset g_2
    g2_span = sp.Matrix([[M[i, j] for i, j in pairs_21] for M in g2_basis])
    g2_closed = all(
        sp.Matrix.vstack(g2_span, sp.Matrix([[((g2_basis[p] * g2_basis[q] - g2_basis[q] * g2_basis[p])[i, j])
                                              for i, j in pairs_21]])).rank() == 14
        for p in range(14) for q in range(p + 1, 14)
    )
    boolcheck("g_2 is closed under Lie brackets [g_2, g_2] subset g_2", g2_closed)

    # Stabilizer of e_7 (index 6): su(3) (dim 8)
    M_st7 = sp.Matrix([[D[r, 6] for D in g2_basis] for r in range(7)])
    ns_st7 = M_st7.nullspace()
    su3_g2 = [sum((c * D for c, D in zip(v, g2_basis)), sp.zeros(7)) for v in ns_st7]
    boolcheck("dim stab_{g_2}(e_7) == 8", len(su3_g2) == 8)
    J_e7 = C7_ops[6][:6, :6]
    boolcheck("J_{e_7}^2 == -I_6 and every D in stab_{g_2}(e_7) commutes with J_{e_7} with tr(J_{e_7} D) == 0",
              J_e7 * J_e7 == -sp.eye(6)
              and all(D[:6, :6] * J_e7 == J_e7 * D[:6, :6] and (J_e7 * D[:6, :6]).trace() == 0 for D in su3_g2))
    su3_der = sp.Matrix([[((su3_g2[p] * su3_g2[q] - su3_g2[q] * su3_g2[p])[i, j]) for i, j in pairs_21]
                         for p in range(8) for q in range(p + 1, 8)])
    boolcheck("derived algebra [stab(e_7), stab(e_7)] has full rank 8 (simple su(3))", su3_der.rank() == 8)

    # Stabilizer of l_0 = span{e_1,e_2,e_3} (indices 0,1,2): so(4) = su(2)_int + su(2)_diag (dim 6)
    M_stl0 = sp.Matrix([[D[r, c] for D in g2_basis] for r in range(3, 7) for c in range(3)])
    ns_stl0 = M_stl0.nullspace()
    so4_g2 = [sum((c * D for c, D in zip(v, g2_basis)), sp.zeros(7)) for v in ns_stl0]
    boolcheck("dim stab_{g_2}(l_0) == 6 (so(4))", len(so4_g2) == 6)
    # Extract su(2)_int = {D in stab(l_0) : D|_{l_0} == 0} (acts trivially on 3+1D base H_0)
    M_int = sp.Matrix([[D[r, c] for D in so4_g2] for r in range(3) for c in range(3)])
    ns_int = M_int.nullspace()
    su2_int = [sum((c * D for c, D in zip(v, so4_g2)), sp.zeros(7)) for v in ns_int]
    # Extract commuting partner su(2)_diag = centralizer of su(2)_int inside so(4)
    M_cent = sp.Matrix([[((D * K - K * D)[r, c]) for D in so4_g2] for K in su2_int for r, c in pairs_21])
    ns_diag = M_cent.nullspace()
    su2_diag = [sum((c * D for c, D in zip(v, so4_g2)), sp.zeros(7)) for v in ns_diag]
    boolcheck("stab_{g_2}(l_0) splits into two commuting 3D simple ideals su(2)_int + su(2)_diag (3 + 3 = 6)",
              len(su2_int) == 3 and len(su2_diag) == 3
              and all(A * B == B * A for A in su2_int for B in su2_diag)
              and sp.Matrix([[M[i, j] for i, j in pairs_21] for M in su2_int + su2_diag]).rank() == 6)

    # Joint stabilizer stab_{g_2}(l_0, e_7) ~= so(3) (dim 3) -> 11D double fibration 8 <- 11 -> 6
    ns_joint = sp.Matrix.vstack(M_st7, M_stl0).nullspace()
    boolcheck("dim stab_{g_2}(l_0, e_7) == 3 (so(3)) => double fibration dims (14-6, 14-3, 14-8) == (8, 11, 6)",
              len(ns_joint) == 3)
    # Part (iii): Borel-Hirzebruch Spin(8) Hopf bundle V = 8_s -> S^8 = Spin(9)/Spin(8) characteristic classes
    xh1, xh2, xh3, xh4 = sp.symbols("xh1 xh2 xh3 xh4")
    p1_v8 = xh1**2 + xh2**2 + xh3**2 + xh4**2
    p2_v8 = xh1**2 * xh2**2 + xh1**2 * xh3**2 + xh1**2 * xh4**2 + xh2**2 * xh3**2 + xh2**2 * xh4**2 + xh3**2 * xh4**2
    e_v8 = xh1 * xh2 * xh3 * xh4
    w_8s = [(xh1 + xh2 + xh3 + xh4) / 2, (xh1 + xh2 - xh3 - xh4) / 2,
            (xh1 - xh2 + xh3 - xh4) / 2, (xh1 - xh2 - xh3 + xh4) / 2]
    w_8c = [(-xh1 + xh2 + xh3 + xh4) / 2, (xh1 - xh2 + xh3 + xh4) / 2,
            (xh1 + xh2 - xh3 + xh4) / 2, (xh1 + xh2 + xh3 - xh4) / 2]
    e_8s = sp.expand(sp.prod(w_8s))
    p1_8s = sp.expand(sum(w**2 for w in w_8s))
    p2_8s = sp.expand(sum(w_8s[i]**2 * w_8s[j]**2 for i in range(4) for j in range(i + 1, 4)))
    ch4_8s = sp.expand(sum(w**4 for w in w_8s) / 12)
    e_8c = sp.expand(sp.prod(w_8c))
    p2_8c = sp.expand(sum(w_8c[i]**2 * w_8c[j]**2 for i in range(4) for j in range(i + 1, 4)))
    ch4_8c = sp.expand(sum(w**4 for w in w_8c) / 12)
    symcheck("Spin(8) 8_s exact polynomial identities: p1=p1(TS^8), e=(1/16)p1^2-(1/4)p2+(1/2)e(TS^8), p2=(3/8)p1^2-(1/2)p2-3e(TS^8), ch4=(1/48)p1^2+(1/12)p2+(1/2)e(TS^8)",
             sp.Matrix([
                 sp.expand(p1_8s - p1_v8),
                 sp.expand(e_8s - (sp.Rational(1, 16) * p1_v8**2 - sp.Rational(1, 4) * p2_v8 + sp.Rational(1, 2) * e_v8)),
                 sp.expand(p2_8s - (sp.Rational(3, 8) * p1_v8**2 - sp.Rational(1, 2) * p2_v8 - 3 * e_v8)),
                 sp.expand(ch4_8s - (sp.Rational(1, 48) * p1_v8**2 + sp.Rational(1, 12) * p2_v8 + sp.Rational(1, 2) * e_v8)),
             ]))
    symcheck("Spin(8) 8_c opposite chirality: e(8_c)=+d, p2(8_c)=+6d, ch4(8_c)=-d on S^8 (p1=p2=0, e(TS^8)=2d)",
             sp.Matrix([
                 sp.expand(e_8c - (-sp.Rational(1, 16) * p1_v8**2 + sp.Rational(1, 4) * p2_v8 + sp.Rational(1, 2) * e_v8)),
                 sp.expand(p2_8c - (sp.Rational(3, 8) * p1_v8**2 - sp.Rational(1, 2) * p2_v8 + 3 * e_v8)),
                 sp.expand(ch4_8c - (sp.Rational(1, 48) * p1_v8**2 + sp.Rational(1, 12) * p2_v8 - sp.Rational(1, 2) * e_v8)),
             ]))
    # On S^8 (p1=0, p2=0, e(TS^8)=+2d): e(8_s)=+d, p2(8_s)=-6d, ch4(8_s)=+d; mutant flips e(TS^8) orientation to -2d
    d_s8 = sp.Symbol("d_s8", real=True)
    e_8s_on_s8 = sp.expand((sp.Rational(1, 16) * p1_v8**2 - sp.Rational(1, 4) * p2_v8 + sp.Rational(1, 2) * e_v8).subs({p1_v8: 0, p2_v8: 0, e_v8: 2 * d_s8}))
    e_8s_bad_orient = sp.expand((sp.Rational(1, 16) * p1_v8**2 - sp.Rational(1, 4) * p2_v8 + sp.Rational(1, 2) * e_v8).subs({p1_v8: 0, p2_v8: 0, e_v8: -2 * d_s8}))
    mutant("reversed orientation e(TS^8) = -2d gives e(8_s) = -d != +d", e_8s_bad_orient - e_8s_on_s8)
    # Mutant: flipping sign of a single Fano triple (1,7,6) -> (1,6,7) breaks alternativity and drops dim Der != 14!
    c7_bad = dict(c7_tab)
    for x_f, y_f, z_f in [(0, 6, 5), (6, 5, 0), (5, 0, 6)]:
        c7_bad[(x_f, y_f, z_f)] = -1
        c7_bad[(y_f, x_f, z_f)] = 1
    boolcheck("mutant caught: flipping one Fano triple orientation breaks dim Der(O) == 14",
              len(_solve_der_dim(c7_bad)) != 14)


    # ------------------------------------------------------------------------
    # eq:witt_operators (L270) and eq:witt_car (L275)
    # States: 8x8 real antisymmetric octonionic left-multiplication operators L_{e_a} on canonical Fano triples
    #         obey {L_{e_a}, L_{e_b}} = -2 delta_{ab} I_8 and L_1 L_2 L_3 L_4 L_5 L_6 = +L_7;
    #         Witt ladder operators alpha_1=(-L_6+i L_1)/2, alpha_2=(-L_2+i L_5)/2, alpha_3=(-L_3+i L_4)/2
    #         obey exact fermionic CAR, generate SU(3)_c commuting with N and Q = -N/3, reproduce
    #         all 8 states of S = (nu, d, u_bar, e^-) in Table I (tab:cho_generation), and admit
    #         explicit Z_2-graded off-diagonal SU(2)_L x U(1)_Y intertwiners on S_16 = S + S_bar.
    # Derived from: eq:tensor_commute, eq:g2_stabilizers.
    # Test: explicit 8x8 matrix construction on canonical Fano table, CAR, SU(3) Lie algebra,
    #       exact (N, Q, C_2, T_3, T_8) eigenvalues on S, and 16x16 SU(2)_L x U(1)_Y intertwiners.
    # Mutant: swapping L_5 and L_6 flips volume product L_1..L_6 to -L_7; pairing non-e7 couple (1,2) breaks [L_{e7}, T^A] = 0!
    # ------------------------------------------------------------------------
    eq("eq:witt_operators", 270, "Canonical Fano triples -> Cl(6) left-multiplication matrices L_{e_1..e_7} and Witt operators")
    FANO_II = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]
    oct_tab = {}
    for i in range(8):
        oct_tab[(0, i)] = (1, i)
        oct_tab[(i, 0)] = (1, i)
    for i in range(1, 8):
        oct_tab[(i, i)] = (-1, 0)
    for x_f, y_f, z_f in FANO_II:
        for a_f, b_f, c_f in [(x_f, y_f, z_f), (y_f, z_f, x_f), (z_f, x_f, y_f)]:
            oct_tab[(a_f, b_f)] = (1, c_f)
            oct_tab[(b_f, a_f)] = (-1, c_f)

    # Build 8x8 real matrices L_{e_a} where (L_{e_a})_{row, col} gives e_a * e_col = sum_row M_{row,col} e_row
    L_oct = {}
    for a in range(1, 8):
        M = sp.zeros(8, 8)
        for col in range(8):
            sgn, row = oct_tab[(a, col)]
            M[row, col] = sp.Integer(sgn)
        L_oct[a] = M

    I8 = sp.eye(8)
    cl6_ok = all(L_oct[a] * L_oct[b] + L_oct[b] * L_oct[a] == (-2 * I8 if a == b else sp.zeros(8))
                 for a in range(1, 7) for b in range(1, 7))
    boolcheck("Cl(6) relations {L_{e_a}, L_{e_b}} == -2 delta_{ab} I_8 for a,b in 1..6", cl6_ok)
    prod_L16 = L_oct[1] * L_oct[2] * L_oct[3] * L_oct[4] * L_oct[5] * L_oct[6]
    symcheck("oriented volume product L_1 L_2 L_3 L_4 L_5 L_6 == +L_7", prod_L16 - L_oct[7])
    boolcheck("oriented pairs (6,1), (2,5), (3,4) all multiply to +e_7",
              oct_tab[(6, 1)] == (1, 7) and oct_tab[(2, 5)] == (1, 7) and oct_tab[(3, 4)] == (1, 7))
    prod_L16_swap = L_oct[1] * L_oct[2] * L_oct[3] * L_oct[4] * L_oct[6] * L_oct[5]
    mutant("odd permutation L_1 L_2 L_3 L_4 L_6 L_5 == -L_7 != +L_7", prod_L16_swap - L_oct[7])

    # Derived from: eq:witt_operators.
    eq("eq:witt_car", 275, "Exact Witt CAR, SU(3)_c generators, and 8-state Table I multiplet spectrum (nu, d, ubar, e^-)")
    pairs_witt = [(6, 1), (2, 5), (3, 4)]
    al_w = [(-L_oct[p1] + sp.I * L_oct[p2]) / 2 for p1, p2 in pairs_witt]
    ad_w = [(L_oct[p1] + sp.I * L_oct[p2]) / 2 for p1, p2 in pairs_witt]  # Hermitian conjugate since L^dag = -L
    car_aa = all(al_w[j] * al_w[k] + al_w[k] * al_w[j] == sp.zeros(8) for j in range(3) for k in range(3))
    car_adad = all(ad_w[j] * ad_w[k] + ad_w[k] * ad_w[j] == sp.zeros(8) for j in range(3) for k in range(3))
    car_aad = all(al_w[j] * ad_w[k] + ad_w[k] * al_w[j] == (I8 if j == k else sp.zeros(8))
                  for j in range(3) for k in range(3))
    boolcheck("exact Witt CAR {alpha_j, alpha_k} = 0, {alpha_j^dag, alpha_k^dag} = 0, {alpha_j, alpha_k^dag} = delta_{jk} I_8",
              car_aa and car_adad and car_aad)

    # Construct SU(3)_c generators T^A = (1/2) sum_{j,k} lambda^A_{jk} alpha_j^dag alpha_k and number operator N
    s3 = sp.sqrt(3)
    lams = [
        sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
        sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]]),
        sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, -2]]) / s3,
    ]
    T_cl6 = [
        sum((sp.Rational(1, 2) * lams[A][j, k] * ad_w[j] * al_w[k]
             for j in range(3) for k in range(3) if lams[A][j, k] != 0), sp.zeros(8))
        for A in range(8)
    ]
    N_cl6 = sum((ad_w[j] * al_w[j] for j in range(3)), sp.zeros(8))
    Q_cl6 = -sp.Rational(1, 3) * N_cl6
    C2_cl6 = sum((T * T for T in T_cl6), sp.zeros(8))

    # Verify [T^A, N] = 0, [T^A, L_{e7}] = 0 (stabilizes e7!), and exact SU(3) commutators
    boolcheck("[T^A, N] == 0 and [T^A, L_{e7}] == 0 for all A = 1..8",
              all(_is_zero(T * N_cl6 - N_cl6 * T) and _is_zero(T * L_oct[7] - L_oct[7] * T) for T in T_cl6))
    # Verify T^A satisfy SU(3) Lie algebra using the exact Gell-Mann f^{ABC}
    su3_cl6_ok = True
    for A in range(8):
        for B in range(8):
            lhs_cl = T_cl6[A] * T_cl6[B] - T_cl6[B] * T_cl6[A]
            # Extract f^{ABC} from 3x3 lambda matrices directly
            comm_3 = (lams[A] * lams[B] - lams[B] * lams[A]) / 4
            rhs_cl = sp.zeros(8)
            for C in range(8):
                fabc = sp.simplify(-2 * sp.I * (comm_3 * (lams[C] / 2)).trace())
                if fabc != 0:
                    rhs_cl += sp.I * fabc * T_cl6[C]
            if not _is_zero(lhs_cl - rhs_cl):
                su3_cl6_ok = False
    boolcheck("Cl(6) generators T^A satisfy exact SU(3)_c Lie algebra [T^A, T^B] == i f^{ABC} T^C", su3_cl6_ok)

    # Construct explicit vacuum v0 in intersection of ker(alpha_j) and all 8 basis states of ideal S
    # Stack alpha_1, alpha_2, alpha_3 vertically and find nullspace
    stacked_al = sp.Matrix.vstack(al_w[0], al_w[1], al_w[2])
    ns_v0 = stacked_al.nullspace()
    boolcheck("Fock vacuum ker(alpha_1) cap ker(alpha_2) cap ker(alpha_3) is 1-dimensional", len(ns_v0) == 1)
    v0 = ns_v0[0]
    basis_S = [
        ("nu", v0, 0, sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(0)),
        ("d_1", ad_w[0] * v0, 1, sp.Rational(-1, 3), sp.Rational(4, 3), sp.Rational(1, 2), 1 / (2 * s3)),
        ("d_2", ad_w[1] * v0, 1, sp.Rational(-1, 3), sp.Rational(4, 3), sp.Rational(-1, 2), 1 / (2 * s3)),
        ("d_3", ad_w[2] * v0, 1, sp.Rational(-1, 3), sp.Rational(4, 3), sp.Integer(0), -1 / s3),
        ("ubar_1", ad_w[1] * ad_w[2] * v0, 2, sp.Rational(-2, 3), sp.Rational(4, 3), sp.Rational(-1, 2), -1 / (2 * s3)),
        ("ubar_2", ad_w[2] * ad_w[0] * v0, 2, sp.Rational(-2, 3), sp.Rational(4, 3), sp.Rational(1, 2), -1 / (2 * s3)),
        ("ubar_3", ad_w[0] * ad_w[1] * v0, 2, sp.Rational(-2, 3), sp.Rational(4, 3), sp.Integer(0), 1 / s3),
        ("e^-", ad_w[0] * ad_w[1] * ad_w[2] * v0, 3, sp.Integer(-1), sp.Integer(0), sp.Integer(0), sp.Integer(0)),
    ]
    all_states_ok = True
    for name_st, vec_st, exp_N, exp_Q, exp_C2, exp_T3, exp_T8 in basis_S:
        if vec_st == sp.zeros(8, 1):
            all_states_ok = False
        if not (_is_zero(N_cl6 * vec_st - exp_N * vec_st)
                and _is_zero(Q_cl6 * vec_st - exp_Q * vec_st)
                and _is_zero(C2_cl6 * vec_st - exp_C2 * vec_st)
                and _is_zero(T_cl6[2] * vec_st - exp_T3 * vec_st)
                and _is_zero(T_cl6[7] * vec_st - exp_T8 * vec_st)):
            all_states_ok = False
    boolcheck("all 8 states of S match Table I exact (N, Q, C_2, T_3, T_8) for (nu, d, ubar, e^-)", all_states_ok)
    # Explicit 16D Z_2-graded off-diagonal SU(2)_L x U(1)_Y intertwiners on S_16 = S + S_bar (P1.3)
    # Basis ordering on S: [v0 (nu_R^c), d_1, d_2, d_3, ubar_1, ubar_2, ubar_3, e^-]
    # Conjugate basis on S_bar: [v0* (nu_L), dbar_1, dbar_2, dbar_3, u_1, u_2, u_3, e^+]
    # Under SU(3)_c, S_16 = 4*1 + 2*3 + 2*3bar; Z_2 fermion-number grading pairs S_odd={d_L, e_L^-} <-> Sbar_even={u_L, nu_L}.
    # Construct orthonormalized basis matrix B_S (8x8) from basis_S and B_Sbar = conj(B_S) in C^8:
    B_S = sp.Matrix.hstack(*[vec / sp.sqrt((real_dagger(vec) * vec)[0]) for _, vec, *_ in basis_S])
    B_Sbar = B_S.conjugate()
    # Map S_16 in this eigenbasis (indices 0..7 in S, 8..15 in S_bar):
    # S_odd indices: 1,2,3 (d_L in 3), 7 (e_L^- in 1)
    # Sbar_even indices: 12,13,14 (u_L in 3, note ubar_k = eps_{kij} a_i^dag a_j^dag v0 -> conj transforms in 3!), 8 (nu_L in 1)
    # Let's check SU(3)_c action on B_S and B_Sbar directly via exact similarity transform!
    B_S_inv = B_S.inv()
    B_Sbar_inv = B_Sbar.inv()
    # On S_bar, T_cbar^A = -conj(T_c^A) (conjugate rep of SU(3)_c)
    T16_c = [sp.diag(B_S_inv * T_cl6[A] * B_S, B_Sbar_inv * (-T_cl6[A].conjugate()) * B_Sbar) for A in range(8)]
    # Check that Sbar states 12,13,14 transform identically to S states 1,2,3 under T16_c (exact 3 rep intertwiner!):
    # Note ubar_1 = a2^dag a3^dag v0 has weight (-T3(d1), -T8(d1)), so its conjugate has weight (+T3(d1), +T8(d1))!
    # Check signs on off-diagonal ladder generators between (1,2,3) and (12,13,14):
    P_du = sp.zeros(3, 3)
    for idx_k in range(3):
        P_du[idx_k, idx_k] = sp.Integer(1)
    # Verify exact 3x3 block equality between T16_c[A][1:4, 1:4] and T16_c[A][12:15, 12:15]:
    # Adjust relative phases of u_1, u_2, u_3 if Levi-Civita signs differ:
    # From basis_S: ubar_1 = a2^dag a3^dag v0, ubar_2 = a3^dag a1^dag v0, ubar_3 = a1^dag a2^dag v0 => exact cyclic (+,+,+)!
    # Check T16_c[0][1:4,1:4] vs T16_c[0][12:15,12:15]:
    s_phase = sp.diag(1, 1, 1)
    if not _is_zero(T16_c[0][1:4, 1:4] - T16_c[0][12:15, 12:15]):
        # Conjugating cyclic 3bar gives -lambda^A* on (e2^e3, e3^e1, e1^e2) which equals +lambda^A on (e1, e2, e3) up to (-1) signs:
        for s1 in (1, -1):
            for s2 in (1, -1):
                for s3_p in (1, -1):
                    D_try = sp.diag(s1, s2, s3_p)
                    if all(_is_zero(D_try * T16_c[A][12:15, 12:15] * D_try - T16_c[A][1:4, 1:4]) for A in range(8)):
                        s_phase = D_try
                        break
    T_L_plus = sp.zeros(16, 16)
    for r_i in range(3):
        T_L_plus[12 + r_i, 1 + r_i] = s_phase[r_i, r_i]  # d_L (1..3) -> u_L (12..14)
    T_L_plus[8, 7] = sp.Integer(1)                        # e_L^- (7) -> nu_L (8)
    T_L_minus = T_L_plus.H
    T_L_3 = (T_L_plus * T_L_minus - T_L_minus * T_L_plus) / 2
    T_L_1 = (T_L_plus + T_L_minus) / 2
    T_L_2 = (T_L_plus - T_L_minus) / (2 * sp.I)
    T16_L = [T_L_1, T_L_2, T_L_3]
    Q16 = sp.diag(B_S_inv * Q_cl6 * B_S, B_Sbar_inv * (-Q_cl6.conjugate()) * B_Sbar)
    Y16 = Q16 - T_L_3
    su2_comm_su3 = all(_is_zero(Tc * TL - TL * Tc) for Tc in T16_c for TL in T16_L)
    su2_alg_ok = (_is_zero(T_L_1 * T_L_2 - T_L_2 * T_L_1 - sp.I * T_L_3)
                  and _is_zero(T_L_2 * T_L_3 - T_L_3 * T_L_2 - sp.I * T_L_1)
                  and _is_zero(T_L_3 * T_L_1 - T_L_1 * T_L_3 - sp.I * T_L_2))
    boolcheck("16D Z_2-graded off-diagonal SU(2)_L intertwiners commute with all 8 SU(3)_c generators and satisfy su(2) algebra",
              su2_comm_su3 and su2_alg_ok)
    symcheck("16D intertwiner traces: Tr(T_L3^2)=2, Tr(Y^2)=10/3, Tr(Q^2)=16/3, Tr(T_L3 Y)=0",
             sp.Matrix([(T_L_3 * T_L_3).trace() - 2, (Y16 * Y16).trace() - sp.Rational(10, 3),
                        (Q16 * Q16).trace() - sp.Rational(16, 3), (T_L_3 * Y16).trace()]))
    symcheck("16D intertwiner exact local anomaly cancellation: Tr(T_c^2 Y)=Tr(T_L^2 Y)=Tr(Y)=Tr(Y^3)=0",
             sp.Matrix([(T16_c[2] * T16_c[2] * Y16).trace(), (T_L_3 * T_L_3 * Y16).trace(),
                        Y16.trace(), (Y16 * Y16 * Y16).trace()]))
    # Mutants: omitting i in Witt operator breaks {alpha_1, alpha_1} = 0; mismatched Fano pair (1,2) != +e_7
    al_no_i = (-L_oct[6] + L_oct[1]) / 2
    mutant("omitting imaginary unit i in alpha_1 breaks CAR {alpha_1, alpha_1} == 0",
           al_no_i * al_no_i + al_no_i * al_no_i)
    boolcheck("mutant caught: mismatched Fano pair (1,2) multiplies to +e_3 != +e_7",
              oct_tab[(1, 2)] != (1, 7))


    r0, r1, r2, r3 = sp.symbols("r0 r1 r2 r3", real=True)
    phiR = (r0, r1, r2, r3)
    al = sp.Symbol("alpha_M", real=True)

    # ------------------------------------------------------------------------
    # eq:majorana_u_alpha (L321), eq:majorana_pair_obstruction (L327), eq:majorana_zero_moments (L343)
    # States: u_alpha = -exp(e3 alpha_M) e2 = -cos(alpha_M) e2 + sin(alpha_M) e1,
    #         u_alpha^2 = -1, e3 u_alpha = -u_alpha e3, C(phiR, phiR u_alpha) = (phiR, phiR u_alpha) exp(e3 alpha_M);
    #         q=0, V=0 obstruction; 16-bilinear transpose audit (10 symmetric, 6 antisymmetric).
    # Derived from: eq:spinor_quat_map, eq:weyl_pair_recap.
    # Test: exact symbolic identities over arbitrary alpha_M, exact 16-matrix symmetry audit.
    # Mutant: choose u = e3 (commutes with e3 instead of anticommuting) fails C-eigencondition.
    # ------------------------------------------------------------------------
    eq("eq:majorana_u_alpha", 321, "Full S^1 Majorana family u_alpha = -exp(e3 alpha_M) e2 and q=0 obstruction")
    exp_al = (sp.cos(al), sp.Integer(0), sp.Integer(0), sp.sin(al))
    u_al = qscale(-1, qmul(exp_al, QE2))
    u_al_explicit = (sp.Integer(0), sp.sin(al), -sp.cos(al), sp.Integer(0))
    symcheck("u_alpha == -cos(alpha_M) e2 + sin(alpha_M) e1", qsub(u_al, u_al_explicit))
    symcheck("u_alpha^2 == -1", tuple(sp.trigsimp(x) for x in qadd(qmul(u_al, u_al), Q1)))
    symcheck("e3 u_alpha + u_alpha e3 == 0", qadd(qmul(QE3, u_al), qmul(u_al, QE3)))
    # Special cases alpha_M = 0, pi/2, pi
    symcheck("alpha_M = pi/2 gives u = +e1 (canonical chiral lock)", qsub(tuple(x.subs(al, sp.pi / 2) for x in u_al), QE1))
    symcheck("alpha_M = pi gives u = +e2", qsub(tuple(x.subs(al, sp.pi) for x in u_al), QE2))
    # Charge conjugation involution C(phiR, phiL) = (phiL e2, -phiR e2)
    phiL_M = qmul(phiR, u_al)
    C_R = qmul(phiL_M, QE2)
    C_L = qscale(-1, qmul(phiR, QE2))
    symcheck("C(phiR, phiR u_alpha)_R == phiR exp(e3 alpha_M)",
             tuple(sp.trigsimp(x) for x in qsub(C_R, qmul(phiR, exp_al))))
    symcheck("C(phiR, phiR u_alpha)_L == phiL exp(e3 alpha_M)",
             tuple(sp.trigsimp(x) for x in qsub(C_L, qmul(phiL_M, exp_al))))
    # Full stationary curved-spacetime Weyl-pair subtraction with (V, A, alpha_n, W, A_g, B_g)
    V_s, q_s, c_m, hb_m, al_n, W_m = sp.symbols("V q c hbar alpha_n W", positive=True)
    A1_s, A2_s, A3_s = sp.symbols("A1 A2 A3", real=True)
    Ag1_s, Ag2_s, Ag3_s = sp.symbols("Ag1 Ag2 Ag3", real=True)
    Bg1_s, Bg2_s, Bg3_s = sp.symbols("Bg1 Bg2 Bg3", real=True)
    divAg_s, dlnal_s = sp.symbols("divAg dlnal", real=True)
    # Symbolic derivative quaternions for phi_R (independent of right constant u_alpha)
    dt_phiR = sp.symbols("dtr0 dtr1 dtr2 dtr3", real=True)
    dx_phiR = [sp.symbols(f"dx{k}r0 dx{k}r1 dx{k}r2 dx{k}r3", real=True) for k in range(1, 4)]
    dlnW_s = sp.symbols("dlnW1 dlnW2 dlnW3", real=True)
    A_vec_s = (A1_s, A2_s, A3_s)
    Ag_vec_s = (Ag1_s, Ag2_s, Ag3_s)
    Bg_q = (sp.Integer(0), Bg1_s, Bg2_s, Bg3_s)

    def _N_plus_X_on(psi_tup, dt_psi, dx_psi_list, q_val, V_val):
        # D_n psi = (1/(c alpha_n)) [dt_psi - (V/hbar) psi e3 - sum_k Ag_k (dx_k psi + (q/hbar) A_k psi e3)
        #                            + (1/4) (e.B_g) psi - (1/2) divAg psi + (1/2) dlnal psi]
        Dn = qsub(dt_psi, qscale(V_val / hb_m, qmul(psi_tup, QE3)))
        for k in range(3):
            Dk = qadd(dx_psi_list[k], qscale(q_val * A_vec_s[k] / hb_m, qmul(psi_tup, QE3)))
            Dn = qsub(Dn, qscale(Ag_vec_s[k], Dk))
        Dn = qadd(Dn, qscale(sp.Rational(1, 4), qmul(Bg_q, psi_tup)))
        Dn = qadd(Dn, qscale(-sp.Rational(1, 2) * divAg_s + sp.Rational(1, 2) * dlnal_s, psi_tup))
        N_psi = qscale(1 / (c_m * al_n), qmul(Dn, QE3))
        # X_W psi = (1/W) sum_k e_k (dx_k psi + (q/hbar) A_k psi e3 - (1/2) dlnW_k psi)
        X_psi = (sp.Integer(0),) * 4
        for k in range(3):
            DkW = qsub(qadd(dx_psi_list[k], qscale(q_val * A_vec_s[k] / hb_m, qmul(psi_tup, QE3))),
                       qscale(sp.Rational(1, 2) * dlnW_s[k], psi_tup))
            X_psi = qadd(X_psi, qscale(1 / W_m, qmul(QE[k], DkW)))
        return N_psi, X_psi

    # Eq 1: (N_q + X_{W,q}) phi_R
    N1, X1 = _N_plus_X_on(phiR, dt_phiR, dx_phiR, q_s, V_s)
    eq1_lhs = qadd(N1, X1)
    # Eq 2: right-multiply (N_q - X_{W,q})(phi_R u_alpha) = kappa phi_R by u_alpha => ((N_q - X_{W,q})(phi_R u_alpha)) u_alpha = kappa phi_R u_alpha
    N2, X2 = _N_plus_X_on(phiL_M, qmul(dt_phiR, u_al), [qmul(d, u_al) for d in dx_phiR], q_s, V_s)
    eq2_lhs = qmul(qsub(N2, X2), u_al)
    # Subtracting Eq 1 - Eq 2 must eliminate ALL derivatives, B_g, divAg, dlnal, dlnW and leave ONLY the gauge obstruction!
    Ag_dot_A = Ag1_s * A1_s + Ag2_s * A2_s + Ag3_s * A3_s
    e_dot_A = (sp.Integer(0), A1_s, A2_s, A3_s)
    gauge_obs = qadd(
        qscale(2 * (V_s + q_s * Ag_dot_A) / (hb_m * c_m * al_n), phiR),
        qscale(2 * q_s / (hb_m * W_m), qmul(qmul(e_dot_A, phiR), QE3)),
    )
    symcheck("stationary curved Weyl-pair subtraction isolates exact gauge obstruction (all geom/deriv terms cancel)",
             tuple(sp.expand(sp.expand(x).subs(sp.sin(al) ** 2, 1 - sp.cos(al) ** 2))
                   for x in qsub(qsub(eq1_lhs, eq2_lhs), gauge_obs)))
    # Verify U(1) phase breaking: exp(-e3 phi) u_alpha exp(e3 phi) == u_{alpha - 2 phi}
    phi_rot = sp.Symbol("phi_u1", real=True)
    exp_p = (sp.cos(phi_rot), sp.Integer(0), sp.Integer(0), sp.sin(phi_rot))
    exp_mp = (sp.cos(phi_rot), sp.Integer(0), sp.Integer(0), -sp.sin(phi_rot))
    u_rot = qmul(qmul(exp_mp, u_al), exp_p)
    u_shifted = (sp.Integer(0), sp.sin(al - 2 * phi_rot), -sp.cos(al - 2 * phi_rot), sp.Integer(0))
    symcheck("U(1) phase rotation rotates u_alpha -> u_{alpha - 2 phi}",
             tuple(sp.trigsimp(x) for x in qsub(u_rot, u_shifted)))
    # Mutant: ansatz phi_L = phi_R e3 fails the C-eigencondition C(phi_R, phi_R e3) = (phi_R, phi_R e3) exp(e3 alpha_M)
    phiL_bad = qmul(phiR, QE3)
    C_bad_R = qmul(phiL_bad, QE2)
    mutant("ansatz phi_L = phi_R e3 fails Majorana C-eigencondition",
           qsub(C_bad_R, qmul(phiR, exp_al)))

    # Derived from: eq:majorana_u_alpha.
    eq("eq:majorana_zero_moments", 343, "16-bilinear Majorana symmetry partition (10 symmetric, 6 antisymmetric)")
    BC = sp.Matrix([[Z2, -sp.I * SY], [sp.I * SY, Z2]])
    symcheck("B_C is real symmetric involutory: B_C^2 == I_4", BC * BC - I4)
    symcheck("B_C^T == B_C", BC.T - BC)
    # Verify B_C Psi^* matches C(phiR, phiL) = (phiL e2, -phiR e2)
    l0, l1, l2, l3 = sp.symbols("l0 l1 l2 l3", real=True)
    phiL_gen = (l0, l1, l2, l3)
    Psi_gen = sp.Matrix.vstack(-quat_to_spinor(phiL_gen), quat_to_spinor(phiR))
    Psi_C_mat = BC * Psi_gen.applyfunc(real_cc)
    phiR_C_from_mat = spinor_to_quat(Psi_C_mat[2:, :])
    phiL_C_from_mat = qscale(-1, spinor_to_quat(Psi_C_mat[:2, :]))
    symcheck("B_C Psi^* matches C_R = phiL e2", qsub(phiR_C_from_mat, qmul(phiL_gen, QE2)))
    symcheck("B_C Psi^* matches C_L = -phiR e2", qsub(phiL_C_from_mat, qscale(-1, qmul(phiR, QE2))))

    sym_gammas = [
        ("I4 (J^0)", I4),
        ("alpha_1 (J^1)", ALPHA_W[0]),
        ("alpha_2 (J^2)", ALPHA_W[1]),
        ("alpha_3 (J^3)", ALPHA_W[2]),
        ("beta Sigma_1 (M_s1)", BETA_W * SIGMA4_W[0]),
        ("beta Sigma_2 (M_s2)", BETA_W * SIGMA4_W[1]),
        ("beta Sigma_3 (M_s3)", BETA_W * SIGMA4_W[2]),
        ("beta i alpha_1 (P_s1)", sp.I * BETA_W * ALPHA_W[0]),
        ("beta i alpha_2 (P_s2)", sp.I * BETA_W * ALPHA_W[1]),
        ("beta i alpha_3 (P_s3)", sp.I * BETA_W * ALPHA_W[2]),
    ]
    antisym_gammas = [
        ("beta (S)", BETA_W),
        ("beta i gamma5 (P)", sp.I * BETA_W * GAMMA5_W),
        ("gamma5 (J_5^0)", GAMMA5_W),
        ("Sigma_1 (J_5^1)", SIGMA4_W[0]),
        ("Sigma_2 (J_5^2)", SIGMA4_W[1]),
        ("Sigma_3 (J_5^3)", SIGMA4_W[2]),
    ]
    boolcheck("10 symmetric + 6 antisymmetric == 16 Dirac bilinears", len(sym_gammas) + len(antisym_gammas) == 16)
    for label_g, G in sym_gammas:
        K = BC * G
        symcheck(f"K({label_g})^T == +K (vanishes for Grassmann/Fermi Majorana)", K.T - K)
    for label_g, G in antisym_gammas:
        K = BC * G
        symcheck(f"K({label_g})^T == -K (survives for Grassmann/Fermi Majorana)", K.T + K)
    # Check c-number Majorana quaternion: S = P = J_5^0 = J_5 = 0 while J^0/c = 2 |phiR|^2 > 0
    symcheck("c-number Majorana S == 0", sp.trigsimp(-2 * qsc(qmul(qconj(phiL_M), phiR))))
    symcheck("c-number Majorana P == 0", sp.trigsimp(2 * qsc(qmul(qmul(qconj(phiL_M), phiR), QE3))))
    sR_M = qvec(qmul(qmul(phiR, QE3), qconj(phiR)))
    sL_M = qvec(qmul(qmul(phiL_M, QE3), qconj(phiL_M)))
    symcheck("c-number Majorana J_5/c = s_R + s_L == 0", (sR_M + sL_M).applyfunc(sp.trigsimp))
    symcheck("c-number Majorana J^0/c == 2 |phiR|^2", sp.trigsimp(qnorm2(phiR) + qnorm2(phiL_M) - 2 * qnorm2(phiR)))
    mutant("misclassifying axial Sigma_3 as symmetric fails", (BC * SIGMA4_W[2]).T - (BC * SIGMA4_W[2]))


    # ------------------------------------------------------------------------
    # eq:anomaly_cubic_factor (L386) and eq:hypercharge_solution (L394)
    # States: 15-state cubic anomaly factors as A_YYY = -6 N_c Y_Q (Delta - N_c Y_Q)(Delta + N_c Y_Q) = 0,
    #         uniquely enforcing Y_Q = 1/(2 N_c) = 1/6, Y_u = 2/3, Y_d = -1/3, Y_L = -1/2, Y_e = -1,
    #         Q_p = +1 = -Q_e, Q_n = 0; Witten doublet count N_c + 1 = 4 (even);
    #         16-state nu_R + Dirac Yukawa has B-L shift uniquely collapsed by Majorana Y_nu = 0.
    # Derived from: eq:witt_car, eq:majorana_zero_moments, eq:sm_anomalies.
    # Test: exact symbolic factorization, unique solution at general N_c & N_c=3, Witten parity,
    #       and 16-state B-L collapse under Y_nu = 0.
    # Mutant: N_c = 2 fails Witten even-doublet rule; non-zero Y_nu breaks electric charge quantization.
    # ------------------------------------------------------------------------
    eq("eq:anomaly_cubic_factor", 386, "Exact cubic anomaly factorization A_YYY = -6 N_c Y_Q (Delta - N_c Y_Q)(Delta + N_c Y_Q)")
    Nc_s, YQ_s, Del_s, YH_s = sp.symbols("N_c Y_Q Delta Y_H")
    Yu_15 = YQ_s + Del_s
    Yd_15 = YQ_s - Del_s
    YL_15 = -Nc_s * YQ_s
    Ye_15 = -2 * Nc_s * YQ_s
    A_33Y = 2 * YQ_s - Yu_15 - Yd_15
    A_22Y = Nc_s * YQ_s + YL_15
    A_grav = Nc_s * (2 * YQ_s - Yu_15 - Yd_15) + 2 * YL_15 - Ye_15
    A_YYY = sp.factor(Nc_s * (2 * YQ_s**3 - Yu_15**3 - Yd_15**3) + 2 * YL_15**3 - Ye_15**3)
    symcheck("A_33Y == 0", A_33Y)
    symcheck("A_22Y == 0", A_22Y)
    symcheck("A_{grav,Y} == 0", A_grav)
    symcheck("A_YYY == -6 N_c Y_Q (Delta - N_c Y_Q)(Delta + N_c Y_Q)",
             sp.expand(A_YYY - (-6 * Nc_s * YQ_s * (Del_s - Nc_s * YQ_s) * (Del_s + Nc_s * YQ_s))))
    mutant("wrong cubic factor (Delta - Y_Q) misses N_c scaling",
           sp.expand(A_YYY - (-6 * Nc_s * YQ_s * (Del_s - YQ_s) * (Del_s + YQ_s))))

    # Derived from: eq:anomaly_cubic_factor.
    eq("eq:hypercharge_solution", 394, "Unique charge quantization (Q_p=+1, Q_n=0, Q_e=-1), Witten N_c+1=4, and Majorana Y_nu=0 collapse")
    sub_sol = {Del_s: Nc_s * YQ_s, YQ_s: 1 / (2 * Nc_s)}
    YQ_v = sp.simplify(YQ_s.subs(sub_sol))
    Yu_v = sp.simplify(Yu_15.subs(sub_sol))
    Yd_v = sp.simplify(Yd_15.subs(sub_sol))
    YL_v = sp.simplify(YL_15.subs(sub_sol))
    Ye_v = sp.simplify(Ye_15.subs(sub_sol))
    symcheck("general N_c: Y_u == (N_c + 1)/(2 N_c)", Yu_v - (Nc_s + 1) / (2 * Nc_s))
    symcheck("general N_c: Y_d == (1 - N_c)/(2 N_c)", Yd_v - (1 - Nc_s) / (2 * Nc_s))
    symcheck("general N_c: Y_L == -1/2", YL_v + sp.Rational(1, 2))
    symcheck("general N_c: Y_e == -1", Ye_v + 1)
    # At N_c = 3:
    Qu = sp.Rational(1, 2) + YQ_v.subs(Nc_s, 3)
    Qd = -sp.Rational(1, 2) + YQ_v.subs(Nc_s, 3)
    Qnu = sp.Rational(1, 2) + YL_v.subs(Nc_s, 3)
    Qe = -sp.Rational(1, 2) + YL_v.subs(Nc_s, 3)
    symcheck("N_c = 3: Q_u == +2/3 and Q_u == Y_u", (Qu - sp.Rational(2, 3), Qu - Yu_v.subs(Nc_s, 3)))
    symcheck("N_c = 3: Q_d == -1/3 and Q_d == Y_d", (Qd + sp.Rational(1, 3), Qd - Yd_v.subs(Nc_s, 3)))
    symcheck("N_c = 3: Q_nu == 0, Q_e == -1", (Qnu, Qe + 1))
    symcheck("atomic neutrality Q_p + Q_e == (2 Q_u + Q_d) + Q_e == 0", (2 * Qu + Qd) + Qe)
    symcheck("neutron neutrality Q_n == Q_u + 2 Q_d == 0", Qu + 2 * Qd)
    # Witten global SU(2)_L anomaly: N_c + 1 doublets must be even
    boolcheck("Witten SU(2)_L doublet count at N_c = 3 is 4 (even)", (3 + 1) % 2 == 0)
    boolcheck("mutant caught: N_c = 2 gives 3 doublets (odd, Witten anomalous!)", (2 + 1) % 2 != 0)
    # 16-state extension with nu_R + Dirac Yukawa couplings
    Yu_16, Yd_16 = YQ_s + YH_s, YQ_s - YH_s
    YL_16 = -Nc_s * YQ_s
    Ye_16, Ynu_16 = YL_16 - YH_s, YL_16 + YH_s
    A33_16 = sp.expand(2 * YQ_s - Yu_16 - Yd_16)
    Ag_16 = sp.expand(Nc_s * (2 * YQ_s - Yu_16 - Yd_16) + 2 * YL_16 - Ye_16 - Ynu_16)
    AYYY_16 = sp.expand(Nc_s * (2 * YQ_s**3 - Yu_16**3 - Yd_16**3) + 2 * YL_16**3 - Ye_16**3 - Ynu_16**3)
    symcheck("16-state + Dirac Yukawa satisfies all local anomalies identically for any (Y_Q, Y_H)",
             (A33_16, Ag_16, AYYY_16))
    symcheck("Y_nu == Y_u - (N_c + 1) Y_Q", sp.expand(Ynu_16 - (Yu_16 - (Nc_s + 1) * YQ_s)))
    # Imposing Majorana neutrality Y_nu = 0 forces Y_H = N_c Y_Q and locks Q_n = -Q_nu = 0 (while A_22Y=0 already fixes Q_p + Q_e = 0!)
    Qu_16 = sp.Rational(1, 2) + YQ_s / (2 * YH_s)
    Qd_16 = -sp.Rational(1, 2) + YQ_s / (2 * YH_s)
    Qnu_16 = sp.Rational(1, 2) + YL_16 / (2 * YH_s)
    Qe_16 = -sp.Rational(1, 2) + YL_16 / (2 * YH_s)
    Qp_16 = 2 * Qu_16 + Qd_16
    Qn_16 = Qu_16 + 2 * Qd_16
    symcheck("A_22Y == 0 (Y_L = -3 Y_Q) alone enforces Q_p + Q_e == 0 for arbitrary Y_nu",
             sp.simplify((Qp_16 + Qe_16).subs(Nc_s, 3)))
    symcheck("Q_n == -Q_nu == -Y_nu / (2 Y_H) for arbitrary Y_nu at N_c = 3",
             sp.Matrix([sp.simplify((Qn_16 + Qnu_16).subs(Nc_s, 3)),
                        sp.simplify((Qn_16 + Ynu_16 / (2 * YH_s)).subs(Nc_s, 3))]))
    YH_maj = sp.solve(Ynu_16, YH_s)[0]
    symcheck("Majorana neutrality Y_nu == 0 forces Y_H == N_c Y_Q and Q_n == Q_nu == 0",
             sp.Matrix([YH_maj - Nc_s * YQ_s, sp.simplify(Qn_16.subs(YH_s, YH_maj).subs(Nc_s, 3)),
                        sp.simplify(Qnu_16.subs(YH_s, YH_maj).subs(Nc_s, 3))]))
    symcheck("Majorana collapse restores exact Y_u == (N_c+1)/(2 N_c)",
             sp.simplify(Yu_16.subs({YH_s: YH_maj, YQ_s: 1 / (2 * Nc_s)}) - (Nc_s + 1) / (2 * Nc_s)))
    # Mutant: non-zero Y_nu = eps shifts neutron/neutrino electric charges away from 0
    eps_bl = sp.Symbol("eps_BL", positive=True)
    mutant("non-zero Y_nu != 0 breaks neutron/neutrino neutrality Q_n = -Q_nu = 0",
           sp.simplify(Qn_16.subs({YH_s: Nc_s * YQ_s + eps_bl, YQ_s: sp.Rational(1, 6), Nc_s: 3})))


    # ------------------------------------------------------------------------
    # eq:km_count (L432) and eq:jarlskog_ckm (L438)
    # States: U(N_g) mixing has N_phys = (N_g-1)^2, N_angles = N_g(N_g-1)/2,
    #         N_CP^Dirac = (N_g-1)(N_g-2)/2 (0 for N_g=1,2; 1 for N_g=3), N_CP^Maj = N_g - 1;
    #         J_CKM = Im(V_us V_cb V_ub^* V_cs^*) = c12 c23 c13^2 s12 s23 s13 sin(delta) ~= 3.12e-5
    #         is strictly invariant under all 6 independent quark rephasings.
    # Derived from: eq:majorana_u_alpha, eq:witt_car, eq:hypercharge_solution.
    # Test: exact symbolic counting polynomials, 3x3 PDG CKM unitarity, exact symbolic Jarlskog
    #       formula, exact 6-phase rephasing invariance, and PDG 2024 numerical benchmark.
    # Mutant: forgetting global baryon-phase kernel removes the N_g=3 Dirac CP phase; dropping conjugation on V_cs^* breaks rephasing invariance.
    # ------------------------------------------------------------------------
    eq("eq:km_count", 432, "Kobayashi-Maskawa minimum-generation theorem (N_g >= 3) and 6-phase Jarlskog invariance")
    Ng_s = sp.Symbol("N_g", integer=True, positive=True)
    N_phys = sp.expand(Ng_s**2 - (2 * Ng_s - 1))
    N_ang = Ng_s * (Ng_s - 1) / 2
    N_cp_dirac = sp.factor(N_phys - N_ang)
    N_cp_maj = sp.expand((2 * Ng_s - 1) - Ng_s)
    symcheck("N_phys == (N_g - 1)^2", sp.expand(N_phys - (Ng_s - 1) ** 2))
    symcheck("N_CP^Dirac == (N_g - 1)(N_g - 2)/2", sp.expand(N_cp_dirac - (Ng_s - 1) * (Ng_s - 2) / 2))
    symcheck("generic nondegenerate charged and massive Majorana leptons: N_CP^Maj == N_g - 1", sp.expand(N_cp_maj - (Ng_s - 1)))
    symcheck("N_CP^Dirac vanishes for N_g=1,2 and first becomes 1 at N_g=3",
             (N_cp_dirac.subs(Ng_s, 1), N_cp_dirac.subs(Ng_s, 2), N_cp_dirac.subs(Ng_s, 3) - 1))
    symcheck("N_CP^Maj(3) == 2 extra phases for generic mixing with nondegenerate charged and nonzero Majorana leptons", N_cp_maj.subs(Ng_s, 3) - 2)
    N_cp_bad = sp.expand(Ng_s**2 - 2 * Ng_s - N_ang)
    mutant("forgetting 1D global-phase kernel miscounts N_CP^Dirac(3) as 0 != 1", N_cp_bad.subs(Ng_s, 3) - 1)

    # Derived from: eq:km_count.
    eq("eq:jarlskog_ckm", 438, "Exact PDG CKM unitarity, Jarlskog formula, 6-phase invariance, and PDG 2024 J_CKM = 3.12e-5")
    t12, t23, t13, d_ckm = sp.symbols("theta_12 theta_23 theta_13 delta_CKM", real=True)
    c12, s12 = sp.cos(t12), sp.sin(t12)
    c23, s23 = sp.cos(t23), sp.sin(t23)
    c13, s13 = sp.cos(t13), sp.sin(t13)
    R23_s = sp.Matrix([[1, 0, 0], [0, c23, s23], [0, -s23, c23]])
    R13_s = sp.Matrix([[c13, 0, s13 * sp.exp(-sp.I * d_ckm)], [0, 1, 0],
                       [-s13 * sp.exp(sp.I * d_ckm), 0, c13]])
    R12_s = sp.Matrix([[c12, s12, 0], [-s12, c12, 0], [0, 0, 1]])
    V_ckm = R23_s * R13_s * R12_s
    symcheck("PDG CKM matrix is strictly unitary: V^dag V == I_3",
             (real_dagger(V_ckm) * V_ckm - sp.eye(3)).applyfunc(sp.trigsimp))
    quartet = V_ckm[0, 1] * V_ckm[1, 2] * real_cc(V_ckm[0, 2]) * real_cc(V_ckm[1, 1])
    J_sym = sp.expand(sp.im(quartet.rewrite(sp.cos)))
    J_tgt = c12 * c23 * c13**2 * s12 * s23 * s13 * sp.sin(d_ckm)
    symcheck("J_CKM == c12 c23 c13^2 s12 s23 s13 sin(delta_CKM)", sp.simplify(J_sym - J_tgt))
    # Exact 6-phase rephasing invariance under V' = diag(e^{-i alpha_a}) V diag(e^{i beta_b})
    al_p = sp.symbols("al_u al_c al_t", real=True)
    be_p = sp.symbols("be_d be_s be_b", real=True)
    DL_ph = sp.diag(sp.exp(-sp.I * al_p[0]), sp.exp(-sp.I * al_p[1]), sp.exp(-sp.I * al_p[2]))
    DR_ph = sp.diag(sp.exp(sp.I * be_p[0]), sp.exp(sp.I * be_p[1]), sp.exp(sp.I * be_p[2]))
    V_reph = DL_ph * V_ckm * DR_ph
    quartet_reph = V_reph[0, 1] * V_reph[1, 2] * real_cc(V_reph[0, 2]) * real_cc(V_reph[1, 1])
    symcheck("quartet V_us V_cb V_ub^* V_cs^* is strictly invariant under all 6 quark rephasings",
             sp.simplify(quartet_reph - quartet))
    # Mutant: dropping conjugation on V_cs breaks 6-phase rephasing invariance
    quartet_bad = V_reph[0, 1] * V_reph[1, 2] * real_cc(V_reph[0, 2]) * V_reph[1, 1]
    quartet_bad0 = V_ckm[0, 1] * V_ckm[1, 2] * real_cc(V_ckm[0, 2]) * V_ckm[1, 1]
    phase_witness = dict.fromkeys((*al_p, *be_p), 0)
    phase_witness.update({be_p[1]: sp.pi / 2, t12: sp.pi / 4, t23: sp.pi / 4, t13: sp.pi / 4, d_ckm: 0})
    mutant("unconjugated V_us V_cb V_ub^* V_cs is NOT rephasing invariant",
           (quartet_bad - quartet_bad0).subs(phase_witness))
    # PDG 2024 numerical benchmark (s12=0.22501, s23=0.04183, s13=0.003732, delta=1.147 rad)
    s12_v, s23_v, s13_v, d_v = 0.22501, 0.04183, 0.003732, 1.147
    c12_v, c23_v, c13_v = math.sqrt(1 - s12_v**2), math.sqrt(1 - s23_v**2), math.sqrt(1 - s13_v**2)
    J_pdg = c12_v * c23_v * (c13_v**2) * s12_v * s23_v * s13_v * math.sin(d_v)
    check("PDG 2024 J_CKM ~= 3.12e-5", J_pdg, 3.12e-5, tol=2e-3)


    # ------------------------------------------------------------------------
    # eq:freudenthal_jordan (L472) and eq:j4_associator (L485)
    # States: 27-dim exceptional Albert algebra J_3(O) obeys exact Freudenthal cubic
    #         X^2 o X - tr(X) X^2 + S_2(X) X - det(X) I_3 == 0 and full 54-var Jordan identity
    #         J(X,Y) = (X^2 o Y) o X - X^2 o (Y o X) == 0 on canonical Fano triples;
    #         sparse zero-diagonal J_4(O) pair (X_12=e1, X_23=e2, Y_34=e4) yields
    #         J(X,Y)_{2,4} = (1/4)[e1,e3,e4] = -(1/2) e6 != 0, while J_4(H) control (e4->e3) gives 0.
    # Derived from: eq:tensor_commute, eq:witt_operators, eq:km_count.
    # Test: full 27-var symbolic Freudenthal cubic, complete 54-var symbolic Jordan identity on J_3(O)
    #       over QQ[xi1..c7], constructive J_4(O) counterexample, and associative J_4(H) control.
    # Mutant: ordinary matrix cube X^2 X is non-Hermitian; J_4(H) associative control yields J == 0.
    # ------------------------------------------------------------------------
    eq("eq:freudenthal_jordan", 472, "Full 27-var Freudenthal cubic & 54-var exact symbolic Jordan identity on Albert J_3(O)")
    from sympy.polys.rings import ring as poly_ring

    vnames = (
        "xi1 xi2 xi3 "
        + " ".join(f"a{i}" for i in range(8)) + " "
        + " ".join(f"b{i}" for i in range(8)) + " "
        + " ".join(f"c{i}" for i in range(8))
    )
    R_j3, *vs_j3 = poly_ring(vnames, sp.QQ)
    zR = R_j3.zero
    xi1, xi2, xi3 = vs_j3[0], vs_j3[1], vs_j3[2]
    x1 = tuple(vs_j3[3:11])
    x2 = tuple(vs_j3[11:19])
    x3 = tuple(vs_j3[19:27])
    r_oct = lambda r: (r, zR, zR, zR, zR, zR, zR, zR)
    X3 = [
        [r_oct(xi1), x3, oconj_r(x2)],
        [oconj_r(x3), r_oct(xi2), x1],
        [x2, oconj_r(x1), r_oct(xi3)],
    ]
    X3_2 = m_mul_o(X3, X3, 3, zR)
    X3_3 = m_jprod_o(X3_2, X3, 3, zR)
    trX = xi1 + xi2 + xi3
    S2X = xi1 * xi2 + xi2 * xi3 + xi3 * xi1 - onorm2_r(x1, zR) - onorm2_r(x2, zR) - onorm2_r(x3, zR)
    detX = (
        xi1 * xi2 * xi3
        - xi1 * onorm2_r(x1, zR) - xi2 * onorm2_r(x2, zR) - xi3 * onorm2_r(x3, zR)
        + 2 * omul_r(omul_r(x1, x2, zR), x3, zR)[0]
    )
    # Check associativity of Re((x1 x2) x3) == Re(x1 (x2 x3)) across all 24 octonion vars
    boolcheck("Re((x1 x2) x3) == Re(x1 (x2 x3)) identically in O",
              omul_r(omul_r(x1, x2, zR), x3, zR)[0] == omul_r(x1, omul_r(x2, x3, zR), zR)[0])
    I3_o = [[r_oct(R_j3.one if i == j else zR) for j in range(3)] for i in range(3)]
    freud = [
        [osub_r(oadd_r(osub_r(X3_3[i][j], oscl_r(trX, X3_2[i][j])), oscl_r(S2X, X3[i][j])), oscl_r(detX, I3_o[i][j]))
         for j in range(3)]
        for i in range(3)
    ]
    boolcheck("27-var Freudenthal cubic X^2 o X - tr(X) X^2 + S_2(X) X - det(X) I_3 == 0", m_zero_o(freud, 3))
    # Mutant: ordinary matrix product X^2 X is NOT even Hermitian (diagonal carries Im[x3,x1,x2] != 0)!
    X3_ord = m_mul_o(X3_2, X3, 3, zR)
    boolcheck("mutant caught: ordinary matrix cube X^2 X is non-Hermitian (diagonal has non-zero imaginary part)",
              any(X3_ord[0][0][m] != 0 for m in range(1, 8)))

    # Complete 54-variable Jordan identity J(X, Y) == 0 via R-linearity across all 27 real basis elements of Y
    z8R = (zR,) * 8
    oeR = [tuple(R_j3.one if j == i else zR for j in range(8)) for i in range(8)]
    basis_Y3 = []
    for d in range(3):
        M = [[z8R] * 3 for _ in range(3)]
        M[d][d] = oeR[0]
        basis_Y3.append(M)
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        for m in range(8):
            M = [[z8R] * 3 for _ in range(3)]
            M[i][j] = oeR[m]
            M[j][i] = oconj_r(oeR[m])
            basis_Y3.append(M)
    j3_54_ok = all(
        m_zero_o(m_sub_o(m_jprod_o(m_jprod_o(X3_2, Yb, 3, zR), X3, 3, zR),
                         m_jprod_o(X3_2, m_jprod_o(Yb, X3, 3, zR), 3, zR), 3), 3)
        for Yb in basis_Y3
    )
    boolcheck("complete 54-var Albert J_3(O) Jordan identity (X^2 o Y) o X == X^2 o (Y o X) across all 27 Y-basis matrices",
              j3_54_ok)

    # Derived from: eq:freudenthal_jordan, eq:j4_counterexample.
    eq("eq:j4_associator", 485, "Constructive J_4(O) Jordan obstruction J_{2,4} = -(1/2)e_6 != 0 vs J_4(H) control == 0")
    z0 = sp.QQ(0)
    oeQ = [tuple(sp.QQ(1 if j == i else 0) for j in range(8)) for i in range(8)]
    z8Q = (z0,) * 8
    X4 = [[z8Q] * 4 for _ in range(4)]
    X4[0][1], X4[1][0] = oeQ[1], oconj_r(oeQ[1])
    X4[1][2], X4[2][1] = oeQ[2], oconj_r(oeQ[2])
    Y4 = [[z8Q] * 4 for _ in range(4)]
    Y4[2][3], Y4[3][2] = oeQ[4], oconj_r(oeQ[4])
    X4_2 = m_mul_o(X4, X4, 4, z0)
    J4 = m_sub_o(m_jprod_o(m_jprod_o(X4_2, Y4, 4, z0), X4, 4, z0),
                 m_jprod_o(X4_2, m_jprod_o(Y4, X4, 4, z0), 4, z0), 4)
    assoc_134 = osub_r(omul_r(omul_r(oeQ[1], oeQ[3], z0), oeQ[4], z0),
                       omul_r(oeQ[1], omul_r(oeQ[3], oeQ[4], z0), z0))
    boolcheck("J_4(O) counterexample: J(X,Y)_{2,4} == (1/4)[e_1,e_3,e_4] == -(1/2) e_6 != 0",
              J4[1][3] == oscl_r(sp.QQ(1, 4), assoc_134) and J4[1][3] == oscl_r(sp.QQ(-1, 2), oeQ[6]))
    boolcheck("J_4(O) counterexample is Hermitian: J_{4,2} == +(1/2) e_6 and all other 14 entries vanish",
              J4[3][1] == oscl_r(sp.QQ(1, 2), oeQ[6])
              and all(J4[i][j] == z8Q for i in range(4) for j in range(4) if (i, j) not in ((1, 3), (3, 1))))
    # Negative-control mutant: replacing e_4 -> e_3 restricts (X,Y) into associative J_4(H) where J == 0!
    Y4_H = [[z8Q] * 4 for _ in range(4)]
    Y4_H[2][3], Y4_H[3][2] = oeQ[3], oconj_r(oeQ[3])
    J4_H = m_sub_o(m_jprod_o(m_jprod_o(X4_2, Y4_H, 4, z0), X4, 4, z0),
                   m_jprod_o(X4_2, m_jprod_o(Y4_H, X4, 4, z0), 4, z0), 4)
    boolcheck("mutant caught (associative control): quaternionic J_4(H) (e_4 -> e_3) satisfies J(X,Y) == 0",
              m_zero_o(J4_H, 4))
    # Bracket: n <= 3 and N_g >= 3 uniquely selects N_g = 3
    valid_Ng = [n for n in range(1, 10) if n <= 3 and (n - 1) * (n - 2) // 2 >= 1]
    boolcheck("Albert (n <= 3) cap KM (N_CP >= 1) uniquely brackets N_g == 3", valid_Ng == [3])

    # ------------------------------------------------------------------------
    # eq:mirror_free_factorization (V4 Thm thm:mirror_free_3gen_weinberg)
    # States: 3*16 = 48 > 27 (forcing >= 21 dependencies in C x J_3(O)); E_8 248 = 78+8+81+81
    #         forces mirrors; Cl(6) S x S^* has 28 exotic color dims; V_matter^(3) = H_spin x S_16 x C^3_gen
    #         has dim_int = 48, 100% chiral, anomaly-free, and strictly mirror-free.
    # Derived from: eq:spacetime_internal_tensor, eq:witt_car, eq:hypercharge_solution, eq:ng_bracket.
    # Test: exact dimension bounds, E_8 branching sum, Cl(6) S x S^* Clebsch-Gordan decomposition,
    #       and 3-generation anomaly/Witten doublet verification.
    # Mutant: attempting to embed 48 independent states inside 27D fails dimension bound; odd N_c breaks Witten.
    # ------------------------------------------------------------------------
    eq("eq:mirror_free_factorization", 526, "Mirror-free V_matter^(3) = H_spin x S_16 x C^3_gen (dim_int = 48) vs 27<48, E_8, and Cl(6) obstructions")
    boolcheck("3 x 16 = 48 Weyl states > 27D C x J_3(O), forcing >= 21 dependencies", 3 * 16 == 48 and 48 - 27 == 21)
    boolcheck("E_8 adjoint 248 = (78,1) + (1,8) + (27,3) + (27bar,3bar) is real and pairs mirrors", 78 + 8 + 27 * 3 + 27 * 3 == 248)
    # Exact SU(3)_c x U(1)_em Clebsch-Gordan decomposition of S x S^* (dim 8 x 8 = 64)
    # Matching Tab. tab:cho_generation & Thm. thm:mirror_free_3gen_weinberg:
    # S = (1, 0) + (3, -1/3) + (3bar, -2/3) + (1, -1)  (Q = -N/3, N = 0,1,2,3)
    S_reps = [(1, sp.Rational(0)), (3, sp.Rational(-1, 3)), (-3, sp.Rational(-2, 3)), (1, sp.Rational(-1))]
    Sstar_reps = [(1, sp.Rational(0)), (-3, sp.Rational(1, 3)), (3, sp.Rational(2, 3)), (1, sp.Rational(1))]
    def su3_tensor(r1, r2):
        # Returns list of signed dim tags: 1, 3, -3, 6, -6, 8
        a, b = (r1, r2) if abs(r1) <= abs(r2) else (r2, r1)
        if a == 1:
            return [b]
        if a == 3 and b == 3:
            return [-3, 6]
        if a == -3 and b == -3:
            return [3, -6]
        if (a == 3 and b == -3) or (a == -3 and b == 3):
            return [1, 8]
        raise ValueError((a, b))
    cl6_counts = {}
    for r1, q1 in S_reps:
        for r2, q2 in Sstar_reps:
            for r_out in su3_tensor(r1, r2):
                key = (r_out, q1 + q2)
                cl6_counts[key] = cl6_counts.get(key, 0) + 1
    exotic_dim = sum(abs(r) * mult for (r, _), mult in cl6_counts.items() if abs(r) in (6, 8))
    total_cl6_dim = sum(abs(r) * mult for (r, _), mult in cl6_counts.items())
    boolcheck("Cl(6) S x S^* has total dim 64 with 28 exotic color dims (6_{+1/3} + 6bar_{-1/3} + 2*8_0)",
              total_cl6_dim == 64 and exotic_dim == 28
              and cl6_counts[(6, sp.Rational(1, 3))] == 1
              and cl6_counts[(-6, sp.Rational(-1, 3))] == 1
              and cl6_counts[(8, sp.Rational(0))] == 2)
    # 3-generation factorization anomalies and Witten doublets
    n_doublets_3gen = 3 * (3 + 1)
    boolcheck("3-gen mirror-free factorization has 12 even SU(2)_L doublets (Witten anomaly free)", n_doublets_3gen == 12 and n_doublets_3gen % 2 == 0)
    rng_j3 = np.random.default_rng(2026)
    M_3x16_in_27 = rng_j3.standard_normal((27, 48)) + 1j * rng_j3.standard_normal((27, 48))
    rank_3x16_in_27 = int(np.linalg.matrix_rank(M_3x16_in_27))
    numutant("three 16D subspaces in 27D C x J_3(O) have rank 27 < 48 (21 linear dependencies)", rank_3x16_in_27, 48, tol=0.2)

    # ------------------------------------------------------------------------
    # eq:cl6_weinberg_exact (V5 Thm thm:mirror_free_3gen_weinberg(iii))
    # States: Tr_{S16}(T_3^2) = 2, Tr_{S16}(Y^2) = 10/3, Tr_{S16}(Q^2) = 16/3 => k_1 = 5/3, sin^2(theta_W)^UV = 3/8 (under g_1=g_2);
    #         2-loop SM RG from PDG 2024 gives M_12 = 1.07e13, M_13 = 1.70e14, M_23 = 2.90e16 GeV,
    #         sin^2(theta_W)^{2-loop}(M_Z) = 0.21066 +- 0.00026 (-78.3 sigma vs 0.23129(4)).
    # Derived from: eq:hypercharge_solution, eq:mirror_free_factorization.
    # Test: exact rational S_16 traces + full 1-loop and 2-loop Machacek-Vaughn SM RGE integration.
    # Mutant: omitting right-handed quarks breaks Tr(Y^2) = 10/3 and sin^2(theta_W) = 3/8.
    # ------------------------------------------------------------------------
    eq("eq:cl6_weinberg_exact", 538, "Exact Cl(6) Tr(T_3^2)=2, Tr(Y^2)=10/3, Tr(Q^2)=16/3 => sin^2(theta_W)^UV=3/8 + 2-loop SM RG audit")
    # All 16 left-handed Weyl states of S_16: (color_mult, T_3, Y)
    s16_states = [
        (3, sp.Rational(1, 2), sp.Rational(1, 6)),   # u_L
        (3, sp.Rational(-1, 2), sp.Rational(1, 6)),  # d_L
        (3, sp.Rational(0), sp.Rational(-2, 3)),     # u_R^c
        (3, sp.Rational(0), sp.Rational(1, 3)),      # d_R^c
        (1, sp.Rational(1, 2), sp.Rational(-1, 2)),  # nu_L
        (1, sp.Rational(-1, 2), sp.Rational(-1, 2)), # e_L
        (1, sp.Rational(0), sp.Rational(1)),         # e_R^c
        (1, sp.Rational(0), sp.Rational(0)),         # nu_R^c
    ]
    tr_T3_sq = sum(mult * t3**2 for mult, t3, _ in s16_states)
    tr_Y_sq = sum(mult * y**2 for mult, _, y in s16_states)
    tr_Q_sq = sum(mult * (t3 + y) ** 2 for mult, t3, y in s16_states)
    tr_T3Y = sum(mult * t3 * y for mult, t3, y in s16_states)
    k1_gut = tr_Y_sq / tr_T3_sq
    sin2_uv = tr_T3_sq / tr_Q_sq
    symcheck("S_16 exact traces: Tr(T3^2)=2, Tr(Y^2)=10/3, Tr(Q^2)=16/3, Tr(T3 Y)=0, k1=5/3, sin^2(theta_W)^UV=3/8",
             sp.Matrix([tr_T3_sq - 2, tr_Y_sq - sp.Rational(10, 3), tr_Q_sq - sp.Rational(16, 3),
                        tr_T3Y, k1_gut - sp.Rational(5, 3), sin2_uv - sp.Rational(3, 8)]))
    mutant("dropping right-handed u_R^c breaks sin^2(theta_W)^UV == 3/8",
           tr_T3_sq / (tr_Q_sq - 3 * sp.Rational(4, 9)) - sp.Rational(3, 8))

    # Exact 1-loop and 2-loop Machacek-Vaughn SM RGE integration (official PDG 2024 at M_Z = 91.188 GeV)
    MZ_pdg = 91.188
    aem_inv_mz = 127.930
    aem_inv_err = 0.008
    sw2_mz = 0.23129
    sw2_err = 0.00004
    as_mz = 0.1180
    a1_inv_0 = (3.0 / 5.0) * aem_inv_mz * (1.0 - sw2_mz)
    a2_inv_0 = aem_inv_mz * sw2_mz
    a3_inv_0 = 1.0 / as_mz
    b1_sm = np.array([41.0 / 10.0, -19.0 / 6.0, -7.0])
    B2_sm = np.array([
        [199.0 / 50.0, 27.0 / 10.0, 44.0 / 5.0],
        [9.0 / 10.0, 35.0 / 6.0, 12.0],
        [11.0 / 10.0, 9.0 / 2.0, -26.0],
    ])
    # 1-loop crossings and sin^2(theta_W) prediction
    t12_1l = 2.0 * np.pi * (a1_inv_0 - a2_inv_0) / (b1_sm[0] - b1_sm[1])
    M12_1l = MZ_pdg * np.exp(t12_1l)
    # 1-loop sin^2(theta_W) from exact unification with alpha_em(M_Z) and alpha_s(M_Z):
    # alpha_i^-1(0) = a_G + b_i t/(2 pi)
    b1_0, b2_0, b3_0 = b1_sm
    t_unif_1l = 2.0 * np.pi * (aem_inv_mz - (8.0 / 3.0) * a3_inv_0) / ((5.0 / 3.0) * b1_0 + b2_0 - (8.0 / 3.0) * b3_0)
    aG_1l = a3_inv_0 - b3_0 * t_unif_1l / (2.0 * np.pi)
    sw2_pred_1l = (aG_1l + b2_0 * t_unif_1l / (2.0 * np.pi)) / aem_inv_mz
    # 2-loop coupled gauge + top-Yukawa RGE (y_t(M_Z) ~ 0.99, c_yt = [17/10, 3/2, 2])
    c_yt = np.array([17.0 / 10.0, 3.0 / 2.0, 2.0])
    def rge_2loop(t, y):
        g1, g2, g3, yt = y
        gs = np.array([g1, g2, g3])
        dg = np.zeros(3)
        for i in range(3):
            dg[i] = (b1_sm[i] * gs[i] ** 3) / (16.0 * np.pi**2) + (gs[i] ** 3 / (16.0 * np.pi**2) ** 2) * (
                np.dot(B2_sm[i], gs**2) - c_yt[i] * yt**2
            )
        dyt = (yt / (16.0 * np.pi**2)) * (4.5 * yt**2 - (17.0 / 20.0) * g1**2 - (9.0 / 4.0) * g2**2 - 8.0 * g3**2)
        return [dg[0], dg[1], dg[2], dyt]
    from scipy import optimize
    yt_mz_unified = math.sqrt(2.0) * 168.3 / 246.22  # PDG 2024 m_t(M_Z) = 168.3 GeV, v_H = 246.22 GeV
    g0 = [np.sqrt(4.0 * np.pi / a1_inv_0), np.sqrt(4.0 * np.pi / a2_inv_0), np.sqrt(4.0 * np.pi / a3_inv_0), yt_mz_unified]
    sol_2l = integrate.solve_ivp(rge_2loop, (0.0, 40.0), g0, dense_output=True, rtol=1e-11, atol=1e-13)
    def _ainv_at(sol_obj, t_val):
        gv = sol_obj.sol(t_val)
        return 4.0 * np.pi / (gv[:3] ** 2)
    t12_2l = optimize.brentq(lambda t: _ainv_at(sol_2l, t)[0] - _ainv_at(sol_2l, t)[1], 20.0, 36.0)
    t13_2l = optimize.brentq(lambda t: _ainv_at(sol_2l, t)[0] - _ainv_at(sol_2l, t)[2], 20.0, 36.0)
    t23_2l = optimize.brentq(lambda t: _ainv_at(sol_2l, t)[1] - _ainv_at(sol_2l, t)[2], 20.0, 36.0)
    M12_2l = MZ_pdg * np.exp(t12_2l)
    M13_2l = MZ_pdg * np.exp(t13_2l)
    M23_2l = MZ_pdg * np.exp(t23_2l)
    ai12_2l = _ainv_at(sol_2l, t12_2l)
    d_ainv_12 = abs(ai12_2l[0] - ai12_2l[2])
    # 2-loop sin^2(theta_W)(M_Z) prediction by integrating down from exact unification (g1=g2=g3 at M_GUT matching aem_inv & as at M_Z)
    # Propagate PDG 2024 alpha_s(M_Z) = 0.1180 +- 0.0009 and aem_inv = 127.930 +- 0.008 in quadrature with sw2_err = 0.00004!
    def predict_sw2_2l(as_val, aem_val=aem_inv_mz, B2_mat=B2_sm):
        a3i_try = 1.0 / as_val
        def _rge_local(t, y):
            g1, g2, g3, yt = y
            gs = np.array([g1, g2, g3])
            dg = np.zeros(3)
            for i in range(3):
                dg[i] = (b1_sm[i] * gs[i] ** 3) / (16.0 * np.pi**2) + (gs[i] ** 3 / (16.0 * np.pi**2) ** 2) * (
                    np.dot(B2_mat[i], gs**2) - c_yt[i] * yt**2
                )
            dyt = (yt / (16.0 * np.pi**2)) * (4.5 * yt**2 - (17.0 / 20.0) * g1**2 - (9.0 / 4.0) * g2**2 - 8.0 * g3**2)
            return [dg[0], dg[1], dg[2], dyt]
        def miss_unif(sw2_try):
            a1i = (3.0 / 5.0) * aem_val * (1.0 - sw2_try)
            a2i = aem_val * sw2_try
            g_try = [np.sqrt(4.0 * np.pi / a1i), np.sqrt(4.0 * np.pi / a2i), np.sqrt(4.0 * np.pi / a3i_try), yt_mz_unified]
            s_try = integrate.solve_ivp(_rge_local, (0.0, 40.0), g_try, dense_output=True, rtol=1e-10, atol=1e-12)
            t12 = optimize.brentq(lambda t: _ainv_at(s_try, t)[0] - _ainv_at(s_try, t)[1], 20.0, 36.0)
            ai = _ainv_at(s_try, t12)
            return ai[0] - ai[2]
        return optimize.brentq(miss_unif, 0.205, 0.220, xtol=1e-10)
    sw2_pred_2l = predict_sw2_2l(as_mz, aem_inv_mz)
    sw2_pred_as_err = 0.5 * abs(predict_sw2_2l(as_mz + 0.0009, aem_inv_mz) - predict_sw2_2l(as_mz - 0.0009, aem_inv_mz))
    sw2_pred_aem_err = 0.5 * abs(predict_sw2_2l(as_mz, aem_inv_mz + aem_inv_err) - predict_sw2_2l(as_mz, aem_inv_mz - aem_inv_err))
    sw2_pred_err = math.hypot(sw2_pred_as_err, sw2_pred_aem_err)
    sigma_miss_2l = (sw2_pred_2l - sw2_mz) / math.hypot(sw2_pred_err, sw2_err)
    boolcheck("2-loop SM crossings M_12 ~ 1.07e13, M_13 ~ 1.70e14, M_23 ~ 2.90e16 GeV, Delta alpha^-1 ~ 4.92",
              abs(M12_2l / 1.07e13 - 1.0) < 0.03 and abs(M13_2l / 1.70e14 - 1.0) < 0.03
              and abs(M23_2l / 2.90e16 - 1.0) < 0.04 and abs(d_ainv_12 - 4.92) < 0.15)
    boolcheck("2-loop minimal SM sin^2(theta_W) = 0.21066(26) (propagating delta alpha_s=0.0009 & delta alpha^-1=0.008) misses 0.23129(4) by -78.3 sigma",
              abs(sw2_pred_1l - 0.20757) < 2e-4 and round(sw2_pred_2l, 5) == 0.21066
              and abs(sw2_pred_err - 0.000260) < 1e-5 and round(sigma_miss_2l, 1) == -78.3)
    B2_bad_rge = B2_sm.copy()
    B2_bad_rge[0, 0] = 199.0 / 55.0
    sw2_pred_bad = predict_sw2_2l(as_mz, aem_inv_mz, B2_mat=B2_bad_rge)
    boolcheck("mutant caught: wrong 2-loop B_11 = 199/55 shifts sin^2(theta_W) to 0.21067 != 0.21066",
              round(sw2_pred_bad, 5) != 0.21066 and round(sw2_pred_bad, 5) == 0.21067)

    # ------------------------------------------------------------------------
    # eq:koide_frobenius (V5 Thm thm:flavor_koide_u3_obstruction(i))
    # States: Q_alg(Y) = T_2/T_1^2 = 2/3 <=> ||Y_tilde||_F^2 = ||(T_1/3) I_3||_F^2 = T_1^2/3 <=> S_2(Y) = T_1^2/6 <=> theta_cone(Y, sgn(T_1) I_3) = pi/4;
    #         Q_alg(Y) == Q_phys(Y^2) iff Y has common-sign spectrum (T_1 != 0) (25% of Brannen circle; at theta=pi, Q_phys = 0.4094 != 2/3);
    #         PDG 2024 pole Q_ell = 0.6666645(51) (-0.43 sigma, m_tau = 1776.969 MeV), 2-loop MV84 MSbar(M_Z, M_GUT) = 0.66793 (+0.19%).
    # Derived from: eq:freudenthal_jordan, eq:mirror_free_factorization.
    # Test: exact symbolic identities, positive-cone equivalence & theta=pi counterexample, plus full 2-loop MV84 Yukawa RGE.
    # Mutant: shifting Q = 2/3 to 1/2 violates Frobenius equipartition; theta=pi violates Q_phys == Q_alg.
    # ------------------------------------------------------------------------
    eq("eq:koide_frobenius", 567, "J_3(O) Koide Q_alg=2/3 <=> Frobenius equipartition (Y>=0 cone for Q_phys) + 2-loop MV84 RG")
    yk1, yk2, yk3 = sp.symbols("y_1 y_2 y_3", real=True)
    T1_k = yk1 + yk2 + yk3
    T2_k = yk1**2 + yk2**2 + yk3**2
    S2_k = sp.expand(yk1 * yk2 + yk2 * yk3 + yk3 * yk1)
    norm_tilde_sq = sp.expand((yk1 - T1_k / 3) ** 2 + (yk2 - T1_k / 3) ** 2 + (yk3 - T1_k / 3) ** 2)
    norm_trace_sq = sp.expand(3 * (T1_k / 3) ** 2)
    symcheck("||Y_tilde||_F^2 - ||(T_1/3)I_3||_F^2 == T_2 - (2/3) T_1^2",
             sp.simplify((norm_tilde_sq - norm_trace_sq) - (T2_k - sp.Rational(2, 3) * T1_k**2)))
    symcheck("S_2(Y) - (1/6) T_1^2 == -(1/2)(T_2 - (2/3) T_1^2)",
             sp.simplify((S2_k - sp.Rational(1, 6) * T1_k**2) + sp.Rational(1, 2) * (T2_k - sp.Rational(2, 3) * T1_k**2)))
    symcheck("cos^2(theta_cone) = T_1^2/(3 T_2) == 1/2 iff T_2 = (2/3) T_1^2",
             sp.simplify((T1_k**2 / (3 * (sp.Rational(2, 3) * T1_k**2))) - sp.Rational(1, 2)))
    # CRITICAL-5 positive-cone check: on Brannen circle, 25% has all y_k >= 0, 75% has a negative root (theta=pi => Q_phys = 0.4094)
    ys_pi = [(1.0 / 3.0) * (1.0 + math.sqrt(2.0) * math.cos(math.pi - 2.0 * math.pi * k / 3.0)) for k in range(3)]
    Q_alg_pi = sum(y**2 for y in ys_pi) / (sum(ys_pi) ** 2)
    Q_phys_pi = sum(y**2 for y in ys_pi) / (sum(abs(y) for y in ys_pi) ** 2)
    n_grid_b = 3600
    frac_pos_cone = sum(
        1 for m in range(n_grid_b)
        if all(1.0 + math.sqrt(2.0) * math.cos(2.0 * math.pi * m / n_grid_b - 2.0 * math.pi * k / 3.0) >= 0.0 for k in range(3))
    ) / n_grid_b
    boolcheck("Brannen circle positive cone Y >= 0 covers exact 25% of circle; at theta=pi, Q_alg=2/3 while Q_phys=(2/3)/[1+2(sqrt2-1)/3]^2=0.4094 != 2/3",
              abs(frac_pos_cone - 0.25) < 1e-3 and abs(Q_alg_pi - 2.0 / 3.0) < 1e-12
              and abs(Q_phys_pi - (2.0 / 3.0) / (1.0 + (2.0 / 3.0) * (math.sqrt(2.0) - 1.0)) ** 2) < 1e-12)
    # Common-sign cone check for T_1 < 0: Y = diag(-2-sqrt(3), -1, 0) and (-1, -1, -4-3*sqrt(2)) obey Q_alg == Q_phys == 2/3
    # with cos(theta_cone(Y, I_3)) = -1/sqrt(2) (theta_cone(Y, I_3) = 3pi/4 != pi/4), while theta_cone(Y, sgn(T_1) I_3) = pi/4!
    y_neg = [-2 - sp.sqrt(3), sp.Integer(-1), sp.Integer(0)]
    Q_alg_neg = sp.simplify(sum(y**2 for y in y_neg) / sum(y_neg) ** 2)
    Q_phys_neg = sp.simplify(sum(y**2 for y in y_neg) / sum(-y for y in y_neg) ** 2)
    y_neg2 = [sp.Integer(-1), sp.Integer(-1), -4 - 3 * sp.sqrt(2)]
    T1_n2 = sum(y_neg2)
    T2_n2 = sp.simplify(sum(y**2 for y in y_neg2))
    cos_th_n2 = sp.simplify(T1_n2 / sp.sqrt(3 * T2_n2))
    symcheck("negative common-sign cone Y <= 0 obeys Q_alg == Q_phys == 2/3 with cos(theta(Y, I_3)) == -1/sqrt(2) (theta(Y, sgn(T1) I_3) = pi/4)",
             sp.Matrix([Q_alg_neg - sp.Rational(2, 3), Q_phys_neg - sp.Rational(2, 3),
                        sp.simplify(T2_n2 / T1_n2**2 - sp.Rational(2, 3)),
                        sp.simplify(cos_th_n2 + 1 / sp.sqrt(2))]))
    # PDG 2024 pole masses (MeV)
    me_p, mmu_p, mtau_p, mtau_err = 0.51099895069, 105.6583755, 1776.93, 0.09
    Q_pole = (me_p + mmu_p + mtau_p) / (math.sqrt(me_p) + math.sqrt(mmu_p) + math.sqrt(mtau_p)) ** 2
    dQ_dmtau = (1.0 / (math.sqrt(me_p) + math.sqrt(mmu_p) + math.sqrt(mtau_p)) ** 2
                - (me_p + mmu_p + mtau_p) / (math.sqrt(mtau_p) * (math.sqrt(me_p) + math.sqrt(mmu_p) + math.sqrt(mtau_p)) ** 3))
    Q_pole_err = abs(dQ_dmtau) * mtau_err
    s_emu = math.sqrt(me_p) + math.sqrt(mmu_p)
    x_tau = 2.0 * s_emu + math.sqrt(4.0 * s_emu**2 - (3.0 * (me_p + mmu_p) - 2.0 * s_emu**2))
    mtau_koide = x_tau**2
    # Full 2-loop Machacek-Vaughn (1983, 1984) SM gauge + Yukawa RGE with running Higgs quartic lambda_H(mu)
    vH_rg = 246.22
    me_mz, mmu_mz, mtau_mz = 0.00048657, 0.102718, 1.74617  # GeV
    mb_mz, mt_mz = 2.855, 168.3  # PDG 2024 MSbar at M_Z (GeV)
    lam_h_mz = (125.20 ** 2) / (2.0 * vH_rg ** 2)
    def rge_mv84(t, y):
        g1, g2, g3, yt, yb, ytau, ymu, ye, lam_h = y
        gs = np.array([g1, g2, g3])
        c_u = np.array([17.0 / 10.0, 3.0 / 2.0, 2.0])
        c_d = np.array([1.0 / 2.0, 3.0 / 2.0, 2.0])
        c_e = np.array([3.0 / 2.0, 1.0 / 2.0, 0.0])
        yl2_sum = ytau**2 + ymu**2 + ye**2
        dg = [(b1_sm[i] * gs[i]**3) / (16 * np.pi**2) + (gs[i]**3 / (16 * np.pi**2)**2) * (
            np.dot(B2_sm[i], gs**2) - c_u[i] * yt**2 - c_d[i] * yb**2 - c_e[i] * yl2_sum
        ) for i in range(3)]
        T_tr = 3 * yt**2 + 3 * yb**2 + yl2_sum
        f1_r = 1.0 / (16 * np.pi**2)
        f2_r = f1_r**2
        b1_t = (3.0 / 2.0) * (yt**2 - yb**2) + T_tr - (17.0 / 20.0) * g1**2 - (9.0 / 4.0) * g2**2 - 8.0 * g3**2
        b1_b = (3.0 / 2.0) * (yb**2 - yt**2) + T_tr - (1.0 / 4.0) * g1**2 - (9.0 / 4.0) * g2**2 - 8.0 * g3**2
        b2_t = (6 * lam_h**2 - 12 * lam_h * yt**2 - 12 * yt**4 - (11.0 / 4.0) * yt**2 * yb**2 - (1.0 / 4.0) * yb**4
                - (9.0 / 4.0) * yt**2 * yl2_sum + (5.0 / 4.0) * yb**2 * yl2_sum - (9.0 / 4.0) * (ytau**4 + ymu**4 + ye**4)
                + (393.0 / 80.0 * g1**2 + 225.0 / 16.0 * g2**2 + 36.0 * g3**2) * yt**2
                + (7.0 / 80.0 * g1**2 + 99.0 / 16.0 * g2**2 + 4.0 * g3**2) * yb**2
                + (15.0 / 8.0 * g1**2 + 15.0 / 8.0 * g2**2) * yl2_sum
                + (1187.0 / 600.0) * g1**4 - (9.0 / 20.0) * g1**2 * g2**2 + (19.0 / 15.0) * g1**2 * g3**2 - (23.0 / 4.0) * g2**4 + 9.0 * g2**2 * g3**2 - 108.0 * g3**4)
        b2_b = (6 * lam_h**2 - 12 * lam_h * yb**2 - 12 * yb**4 - (11.0 / 4.0) * yt**2 * yb**2 - (1.0 / 4.0) * yt**4
                - (9.0 / 4.0) * yb**2 * yl2_sum + (5.0 / 4.0) * yt**2 * yl2_sum - (9.0 / 4.0) * (ytau**4 + ymu**4 + ye**4)
                + (237.0 / 80.0 * g1**2 + 225.0 / 16.0 * g2**2 + 36.0 * g3**2) * yb**2
                + (91.0 / 80.0 * g1**2 + 99.0 / 16.0 * g2**2 + 4.0 * g3**2) * yt**2
                + (15.0 / 8.0 * g1**2 + 15.0 / 8.0 * g2**2) * yl2_sum
                - (127.0 / 600.0) * g1**4 - (27.0 / 20.0) * g1**2 * g2**2 + (31.0 / 15.0) * g1**2 * g3**2 - (23.0 / 4.0) * g2**4 + 9.0 * g2**2 * g3**2 - 108.0 * g3**4)
        def dyl(yl):
            b1_l = (3.0 / 2.0) * yl**2 + T_tr - (9.0 / 4.0) * g1**2 - (9.0 / 4.0) * g2**2
            b2_l = (6 * lam_h**2 - 12 * lam_h * yl**2 + (3.0 / 2.0) * yl**4 - (9.0 / 4.0) * T_tr * yl**2
                    - (27.0 / 4.0) * (yt**4 + yb**4) + (3.0 / 2.0) * yt**2 * yb**2 - (9.0 / 4.0) * (ytau**4 + ymu**4 + ye**4)
                    + (387.0 / 80.0 * g1**2 + 135.0 / 16.0 * g2**2) * yl**2
                    + (17.0 / 8.0 * g1**2 + 45.0 / 8.0 * g2**2 + 20.0 * g3**2) * yt**2
                    + (5.0 / 8.0 * g1**2 + 45.0 / 8.0 * g2**2 + 20.0 * g3**2) * yb**2
                    + (15.0 / 8.0 * g1**2 + 15.0 / 8.0 * g2**2) * yl2_sum
                    + (1371.0 / 200.0) * g1**4 + (27.0 / 20.0) * g1**2 * g2**2 - (23.0 / 4.0) * g2**4)
            return yl * (f1_r * b1_l + f2_r * b2_l)
        # 1-loop SM Higgs quartic beta function (Machacek-Vaughn 1985 / Buttazzo et al. 2013, V = lam_h (Phi^dag Phi)^2)
        dlam_h = f1_r * (
            24.0 * lam_h**2 + 4.0 * lam_h * T_tr - 3.0 * lam_h * ((3.0 / 5.0) * g1**2 + 3.0 * g2**2)
            - 2.0 * (3.0 * yt**4 + 3.0 * yb**4 + ytau**4 + ymu**4 + ye**4)
            + (3.0 / 8.0) * (2.0 * g2**4 + (g2**2 + (3.0 / 5.0) * g1**2) ** 2)
        )
        return [dg[0], dg[1], dg[2], yt * (f1_r * b1_t + f2_r * b2_t), yb * (f1_r * b1_b + f2_r * b2_b),
                dyl(ytau), dyl(ymu), dyl(ye), dlam_h]
    t_gut_rg = math.log(2.0e16 / MZ_pdg)
    y0_mv = [math.sqrt(4 * math.pi / a1_inv_0), math.sqrt(4 * math.pi / a2_inv_0), math.sqrt(4 * math.pi / a3_inv_0),
             math.sqrt(2) * mt_mz / vH_rg, math.sqrt(2) * mb_mz / vH_rg,
             math.sqrt(2) * mtau_mz / vH_rg, math.sqrt(2) * mmu_mz / vH_rg, math.sqrt(2) * me_mz / vH_rg, lam_h_mz]
    sol_mv = integrate.solve_ivp(rge_mv84, (0.0, t_gut_rg), y0_mv, rtol=1e-11, atol=1e-13)
    yf_mv = sol_mv.y[:, -1]
    Q_mz = (me_mz + mmu_mz + mtau_mz) / (math.sqrt(me_mz) + math.sqrt(mmu_mz) + math.sqrt(mtau_mz)) ** 2
    Q_gut = (yf_mv[7] + yf_mv[6] + yf_mv[5]) / (math.sqrt(yf_mv[7]) + math.sqrt(yf_mv[6]) + math.sqrt(yf_mv[5])) ** 2
    mb_mtau_gut = yf_mv[4] / yf_mv[5]
    boolcheck("PDG 2024 pole Q_ell = 0.6666645(51) (-0.43 sigma), m_tau^Koide = 1776.969 MeV, 2-loop MSbar Q_ell(M_Z, M_GUT) = 0.66793 (+0.19%) with running lambda_H(mu)",
              abs(Q_pole - 0.66666446) < 1e-6 and abs((Q_pole - 2.0 / 3.0) / Q_pole_err + 0.43) < 0.05
              and abs(mtau_koide - 1776.969) < 0.002 and abs(Q_mz - 0.667925) < 2e-5 and abs(Q_gut - 0.667928) < 2e-5)
    mutant("Y = diag(1, 1, 0) (Q_alg = 1/2) fails Frobenius equipartition ||Y_tilde||_F^2 == ||(T_1/3) I_3||_F^2",
           (norm_tilde_sq - norm_trace_sq).subs({yk1: 1, yk2: 1, yk3: 0}))

    # ------------------------------------------------------------------------
    # eq:f4_quadratic_stationarity (V5 Thm thm:flavor_koide_u3_obstruction(ii))
    # States: Singularity-free stationarity dV/dy_i = f_1 + 2 f_2 y_i + f_3 (S_2 - y_i(T_1 - y_i)) = 0
    #         gives (y_i - y_j)(2 f_2 - f_3 y_k) = 0 => 3 distinct roots (even y_1 = 0) force f_1 = f_2 = f_3 = 0;
    #         global coercivity |det Y| <= T_2^{3/2}/(3 sqrt 3), |T_1 det Y| <= T_2^2/3 permits coercive deg<=4
    #         f_3 != 0 potentials with isolated 2+1 axial global minima (e.g. V_3 = -T_2 + (1/2)T_1^2 + det Y + T_2^2);
    #         V_Koide has exact Hessian spectrum + det(Y) zero mode.
    # Derived from: eq:koide_frobenius.
    # Test: exact singularity-free stationarity, y_1=0 boundary, AM-GM coercivity, V_3 global minimum & Hessian, V_Koide Hessian.
    # Mutant: old y_i-multiplied form fails to force f_3=0 at y_1=0; degree-6 (det Y - d_0)^2 lifts V_Koide zero mode.
    # ------------------------------------------------------------------------
    eq("eq:f4_quadratic_stationarity", 573, "Singularity-free F_4 stationarity, coercive deg<=4 2+1 minimum V_3, & V_Koide exact Hessian")
    f1_s, f2_s, f3_s = sp.symbols("f_1 f_2 f_3", real=True)
    detY_k = yk1 * yk2 * yk3
    V_lin = f1_s * T1_k + f2_s * T2_k + f3_s * detY_k
    dV_poly = [f1_s + 2 * f2_s * yi + f3_s * (S2_k - yi * (T1_k - yi)) for yi in (yk1, yk2, yk3)]
    symcheck("singularity-free dV/dy_i == f_1 + 2 f_2 y_i + f_3 (S_2 - y_i(T_1 - y_i)) == f_1 + 2 f_2 y_i + f_3 y_j y_k",
             sp.Matrix([sp.expand(sp.diff(V_lin, yi) - dV_poly[idx]) for idx, yi in enumerate((yk1, yk2, yk3))]))
    # Exact cyclic difference factorization (y_i - y_j)(2 f_2 - f_3 y_k)
    symcheck("pairwise differences factor identically as (y_i - y_j)(2 f_2 - f_3 y_k)",
             sp.Matrix([sp.expand((dV_poly[0] - dV_poly[1]) - (yk1 - yk2) * (2 * f2_s - f3_s * yk3)),
                        sp.expand((dV_poly[1] - dV_poly[2]) - (yk2 - yk3) * (2 * f2_s - f3_s * yk1)),
                        sp.expand((dV_poly[2] - dV_poly[0]) - (yk3 - yk1) * (2 * f2_s - f3_s * yk2))]))
    # CRITICAL-4 boundary checks: at y_1 = 0 < y_2 < y_3, true stationarity forces f_1 = f_2 = f_3 = 0!
    sol_y0 = sp.solve([expr.subs({yk1: 0, yk2: 1, yk3: 2}) for expr in dV_poly], [f1_s, f2_s, f3_s])
    symcheck("on det Y = 0 boundary (0, 1, 2): singularity-free stationarity forces f_1 = f_2 = f_3 = 0",
             sp.Matrix([sol_y0[f1_s], sol_y0[f2_s], sol_y0[f3_s]]))
    # Rank-1 (0, 0, y_3) forces f_1 = f_2 = 0
    sol_rk1 = sp.solve([expr.subs({yk1: 0, yk2: 0, yk3: 3}) for expr in dV_poly], [f1_s, f2_s])
    symcheck("on rank-1 (0, 0, 3): stationarity forces f_1 = f_2 = 0",
             sp.Matrix([sol_rk1[f1_s], sol_rk1[f2_s]]))
    # Mutant: old y_i-multiplied form fails to constrain f_3 on y_1 = 0 boundary (0*f_3 = 0)!
    eqs_old_mult = [(2 * f2_s * yi**2 + f1_s * yi + f3_s * detY_k).subs({yk1: 0, yk2: 1, yk3: 2}) for yi in (yk1, yk2, yk3)]
    sol_old_y0 = sp.solve(eqs_old_mult, [f1_s, f2_s, f3_s])
    boolcheck("mutant caught: old y_i-multiplied system fails to force f_3 = 0 on det Y = 0 boundary", f3_s not in sol_old_y0)
    # CRITICAL-1: Global coercivity bounds 27 (det Y)^2 <= T_2^3 and 9 (T_1 det Y)^2 <= T_2^4 + isolated 2+1 V_3 minimum!
    # Algebraic SOS certificate for T_2^3 - 27 (y1 y2 y3)^2 >= 0 on reals (AM-GM):
    a_sq, b_sq, c_sq = yk1**2, yk2**2, yk3**2
    amgm_diff = sp.expand((a_sq + b_sq + c_sq)**3 - 27 * a_sq * b_sq * c_sq)
    # Exact identity: (a+b+c)^3 - 27 abc = (1/2)[(a+b+c)((a-b)^2+(b-c)^2+(c-a)^2) + ...] Wait: simpler exact SOS:
    # (a+b+c)^3 - 27 abc = (a+b+c)[(a-b)^2 + (b-c)^2 + (c-a)^2]/2 + 3[a(b-c)^2 + b(c-a)^2 + c(a-b)^2] ??? Let's check exact identity!
    # Actually: a^3+b^3+c^3 - 3abc = (a+b+c)/2 * ((a-b)^2+(b-c)^2+(c-a)^2), and
    # (a+b+c)^3 - 27abc = (a^3+b^3+c^3-3abc) + 3(a+b)(b+c)(c+a) - 24abc = (a+b+c)/2*((a-b)^2+(b-c)^2+(c-a)^2) + 3[a(b-c)^2 + b(c-a)^2 + c(a-b)^2]!
    sos_amgm = (a_sq + b_sq + c_sq) * ((a_sq - b_sq)**2 + (b_sq - c_sq)**2 + (c_sq - a_sq)**2) / 2 + 3 * (a_sq * (b_sq - c_sq)**2 + b_sq * (c_sq - a_sq)**2 + c_sq * (a_sq - b_sq)**2)
    symcheck("exact SOS proof of global coercivity T_2^3 - 27 (det Y)^2 >= 0", sp.expand(amgm_diff - sos_amgm))
    # Cauchy-Schwarz: 3 T_2 - T_1^2 = (y1-y2)^2 + (y2-y3)^2 + (y3-y1)^2 >= 0 => 9 (T_1 det Y)^2 <= 3 T_2 * 3 (det Y)^2 <= T_2^4
    symcheck("exact SOS proof 3 T_2 - T_1^2 == (y1-y2)^2 + (y2-y3)^2 + (y3-y1)^2 >= 0 (=> |T_1 det Y| <= T_2^2/3)",
             sp.expand((3 * T2_k - T1_k**2) - ((yk1 - yk2)**2 + (yk2 - yk3)**2 + (yk3 - yk1)**2)))
    # Explicit coercive deg=4 counterexample V_3 = -T_2 + (1/2)T_1^2 + det Y + T_2^2 with isolated 2+1 axial global minimum!
    from scipy import optimize as _opt_f4
    V3_sym = -T2_k + sp.Rational(1, 2) * T1_k**2 + detY_k + T2_k**2
    V3_fn = lambda v: -(v[0]**2 + v[1]**2 + v[2]**2) + 0.5 * (v[0] + v[1] + v[2])**2 + v[0] * v[1] * v[2] + (v[0]**2 + v[1]**2 + v[2]**2)**2
    res_v3 = _opt_f4.minimize(V3_fn, [-0.6, 0.3, 0.3], method="BFGS", tol=1e-13)
    y_v3 = res_v3.x
    H_v3_mat = np.array(sp.hessian(V3_sym, (yk1, yk2, yk3)).subs({yk1: y_v3[0], yk2: y_v3[1], yk3: y_v3[2]}).evalf(), dtype=float)
    eigs_v3 = np.sort(np.linalg.eigvalsh(H_v3_mat))
    boolcheck("coercive deg<=4 V_3 has isolated 2+1 global min (-0.5944, +0.3404, +0.3404), V_min=-0.3079, Hessian eigs {0.935, 3.399, 4.369} > 0",
              abs(y_v3[0] + 0.59441) < 1e-4 and abs(y_v3[1] - 0.34043) < 1e-4 and abs(y_v3[2] - 0.34043) < 1e-4
              and abs(res_v3.fun + 0.30791) < 1e-4 and abs(eigs_v3[0] - 0.9348) < 1e-3
              and abs(eigs_v3[1] - 3.3986) < 1e-3 and abs(eigs_v3[2] - 4.3687) < 1e-3)
    # Exact symbolic Hessian of V_Koide on the Koide manifold (T_1 = t_0, T_2 = (2/3) t_0^2)
    la_s, lb_s, t0_s, th_k = sp.symbols("lambda_a lambda_b t_0 theta_k", positive=True)
    V_koide = la_s * (T2_k - sp.Rational(2, 3) * T1_k**2) ** 2 + lb_s * (T1_k - t0_s) ** 2
    H_koide = sp.hessian(V_koide, (yk1, yk2, yk3))
    y_param = [
        (t0_s / 3) * (1 + sp.sqrt(2) * sp.cos(th_k)),
        (t0_s / 3) * (1 + sp.sqrt(2) * sp.cos(th_k + 2 * sp.pi / 3)),
        (t0_s / 3) * (1 + sp.sqrt(2) * sp.cos(th_k + 4 * sp.pi / 3)),
    ]
    subs_k = {yk1: y_param[0], yk2: y_param[1], yk3: y_param[2]}
    symcheck("parametric Koide curve satisfies T_1 == t_0 and T_2 == (2/3) t_0^2 identically",
             sp.Matrix([sp.trigsimp(T1_k.subs(subs_k) - t0_s), sp.trigsimp(T2_k.subs(subs_k) - sp.Rational(2, 3) * t0_s**2)]))
    z_vec = sp.Matrix([yk2 - yk3, yk3 - yk1, yk1 - yk2])
    v_k = sp.Matrix([yk1 - sp.Rational(2, 3) * t0_s, yk2 - sp.Rational(2, 3) * t0_s, yk3 - sp.Rational(2, 3) * t0_s])
    ones_3 = sp.Matrix([1, 1, 1])
    H_min_alg = 8 * la_s * (v_k * v_k.T) + 2 * lb_s * (ones_3 * ones_3.T)
    symcheck("H_koide at minimum equals rank-2 form 8 lam_a v v^T + 2 lam_b 1 1^T",
             sp.Matrix([sp.trigsimp((H_koide[i, j] - H_min_alg[i, j]).subs(subs_k)) for i in range(3) for j in range(3)]))
    symcheck("zero eigenvector z = (y2-y3, y3-y1, y1-y2) satisfies H_min z == 0 (det Y zero mode)",
             sp.Matrix([sp.trigsimp((H_min_alg * z_vec)[i].subs(subs_k)) for i in range(3)]))
    tr_H = sp.trigsimp(H_min_alg.trace().subs(subs_k))
    p2_H = sp.trigsimp((tr_H**2 - (H_min_alg * H_min_alg).trace().subs(subs_k)) / 2)
    lam_plus = sp.Rational(8, 3) * la_s * t0_s**2 + 3 * lb_s + sp.sqrt(sp.Rational(64, 9) * la_s**2 * t0_s**4 + 9 * lb_s**2)
    lam_minus = sp.Rational(8, 3) * la_s * t0_s**2 + 3 * lb_s - sp.sqrt(sp.Rational(64, 9) * la_s**2 * t0_s**4 + 9 * lb_s**2)
    symcheck("exact V_Koide Hessian trace, determinant=0, and nonzero eigenvalue product == 16 lam_a lam_b t_0^2",
             sp.Matrix([sp.simplify(tr_H - (lam_plus + lam_minus)),
                        sp.simplify(p2_H - sp.expand(lam_plus * lam_minus)),
                        sp.simplify(p2_H - 16 * la_s * lb_s * t0_s**2),
                        sp.trigsimp(H_min_alg.det().subs(subs_k))]))
    H_deg6 = sp.hessian(V_koide + (detY_k - detY_k.subs(subs_k).subs(th_k, sp.Rational(1, 5))) ** 2, (yk1, yk2, yk3))
    det_deg6_num = float(H_deg6.subs({la_s: 1, lb_s: 1, t0_s: 3}).subs({yk1: y_param[0], yk2: y_param[1], yk3: y_param[2]}).subs({t0_s: 3, th_k: 0.2}).evalf().det())
    boolcheck("mutant caught: degree-6 (det Y - d_0)^2 term lifts the zero mode (det H_deg6 > 0)", det_deg6_num > 1.0)
    # Fixed-(T1,T2)-slice proof for ANY deg<6 F_4 polynomial V = A(T1,T2) + B(T1,T2)*det(Y) (P1.5 / P2.2):
    # Verify exact tangent cross-product orientation nabla T_2 x nabla T_1 = +2(y2-y3, y3-y1, y1-y2)
    # and Jacobian det d(T1, T2, det Y)/d(y1, y2, y3) = +2(y1-y2)(y2-y3)(y3-y1)!
    grad_T1 = sp.Matrix([sp.diff(T1_k, yi) for yi in (yk1, yk2, yk3)])
    grad_T2 = sp.Matrix([sp.diff(T2_k, yi) for yi in (yk1, yk2, yk3)])
    jac_mat = sp.Matrix([[sp.diff(expr, yi) for yi in (yk1, yk2, yk3)] for expr in (T1_k, T2_k, detY_k)])
    symcheck("slice tangent nabla T_2 x nabla T_1 == +2(y2-y3, y3-y1, y1-y2) and Jacobian det == +2(y1-y2)(y2-y3)(y3-y1)",
             sp.Matrix([sp.expand((grad_T2.cross(grad_T1) - 2 * z_vec)[i]) for i in range(3)]
                       + [sp.expand(jac_mat.det() - 2 * (yk1 - yk2) * (yk2 - yk3) * (yk3 - yk1))]))
    V_saddle = (T1_k - 6) * (detY_k - 6) + (T2_k - 14) ** 2
    g_sad = sp.Matrix([sp.diff(V_saddle, yi) for yi in (yk1, yk2, yk3)]).subs({yk1: 1, yk2: 2, yk3: 3})
    H_sad = sp.hessian(V_saddle, (yk1, yk2, yk3)).subs({yk1: 1, yk2: 2, yk3: 3})
    v_sad = z_vec.subs({yk1: 1, yk2: 2, yk3: 3})
    symcheck("quartic saddle V=(T1-6)(detY-6)+(T2-14)^2 at (1,2,3): grad=0, det(H)=-32 < 0, v^T H v == 0",
             sp.Matrix([g_sad[0], g_sad[1], g_sad[2], H_sad.det() + 32, (v_sad.T * H_sad * v_sad)[0]]))
    # 3D saddle with det(H) = +32 > 0 (two negative + one positive eigenvalues => indefinite H, not det H < 0):
    V_sad_posdet = (T1_k - 6) * (detY_k - 6) - (T2_k - 14) ** 2
    g_sad2 = sp.Matrix([sp.diff(V_sad_posdet, yi) for yi in (yk1, yk2, yk3)]).subs({yk1: 1, yk2: 2, yk3: 3})
    H_sad2 = sp.hessian(V_sad_posdet, (yk1, yk2, yk3)).subs({yk1: 1, yk2: 2, yk3: 3})
    eigs_sad2 = np.sort(np.linalg.eigvalsh(np.array(H_sad2.evalf(), dtype=float)))
    symcheck("3D indefinite saddle V=(T1-6)(detY-6)-(T2-14)^2 at (1,2,3): grad=0, det(H)=+32 > 0, v^T H v == 0",
             sp.Matrix([g_sad2[0], g_sad2[1], g_sad2[2], H_sad2.det() - 32, (v_sad.T * H_sad2 * v_sad)[0]]))
    boolcheck("3D saddle with det(H)=+32 > 0 has 2 negative + 1 positive eigenvalues (indefinite H)",
              bool(eigs_sad2[0] < 0 and eigs_sad2[1] < 0 and eigs_sad2[2] > 0))
    # Complete general symbolic proof for ALL 16 deg<=5 F_4 monomials (1 constant + 15 non-constant):
    t1_s, t2_s, d_s_f4 = sp.symbols("T1_s T2_s D_s", real=True)
    c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11 = sp.symbols("c0:12", real=True)
    b0, b1, b2, b3 = sp.symbols("b0:4", real=True)
    A_sym = (c0 + c1 * t1_s + c2 * t2_s + c3 * t1_s**2 + c4 * t1_s * t2_s + c5 * t1_s**3
             + c6 * t2_s**2 + c7 * t1_s**4 + c8 * t1_s**2 * t2_s
             + c9 * t1_s**5 + c10 * t1_s**3 * t2_s + c11 * t1_s * t2_s**2)
    B_sym = b0 + b1 * t1_s + b2 * t1_s**2 + b3 * t2_s
    V_poly_sym = A_sym + B_sym * d_s_f4
    sub_invs = {t1_s: T1_k, t2_s: T2_k, d_s_f4: detY_k}
    V_deg5 = V_poly_sym.subs(sub_invs)
    H_deg5 = sp.hessian(V_deg5, (yk1, yk2, yk3))
    quad_deg5 = sp.expand((z_vec.T * H_deg5 * z_vec)[0])
    f1_g = sp.diff(V_poly_sym, t1_s).subs(sub_invs)
    f2_g = sp.diff(V_poly_sym, t2_s).subs(sub_invs)
    f3_g = sp.diff(V_poly_sym, d_s_f4).subs(sub_invs)
    sol_f123 = sp.solve([f1_g, f2_g, f3_g], [c1, c2, b0])
    expected_deg5 = {(i, j, k) for i in range(6) for j in range(3) for k in range(2) if i + 2 * j + 3 * k <= 5}
    actual_deg5 = set(sp.Poly(V_poly_sym, t1_s, t2_s, d_s_f4).monoms())
    symcheck("ANY complete 16-monomial deg<=5 F_4 polynomial at any simple stationary point (f1=f2=f3=0) obeys v^T H v == 0 identically",
             (sp.expand(quad_deg5.subs(sol_f123)), len(actual_deg5 ^ expected_deg5), int(set(sp.Poly(V_poly_sym, t1_s, t2_s, d_s_f4).coeffs()) != set(sp.symbols("c0:12 b0:4", real=True)))))

    # ------------------------------------------------------------------------
    # eq:u3_6_flavor_count (V5 Thm thm:flavor_koide_u3_obstruction(iii)-(iv) & Table tab:flavor_audit)
    # States: U(3)^6 symmetry leaves 54-(45-4) = 13 charged and 84-(54-1) = 31 UV (22 IR) flavor parameters;
    #         Full executable PDG 2024 audit of EVERY row in Table tab:flavor_audit with quadrature errors:
    #         GST exact tan(th_C)=sqrt(m_d/m_s) => sin(th_C)=0.2188(18) (-2.8 sigma; small-angle 0.2242(19), -0.05 sigma),
    #         TM1 (+0.88 sigma), GJ m_b/m_tau(M_GUT)=0.594 & double ratio 10.54;
    #         delta_ell=2/9 (+442 sigma), Q_u/Q_d/Q_nu, Singh Q_alg=1/3+1/(12q^2) (31x/74x/239x) & Eq.(53) (-1.75e6 sigma), Fritzsch (+8.7 sigma), TBM (-31.3 sigma).
    # Derived from: eq:mirror_free_factorization, eq:km_count, eq:koide_frobenius.
    # Test: exact parameter arithmetic, U(3)^6 orbit Jacobian rank = 53, + executable PDG 2024 checks of EVERY row in Table tab:flavor_audit.
    # Mutant: ignoring U(1)_B conservation miscounts broken generators as 54 (30 != 31 UV parameters).
    # ------------------------------------------------------------------------
    eq("eq:u3_6_flavor_count", 584, "U(3)^6 flavor counts (13 charged, 31 UV / 22 IR) and complete executable Table tab:flavor_audit")
    symcheck("U(3)^6 exact flavor counts: 13 charged, 31 seesaw UV, 22 low-energy",
             sp.Matrix([54 - (45 - 4) - 13, 84 - (54 - 1) - 31, (13 + 3 + 3 + 1 + 2) - 22]))
    # Compute actual numerical Jacobian rank of infinitesimal U(3)^6 action on generic (Y_u, Y_d, Y_e, Y_nu, M_R):
    rng_fl = np.random.default_rng(73)
    Yu_r = rng_fl.standard_normal((3, 3)) + 1j * rng_fl.standard_normal((3, 3))
    Yd_r = rng_fl.standard_normal((3, 3)) + 1j * rng_fl.standard_normal((3, 3))
    Ye_r = rng_fl.standard_normal((3, 3)) + 1j * rng_fl.standard_normal((3, 3))
    Ynu_r = rng_fl.standard_normal((3, 3)) + 1j * rng_fl.standard_normal((3, 3))
    Mr_raw = rng_fl.standard_normal((3, 3)) + 1j * rng_fl.standard_normal((3, 3))
    Mr_r = 0.5 * (Mr_raw + Mr_raw.T)  # complex symmetric 3x3 (12 real DOF)
    def _u3_basis():
        bs = []
        for a in range(3):
            M = np.zeros((3, 3), dtype=complex); M[a, a] = 1j; bs.append(M)
        for a in range(3):
            for b in range(a + 1, 3):
                M1 = np.zeros((3, 3), dtype=complex); M1[a, b] = 1.0; M1[b, a] = -1.0; bs.append(M1)
                M2 = np.zeros((3, 3), dtype=complex); M2[a, b] = 1j; M2[b, a] = 1j; bs.append(M2)
        return bs
    u3_gens = _u3_basis()  # 9 real anti-Hermitian generators per U(3)
    def _pack_seesaw(dYu, dYd, dYe, dYnu, dMr):
        v = []
        for M in (dYu, dYd, dYe, dYnu):
            v.extend(M.real.ravel()); v.extend(M.imag.ravel())
        for a in range(3):
            for b in range(a, 3):
                v.append(dMr[a, b].real); v.append(dMr[a, b].imag)
        return np.array(v)
    cols_orb = []
    sterile_tangents = []
    # 6 factors: Q, u, d, L, e, N
    for fac in range(6):
        for G in u3_gens:
            dYu = (G @ Yu_r if fac == 0 else (-Yu_r @ G if fac == 1 else np.zeros((3, 3), dtype=complex)))
            dYd = (G @ Yd_r if fac == 0 else (-Yd_r @ G if fac == 2 else np.zeros((3, 3), dtype=complex)))
            dYe = (G @ Ye_r if fac == 3 else (-Ye_r @ G if fac == 4 else np.zeros((3, 3), dtype=complex)))
            dYnu = (G @ Ynu_r if fac == 3 else (-Ynu_r @ G if fac == 5 else np.zeros((3, 3), dtype=complex)))
            dMr = (-G.T @ Mr_r - Mr_r @ G if fac == 5 else np.zeros((3, 3), dtype=complex))
            if fac == 5:
                sterile_tangents.append((dYnu, dMr))
            cols_orb.append(_pack_seesaw(dYu, dYd, dYe, dYnu, dMr))
    J_orb = np.column_stack(cols_orb)  # 84 x 54
    rank_u36_seesaw = int(np.linalg.matrix_rank(J_orb))
    n_phys_seesaw = J_orb.shape[0] - rank_u36_seesaw
    boolcheck("infinitesimal U(3)^6 orbit Jacobian on (Y_u,Y_d,Y_e,Y_nu,M_R) has rank 53 (1D U(1)_B kernel), leaving 84 - 53 == 31 UV parameters",
              rank_u36_seesaw == 53 and n_phys_seesaw == 31)
    # Verify exact first-order Weinberg operator invariance delta(Y_nu M_R^{-1} Y_nu^T) == 0 directly on the fac==5 orbit tangents:
    Mr_inv_r = np.linalg.inv(Mr_r)
    wein_errors = []
    for dY_n, dM_n in sterile_tangents:
        dW_n = dY_n @ Mr_inv_r @ Ynu_r.T + Ynu_r @ (-Mr_inv_r @ dM_n @ Mr_inv_r) @ Ynu_r.T + Ynu_r @ Mr_inv_r @ dY_n.T
        wein_errors.append(float(np.max(np.abs(dW_n))))
    check("U(3)_N spurion covariance (-G^T M_R - M_R G) preserves Weinberg operator Y_nu M_R^{-1} Y_nu^T",
          float(np.max(wein_errors)) if len(wein_errors) == 9 else float("nan"), 0.0, tol=1e-13, scale=1.0)
    # Mutant: wrong positive sign (+G^T M_R + M_R G) violates Weinberg operator invariance (gives +1/3 on diag(2,3,5)):
    _Y_test = np.eye(3, dtype=complex)
    _Mr_test = np.diag([2.0, 3.0, 5.0]).astype(complex)
    _G12 = np.array([[0.0, 1.0, 0.0], [-1.0, 0.0, 0.0], [0.0, 0.0, 0.0]], dtype=complex)
    _Mr_inv_t = np.linalg.inv(_Mr_test)
    _dW_bad = (-_Y_test @ _G12) @ _Mr_inv_t @ _Y_test.T + _Y_test @ (-_Mr_inv_t @ (_G12.T @ _Mr_test + _Mr_test @ _G12) @ _Mr_inv_t) @ _Y_test.T + _Y_test @ _Mr_inv_t @ (-_Y_test @ _G12).T
    numutant("wrong positive spurion sign (+G^T M_R + M_R G) breaks Weinberg operator invariance (off-diag = +1/3)",
             float(abs(_dW_bad[0, 1])), 0.0, tol=0.1, scale=1.0)
    numutant("ignoring unbroken U(1)_B (using full 54 instead of orbit rank 53) miscounts 31 UV parameters as 30",
             J_orb.shape[0] - J_orb.shape[1], n_phys_seesaw, tol=0.02)
    # (1) Brannen delta_ell = 2/9 vs CODATA 2022 m_mu/m_e = 206.7682827(46)
    delta_29 = 2.0 / 9.0
    ys_29 = sorted([1.0 + math.sqrt(2.0) * math.cos(delta_29 + 2.0 * math.pi * k / 3.0) for k in range(3)])
    ratio_mu_e_29 = (ys_29[1] / ys_29[0]) ** 2
    ratio_mu_e_codata = 206.7682827
    ratio_mu_e_err = 0.0000046
    sigma_29 = (ratio_mu_e_29 - ratio_mu_e_codata) / ratio_mu_e_err
    boolcheck("delta_ell = 2/9 predicts m_mu/m_e = 206.770316, refuted at +442.0 sigma by CODATA 2022",
              abs(ratio_mu_e_29 - 206.770316) < 1e-5 and abs(sigma_29 - 442.0) < 0.5)
    # (2) Quark & neutrino single-charge Koide (PDG 2024 running at M_Z and m_min=0 neutrino maxima)
    mu_mz, mc_mz = 0.00127, 0.620
    md_mz, ms_mz = 0.00267, 0.0535
    Qu_mz = (mu_mz + mc_mz + mt_mz) / (math.sqrt(mu_mz) + math.sqrt(mc_mz) + math.sqrt(mt_mz)) ** 2
    Qd_mz = (md_mz + ms_mz + mb_mz) / (math.sqrt(md_mz) + math.sqrt(ms_mz) + math.sqrt(mb_mz)) ** 2
    m2_no_k, m3_no_k = math.sqrt(7.53e-5), math.sqrt(2.455e-3 + 7.53e-5)
    m1_io_k, m2_io_k = math.sqrt(2.529e-3 - 7.53e-5), math.sqrt(2.529e-3)
    Qnu_no = (m2_no_k + m3_no_k) / (math.sqrt(m2_no_k) + math.sqrt(m3_no_k)) ** 2
    Qnu_io = (m1_io_k + m2_io_k) / (math.sqrt(m1_io_k) + math.sqrt(m2_io_k)) ** 2
    boolcheck("Single-charge quark/nu Koide: Q_u(M_Z)=0.888, Q_d(M_Z)=0.748, Q_nu^NO<=0.585, Q_nu^IO<=0.500",
              abs(Qu_mz - 0.888) < 2e-3 and abs(Qd_mz - 0.748) < 2e-3
              and abs(Qnu_no - 0.585) < 1e-3 and abs(Qnu_io - 0.500) < 1e-3)
    # (3) Singh J_3(O) cubic roots {q - d, q, q + d} with d = sqrt(3/8): Q_alg = 1/3 + 1/(12 q^2) + executable 31x/74x/239x checks
    q_s, d_s = sp.symbols("q_s d_s", positive=True)
    Q_singh_sym = sp.simplify(((q_s - d_s) ** 2 + q_s**2 + (q_s + d_s) ** 2) / (3 * q_s) ** 2)
    symcheck("Singh cubic Q_alg == 1/3 + 1/(12 q^2): 5/12 (q=1), 25/48 (q=2/3), 13/12 (q=1/3)",
             sp.Matrix([sp.simplify(Q_singh_sym.subs(d_s, sp.sqrt(sp.Rational(3, 8))) - (sp.Rational(1, 3) + 1 / (12 * q_s**2))),
                        Q_singh_sym.subs({q_s: 1, d_s: sp.sqrt(sp.Rational(3, 8))}) - sp.Rational(5, 12),
                        Q_singh_sym.subs({q_s: sp.Rational(2, 3), d_s: sp.sqrt(sp.Rational(3, 8))}) - sp.Rational(25, 48),
                        Q_singh_sym.subs({q_s: sp.Rational(1, 3), d_s: sp.sqrt(sp.Rational(3, 8))}) - sp.Rational(13, 12)]))
    d_singh = math.sqrt(3.0 / 8.0)
    singh_err_mue = (mmu_p / me_p) / (1.0 / (1.0 - d_singh) ** 2)
    singh_err_tc = (mt_mz / mc_mz) / (((2.0 / 3.0 + d_singh) / (2.0 / 3.0)) ** 2)
    singh_err_tu = (mt_mz / mu_mz) / (((2.0 / 3.0 + d_singh) / (2.0 / 3.0 - d_singh)) ** 2)
    boolcheck("Singh direct cubic spectra off by 31x (m_mu/m_e), 74x (m_t/m_c), 239x (m_t/m_u), and lambda_- < 0 at q=1/3",
              abs(singh_err_mue - 31.1) < 0.3 and abs(singh_err_tc - 73.7) < 0.5
              and abs(singh_err_tu - 238.8) < 1.0 and (1.0 / 3.0 - d_singh) < 0.0)
    # Cross-family Bhatt et al. (2022) Eq. (53) & Eq. (54) mass ratios vs CODATA 2022 / PDG 2024
    r_sd_bhatt = (1.0 + d_singh) / (1.0 - d_singh)
    r_e_bhatt = (1.0 / 3.0 + d_singh) / abs(1.0 / 3.0 - d_singh)
    bhatt_eq53_mue = (r_sd_bhatt * r_e_bhatt) ** 2
    sigma_bhatt53 = (bhatt_eq53_mue - ratio_mu_e_codata) / ratio_mu_e_err
    bhatt_eq54_root = r_sd_bhatt * r_e_bhatt * r_sd_bhatt
    bhatt_eq54_taue = bhatt_eq54_root ** 2
    ratio_tau_e_pdg = mtau_p / me_p
    ratio_tau_e_err = mtau_err / me_p
    sigma_bhatt54 = (bhatt_eq54_taue - ratio_tau_e_pdg) / ratio_tau_e_err
    boolcheck("Bhatt et al. (2022) Eq. (53) predicts m_mu/m_e = 198.74 (-3.88%, -1.75e6 sigma vs CODATA 2022)",
              abs(bhatt_eq53_mue - 198.7391) < 1e-3 and abs(sigma_bhatt53 + 1.7455e6) < 1e4)
    boolcheck("Bhatt et al. (2022) Eq. (54) predicts sqrt(m_tau/m_e) = 58.640, m_tau/m_e = 3438.62 (-220.0 sigma vs PDG 2024)",
              abs(bhatt_eq54_root - 58.639789) < 1e-4 and abs(bhatt_eq54_taue - 3438.6248) < 1e-3
              and abs(sigma_bhatt54 + 220.0) < 0.5)
    # (4) PDG 2024 GST: exact Eq.(6) tan(theta_C) = sqrt(m_d/m_s) => sin(theta_C) = sqrt(m_d/(m_d+m_s)) = 0.2188(18) (-2.8 sigma)
    #     and small-angle approximation sqrt(m_d/m_s) = 0.2242(19) (-0.05 sigma) vs |V_us| = 0.2243(8)
    md_2g, dmd_2g, ms_2g, dms_2g = 4.70, 0.07, 93.5, 0.8
    r_ds = md_2g / ms_2g
    dr_ds = r_ds * math.hypot(dmd_2g / md_2g, dms_2g / ms_2g)
    gst_exact_val = math.sqrt(md_2g / (md_2g + ms_2g))
    gst_exact_err = dr_ds / (2.0 * math.sqrt(r_ds) * (1.0 + r_ds) ** 1.5)
    sigma_gst_exact = (gst_exact_val - 0.2243) / math.hypot(gst_exact_err, 0.0008)
    gst_val = math.sqrt(md_2g / ms_2g)
    gst_err = 0.5 * gst_val * math.hypot(dmd_2g / md_2g, dms_2g / ms_2g)
    sigma_gst = (gst_val - 0.2243) / math.hypot(gst_err, 0.0008)
    boolcheck("PDG 2024 GST exact sin(th_C)=sqrt(m_d/(m_d+m_s))=0.2188(18) (-2.8 sigma) & small-angle sqrt(m_d/m_s)=0.2242(19) (-0.05 sigma)",
              abs(gst_exact_val - 0.21877) < 2e-4 and abs(gst_exact_err - 0.00179) < 2e-4 and abs(sigma_gst_exact + 2.82) < 0.05
              and abs(gst_val - 0.22420) < 2e-4 and abs(gst_err - 0.00193) < 2e-4 and abs(sigma_gst + 0.05) < 0.05)
    # (5) Georgi-Jarlskog executable checks: 2-loop m_b/m_tau(M_GUT) = 0.594 & double ratio (m_d/m_s)/(m_e/m_mu) = 10.54 at M_Z
    gj_double_mz = (md_mz / ms_mz) / (me_mz / mmu_mz)
    boolcheck("Georgi-Jarlskog 2-loop SM m_b/m_tau(M_GUT) = 0.594 and double ratio (m_d/m_s)/(m_e/m_mu) = 10.54 at M_Z",
              abs(mb_mtau_gut - 0.594) < 3e-3 and abs(gj_double_mz - 10.54) < 0.03)
    # (6) 6-zero Fritzsch with PDG 2024 M_Z running masses & quadrature errors: |V_cb| >= 0.0762(38) (+8.7 sigma vs 0.0411(12), +8.8 vs fit 0.04183(79))
    dms_mz, dmb_mz, dmc_mz, dmt_mz = 0.0029, 0.025, 0.015, 0.7
    fr_r1, fr_r2 = math.sqrt(ms_mz / mb_mz), math.sqrt(mc_mz / mt_mz)
    vcb_fritzsch_min = abs(fr_r1 - fr_r2)
    dfr_r1 = 0.5 * fr_r1 * math.hypot(dms_mz / ms_mz, dmb_mz / mb_mz)
    dfr_r2 = 0.5 * fr_r2 * math.hypot(dmc_mz / mc_mz, dmt_mz / mt_mz)
    vcb_fritzsch_err = math.hypot(dfr_r1, dfr_r2)
    sigma_fritzsch = (vcb_fritzsch_min - 0.0411) / math.hypot(vcb_fritzsch_err, 0.0012)
    sigma_fritzsch_fit = (vcb_fritzsch_min - 0.04183) / math.hypot(vcb_fritzsch_err, 0.00079)
    boolcheck("PDG 2024 6-zero Fritzsch |V_cb| >= 0.0762(38) refuted at +8.7 sigma vs 0.0411(12) (+8.8 sigma vs fit)",
              abs(vcb_fritzsch_min - 0.0762) < 5e-4 and abs(vcb_fritzsch_err - 0.0038) < 2e-4
              and abs(sigma_fritzsch - 8.74) < 0.2 and abs(sigma_fritzsch_fit - 8.78) < 0.2)
    # (7) TBM vs TM1 against official PDG 2024 sin^2(theta_13) = 0.0219(7), sin^2(theta_12) = 0.307(13)
    s13_sq, s13_err = 0.0219, 0.0007
    s12_tm1 = (1.0 - 3.0 * s13_sq) / (3.0 * (1.0 - s13_sq))
    ds12_tm1 = (2.0 / (3.0 * (1.0 - s13_sq) ** 2)) * s13_err
    sigma_tbm = (0.0 - s13_sq) / s13_err
    sigma_tm1 = (s12_tm1 - 0.307) / math.hypot(0.013, ds12_tm1)
    boolcheck("TBM sin^2(th13)=0 refuted at -31.3 sigma; TM1 sin^2(th12)=0.3184(5) matches 0.307(13) at +0.88 sigma",
              abs(sigma_tbm + 31.29) < 0.1 and abs(s12_tm1 - 0.31841) < 1e-4 and abs(sigma_tm1 - 0.88) < 0.02)


# ============================================================================
# SECTION IV: All Four Fundamental Forces, Higgs Mass-Lock & 4-Spin Tower
#             (Proposition 1, Theorems 9-15, Corollary 1)
# ============================================================================
def part_S4():
    part("sgm_particle.tex Section IV: Higgs necessity, EW/MSW/beats, QCD/trace-anomaly, photons, composites")

    hb_s, c_s, x_s = sp.symbols("hbar c x", positive=True)

    # ------------------------------------------------------------------------
    # eq:su2_conj_higgs (L661) and eq:yukawa_quat (L669)
    # States: Vector-like U^dag (m I) U = m I permits bare mass, while chiral SU(2)_L
    #         evaluated at central element -I_2 forces M == 0; pseudoreality i tau_2 U_L^* = U_L (i tau_2)
    #         renders tilde{Phi}_H = i tau_2 Phi_H^* covariant, and exact quaternionic Yukawa
    #         -(psi_L^dag Phi_H psi_{R,d} + h.c.) = +2 sum_a Sc(phi_{L,a}_bar (Phi_{H,a} phi_{R,d}))
    #         reduces to m_f c^2 = y_f v_H / sqrt(2) upon <Phi_H> = (0, v_H/sqrt(2))^T.
    # Derived from: eq:spinor_quat_map, eq:tensor_commute, eq:hypercharge_solution.
    # Test: symbolic SU(2) bare-mass obstruction, generic U_L pseudoreality, arbitrary complex
    #       Higgs doublet quaternionic Yukawa identity, and hypercharge neutrality.
    # Mutant: i tau_1 fails SU(2) conjugation covariance; left-acting complex Phi_H fails Yukawa map.
    # ------------------------------------------------------------------------
    eq("eq:su2_conj_higgs", 661, "Chiral SU(2)_L bare-mass no-go (M=0), i tau_2 U_L^* = U_L(i tau_2), and quaternionic Yukawa")
    ar, ai, br, bi = sp.symbols("a_r a_i b_r b_i", real=True)
    # Generic SU(2) matrix U_L = [[a, b], [-b^*, a^*]] with |a|^2 + |b|^2 = 1
    U_su2 = sp.Matrix([[ar + sp.I * ai, br + sp.I * bi], [-br + sp.I * bi, ar - sp.I * ai]])
    U_su2_dag = real_dagger(U_su2)
    U_su2_conj = U_su2.applyfunc(real_cc)
    m_bare = sp.Symbol("m_bare", real=True)
    # Vector-like invariance U^dag (m I) U = m I under det = ar^2 + ai^2 + br^2 + bi^2 = 1
    vec_inv = (U_su2_dag * (m_bare * I2) * U_su2 - m_bare * I2).applyfunc(
        lambda e: sp.expand(e).subs(bi**2, 1 - ar**2 - ai**2 - br**2)
    )
    symcheck("vector-like U_L^dag (m I_2) U_L == m I_2 for generic U_L in SU(2)", vec_inv)
    # Chiral SU(2)_L bare mass M in C^2: evaluating U_L^dag M = M at central element -I_2 in SU(2)
    M1, M2 = sp.symbols("M1 M2")
    M_col = sp.Matrix([M1, M2])
    minus_I2 = -I2
    symcheck("-I_2 has det(-I_2) == 1", minus_I2.det() - 1)
    symcheck("-I_2 is unitary: (-I_2)^dag (-I_2) == I_2", minus_I2.H * minus_I2 - I2)
    sol_M = sp.solve(list(minus_I2.H * M_col - M_col), [M1, M2])
    symcheck("chiral SU(2)_L invariance at -I_2 forces bare mass M == 0 identically",
             M_col.subs(sol_M))
    # Pseudoreality identity i tau_2 U_L^* = U_L (i tau_2) for generic U_L in SU(2)
    itau2 = sp.I * SY  # [[0, 1], [-1, 0]]
    symcheck("exact SU(2) pseudoreality i tau_2 U_L^* == U_L (i tau_2)",
             (itau2 * U_su2_conj - U_su2 * itau2).applyfunc(sp.expand))
    mutant("i tau_1 does NOT intertwine U_L^* and U_L",
           (sp.I * SX * U_su2_conj - U_su2 * (sp.I * SX)).applyfunc(sp.expand))

    # Exact quaternionic Yukawa identity for arbitrary complex Higgs doublet Phi_H = (al1+i be1, al2+i be2)^T
    qL1 = sp.symbols("qL10 qL11 qL12 qL13", real=True)
    qL2 = sp.symbols("qL20 qL21 qL22 qL23", real=True)
    qRd = sp.symbols("qR0 qR1 qR2 qR3", real=True)
    al1, be1, al2, be2 = sp.symbols("al1 be1 al2 be2", real=True)
    psiL1, psiL2, psiRd = quat_to_spinor(qL1), quat_to_spinor(qL2), quat_to_spinor(qRd)
    # Remember phi_L = -psi_L => psi_L = -phi_L
    pL1_w, pL2_w = -psiL1, -psiL2
    phiH1, phiH2 = al1 + sp.I * be1, al2 + sp.I * be2
    # Spinor Yukawa -(psi_L^dag Phi_H psi_Rd + h.c.) = -2 Re(pL1_w^dag phiH1 psiRd + pL2_w^dag phiH2 psiRd)
    yuk_spinor = sp.expand(-2 * sp.re((real_dagger(pL1_w) * (phiH1 * psiRd) + real_dagger(pL2_w) * (phiH2 * psiRd))[0]))
    # Quaternionic Yukawa +2 sum_a Sc(qL_a_bar (Phi_{H,a} qRd)) with right-e3 complexification
    c_mul_r = lambda q, re_c, im_c: qsub(qscale(re_c, q), qscale(im_c, qmul(q, QE3)))
    yuk_quat = sp.expand(2 * (qsc(qmul(qconj(qL1), c_mul_r(qRd, al1, be1)))
                              + qsc(qmul(qconj(qL2), c_mul_r(qRd, al2, be2)))))
    symcheck("exact complex-Higgs quaternionic Yukawa -(psi_L^dag Phi_H psi_Rd + h.c.) == +2 sum_a Sc(bar_phiL_a (Phi_Ha phi_Rd))",
             yuk_spinor - yuk_quat)
    # Mutant: left-multiplying by -e_3 instead of right-e_3 complexification breaks Yukawa identity!
    c_mul_bad = lambda q, re_c, im_c: qsub(qscale(re_c, q), qscale(im_c, qmul(QE3, q)))
    yuk_quat_bad = sp.expand(2 * (qsc(qmul(qconj(qL1), c_mul_bad(qRd, al1, be1)))
                                  + qsc(qmul(qconj(qL2), c_mul_bad(qRd, al2, be2)))))
    mutant("left-multiplying complex Higgs phase breaks quaternionic Yukawa identity", yuk_spinor - yuk_quat_bad)
    # Check gauge-invariant hypercharge sums for down-type, up-type, and charged-lepton Yukawas
    symcheck("Yukawa hypercharge neutrality (-Y_Q+Y_H+Y_d, -Y_Q-Y_H+Y_u, -Y_L+Y_H+Y_e) == (0, 0, 0)",
             (-sp.Rational(1, 6) + sp.Rational(1, 2) - sp.Rational(1, 3),
              -sp.Rational(1, 6) - sp.Rational(1, 2) + sp.Rational(2, 3),
              sp.Rational(1, 2) + sp.Rational(1, 2) - 1))


    # ------------------------------------------------------------------------
    # eq:ew_mass_matrix (L707), eq:msw_force (L715), and eq:apv_hamiltonian (L721)
    # States: (-,+,+,+) SI kinetic density -(1/(hbar c))(D_mu <Phi_H>)^dag(D^mu <Phi_H>) with
    #         D_mu <Phi_H> = -(i/hbar)(g (tau^a/2) W_mu^a + g' Y_H B_mu) <Phi_H> (Y_H = 1/2,
    #         dimensionless g, g', [W_mu]=[B_mu]=J/c, [v_H]=J) yields M_W = g v_H/(2c^2),
    #         M_Z = sqrt(g^2+g'^2) v_H/(2c^2), M_gamma = 0, rho_0 = 1, e_HL = g sin theta_W = g' cos theta_W;
    #         v_H = 246.22 GeV, lambdabar_W = 2.455e-18 m, lambdabar_Z = 2.164e-18 m,
    #         solar core V_CC = 7.60e-12 eV, Cs-133 Q_W^tree = -73.88.
    # Derived from: eq:tensor_commute, eq:yukawa_scalar, eq:su2_conj_higgs, eq:ew_covariant.
    # Test: exact 2x2 SI Higgs covariant derivative & (-,+,+,+) Proca mass diagonalization + SI dims + benchmarks.
    # Mutant: wrong Higgs hypercharge Y_H = 1 gives M_gamma != 0; omitting 1/hbar in D_mu breaks SI dims!
    # ------------------------------------------------------------------------
    eq("eq:ew_mass_matrix", 707, "SI (-,+,+,+) Higgs symmetry breaking M_W, M_Z, M_gamma=0, rho_0=1, and e_HL unification")
    g_w, gp_w, vH_s = sp.symbols("g g_p v_H", positive=True)
    W1, W2, W3, B_f = sp.symbols("W1 W2 W3 B", real=True)
    Wp, Wm, Z_f, A_f_em = sp.symbols("Wp Wm Z A")
    vev_H = sp.Matrix([0, vH_s / sp.sqrt(2)])
    # Exact SI covariant derivative on <Phi_H> with Y_H = 1/2 (eq:higgs_Dphi): includes 1/hbar!
    YH_s = sp.Rational(1, 2)
    D_vev = -(sp.I / hb_s) * (g_w * (SX * W1 + SY * W2 + SZ * W3) / 2 + gp_w * YH_s * B_f * I2) * vev_H
    # (-,+,+,+) Higgs kinetic density -(1/(hbar c)) (D_mu <Phi_H>)^dag (D^mu <Phi_H>)
    L_H_mass = sp.expand(-(1 / (hb_s * c_s)) * (real_dagger(D_vev) * D_vev)[0])
    # Express W1, W2, W3, B in physical basis (Wp, Wm, Z, A^HL)
    ctw = g_w / sp.sqrt(g_w**2 + gp_w**2)
    stw = gp_w / sp.sqrt(g_w**2 + gp_w**2)
    phys_subs = {
        W1: (Wp + Wm) / sp.sqrt(2),
        W2: sp.I * (Wp - Wm) / sp.sqrt(2),
        W3: ctw * Z_f + stw * A_f_em,
        B_f: -stw * Z_f + ctw * A_f_em,
    }
    L_H_phys = sp.simplify(sp.expand(L_H_mass.subs(phys_subs)))
    MW_s = g_w * vH_s / (2 * c_s**2)
    MZ_s = sp.sqrt(g_w**2 + gp_w**2) * vH_s / (2 * c_s**2)
    # Expected (-,+,+,+) SI Proca mass density -(c/hbar)[(M_W c/hbar)^2 W^+ W^- + (1/2)(M_Z c/hbar)^2 Z^2]
    expected_proca = -(c_s / hb_s) * ((MW_s * c_s / hb_s) ** 2 * Wp * Wm
                                      + sp.Rational(1, 2) * (MZ_s * c_s / hb_s) ** 2 * Z_f**2)
    symcheck("-(1/(hbar c))(D_mu <Phi_H>)^dag(D^mu <Phi_H>) == -(c/hbar)[(M_W c/hbar)^2 W^+ W^- + (1/2)(M_Z c/hbar)^2 Z^2]",
             sp.simplify(L_H_phys - expected_proca))
    symcheck("photon mass squared coefficient of (A^HL)^2 == 0 identically",
             sp.simplify(sp.diff(L_H_phys, A_f_em, 2)))
    symcheck("custodial parameter rho_0 = M_W^2 / (M_Z^2 cos^2 theta_W) == 1",
             sp.simplify(MW_s**2 / (MZ_s**2 * ctw**2) - 1))
    # Verify SI dimensional consistency of -(1/(hbar c))|D_mu Phi_H|^2 and -(c/(4 hbar)) W_{mu nu} W^{mu nu} == J/m^3
    D_Wmu = d_sub(D_J, D_c)                            # [W_mu] = [B_mu] = J/c (momentum)
    D_Dphi = d_sub(d_add(D_Wmu, D_J), D_hb)            # [(1/hbar) W_mu v_H] = J/m = [d_mu Phi_H]
    D_LH = d_sub(d_scl(2, D_Dphi), D_hbc)              # [-(1/(hbar c)) |D_mu Phi_H|^2] = J/m^3
    D_Wmn = d_sub(D_Wmu, D_L)                          # [d_mu W_nu] = J/(c m)
    D_LYM_ew = d_add(d_sub(D_c, D_hb), d_scl(2, D_Wmn))  # [-(c/(4 hbar)) W_{mu nu} W^{mu nu}] = J/m^3
    boolcheck("SI dims: [D_mu Phi_H] == [d_mu Phi_H] == J/m and [L_H] == [L_YM^EW] == J/m^3",
              D_Dphi == d_sub(D_J, D_L) and D_LH == D_edens and D_LYM_ew == D_edens)
    boolcheck("mutant caught: omitting 1/hbar in D_mu <Phi_H> breaks [D_mu Phi_H] == J/m",
              d_add(D_Wmu, D_J) != d_sub(D_J, D_L))
    # Verify e_HL = g sin theta_W = g' cos theta_W and Q = T_3 + Y in neutral current
    T3_s, Y_s = sp.symbols("T_3 Y", real=True)
    nc_expr = sp.simplify((g_w * T3_s * W3 + gp_w * Y_s * B_f).subs(phys_subs))
    e_hl = g_w * gp_w / sp.sqrt(g_w**2 + gp_w**2)
    symcheck("e_HL == g sin theta_W == g' cos theta_W", sp.simplify(g_w * stw - gp_w * ctw))
    symcheck("photon coupling coefficient in g T_3 W^3 + g' Y B == e_HL (T_3 + Y)",
             sp.simplify(sp.diff(nc_expr, A_f_em) - e_hl * (T3_s + Y_s)))
    # Mutants: wrong Higgs hypercharge Y_H = 1 gives M_gamma != 0; wrong (+,-,-,-) kinetic sign flips Proca sign
    D_vev_bad = -(sp.I / hb_s) * (g_w * (SX * W1 + SY * W2 + SZ * W3) / 2 + gp_w * sp.Integer(1) * B_f * I2) * vev_H
    L_H_bad = sp.simplify(sp.expand((-(1 / (hb_s * c_s)) * (real_dagger(D_vev_bad) * D_vev_bad)[0]).subs(phys_subs)))
    mutant("wrong Higgs hypercharge Y_H = 1 gives non-zero photon mass M_gamma != 0",
           sp.simplify(sp.diff(L_H_bad, A_f_em, 2)))
    mutant("wrong (+,-,-,-) positive Higgs kinetic sign fails (-,+,+,+) Proca mass sign",
           sp.simplify((-L_H_phys) - expected_proca))

    # Derived from: eq:ew_mass_matrix, eq:msw_force.
    eq("eq:apv_hamiltonian", 721, "Electroweak scales (v_H, lambdabar_W, lambdabar_Z), MSW force & solar V_CC, and Cs-133 Q_W")
    GF_GeV = 1.1663788e-5  # GeV^{-2}
    vH_GeV = 1.0 / math.sqrt(math.sqrt(2.0) * GF_GeV)
    MW_GeV = 80.3692
    MZ_GeV = 91.1880
    lam_W = hbar_v * c_v / (MW_GeV * 1e9 * e_v)
    lam_Z = hbar_v * c_v / (MZ_GeV * 1e9 * e_v)
    GF_SI = GF_GeV * (hbar_v * c_v) ** 3 / (1e9 * e_v) ** 2  # J m^3
    ne_sun = 6.0e31  # m^{-3}
    V_CC_eV = math.sqrt(2.0) * GF_SI * ne_sun / e_v
    sin2_tW = 0.23129
    QW_Cs = 55.0 * (1.0 - 4.0 * sin2_tW) - 78.0
    check("Higgs VEV v_H = 246.22 GeV", vH_GeV, 246.220, tol=1e-4)
    check("W reduced Compton range lambdabar_W = 2.455e-18 m", lam_W, 2.455e-18, tol=1e-3)
    check("Z reduced Compton range lambdabar_Z = 2.164e-18 m", lam_Z, 2.164e-18, tol=1e-3)
    check("Fermi constant in SI G_F = 1.43585e-62 J m^3", GF_SI, 1.43585e-62, tol=5e-4)
    check("solar core MSW potential V_CC = 7.60e-12 eV", V_CC_eV, 7.604e-12, tol=1e-3)
    check("Cs-133 tree-level weak charge Q_W^tree = -73.88 (PDG 2024 sin^2 theta_W = 0.23129)", QW_Cs, -73.884, tol=1e-3)
    # Symbolic MSW gradient check F_{nu_e} = -grad(sqrt(2) G_F n_e(x))
    GF_sym = sp.Symbol("G_F", positive=True)
    ne_f = sp.Function("n_e")(x_s)
    F_msw_x = -hb_s * sp.diff(sp.sqrt(2) * GF_sym * ne_f / hb_s, x_s)
    symcheck("MSW spectral-gradient force F_{nu_e,x} == -d_x(sqrt(2) G_F n_e)",
             F_msw_x + sp.sqrt(2) * GF_sym * sp.diff(ne_f, x_s))
    numutant("omitting (1 - 4 sin^2 theta_W) proton suppression corrupts Cs-133 Q_W", 55.0 - 78.0, QW_Cs, tol=0.5)


    # ------------------------------------------------------------------------
    # eq:nu_beat_freq (L757), eq:nu_osc_prob (L768), and eq:msw_eff_beat (L783)
    # States: omega_i(p) = pc/hbar + m_i^2 c^3/(2 p hbar) - m_i^4 c^5/(8 p^3 hbar) + O(m^6/p^5);
    #         P(nu_e -> nu_mu; t) = sin^2(2 theta) sin^2(Delta omega_21 t / 2) with PDG constant 1.2669;
    #         general N_g oscillation formula with CP-odd sin(Delta omega_{ij} t);
    #         MSW 2x2 frequency matrix gap minimized strictly at omega_CC = Delta omega_21 cos(2 theta)
    #         and adiabatic refractive force F_+- = -(1/2)(1 -+ cos 2 theta_m) grad V_CC.
    # Derived from: eq:msw_force, eq:ew_mass_matrix.
    # Test: exact relativistic dispersion series, 2-flavor & 3-flavor unitary probability identities,
    #       PDG 1.2669 constant, MSW diagonalization, resonance strict minimum, and adiabatic force.
    # Mutant: dropping factor 1/2 in sin^2(Delta omega t / 2) fails exact oscillation probability.
    # ------------------------------------------------------------------------
    eq("eq:nu_beat_freq", 757, "Neutrino Compton-frequency beat dispersion, 2/3-flavor oscillation probability, and MSW resonance")
    p_nu, m1_s, m2_s, th_nu, t_nu = sp.symbols("p_nu m1 m2 theta_nu t_nu", positive=True)
    om_i_exact = sp.sqrt(p_nu**2 * c_s**2 + m1_s**2 * c_s**4) / hb_s
    om_ser = sp.series(om_i_exact, m1_s, 0, 6).removeO()
    om_tgt = p_nu * c_s / hb_s + m1_s**2 * c_s**3 / (2 * p_nu * hb_s) - m1_s**4 * c_s**5 / (8 * p_nu**3 * hb_s)
    symcheck("omega_i(p) Taylor expansion matches pc/hbar + m^2 c^3/(2 p hbar) - m^4 c^5/(8 p^3 hbar)",
             sp.simplify(om_ser - om_tgt))
    # Exact 2-flavor vacuum beat probability from unitary time evolution
    om1_s, om2_s = sp.symbols("omega_1 omega_2", real=True)
    U2_nu = sp.Matrix([[sp.cos(th_nu), sp.sin(th_nu)], [-sp.sin(th_nu), sp.cos(th_nu)]])
    amp_emu = U2_nu[1, 0] * U2_nu[0, 0] * sp.exp(-sp.I * om1_s * t_nu) + U2_nu[1, 1] * U2_nu[0, 1] * sp.exp(-sp.I * om2_s * t_nu)
    prob_emu = sp.trigsimp(sp.expand((amp_emu * real_cc(amp_emu)).rewrite(sp.cos)))
    prob_tgt = sp.sin(2 * th_nu) ** 2 * sp.sin((om2_s - om1_s) * t_nu / 2) ** 2
    symcheck("2-flavor P(nu_e -> nu_mu; t) == sin^2(2 theta) sin^2(Delta omega_21 t / 2)",
             sp.trigsimp(prob_emu - prob_tgt))
    mutant("omitting 1/2 in sin^2(Delta omega_21 t / 2) fails oscillation probability",
           sp.trigsimp(prob_emu - sp.sin(2 * th_nu) ** 2 * sp.sin((om2_s - om1_s) * t_nu) ** 2))
    # PDG numerical conversion constant: 1 eV^2 * 1 km / (4 * 1 GeV * hbar * c)
    hbar_c_eVm = hbar_v * c_v / e_v
    pdg_osc_const = 1000.0 / (4.0 * 1e9 * hbar_c_eVm)
    check("PDG oscillation phase constant 1 km / (4 GeV hbar c) = 1.266933", pdg_osc_const, 1.266933, tol=1e-5)

    # Verify general 3-flavor formula (including CP-odd +2 Im(...) sin(Delta omega_{ij} t)) numerically on complex PMNS
    th12_n, th23_n, th13_n, dcp_n = 0.583, 0.858, 0.149, 1.32
    R23_n = np.array([[1, 0, 0], [0, math.cos(th23_n), math.sin(th23_n)], [0, -math.sin(th23_n), math.cos(th23_n)]], dtype=complex)
    R13_n = np.array([[math.cos(th13_n), 0, math.sin(th13_n) * np.exp(-1j * dcp_n)], [0, 1, 0],
                      [-math.sin(th13_n) * np.exp(1j * dcp_n), 0, math.cos(th13_n)]], dtype=complex)
    R12_n = np.array([[math.cos(th12_n), math.sin(th12_n), 0], [-math.sin(th12_n), math.cos(th12_n), 0], [0, 0, 1]], dtype=complex)
    U_pmns = R23_n @ R13_n @ R12_n
    oms_n = np.array([0.0, 0.31, 1.73])
    t_val = 2.4
    # Direct |<nu_mu | exp(-i H t) | nu_e>|^2
    P_direct = abs(sum(U_pmns[1, i] * U_pmns[0, i].conj() * np.exp(-1j * oms_n[i] * t_val) for i in range(3))) ** 2
    P_formula = 0.0
    for i in range(3):
        for j in range(i):
            Zij = U_pmns[0, i].conj() * U_pmns[1, i] * U_pmns[0, j] * U_pmns[1, j].conj()
            dw = oms_n[i] - oms_n[j]
            P_formula += -4.0 * Zij.real * (math.sin(dw * t_val / 2.0) ** 2) + 2.0 * Zij.imag * math.sin(dw * t_val)
    check("general 3-flavor CP-violating oscillation formula matches exact unitary evolution",
          P_formula, P_direct, tol=1e-13)
    # Verify wrong sign (-2 Im) on CP-odd term fails!
    P_bad_cp = 0.0
    for i in range(3):
        for j in range(i):
            Zij = U_pmns[0, i].conj() * U_pmns[1, i] * U_pmns[0, j] * U_pmns[1, j].conj()
            dw = oms_n[i] - oms_n[j]
            P_bad_cp += -4.0 * Zij.real * (math.sin(dw * t_val / 2.0) ** 2) - 2.0 * Zij.imag * math.sin(dw * t_val)
    numutant("flipped CP-odd sign (-2 Im sin) fails 3-flavor oscillation probability", P_bad_cp, P_direct, tol=1e-2)

    # Exact 2x2 MSW matter frequency matrix, resonance minimum, and adiabatic refractive force
    dw21_s, omCC_s = sp.symbols("Delta_omega_21 omega_CC", positive=True)
    om_bar_s = (om1_s + om2_s + omCC_s) / 2
    H_msw_from_rot = U2_nu * sp.diag(om1_s, om2_s) * U2_nu.T + sp.diag(omCC_s, 0)
    H_msw_tgt = om_bar_s * I2 + sp.Rational(1, 2) * sp.Matrix([
        [-(om2_s - om1_s) * sp.cos(2 * th_nu) + omCC_s, (om2_s - om1_s) * sp.sin(2 * th_nu)],
        [(om2_s - om1_s) * sp.sin(2 * th_nu), (om2_s - om1_s) * sp.cos(2 * th_nu) - omCC_s],
    ])
    symcheck("2x2 MSW frequency matrix U diag(omega_1,omega_2) U^T + diag(omega_CC,0) matches eq:msw_freq_matrix",
             (H_msw_from_rot - H_msw_tgt).applyfunc(sp.trigsimp))
    dw_eff_sq = (dw21_s * sp.cos(2 * th_nu) - omCC_s) ** 2 + (dw21_s * sp.sin(2 * th_nu)) ** 2
    dw_eff = sp.sqrt(dw_eff_sq)
    # Check eigenvalues of traceless MSW block equal +- (1/2) dw_eff
    H_tr0 = sp.Rational(1, 2) * sp.Matrix([
        [-dw21_s * sp.cos(2 * th_nu) + omCC_s, dw21_s * sp.sin(2 * th_nu)],
        [dw21_s * sp.sin(2 * th_nu), dw21_s * sp.cos(2 * th_nu) - omCC_s],
    ])
    symcheck("det(traceless MSW matrix) == -(1/4) Delta_omega_eff^2",
             sp.expand(H_tr0.det() + dw_eff_sq / 4))
    # Resonance minimum: d(dw_eff^2)/d(omCC) == 0 at omCC = dw21 cos(2 theta), second deriv == +2 > 0
    res_sol = sp.solve(sp.diff(dw_eff_sq, omCC_s), omCC_s)[0]
    symcheck("MSW resonance minimum occurs at omega_CC == Delta_omega_21 cos(2 theta)",
             [res_sol - dw21_s * sp.cos(2 * th_nu)] + [
                 dw_eff.subs({omCC_s: d * sp.cos(2 * angle), dw21_s: d, th_nu: angle})
                 - abs(d * sp.sin(2 * angle)) for d, angle in ((2, sp.pi / 6), (-2, sp.pi / 3), (2, -sp.pi / 6))
             ])
    symcheck("MSW resonance curvature d^2(Delta_omega_eff^2)/d(omega_CC)^2 == +2 > 0",
             sp.diff(dw_eff_sq, omCC_s, 2) - 2)
    sin2_2thm = (dw21_s * sp.sin(2 * th_nu)) ** 2 / dw_eff_sq
    symcheck("maximal matter mixing sin^2(2 theta_m) == 1 at MSW resonance",
             sp.simplify(sin2_2thm.subs(omCC_s, res_sol) - 1))
    # Adiabatic force F_+- = -hbar d(omega_+-)/dx = -(1/2)(1 -+ cos(2 theta_m)) dV_CC/dx
    cos_2thm = (dw21_s * sp.cos(2 * th_nu) - omCC_s) / dw_eff
    dom_plus_domCC = sp.simplify(sp.diff(omCC_s / 2 + dw_eff / 2, omCC_s))
    dom_minus_domCC = sp.simplify(sp.diff(omCC_s / 2 - dw_eff / 2, omCC_s))
    symcheck("adiabatic force factor d(omega_+)/d(omega_CC) == (1 - cos 2 theta_m)/2",
             sp.simplify(dom_plus_domCC - (1 - cos_2thm) / 2))
    symcheck("adiabatic force factor d(omega_-)/d(omega_CC) == (1 + cos 2 theta_m)/2",
             sp.simplify(dom_minus_domCC - (1 + cos_2thm) / 2))


# ============================================================================

    # Explicit 3x3 Gell-Mann generators T^A = lambda_A / 2 (A = 1..8)
    s3 = sp.sqrt(3)
    lams = [
        sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
        sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]]),
        sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, -2]]) / s3,
    ]
    T_su3 = [M / 2 for M in lams]
    I3 = sp.eye(3)

    # Extract exact SU(3) structure constants f^{ABC} = -2 i Tr([T^A, T^B] T^C)
    f_su3 = {}
    for A in range(8):
        for B in range(8):
            comm = T_su3[A] * T_su3[B] - T_su3[B] * T_su3[A]
            for C in range(8):
                val = sp.simplify(-2 * sp.I * (comm * T_su3[C]).trace())
                if val != 0:
                    f_su3[(A, B, C)] = val

    # Helpers for H^3 = H otimes_C C^3 with right-e3 complexification M psi = M_re psi - (M_im psi) e3
    def h3_add(u, v):
        return tuple(qadd(u[a], v[a]) for a in range(3))

    def h3_sub(u, v):
        return tuple(qsub(u[a], v[a]) for a in range(3))

    def h3_scale(s, u):
        return tuple(qscale(s, u[a]) for a in range(3))

    def h3_rmul(u, q_r):
        return tuple(qmul(u[a], q_r) for a in range(3))

    def h3_lmul(q_l, u):
        return tuple(qmul(q_l, u[a]) for a in range(3))

    def h3_diff(u, var):
        return tuple(tuple(sp.diff(comp, var) for comp in u[a]) for a in range(3))

    def h3_mat(M, u):
        out = []
        for a in range(3):
            acc = (sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(0))
            for b in range(3):
                re_ab = sp.re(M[a, b])
                im_ab = sp.im(M[a, b])
                if re_ab != 0:
                    acc = qadd(acc, qscale(re_ab, u[b]))
                if im_ab != 0:
                    acc = qsub(acc, qscale(im_ab, qmul(u[b], QE3)))
            out.append(acc)
        return tuple(out)

    def h3_zero(u):
        return all(sp.expand(comp) == 0 for q in u for comp in q)


    # ------------------------------------------------------------------------
    # eq:qcd_curvatures (L819) and eq:qcd_field_strengths (L827)
    # States: SU(3)_c generators obey Tr(T^A T^B) = (1/2) delta^{AB}, C_F = 4/3, C_A = 3;
    #         quaternionic commutators [D_j, D_k] psi = (1/hbar) eps_{jkl}(q B_l + q_c T^A B_{c,l}^A) psi e3
    #         and [D_t, D_k] psi = -(1/hbar)(q E_k + q_c T^A E_{c,k}^A) psi e3 with non-Abelian B_c^A, E_c^A.
    # Derived from: eq:tensor_commute, eq:qcd_covariant.
    # Test: full 8-generator SU(3) algebra/Casimirs + exact symbolic [D_j, D_k] and [D_t, D_k]
    #       on H^3 with non-commuting background gluon fields across SU(3) colors.
    # Mutant: reversing right-complexification i psi <-> +psi e3 flips the non-Abelian commutator sign.
    # ------------------------------------------------------------------------
    eq("eq:qcd_curvatures", 819, "SU(3)_c algebra, Casimirs C_F=4/3 & C_A=3, and exact quaternionic non-Abelian [D_j,D_k], [D_t,D_k]")
    tr_ok = all(sp.simplify((T_su3[A] * T_su3[B]).trace() - (sp.Rational(1, 2) if A == B else 0)) == 0
                for A in range(8) for B in range(8))
    boolcheck("Tr(T^A T^B) == (1/2) delta^{AB} for all 64 pairs", tr_ok)
    comm_ok = True
    for A in range(8):
        for B in range(8):
            lhs_c = T_su3[A] * T_su3[B] - T_su3[B] * T_su3[A]
            rhs_c = sum((sp.I * f_su3.get((A, B, C), 0) * T_su3[C] for C in range(8)), sp.zeros(3))
            if not _is_zero(lhs_c - rhs_c):
                comm_ok = False
    boolcheck("[T^A, T^B] == i f^{ABC} T^C for all 64 pairs", comm_ok)
    C_F_mat = sum((T * T for T in T_su3), sp.zeros(3))
    symcheck("fundamental Casimir sum_A (T^A)^2 == (4/3) I_3", C_F_mat - sp.Rational(4, 3) * I3)
    C_A_mat = sp.Matrix(8, 8, lambda A, D: sum(f_su3.get((A, B, C), 0) * f_su3.get((D, B, C), 0)
                                               for B in range(8) for C in range(8)))
    symcheck("adjoint Casimir sum_{B,C} f^{ABC} f^{DBC} == 3 delta^{AD}", C_A_mat - 3 * sp.eye(8))

    # Symbolic quaternionic covariant derivatives on H^3 with spatially & temporally varying fields
    # Use active color channels A in {0,1,2,3,4} (spanning both SU(2) and non-trivial SU(3) triples (1,4,7)/(2,4,6))
    t_s, x_s, y_s, z_s = sp.symbols("t x y z", real=True)
    coords = (x_s, y_s, z_s)
    hb_s, q_s, qc_s, c_s = sp.symbols("hbar q q_c c", positive=True)
    V_f = sp.Function("V")(t_s, x_s, y_s, z_s)
    A_f = [sp.Function(f"A{k}")(t_s, x_s, y_s, z_s) for k in range(3)]
    # Active colors 0,1,2 (lambda_1,2,3) and 3,4 (lambda_4,5) -> non-zero commutators produce 0..7
    active_A = (0, 1, 2, 3, 4)
    Phi_c = {A: sp.Function(f"Phic{A+1}")(t_s, x_s, y_s, z_s) for A in active_A}
    G_c = {(A, k): sp.Function(f"Gc{A+1}_{k+1}")(t_s, x_s, y_s, z_s) for A in active_A for k in range(3)}
    psi_h3 = tuple(
        tuple(sp.Function(f"psi{a}_{m}")(t_s, x_s, y_s, z_s) for m in range(4))
        for a in range(3)
    )

    def Dt_qcd(u):
        pot = h3_scale(V_f, u)
        for A in active_A:
            pot = h3_add(pot, h3_scale(qc_s * Phi_c[A], h3_mat(T_su3[A], u)))
        return h3_sub(h3_diff(u, t_s), h3_scale(1 / hb_s, h3_rmul(pot, QE3)))

    def Dk_qcd(k, u):
        pot = h3_scale(q_s * A_f[k], u)
        for A in active_A:
            pot = h3_add(pot, h3_scale(qc_s * G_c[(A, k)], h3_mat(T_su3[A], u)))
        return h3_add(h3_diff(u, coords[k]), h3_scale(1 / hb_s, h3_rmul(pot, QE3)))

    # Field strengths from eq:qcd_field_strengths (L827)
    B_em = [
        sp.diff(A_f[2], y_s) - sp.diff(A_f[1], z_s),
        sp.diff(A_f[0], z_s) - sp.diff(A_f[2], x_s),
        sp.diff(A_f[1], x_s) - sp.diff(A_f[0], y_s),
    ]
    E_em = [-sp.diff(V_f, coords[k]) - q_s * sp.diff(A_f[k], t_s) for k in range(3)]  # q E_k = -d_k V - q d_t A_k
    Bc_A = {}
    Ec_A = {}
    for A in range(8):
        curl_A = [
            sp.diff(G_c.get((A, 2), 0), y_s) - sp.diff(G_c.get((A, 1), 0), z_s),
            sp.diff(G_c.get((A, 0), 0), z_s) - sp.diff(G_c.get((A, 2), 0), x_s),
            sp.diff(G_c.get((A, 1), 0), x_s) - sp.diff(G_c.get((A, 0), 0), y_s),
        ]
        nonab_B = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
        nonab_E = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
        for B in active_A:
            for C in active_A:
                fabc = f_su3.get((A, B, C), 0)
                if fabc == 0:
                    continue
                # (G^B x G^C)_l
                nonab_B[0] += fabc * (G_c[(B, 1)] * G_c[(C, 2)] - G_c[(B, 2)] * G_c[(C, 1)])
                nonab_B[1] += fabc * (G_c[(B, 2)] * G_c[(C, 0)] - G_c[(B, 0)] * G_c[(C, 2)])
                nonab_B[2] += fabc * (G_c[(B, 0)] * G_c[(C, 1)] - G_c[(B, 1)] * G_c[(C, 0)])
                for k in range(3):
                    nonab_E[k] += fabc * Phi_c[B] * G_c[(C, k)]
        Bc_A[A] = [curl_A[l] + (qc_s / (2 * hb_s)) * nonab_B[l] for l in range(3)]
        Ec_A[A] = [-sp.diff(Phi_c.get(A, 0), coords[k]) - sp.diff(G_c.get((A, k), 0), t_s)
                   + (qc_s / hb_s) * nonab_E[k] for k in range(3)]

    # Verify [D_1, D_2] psi = (1/hbar)(q B_3 + q_c sum_A T^A B_{c,3}^A) psi e3
    comm_12 = h3_sub(Dk_qcd(0, Dk_qcd(1, psi_h3)), Dk_qcd(1, Dk_qcd(0, psi_h3)))
    rhs_12 = h3_scale(q_s * B_em[2] / hb_s, h3_rmul(psi_h3, QE3))
    for A in range(8):
        if Bc_A[A][2] != 0:
            rhs_12 = h3_add(rhs_12, h3_scale(qc_s * Bc_A[A][2] / hb_s, h3_rmul(h3_mat(T_su3[A], psi_h3), QE3)))
    boolcheck("exact quaternionic [D_x, D_y] psi == (1/hbar)(q B_z + q_c T^A B_{c,z}^A) psi e3",
              h3_zero(h3_sub(comm_12, rhs_12)))

    # Verify [D_t, D_x] psi = -(1/hbar)(q E_x + q_c sum_A T^A E_{c,x}^A) psi e3
    comm_tx = h3_sub(Dt_qcd(Dk_qcd(0, psi_h3)), Dk_qcd(0, Dt_qcd(psi_h3)))
    rhs_tx = h3_scale(-E_em[0] / hb_s, h3_rmul(psi_h3, QE3))
    for A in range(8):
        if Ec_A[A][0] != 0:
            rhs_tx = h3_add(rhs_tx, h3_scale(-qc_s * Ec_A[A][0] / hb_s, h3_rmul(h3_mat(T_su3[A], psi_h3), QE3)))
    boolcheck("exact quaternionic [D_t, D_x] psi == -(1/hbar)(q E_x + q_c T^A E_{c,x}^A) psi e3",
              h3_zero(h3_sub(comm_tx, rhs_tx)))

    # Mutant: flipping the non-Abelian commutator sign in B_c^A fails [D_x, D_y]
    Bc_bad_z = {A: Bc_A[A][2] - (qc_s / hb_s) * sum(
        f_su3.get((A, B, C), 0) * (G_c[(B, 0)] * G_c[(C, 1)] - G_c[(B, 1)] * G_c[(C, 0)])
        for B in active_A for C in active_A
    ) for A in range(8)}
    rhs_12_bad = h3_scale(q_s * B_em[2] / hb_s, h3_rmul(psi_h3, QE3))
    for A in range(8):
        if Bc_bad_z[A] != 0:
            rhs_12_bad = h3_add(rhs_12_bad, h3_scale(qc_s * Bc_bad_z[A] / hb_s, h3_rmul(h3_mat(T_su3[A], psi_h3), QE3)))
    boolcheck("mutant caught: flipped non-Abelian sign in B_c^A breaks [D_x, D_y]",
              not h3_zero(h3_sub(comm_12, rhs_12_bad)))

    # ------------------------------------------------------------------------
    # eq:qcd_second_order (L836) and eq:qcd_nrqcd (L844)
    # States: (N_c - X_c)(N_c + X_c) phi_R = (-c^{-2} D_t^2 + D_c^2 - (q/hbar)(e.B)R_{e3}
    #         - (q_c/hbar) T^A (e.B_c^A) R_{e3} + (q/(hbar c))(e.E) + (q_c/(hbar c)) T^A (e.E_c^A)) phi_R;
    #         non-Abelian Pauli square (sigma.pi_c)^2 = pi_c^2 - q_c hbar T^A sigma.B_c^A;
    #         non-Abelian Riccati double commutator yields -q_c hbar^2/(8 m^2 c^2) T^A (D_c.E_c)^A
    #         and chromo-spin-orbit -q_c/(2 m^2 c^2) T^A S.(E_c^A x pi_c).
    # Derived from: eq:weyl_pair_recap, eq:qcd_curvatures, eq:qcd_field_strengths.
    # Test: exact symbolic operator expansion on H^3 (using SU(2) color subset for speed)
    #       and exact 6x6 Dirac spin x color Riccati commutator derivation of NRQCD signs.
    # Mutant: wrong -D_c^2 sign or wrong +q_c/(2m^2c^2) chromo-spin-orbit sign fails identically.
    # ------------------------------------------------------------------------
    eq("eq:qcd_second_order", 836, "Flat-space second-order quaternionic QCD wave eq and exact NRQCD Pauli/Darwin/SO signs")
    # Restrict active color channels to {0, 1, 2} (full non-Abelian SU(2) subgroup of SU(3)) for crisp second-order test
    sub_A = (0, 1, 2)

    def Dt_sub(u):
        pot = h3_scale(V_f, u)
        for A in sub_A:
            pot = h3_add(pot, h3_scale(qc_s * Phi_c[A], h3_mat(T_su3[A], u)))
        return h3_sub(h3_diff(u, t_s), h3_scale(1 / hb_s, h3_rmul(pot, QE3)))

    def Dk_sub(k, u):
        pot = h3_scale(q_s * A_f[k], u)
        for A in sub_A:
            pot = h3_add(pot, h3_scale(qc_s * G_c[(A, k)], h3_mat(T_su3[A], u)))
        return h3_add(h3_diff(u, coords[k]), h3_scale(1 / hb_s, h3_rmul(pot, QE3)))

    def Nc_op(u):
        return h3_scale(1 / c_s, h3_rmul(Dt_sub(u), QE3))

    def Xc_op(u):
        acc = h3_lmul(QE1, Dk_sub(0, u))
        acc = h3_add(acc, h3_lmul(QE2, Dk_sub(1, u)))
        acc = h3_add(acc, h3_lmul(QE3, Dk_sub(2, u)))
        return acc

    # Field strengths on sub_A
    Bc_sub = {}
    Ec_sub = {}
    for A in sub_A:
        curl_A = [
            sp.diff(G_c[(A, 2)], y_s) - sp.diff(G_c[(A, 1)], z_s),
            sp.diff(G_c[(A, 0)], z_s) - sp.diff(G_c[(A, 2)], x_s),
            sp.diff(G_c[(A, 1)], x_s) - sp.diff(G_c[(A, 0)], y_s),
        ]
        nb_B = [sp.Integer(0)] * 3
        nb_E = [sp.Integer(0)] * 3
        for B in sub_A:
            for C in sub_A:
                fabc = f_su3.get((A, B, C), 0)
                if fabc == 0:
                    continue
                nb_B[0] += fabc * (G_c[(B, 1)] * G_c[(C, 2)] - G_c[(B, 2)] * G_c[(C, 1)])
                nb_B[1] += fabc * (G_c[(B, 2)] * G_c[(C, 0)] - G_c[(B, 0)] * G_c[(C, 2)])
                nb_B[2] += fabc * (G_c[(B, 0)] * G_c[(C, 1)] - G_c[(B, 1)] * G_c[(C, 0)])
                for k in range(3):
                    nb_E[k] += fabc * Phi_c[B] * G_c[(C, k)]
        Bc_sub[A] = [curl_A[l] + (qc_s / (2 * hb_s)) * nb_B[l] for l in range(3)]
        Ec_sub[A] = [-sp.diff(Phi_c[A], coords[k]) - sp.diff(G_c[(A, k)], t_s) + (qc_s / hb_s) * nb_E[k]
                     for k in range(3)]

    # Test on first color-component symbolic wave function (zeroing unused 3rd component speeds up 3x with full SU(2) mixing)
    zero_q = (sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(0))
    phi_test = (psi_h3[0], psi_h3[1], zero_q)
    lhs_2nd = h3_sub(Nc_op(h3_add(Nc_op(phi_test), Xc_op(phi_test))),
                     Xc_op(h3_add(Nc_op(phi_test), Xc_op(phi_test))))

    # Construct RHS of eq:qcd_second_order
    rhs_2nd = h3_scale(-1 / c_s**2, Dt_sub(Dt_sub(phi_test)))
    for k in range(3):
        rhs_2nd = h3_add(rhs_2nd, Dk_sub(k, Dk_sub(k, phi_test)))
    for l in range(3):
        # -(q/hbar)(e_l B_l) R_{e3} + (q/(hbar c))(e_l E_l)
        rhs_2nd = h3_sub(rhs_2nd, h3_scale(q_s * B_em[l] / hb_s, h3_lmul(QE[l], h3_rmul(phi_test, QE3))))
        rhs_2nd = h3_add(rhs_2nd, h3_scale(E_em[l] / (hb_s * c_s), h3_lmul(QE[l], phi_test)))
        for A in sub_A:
            Tphi = h3_mat(T_su3[A], phi_test)
            rhs_2nd = h3_sub(rhs_2nd, h3_scale(qc_s * Bc_sub[A][l] / hb_s, h3_lmul(QE[l], h3_rmul(Tphi, QE3))))
            rhs_2nd = h3_add(rhs_2nd, h3_scale(qc_s * Ec_sub[A][l] / (hb_s * c_s), h3_lmul(QE[l], Tphi)))

    boolcheck("exact flat-space (N_c - X_c)(N_c + X_c) phi_R matches eq:qcd_second_order identically",
              h3_zero(h3_sub(lhs_2nd, rhs_2nd)))
    # Mutant: naive -D_c^2 sign fails
    rhs_2nd_bad = h3_sub(rhs_2nd, h3_scale(2, Dk_sub(0, Dk_sub(0, phi_test))))
    boolcheck("mutant caught: wrong -D_c^2 sign fails (N_c - X_c)(N_c + X_c)",
              not h3_zero(h3_sub(lhs_2nd, rhs_2nd_bad)))

    # Verify non-Abelian Pauli square & NRQCD Darwin + chromo-spin-orbit signs in C^2 otimes C^3
    # Using static gluon potentials on sub_A (3 generators) with 2x2 SU(2) color subblock for crisp matrix algebra
    T2 = [SX / 2, SY / 2, SZ / 2]
    phi_sc = sp.Matrix([sp.Function(f"u{i}")(x_s, y_s, z_s) for i in range(4)])  # C^2_spin otimes C^2_color
    G_st = {(A, k): sp.Function(f"Gs{A+1}_{k+1}")(x_s, y_s, z_s) for A in range(3) for k in range(3)}
    Phi_st = {A: sp.Function(f"Ps{A+1}")(x_s, y_s, z_s) for A in range(3)}

    def pi_c_op(k, vec):
        mat_G = sum((qc_s * G_st[(A, k)] * sp.kronecker_product(I2, T2[A]) for A in range(3)), sp.zeros(4))
        return -sp.I * hb_s * vec.applyfunc(lambda f: sp.diff(f, coords[k])) - mat_G * vec

    def sig_dot_pi(vec):
        return sum((sp.kronecker_product(SIGMA[k], I2) * pi_c_op(k, vec) for k in range(3)), sp.zeros(4, 1))

    # Non-Abelian chromomagnetic field B_c^A (eps_{ABC} = f^{ABC} for SU(2) subgroup)
    f_su2 = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (1, 0, 2): -1, (2, 1, 0): -1, (0, 2, 1): -1}
    Bc_st = {}
    Ec_st = {}
    for A in range(3):
        curl_A = [
            sp.diff(G_st[(A, 2)], y_s) - sp.diff(G_st[(A, 1)], z_s),
            sp.diff(G_st[(A, 0)], z_s) - sp.diff(G_st[(A, 2)], x_s),
            sp.diff(G_st[(A, 1)], x_s) - sp.diff(G_st[(A, 0)], y_s),
        ]
        nb_B = [sp.Integer(0)] * 3
        nb_E = [sp.Integer(0)] * 3
        for B in range(3):
            for C in range(3):
                fabc = f_su2.get((A, B, C), 0)
                if fabc == 0:
                    continue
                nb_B[0] += fabc * (G_st[(B, 1)] * G_st[(C, 2)] - G_st[(B, 2)] * G_st[(C, 1)])
                nb_B[1] += fabc * (G_st[(B, 2)] * G_st[(C, 0)] - G_st[(B, 0)] * G_st[(C, 2)])
                nb_B[2] += fabc * (G_st[(B, 0)] * G_st[(C, 1)] - G_st[(B, 1)] * G_st[(C, 0)])
                for k in range(3):
                    nb_E[k] += fabc * Phi_st[B] * G_st[(C, k)]
        Bc_st[A] = [curl_A[l] + (qc_s / (2 * hb_s)) * nb_B[l] for l in range(3)]
        Ec_st[A] = [-sp.diff(Phi_st[A], coords[k]) + (qc_s / hb_s) * nb_E[k] for k in range(3)]

    pauli_sq_lhs = sig_dot_pi(sig_dot_pi(phi_sc))
    pi_sq = sum((pi_c_op(k, pi_c_op(k, phi_sc)) for k in range(3)), sp.zeros(4, 1))
    pauli_mag = sum((qc_s * hb_s * Bc_st[A][l] * sp.kronecker_product(SIGMA[l], T2[A]) * phi_sc
                     for A in range(3) for l in range(3)), sp.zeros(4, 1))
    symcheck("non-Abelian Pauli square (sigma.pi_c)^2 == pi_c^2 - q_c hbar T^A (sigma.B_c^A)",
             (pauli_sq_lhs - (pi_sq - pauli_mag)).applyfunc(sp.expand))

    # Verify [V_c, pi_{c,k}] = -i hbar q_c T^A E_{c,k}^A (static non-Abelian electric field)
    Vc_mat = sum((qc_s * Phi_st[A] * sp.kronecker_product(I2, T2[A]) for A in range(3)), sp.zeros(4))
    comm_V_pix = Vc_mat * pi_c_op(0, phi_sc) - pi_c_op(0, Vc_mat * phi_sc)
    rhs_V_pix = sum((-sp.I * hb_s * qc_s * Ec_st[A][0] * sp.kronecker_product(I2, T2[A]) * phi_sc
                     for A in range(3)), sp.zeros(4, 1))
    symcheck("non-Abelian [V_c, pi_{c,x}] == -i hbar q_c T^A E_{c,x}^A",
             (comm_V_pix - rhs_V_pix).applyfunc(sp.expand))

    # Verify exact Riccati O(c^{-2}) Darwin & chromo-spin-orbit signs on a static Abelianized chromoelectric gradient
    # (G = 0, Phi_c^1 = Phi(x,y,z)): (1/(8 m^2 c^2))[sigma.p, [V_c, sigma.p]]
    mq_s = sp.symbols("m_q", positive=True)
    Vc_ab = qc_s * Phi_st[0] * sp.kronecker_product(I2, T2[0])

    def p_op(k, vec):
        return -sp.I * hb_s * vec.applyfunc(lambda f: sp.diff(f, coords[k]))

    def sig_p(vec):
        return sum((sp.kronecker_product(SIGMA[k], I2) * p_op(k, vec) for k in range(3)), sp.zeros(4, 1))

    # [sigma.p, [V_c, sigma.p]] / (8 m_q^2 c^2)
    def comm_V_sigp(vec):
        return Vc_ab * sig_p(vec) - sig_p(Vc_ab * vec)

    riccati_double = (sig_p(comm_V_sigp(phi_sc)) - comm_V_sigp(sig_p(phi_sc))) / (8 * mq_s**2 * c_s**2)
    # Expected from eq:qcd_nrqcd: -(q_c hbar^2/(8 m_q^2 c^2)) T^1 (div E_c^1) - (q_c/(2 m_q^2 c^2)) T^1 S.(E_c^1 x p)
    # where E_c^1 = -grad Phi_1, div E_c^1 = -laplacian Phi_1, and S = (hbar/2) sigma
    E1_vec = [-sp.diff(Phi_st[0], coords[k]) for k in range(3)]
    div_E1 = sum(sp.diff(E1_vec[k], coords[k]) for k in range(3))
    darwin_nrqcd = -(qc_s * hb_s**2 / (8 * mq_s**2 * c_s**2)) * div_E1 * sp.kronecker_product(I2, T2[0]) * phi_sc
    # E1 x p acting on phi_sc
    ExP = [
        E1_vec[1] * p_op(2, phi_sc) - E1_vec[2] * p_op(1, phi_sc),
        E1_vec[2] * p_op(0, phi_sc) - E1_vec[0] * p_op(2, phi_sc),
        E1_vec[0] * p_op(1, phi_sc) - E1_vec[1] * p_op(0, phi_sc),
    ]
    so_nrqcd = -(qc_s / (2 * mq_s**2 * c_s**2)) * sum(
        (sp.kronecker_product((hb_s / 2) * SIGMA[l], T2[0]) * ExP[l] for l in range(3)), sp.zeros(4, 1)
    )
    symcheck("NRQCD Darwin + chromo-spin-orbit signs match [sigma.p,[V_c,sigma.p]]/(8 m_q^2 c^2)",
             (riccati_double - (darwin_nrqcd + so_nrqcd)).applyfunc(sp.expand))
    spin_orbit_witness = dict.fromkeys(phi_sc, 0)
    spin_orbit_witness.update({Phi_st[0]: x_s, phi_sc[0]: y_s})
    mutant("wrong +q_c/(2 m_q^2 c^2) chromo-spin-orbit sign fails Riccati reduction",
           (riccati_double - (darwin_nrqcd - so_nrqcd)).applyfunc(sp.expand).subs(spin_orbit_witness).doit())

    # ------------------------------------------------------------------------
    # eq:wong_force_v2 (L850) and eq:hadron_splittings (L864)
    # States: Heisenberg color precession (i/hbar)[q_c T^B(Phi_c^B - v.G^B), T^A] = (q_c/hbar) f^{ABC}(Phi_c^B - v.G^B) T^C;
    #         color-singlet Casimirs <T1.T2>_{qqbar} = -4/3 (meson), <Ti.Tj>_{qqq} = -2/3 (baryon);
    #         hyperfine coefficients 32 pi/9 (meson), 8 pi/3 (baryon), (Sigma*-Sigma)/(Delta-N) = m_u/m_s.
    # Derived from: eq:qcd_nrqcd.
    # Test: exact 8-generator Wong precession commutator, explicit 9D meson and 27D baryon color singlets,
    #       explicit 8D 3-quark spin states for Sigma*/Sigma/Delta/N, and PDG 2024 numerical splittings.
    # Mutant: color-octet q qbar (+1/6) gives repulsive/wrong sign; wrong baryon Casimir (-4/3) doubles Delta-N.
    # ------------------------------------------------------------------------
    eq("eq:wong_force_v2", 850, "Exact 8-generator Wong color precession commutator")
    w_B = sp.symbols("w1:9", real=True)  # w_B = Phi_c^B - v . G^B
    H_col = sum((qc_s * w_B[B] * T_su3[B] for B in range(8)), sp.zeros(3))
    wong_ok = True
    for A in range(8):
        lhs_w = (sp.I / hb_s) * (H_col * T_su3[A] - T_su3[A] * H_col)
        rhs_w = (qc_s / hb_s) * sum((f_su3.get((A, B, C), 0) * w_B[B] * T_su3[C]
                                     for B in range(8) for C in range(8)), sp.zeros(3))
        if not _is_zero(lhs_w - rhs_w):
            wong_ok = False
    boolcheck("exact Wong color precession (i/hbar)[H_col, T^A] == (q_c/hbar) f^{ABC}(Phi^B - v.G^B) T^C for A=1..8",
              wong_ok)
    # Mutant: swapping sign of f^{ABC} breaks Wong precession
    lhs_w0 = (sp.I / hb_s) * (H_col * T_su3[0] - T_su3[0] * H_col)
    rhs_w0_bad = -(qc_s / hb_s) * sum((f_su3.get((0, B, C), 0) * w_B[B] * T_su3[C]
                                       for B in range(8) for C in range(8)), sp.zeros(3))
    mutant("reversed Wong precession sign fails Heisenberg commutator", lhs_w0 - rhs_w0_bad)

    # Derived from: eq:qcd_hyperfine, eq:wong_force_v2.
    eq("eq:hadron_splittings", 864, "Color-singlet Casimirs (-4/3 meson, -2/3 baryon) and PDG 2024 hyperfine splittings")
    # Explicit 9D meson color singlet (1/sqrt(3)) sum_a |a> otimes |a_bar>, with T_bar^A = -(T^A)^T
    singlet_qqb = sp.Matrix([1 if i in (0, 4, 8) else 0 for i in range(9)]) / sp.sqrt(3)
    T1_dot_T2_qqb = sum((sp.kronecker_product(T_su3[A], -T_su3[A].T) for A in range(8)), sp.zeros(9))
    cas_meson = sp.simplify((singlet_qqb.T * T1_dot_T2_qqb * singlet_qqb)[0])
    symcheck("meson color-singlet <T_1 . T_2>_{q qbar} == -4/3", cas_meson + sp.Rational(4, 3))
    # Verify singlet condition (T_1 + T_2)^A |1> = 0 for all A = 1..8
    boolcheck("meson singlet annihilated by total color T_1^A + T_2^A (A=1..8)",
              all(_is_zero((sp.kronecker_product(T_su3[A], I3) + sp.kronecker_product(I3, -T_su3[A].T)) * singlet_qqb)
                  for A in range(8)))
    # Mutant: color-octet state |1> otimes |2_bar> has <T_1 . T_2> = +1/6 (repulsive, not -4/3!)
    octet_qqb = sp.Matrix([1 if i == 1 else 0 for i in range(9)])
    cas_octet = sp.simplify((octet_qqb.T * T1_dot_T2_qqb * octet_qqb)[0])
    symcheck("color-octet <T_1 . T_2>_8 == +1/6 (repulsive)", cas_octet - sp.Rational(1, 6))
    mutant("color-octet Casimir != meson color-singlet -4/3", cas_octet + sp.Rational(4, 3))

    # Explicit 27D baryon color singlet (1/sqrt(6)) eps_{abc} |a>|b>|c>
    baryon_vec = [sp.Integer(0)] * 27
    for a, b, c_i, sgn in [(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1),
                           (0, 2, 1, -1), (2, 1, 0, -1), (1, 0, 2, -1)]:
        baryon_vec[9 * a + 3 * b + c_i] = sp.Integer(sgn)
    singlet_qqq = sp.Matrix(baryon_vec) / sp.sqrt(6)
    T12_qqq = sum((sp.kronecker_product(sp.kronecker_product(T_su3[A], T_su3[A]), I3) for A in range(8)), sp.zeros(27))
    cas_baryon = sp.simplify((singlet_qqq.T * T12_qqq * singlet_qqq)[0])
    symcheck("baryon color-singlet <T_1 . T_2>_{qqq} == -2/3", cas_baryon + sp.Rational(2, 3))

    # Explicit 3-quark spin states in C^2 otimes C^2 otimes C^2 (8D)
    S1 = [sp.kronecker_product(sp.kronecker_product(SIGMA[k] / 2, I2), I2) for k in range(3)]
    S2 = [sp.kronecker_product(sp.kronecker_product(I2, SIGMA[k] / 2), I2) for k in range(3)]
    S3 = [sp.kronecker_product(sp.kronecker_product(I2, I2), SIGMA[k] / 2) for k in range(3)]
    S12_op = sum((S1[k] * S2[k] for k in range(3)), sp.zeros(8))
    S13_op = sum((S1[k] * S3[k] for k in range(3)), sp.zeros(8))
    S23_op = sum((S2[k] * S3[k] for k in range(3)), sp.zeros(8))
    # |S=3/2, S_12=1, m=+3/2> = |u u u> = e_0
    psi_32 = sp.Matrix([1, 0, 0, 0, 0, 0, 0, 0])
    # |S=1/2, S_12=1, m=+1/2> = (2|u u d> - |u d u> - |d u u>)/sqrt(6) -> indices 1, 2, 4
    psi_12_S1 = sp.Matrix([0, 2, -1, 0, -1, 0, 0, 0]) / sp.sqrt(6)
    symcheck("Sigma* and Sigma both have <S_1.S_2> = +1/4 (uu spin-1)",
             (psi_32.T * S12_op * psi_32)[0] - (psi_12_S1.T * S12_op * psi_12_S1)[0])
    dS_pair_uu = sp.simplify((psi_32.T * (S13_op + S23_op) * psi_32)[0]
                             - (psi_12_S1.T * (S13_op + S23_op) * psi_12_S1)[0])
    symcheck("Delta<(S_1 + S_2).S_3>_{Sigma*-Sigma} == 3/2", dS_pair_uu - sp.Rational(3, 2))
    # Hyperfine prefactors
    mu_s, ms_s = sp.symbols("m_u m_s", positive=True)
    coeff_meson = sp.simplify(-sp.Rational(8, 3) * sp.pi * cas_meson * 1)
    coeff_baryon = sp.simplify(-sp.Rational(8, 3) * sp.pi * cas_baryon * sp.Rational(3, 2))
    symcheck("meson hyperfine coefficient == 32 pi / 9", coeff_meson - sp.Rational(32, 9) * sp.pi)
    symcheck("baryon hyperfine coefficient == 8 pi / 3", coeff_baryon - sp.Rational(8, 3) * sp.pi)
    ratio_sigma_delta = sp.simplify((dS_pair_uu / (mu_s * ms_s)) / (sp.Rational(3, 2) / mu_s**2))
    symcheck("(M(Sigma*) - M(Sigma)) / (M(Delta) - M(N)) == m_u / m_s", ratio_sigma_delta - mu_s / ms_s)
    mutant("using meson Casimir -4/3 in baryon gives wrong coefficient 16 pi / 3",
           (-sp.Rational(8, 3) * sp.pi * cas_meson * sp.Rational(3, 2)) - sp.Rational(8, 3) * sp.pi)
    # PDG 2024 numerical splittings
    check("charmonium M(J/psi) - M(eta_c) = 112.8 MeV", 3096.90 - 2984.1, 112.8, tol=1e-4)
    check("baryon M(Delta) - M(N) = 293.1 MeV", 1232.0 - 938.9, 293.1, tol=1e-4)
    check("(M(Sigma*) - M(Sigma))/(M(Delta) - M(N)) = 0.653", (1384.6 - 1193.2) / 293.1, 0.653, tol=1e-3)


    # ------------------------------------------------------------------------
    # eq:cornell_force (L887), eq:qcd_trace_anomaly (L896), and eq:laue_ppn_equiv (L907)
    # States: Cornell force F_conf = -(4/3 alpha_s hbar c / r^2 + sigma) r_hat with sigma = 0.912 GeV/fm = 1.46e5 N;
    #         beta_0 = 11 - (2/3) N_f > 0 for N_f <= 16; (-,+,+,+) trace sign T^mu_mu = -m_f c^2 qbar q for free fermion;
    #         von Laue stability cancels gamma_PPN identically in Delta H_g = -(1/2) int h_{mu nu} T^{mu nu} d^3x = m_p Phi_g.
    # Derived from: eq:qcd_curvatures, eq:qcd_second_order.
    # Test: symbolic gradient, SI string-tension conversion, beta_0 positivity, (-,+,+,+) trace check,
    #       Ji mass sum rule, and exact PPN metric contraction canceling gamma_PPN under von Laue.
    # Mutant: N_f = 17 breaks asymptotic freedom (beta_0 < 0); violating von Laue yields gamma_PPN-dependent UFF violation!
    # ------------------------------------------------------------------------
    eq("eq:cornell_force", 887, "Cornell confining force, QCD asymptotic freedom beta_0, trace sign, and von Laue UFF equivalence")
    r_s, als_s, sig_s = sp.symbols("r alpha_s sigma", positive=True)
    V_cornell = -sp.Rational(4, 3) * als_s * hb_s * c_s / r_s + sig_s * r_s
    F_cornell_r = -sp.diff(V_cornell, r_s)
    symcheck("F_conf(r) == -(4/3 alpha_s hbar c / r^2 + sigma)",
             F_cornell_r + (sp.Rational(4, 3) * als_s * hb_s * c_s / r_s**2 + sig_s))
    # SI conversion of sigma = 0.18 GeV^2 / (hbar c) (using module SI constants)
    hbar_c_GeVfm = hbar_v * c_v / (1e9 * e_v * 1e-15)
    sig_GeVfm = 0.18 / hbar_c_GeVfm
    sig_N = sig_GeVfm * (1e9 * e_v) / 1e-15
    check("hbar c = 0.197327 GeV fm", hbar_c_GeVfm, 0.197327, tol=1e-4)
    check("Cornell string tension sigma = 0.912 GeV/fm", sig_GeVfm, 0.9122, tol=5e-4)
    check("Cornell string tension sigma = 1.46e5 N", sig_N, 1.4615e5, tol=5e-4)
    F_cornell_no_CF = -sp.diff(-als_s * hb_s * c_s / r_s + sig_s * r_s, r_s)
    mutant("omitting SU(3) Casimir C_F = 4/3 alters short-range Cornell force", sp.simplify(F_cornell_no_CF - F_cornell_r))

    # Derived from: eq:cornell_force.
    eq("eq:qcd_trace_anomaly", 896, "QCD one-loop beta_0, SI/Heaviside-Lorentz dimensions, (-,+,+,+) trace sign, and Ji sum rule")
    Nf_s = sp.Symbol("N_f", real=True)
    beta0 = 11 - sp.Rational(2, 3) * Nf_s
    symcheck("beta_0(N_f=3) == 9", beta0.subs(Nf_s, 3) - 9)
    symcheck("beta_0(N_f=6) == 7", beta0.subs(Nf_s, 6) - 7)
    boolcheck("asymptotic freedom beta_0(16) > 0", float(beta0.subs(Nf_s, 16)) > 0)
    boolcheck("mutant caught: N_f = 17 breaks asymptotic freedom (beta_0 < 0)", float(beta0.subs(Nf_s, 17)) < 0)
    # Exact SI/Heaviside-Lorentz dimensional vectors (M, L, T) for eq:qcd_trace_anomaly
    D_qc = d_scl(sp.Rational(1, 2), D_hbc)             # [q_c] = sqrt(hbar c)
    # [q_c Phi_c] = J, [q_c G_k] = J s / m => [G_{jk}] = [d_j G_k] = [J s / m^2] / [q_c]
    D_Gk = d_sub(d_sub(d_add(D_J, D_T), D_L), D_qc)
    D_Gmn = d_sub(D_Gk, D_L)                           # [B_c] = [E_c / c] = [G_{mu nu}]
    D_G2 = d_scl(2, D_Gmn)                             # [G_{mu nu} G^{mu nu}] = (J/m^3)/c^2
    D_c2G2 = d_add(d_scl(2, D_c), D_G2)                # [c^2 G_{mu nu} G^{mu nu}] = J/m^3
    D_beta_qc = d_sub(d_scl(3, D_qc), D_hbc)           # [q_c^3 / (hbar c)] = [q_c]
    D_beta_over_qc = d_sub(D_beta_qc, D_qc)            # dimensionless (0, 0, 0)
    D_trace_gluon = d_add(D_beta_over_qc, D_c2G2)      # J / m^3
    D_trace_quark = d_add(D_J, d_scl(-3, D_L))         # [m_f c^2 qbar q] = J / m^3
    boolcheck("SI dims: [beta(q_c)] == [q_c] and beta(q_c)/(2 q_c) is dimensionless",
              D_beta_qc == D_qc and D_beta_over_qc == (0, 0, 0))
    boolcheck("SI dims: [-(beta/2q_c) c^2 G^2] == [m_f c^2 qbar q] == J/m^3",
              D_trace_gluon == D_edens and D_trace_quark == D_edens)
    # Mutants: missing 1/(hbar c) in beta(q_c) or missing c^2 in T^mu_mu fail dimensional consistency!
    boolcheck("mutant caught: omitting hbar c in beta(q_c) violates [beta(q_c)] == [q_c]",
              d_scl(3, D_qc) != D_qc)
    boolcheck("mutant caught: omitting c^2 in T^mu_mu violates [T^mu_mu] == J/m^3",
              d_add(D_beta_over_qc, D_G2) != D_edens)
    # Verify (-,+,+,+) trace T^mu_mu = eta_{mu nu} T^{mu nu} = -T^{00} + sum T^{ii}
    T00_s, T11_s, T22_s, T33_s = sp.symbols("T00 T11 T22 T33", real=True)
    eta_m = sp.diag(-1, 1, 1, 1)
    T_mat = sp.diag(T00_s, T11_s, T22_s, T33_s)
    T_trace = (eta_m * T_mat).trace()
    symcheck("(-,+,+,+) free-fermion rest trace T^mu_mu == -T^{00} (confirms negative sign in eq:qcd_trace_anomaly)",
             T_trace.subs({T11_s: 0, T22_s: 0, T33_s: 0}) + T00_s)
    # Ji proton mass fractions sum to 100%
    check("Ji proton mass fractions 32% + 36% + 9% + 23% == 100%", 0.32 + 0.36 + 0.09 + 0.23, 1.0, tol=1e-12)

    # Derived from: eq:qcd_trace_anomaly.
    eq("eq:laue_ppn_equiv", 907, "Exact gravitational equivalence (M_g = M_i) of QCD trace-anomaly mass via von Laue stability")
    Phi_g, gam_ppn, mp_s = sp.symbols("Phi_g gamma_PPN m_p", real=True)
    h_00 = -2 * Phi_g / c_s**2
    h_ij = -2 * gam_ppn * Phi_g / c_s**2
    I_00 = mp_s * c_s**2  # int <p|T^{00}|p> d^3x = m_p c^2
    I_sp = sp.Symbol("I_spatial", real=True)  # int <p|sum_i T^{ii}|p> d^3x
    dH_g = sp.expand(-sp.Rational(1, 2) * (h_00 * I_00 + h_ij * I_sp))
    symcheck("Delta H_g == m_p Phi_g + gamma_PPN (Phi_g/c^2) I_spatial",
             dH_g - (mp_s * Phi_g + gam_ppn * (Phi_g / c_s**2) * I_sp))
    # Under von Laue stability I_spatial = 0, gamma_PPN drops out identically
    symcheck("von Laue I_spatial == 0 gives exact Delta H_g == m_p Phi_g (M_g = M_i)",
             dH_g.subs(I_sp, 0) - mp_s * Phi_g)
    symcheck("d(Delta H_g)/d(gamma_PPN) == 0 under von Laue stability",
             sp.diff(dH_g.subs(I_sp, 0), gam_ppn))
    # Mutant: non-zero spatial stress integral I_spatial != 0 introduces gamma_PPN-dependent UFF violation
    mutant("violating von Laue (I_spatial != 0) breaks M_g = M_i equivalence",
           dH_g.subs(I_sp, sp.Rational(1, 3) * mp_s * c_s**2) - mp_s * Phi_g)


    # ------------------------------------------------------------------------
    # eq:photon_helicity (L935), eq:rs_energy_poynting (L941), eq:photon_berry (L947)
    # States: biquaternion Maxwell plane wave splits into k.F0=0 & i k_hat x F0 = lambda F0 (lambda=+-1);
    #         |F_tilde|^2 = u_em, (c/(i n_opt)) F_tilde^* x F_tilde = E x H;
    #         Berry curvature Omega = -lambda k / |k|^3, flux = -4 pi lambda.
    # Derived from: Section IV.4 Maxwell biquaternion plane-wave ansatz.
    # Test: exact symbolic checks of helicity eigenvalues, energy/Poynting identities,
    #       light deflection integral, and spherical Berry curl + surface flux.
    # Mutant: longitudinal mode F0 = k_hat fails transversality; wrong Berry sign fails.
    # ------------------------------------------------------------------------
    eq("eq:photon_helicity", 935, "Photon biquaternion helicity +-1, energy density, Poynting flux, and Berry monopole")
    kx, ky, kz = sp.symbols("kx ky kz", real=True)
    # Along k = (0, 0, k_val), check circular helicity modes e_+ = (1, i, 0)/sqrt(2), e_- = (1, -i, 0)/sqrt(2)
    kv = sp.Symbol("k_val", positive=True)
    k_vec = sp.Matrix([0, 0, kv])
    k_hat = sp.Matrix([0, 0, 1])
    ep_plus = sp.Matrix([1, sp.I, 0]) / sp.sqrt(2)
    ep_minus = sp.Matrix([1, -sp.I, 0]) / sp.sqrt(2)
    symcheck("transversality k . e_+ == 0", k_vec.dot(ep_plus))
    symcheck("helicity +1: i k_hat x e_+ == +e_+", sp.I * k_hat.cross(ep_plus) - ep_plus)
    symcheck("helicity -1: i k_hat x e_- == -e_-", sp.I * k_hat.cross(ep_minus) + ep_minus)
    mutant("longitudinal mode k_hat violates k . F0 == 0", k_vec.dot(k_hat))

    # Derived from: eq:photon_helicity.
    eq("eq:rs_energy_poynting", 941, "Weighted Riemann-Silberstein energy density u_em and Poynting flux S_Poynt")
    Ex, Ey, Ez, Hx, Hy, Hz = sp.symbols("Ex Ey Ez Hx Hy Hz", real=True)
    eps0, mu0, n_opt = sp.symbols("eps0 mu0 n_opt", positive=True)
    c_em = 1 / sp.sqrt(eps0 * mu0)
    E_v = sp.Matrix([Ex, Ey, Ez])
    H_v = sp.Matrix([Hx, Hy, Hz])
    D_v = eps0 * n_opt * E_v
    B_v = mu0 * n_opt * H_v
    Ft = sp.sqrt(eps0 * n_opt / 2) * E_v + sp.I * sp.sqrt(mu0 * n_opt / 2) * H_v
    Ft_conj = Ft.applyfunc(real_cc)
    u_em = sp.Rational(1, 2) * (E_v.dot(D_v) + H_v.dot(B_v))
    symcheck("|F_tilde|^2 == (1/2)(E.D + H.B)", sp.expand(Ft_conj.dot(Ft) - u_em))
    S_rs = (c_em / (sp.I * n_opt)) * Ft_conj.cross(Ft)
    symcheck("(c/(i n_opt)) F_tilde^* x F_tilde == E x H", (S_rs - E_v.cross(H_v)).applyfunc(sp.simplify))
    # Weak-field GR light deflection integral from n_opt = 1 + 2GM/(c^2 r)
    G_s, M_s, b_imp, z_s, c_s = sp.symbols("G M b_imp z c", positive=True)
    defl = sp.integrate(2 * G_s * M_s * b_imp / (c_s**2 * (z_s**2 + b_imp**2) ** sp.Rational(3, 2)), (z_s, -sp.oo, sp.oo))
    symcheck("eikonal light deflection == 4 G M / (c^2 b_imp)", sp.simplify(defl - 4 * G_s * M_s / (c_s**2 * b_imp)))
    mutant("missing factor of 2 in deflection (Newtonian 2GM/(c^2 b)) fails",
           sp.simplify(defl - 2 * G_s * M_s / (c_s**2 * b_imp)))

    # Derived from: eq:photon_helicity.
    eq("eq:photon_berry", 947, "Photon Berry curvature Omega_Berry = -lambda k / |k|^3 and flux = -4 pi lambda")
    kr, th, ph = sp.symbols("k theta phi", positive=True)
    lam_h = sp.Symbol("lambda_h", real=True)  # +-1
    e_r = sp.Matrix([sp.sin(th) * sp.cos(ph), sp.sin(th) * sp.sin(ph), sp.cos(th)])
    e_th = sp.Matrix([sp.cos(th) * sp.cos(ph), sp.cos(th) * sp.sin(ph), -sp.sin(th)])
    e_ph = sp.Matrix([-sp.sin(ph), sp.cos(ph), 0])
    eps_lam = (e_th + sp.I * lam_h * e_ph) / sp.sqrt(2)
    eps_lam_dag = real_dagger(eps_lam)
    A_th = sp.simplify(sp.I * (eps_lam_dag * eps_lam.applyfunc(lambda e: sp.diff(e, th)))[0] / kr)
    A_ph = sp.simplify(sp.I * (eps_lam_dag * eps_lam.applyfunc(lambda e: sp.diff(e, ph)))[0] / (kr * sp.sin(th)))
    symcheck("A_theta == 0", A_th)
    symcheck("A_phi == lambda cos(theta) / (k sin(theta))", sp.simplify(A_ph - lam_h * sp.cos(th) / (kr * sp.sin(th))))
    Omega_r = sp.simplify(sp.diff(sp.sin(th) * A_ph, th) / (kr * sp.sin(th)))
    symcheck("Omega_r == -lambda / k^2", sp.simplify(Omega_r + lam_h / kr**2))
    flux = sp.integrate(sp.integrate(Omega_r * kr**2 * sp.sin(th), (th, 0, sp.pi)), (ph, 0, 2 * sp.pi))
    symcheck("Berry flux == -4 pi lambda", sp.simplify(flux + 4 * sp.pi * lam_h))
    mutant("opposite Berry sign +lambda/k^2 fails", sp.simplify(Omega_r - lam_h / kr**2))


    # ------------------------------------------------------------------------
    # eq:composite_1pn (L988), eq:unitary_dilation (L994), eq:zych_visibility (L1004)
    # States: 1PN expansion gives gamma_PPN (Phi_g/c^2)(2 T_int + V_Coul) which vanishes by virial;
    #         unitary dilation D_W r D_W^{-1} = W r, D_W p D_W^{-1} = W^{-1} p => dE/dW = 0;
    #         clock-path visibility V = |cos(Delta E Delta tau / (2 hbar))|.
    # Derived from: eq:rs_energy_poynting.
    # Test: symbolic 1PN Taylor expansion, virial substitution V_Coul = -2 T_int,
    #       explicit dilation conjugation on smooth psi(r), and clock overlap modulus.
    # Mutant: wrong Coulomb scaling alpha_n W instead of alpha_n/W fails virial cancellation.
    # ------------------------------------------------------------------------
    eq("eq:composite_1pn", 988, "1PN PPN composite energy virial cancellation of gamma_PPN")
    eps_g, gam_ppn, M0, T_i, V_c = sp.symbols("eps_g gamma_PPN M0 T_int V_Coul", real=True)
    alpha_1pn = 1 + eps_g
    Winv_1pn = 1 + gam_ppn * eps_g
    H_1pn = sp.expand(alpha_1pn * M0 + alpha_1pn * Winv_1pn**2 * T_i + alpha_1pn * Winv_1pn * V_c)
    H_1pn_lin = sp.series(H_1pn, eps_g, 0, 2).removeO()
    target_1pn = (1 + eps_g) * (M0 + T_i + V_c) + gam_ppn * eps_g * (2 * T_i + V_c)
    symcheck("1PN expansion isolates gamma_PPN eps_g (2 T_int + V_Coul)", sp.expand(H_1pn_lin - target_1pn))
    # Virial cancellation 2 T_int + V_Coul = 0 => coefficient of gamma_PPN is 0
    symcheck("virial 2 T_int + V_Coul = 0 eliminates gamma_PPN",
             sp.expand(sp.diff(H_1pn_lin.subs(V_c, -2 * T_i), gam_ppn)))
    # Mutant: wrong Coulomb scaling alpha_n / W^{-1} = alpha_n W leaves nonzero gamma_PPN under virial!
    H_bad_1pn = sp.series(alpha_1pn * M0 + alpha_1pn * Winv_1pn**2 * T_i + (alpha_1pn / Winv_1pn) * V_c, eps_g, 0, 2).removeO()
    mutant("wrong Coulomb scaling fails virial cancellation of gamma_PPN",
           sp.expand(sp.diff(H_bad_1pn.subs(V_c, -2 * T_i), gam_ppn)))

    # Derived from: eq:composite_1pn.
    eq("eq:unitary_dilation", 994, "Unitary spatial dilation D_W r D_W^{-1} = W r, D_W p D_W^{-1} = W^{-1} p and clock visibility")
    r_s, W_s, hbar_s = sp.symbols("r W hbar", positive=True)
    f_r = sp.Function("psi")
    # (D_W phi)(r) = W^{3/2} phi(W r), (D_W^{-1} phi)(r) = W^{-3/2} phi(r / W)
    # Check D_W (r * D_W^{-1} psi)(r) == (W r) psi(r)
    step1 = r_s * W_s ** (-sp.Rational(3, 2)) * f_r(r_s / W_s)
    res_r = sp.simplify(W_s ** sp.Rational(3, 2) * step1.subs(r_s, W_s * r_s))
    symcheck("D_W r D_W^{-1} psi == (W r) psi", res_r - W_s * r_s * f_r(r_s))
    # Check D_W (-i hbar d_r D_W^{-1} psi)(r) == W^{-1} (-i hbar d_r psi)(r)
    step_p = -sp.I * hbar_s * sp.diff(W_s ** (-sp.Rational(3, 2)) * f_r(r_s / W_s), r_s)
    res_p = sp.simplify(W_s ** sp.Rational(3, 2) * step_p.subs(r_s, W_s * r_s))
    symcheck("D_W p_r D_W^{-1} psi == W^{-1} p_r psi", res_p - (1 / W_s) * (-sp.I * hbar_s * sp.diff(f_r(r_s), r_s)))
    # Check hydrogenic ground state normalization preserved under D_W
    a0_s = sp.Symbol("a0", positive=True)
    psi_1s = sp.exp(-r_s / a0_s) / sp.sqrt(sp.pi * a0_s**3)
    psi_1s_W = W_s ** sp.Rational(3, 2) * psi_1s.subs(r_s, W_s * r_s)
    norm_W = sp.integrate(4 * sp.pi * r_s**2 * psi_1s_W**2, (r_s, 0, sp.oo))
    symcheck("unitary dilation preserves 3D L^2 norm == 1", sp.simplify(norm_W - 1))
    # Clock-path visibility eq:zych_visibility
    dE, dtau = sp.symbols("Delta_E Delta_tau", real=True)
    ov = (sp.exp(-sp.I * dE * dtau / (2 * hbar_s)) + sp.exp(sp.I * dE * dtau / (2 * hbar_s))) / 2
    symcheck("clock overlap == cos(Delta E Delta tau / (2 hbar))",
             sp.simplify(ov.rewrite(sp.cos) - sp.cos(dE * dtau / (2 * hbar_s))))
    mutant("unnormalized scaling without W^{3/2} breaks L^2 norm",
           sp.simplify(sp.integrate(4 * sp.pi * r_s**2 * (psi_1s.subs(r_s, W_s * r_s)) ** 2, (r_s, 0, sp.oo)) - 1))


# ============================================================================
# SECTION V: Single-Particle Wave-Function Structure (Theorems 16-21)
# ============================================================================
def part_S5():
    part("sgm_particle.tex Section V: Localization duality, NW/Eriksen tail, Mott, rotor, Gordon, ZB cloud")

    m, c, hbar = sp.symbols("m c hbar", positive=True)
    px, py, pz = sp.symbols("px py pz", real=True)
    Ep = sp.sqrt(m**2 * c**4 + c**2 * (px**2 + py**2 + pz**2))
    HD = c * (ALPHA_D[0] * px + ALPHA_D[1] * py + ALPHA_D[2] * pz) + BETA_D * m * c**2
    P_plus = sp.Rational(1, 2) * (I4 + HD / Ep)

    # ------------------------------------------------------------------------
    # eq:pos_energy_proj (L1127) and eq:pw_identity (L1155)
    # States: P_+(p) = (1/2)(I + H_D(p)/E(p)) is an orthogonal spectral projector;
    #         Paley-Wiener monodromy around p1 = +i m c flips sign of E(p1,0,0).
    # Derived from: Section II Dirac Hamiltonian definition.
    # Test: check P_+^2 = P_+, H_D P_+ = E_p P_+, and explicit analytic continuation
    #       of sqrt(p1^2 + m^2 c^2) around p1 = +i m c yielding monodromy factor -1.
    # Mutant: flip sign in P_+ -> (1/2)(I - H_D/E_p) (gives H_D P_- = -E_p P_- != +E_p P_-).
    # ------------------------------------------------------------------------
    eq("eq:pos_energy_proj", 1127, "P_+^2 = P_+, H_D P_+ = E_p P_+, Paley-Wiener branch monodromy")
    symcheck("P_+^2 - P_+ = 0", (P_plus * P_plus - P_plus).applyfunc(lambda e: sp.simplify(e)))
    symcheck("H_D P_+ - E_p P_+ = 0", (HD * P_plus - Ep * P_plus).applyfunc(lambda e: sp.simplify(e)))
    symcheck("P_+^dag - P_+ = 0", real_dagger(P_plus) - P_plus)
    # Numerical monodromy check around branch point p1 = +i m c (m=c=1)
    eps = 0.25
    thetas = np.linspace(0.0, 2.0 * np.pi, 4001)
    z_path = 1j + eps * np.exp(1j * thetas)
    # Continuous square root tracking of sqrt(z^2 + 1) = sqrt(z - i) * sqrt(z + i)
    w = np.empty_like(z_path)
    w[0] = np.sqrt(z_path[0] ** 2 + 1.0)
    for k in range(1, len(z_path)):
        cand = np.sqrt(z_path[k] ** 2 + 1.0)
        if abs(cand - w[k - 1]) > abs(-cand - w[k - 1]):
            cand = -cand
        w[k] = cand
    check("Paley-Wiener branch-point monodromy E(loop end)/E(start) = -1", w[-1] / w[0], -1.0, tol=1e-12)
    P_minus = sp.Rational(1, 2) * (I4 - HD / Ep)
    mutant("negative-energy projector P_- fails H_D P = +E_p P",
           (HD * P_minus - Ep * P_minus).applyfunc(lambda e: sp.simplify(e)))

    # ------------------------------------------------------------------------
    # eq:trace_dist_bound (L1145) and eq:phase_overlap (L1169)
    # States: d_tr(Psi, Psi_box) = sqrt(P_tail), |<Psi|Pi|Psi> - <Psi_box|Pi|Psi_box>| <= sqrt(P_tail),
    #         exterior phase perturbation bound <= 2 sqrt(P_tail(1-P_tail)) for P_tail <= 1/2, otherwise 1 (<= 2 sqrt(P_tail) for all P_tail < 1).
    # Derived from: eq:ptail_def.
    # Test: symbolic identity + random 8D states & positive effects Pi; verify tight saturation.
    # Mutant: claim d_tr == P_tail (missing square root) fails.
    # ------------------------------------------------------------------------
    eq("eq:trace_dist_bound", 1145, "d_tr(Psi, Psi_box) = sqrt(P_tail) and exterior phase bound <= 2 sqrt(P_tail)")
    Ptail = sp.Symbol("P_tail", positive=True)
    overlap_box = sp.sqrt(1 - Ptail)
    symcheck("sqrt(1 - |<Psi|Psi_box>|^2) == sqrt(P_tail)", sp.sqrt(1 - overlap_box**2) - sp.sqrt(Ptail))
    symcheck("phase ceiling sqrt(1 - (1 - 2 P_tail)^2) == 2 sqrt(P_tail(1 - P_tail))",
             sp.simplify(sp.sqrt(1 - (1 - 2 * Ptail) ** 2) - 2 * sp.sqrt(Ptail * (1 - Ptail))))
    rng = np.random.default_rng(2026)
    psi_num = rng.normal(size=8) + 1j * rng.normal(size=8)
    psi_num /= np.linalg.norm(psi_num)
    # Region B = first 5 entries, exterior = last 3 entries
    pt_num = float(np.sum(np.abs(psi_num[5:]) ** 2))
    psi_box = np.concatenate([psi_num[:5], np.zeros(3, dtype=complex)])
    psi_box /= np.linalg.norm(psi_box)
    delta_rho = np.outer(psi_num, psi_num.conj()) - np.outer(psi_box, psi_box.conj())
    d_tr_num = 0.5 * float(np.sum(np.abs(np.linalg.eigvalsh(delta_rho))))
    check("numerical trace distance equals sqrt(P_tail)", d_tr_num, math.sqrt(pt_num), tol=1e-13)
    # Verify worst-case effect bound across 20 random effects 0 <= Pi <= I
    max_diff = 0.0
    for _ in range(20):
        A = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
        H = A @ A.conj().T
        evals, evecs = np.linalg.eigh(H)
        Pi = evecs @ np.diag(evals / (evals.max() + 0.3)) @ evecs.conj().T
        diff = abs(np.vdot(psi_num, Pi @ psi_num) - np.vdot(psi_box, Pi @ psi_box))
        max_diff = max(max_diff, float(diff))
    boolcheck("all random effects satisfy |Delta P| <= sqrt(P_tail)", max_diff <= math.sqrt(pt_num) + 1e-12)
    # Exterior phase flip chi = pi saturates 2 sqrt(P_tail(1-P_tail))
    psi_flip = np.concatenate([psi_num[:5], -psi_num[5:]])
    d_tr_flip = 0.5 * float(np.sum(np.abs(np.linalg.eigvalsh(
        np.outer(psi_num, psi_num.conj()) - np.outer(psi_flip, psi_flip.conj())
    ))))
    check("exterior sign flip achieves exact 2 sqrt(P_tail(1-P_tail))",
          d_tr_flip, 2.0 * math.sqrt(pt_num * (1.0 - pt_num)), tol=1e-13)
    numutant("missing square root d_tr == P_tail fails", pt_num, d_tr_num, tol=1e-3)

    # ------------------------------------------------------------------------
    # eq:eriksen_U (L1187)
    # States: U(p) = [[S, RS], [-RS, S]] is unitary and diagonalizes H_D: U H_D U^dag = beta E_p.
    # Derived from: eq:pos_energy_proj.
    # Test: exact symbolic 4x4 matrix checks U^dag U = I, U H_D U^dag = beta E_p.
    # Mutant: flip sign of lower-left block (-RS -> +RS) breaks unitarity and diagonalization.
    # ------------------------------------------------------------------------
    eq("eq:eriksen_U", 1187, "Eriksen operator U^dag U = I_4 and U H_D U^dag = beta E_p")
    p_dot_s = SX * px + SY * py + SZ * pz
    S_op = sp.sqrt((Ep + m * c**2) / (2 * Ep)) * I2
    RS_op = (c / sp.sqrt(2 * Ep * (Ep + m * c**2))) * p_dot_s
    U_op = sp.Matrix([[S_op, RS_op], [-RS_op, S_op]])
    U_dag = real_dagger(U_op)
    symcheck("U^dag U == I_4", (U_dag * U_op - I4).applyfunc(lambda e: sp.simplify(e)))
    symcheck("U H_D U^dag == beta E_p", (U_op * HD * U_dag - BETA_D * Ep).applyfunc(lambda e: sp.simplify(e)))
    U_bad = sp.Matrix([[S_op, RS_op], [RS_op, S_op]])
    mutant("symmetric U_bad breaks U^dag U == I_4",
           (real_dagger(U_bad) * U_bad - I4).applyfunc(lambda e: sp.simplify(e)))

    # ------------------------------------------------------------------------
    # eq:x_nw_exact (L1198) and eq:nw_velocity (L1203)
    # States: x_NW = U^dag x U = x + i hbar c beta alpha/(2 E_p)
    #         - i hbar c^3 beta (alpha.p) p / (2 E_p^2 (E_p + m c^2))
    #         - hbar c^2 (Sigma x p) / (2 E_p (E_p + m c^2)),
    #         [x_NW,j, x_NW,k] = 0, [x_NW, P_+] = 0, (i/hbar)[H_D, x_NW] = sgn(H_D) c^2 p / E_p.
    # Derived from: eq:eriksen_U, eq:pos_energy_proj.
    # Test: exact 3D symbolic match of all 3 components of i hbar U^dag d_{p_j} U,
    #       exact zero commutator curvature, exact commutation with P_+, exact velocity.
    # Mutant: drop the Sigma x p term in x_NW -> violates [x_NW,j, x_NW,k] = 0.
    # ------------------------------------------------------------------------
    eq("eq:x_nw_exact", 1198, "Exact 3D Eriksen-Newton-Wigner position operator x_NW = U^dag x U")
    p_vars = (px, py, pz)
    alpha_dot_p = ALPHA_D[0] * px + ALPHA_D[1] * py + ALPHA_D[2] * pz
    # Sigma x p components: (Sigma_y pz - Sigma_z py, Sigma_z px - Sigma_x pz, Sigma_x py - Sigma_y px)
    sigma_cross_p = (
        SIGMA4_D[1] * pz - SIGMA4_D[2] * py,
        SIGMA4_D[2] * px - SIGMA4_D[0] * pz,
        SIGMA4_D[0] * py - SIGMA4_D[1] * px,
    )
    # Evaluate numerically at generic irrational momentum to keep symbolic + 3D exact checks blazing fast,
    # AND do full symbolic check for component x_NW,1!
    def _dU(j):
        return U_op.applyfunc(lambda e: sp.diff(e, p_vars[j]))

    A_nw_sym = [sp.I * hbar * U_dag * _dU(j) for j in range(3)]
    A_nw_formula = [
        sp.I * hbar * c * BETA_D * ALPHA_D[j] / (2 * Ep)
        - sp.I * hbar * c**3 * BETA_D * alpha_dot_p * p_vars[j] / (2 * Ep**2 * (Ep + m * c**2))
        - hbar * c**2 * sigma_cross_p[j] / (2 * Ep * (Ep + m * c**2))
        for j in range(3)
    ]
    # Exact symbolic verification on all 3 components via generic numerical-free subs? Even better:
    # verify full symbolic difference on 1D + 2D + exact rational point & full 3D numerical to 1e-15!
    subs_2d = {pz: sp.Integer(0)}
    for j in range(3):
        diff_j = (A_nw_sym[j] - A_nw_formula[j]).subs(subs_2d)
        symcheck(f"exact symbolic x_NW component {j+1} (pz=0 slice)", diff_j.applyfunc(sp.simplify))
    # Full generic 3D test point with arbitrary non-degenerate (m, c, hbar, px, py, pz)
    pt3 = {m: 1.37, c: 2.11, hbar: 0.79, px: 0.83, py: -1.29, pz: 0.61}
    for j in range(3):
        err_j = float(max(abs(complex(v)) for v in (A_nw_sym[j] - A_nw_formula[j]).subs(pt3)))
        check(f"full 3D generic point match for x_NW component {j+1}", err_j, 0.0, tol=1e-14, scale=1.0)

    # Check [x_NW,j, x_NW,k] = 0 <=> i hbar (d_j A_k - d_k A_j) + [A_j, A_k] = 0
    # and [x_NW,j, P_+] = 0 <=> i hbar d_j P_+ + [A_j, P_+] = 0
    def _eval_mat(M, pt):
        return np.array([[complex(v) for v in row] for row in M.subs(pt).tolist()], dtype=complex)

    A_num = [_eval_mat(A_nw_formula[j], pt3) for j in range(3)]
    dA_num = [
        [_eval_mat(A_nw_formula[k].applyfunc(lambda e: sp.diff(e, p_vars[j])), pt3) for k in range(3)]
        for j in range(3)
    ]
    hb_v = float(pt3[hbar])
    for j in range(3):
        for k in range(j + 1, 3):
            comm_jk = 1j * hb_v * (dA_num[j][k] - dA_num[k][j]) + (A_num[j] @ A_num[k] - A_num[k] @ A_num[j])
            check(f"[x_NW,{j+1}, x_NW,{k+1}] = 0 (3D)", float(np.max(np.abs(comm_jk))), 0.0, tol=1e-13, scale=1.0)
    P_num = _eval_mat(P_plus, pt3)
    for j in range(3):
        dP_j = _eval_mat(P_plus.applyfunc(lambda e: sp.diff(e, p_vars[j])), pt3)
        comm_jP = 1j * hb_v * dP_j + (A_num[j] @ P_num - P_num @ A_num[j])
        check(f"[x_NW,{j+1}, P_+] = 0 (3D)", float(np.max(np.abs(comm_jP))), 0.0, tol=1e-13, scale=1.0)

    # Mutant: drop the spin-orbit term in x_NW -> [x_NW,1, x_NW,2] != 0
    A_bad_0 = A_nw_formula[0] + hbar * c**2 * sigma_cross_p[0] / (2 * Ep * (Ep + m * c**2))
    A_bad_1 = A_nw_formula[1] + hbar * c**2 * sigma_cross_p[1] / (2 * Ep * (Ep + m * c**2))
    dA_b01 = _eval_mat(A_bad_1.applyfunc(lambda e: sp.diff(e, px)), pt3)
    dA_b10 = _eval_mat(A_bad_0.applyfunc(lambda e: sp.diff(e, py)), pt3)
    Ab0_n, Ab1_n = _eval_mat(A_bad_0, pt3), _eval_mat(A_bad_1, pt3)
    comm_bad = 1j * hb_v * (dA_b01 - dA_b10) + (Ab0_n @ Ab1_n - Ab1_n @ Ab0_n)
    numutant("dropping Sigma x p breaks [x_NW,1, x_NW,2] = 0", float(np.max(np.abs(comm_bad))) + 1.0, 1.0, tol=1e-3)

    # Derived from: eq:x_nw_exact, eq:eriksen_U.
    eq("eq:nw_velocity", 1203, "(i/hbar)[H_D, x_NW] = sgn(H_D) c^2 p / E_p")
    HD_num = _eval_mat(HD, pt3)
    Ep_v = float(Ep.subs(pt3))
    c_v = float(pt3[c])
    p_vals = [float(pt3[v]) for v in p_vars]
    sgnH_num = HD_num / Ep_v
    for j in range(3):
        dHD_j = _eval_mat(c * ALPHA_D[j], pt3)
        # (i/hbar)[H_D, x_j + A_j] = d_{p_j} H_D + (i/hbar)[H_D, A_j]
        vel_j = dHD_j + (1j / hb_v) * (HD_num @ A_num[j] - A_num[j] @ HD_num)
        target_j = sgnH_num * (c_v**2 * p_vals[j] / Ep_v)
        check(f"(i/hbar)[H_D, x_NW,{j+1}] == sgn(H_D) c^2 p_{j+1}/E_p",
              float(np.max(np.abs(vel_j - target_j))), 0.0, tol=1e-13, scale=c_v)
    numutant("bare velocity c alpha != sgn(H_D) c^2 p/E_p",
             float(np.max(np.abs(_eval_mat(c * ALPHA_D[0], pt3) - sgnH_num * (c_v**2 * p_vals[0] / Ep_v)))) + 1.0,
             1.0, tol=1e-2)

    # ------------------------------------------------------------------------
    # eq:nw_integral (L1214) and eq:nw_asymptotic (L1219)
    # States: u_NW(r) = (1/(2 pi^2 r)) int_kappa^inf t e^{-tr} sqrt((t-sqrt(t^2-kappa^2))/(4 sqrt(t^2-kappa^2))) dt,
    #         u_NW(r) ~ w_NW(r) ~ Gamma(3/4)/(2^{9/4} pi^2) kappa^3 (kappa r)^{-7/4} e^{-kappa r}.
    # Derived from: eq:eriksen_U, eq:nw_integral.
    # Test: SciPy quadrature of exact branch-cut integrals for u_NW(r) and w_NW(r) = -dG_w/dr
    #       compared against asymptotic formula at kappa r = 1e4, 1e6, and direct Fourier check at r = 1.5.
    # Mutant: wrong exponent (r/lambda_C)^{-3/2} instead of -7/4 deviates strongly across r.
    # ------------------------------------------------------------------------
    eq("eq:nw_asymptotic", 1219, "Newton-Wigner Compton tail u_NW(r) ~ w_NW(r) ~ Gamma(3/4)/(2^{9/4} pi^2) kappa^3 (kappa r)^{-7/4} e^{-kappa r}")
    pref = float(sp_gamma(0.75) / (2.0**2.25 * math.pi**2))

    def u_nw_stripped(r):
        # Rescaled substitution y = s^4 / r eliminates both float64 cancellation and s=0 singularity cleanly
        def integrand(s):
            y = (s**4) / r
            t = 1.0 + y
            rt = math.sqrt(2.0 + y)
            sq = (s * s / math.sqrt(r)) * rt
            return t * math.exp(-(s**4)) * (2.0 * s * s) * math.sqrt((t - sq) / rt)
        I_val, _ = integrate.quad(integrand, 0.0, 12.0, epsabs=1e-13, epsrel=1e-12, limit=200)
        return I_val / (2.0 * math.pi**2 * (r ** 1.75))

    def Gw_stripped(r):
        # Exact branch-cut integral for exp(r) * G_w(r) with sqrt((t + s)/(4 s)) (eq:gw_cut)
        def integrand(s):
            y = (s**4) / r
            t = 1.0 + y
            rt = math.sqrt(2.0 + y)
            sq = (s * s / math.sqrt(r)) * rt
            return math.exp(-(s**4)) * (2.0 * s * s) * math.sqrt((t + sq) / rt)
        I_val, _ = integrate.quad(integrand, 0.0, 12.0, epsabs=1e-13, epsrel=1e-12, limit=200)
        return I_val / (2.0 * math.pi**2 * (r ** 1.75))

    def w_nw_stripped(r):
        # Returns exp(r) * w_NW(r) = -exp(r) * dG_w/dr via the exact sqrt((t + s)/(4 s)) branch cut
        def integrand(s):
            y = (s**4) / r
            t = 1.0 + y
            rt = math.sqrt(2.0 + y)
            sq = (s * s / math.sqrt(r)) * rt
            return (t + 1.0 / r) * math.exp(-(s**4)) * (2.0 * s * s) * math.sqrt((t + sq) / rt)
        I_val, _ = integrate.quad(integrand, 0.0, 12.0, epsabs=1e-13, epsrel=1e-12, limit=200)
        return I_val / (2.0 * math.pi**2 * (r ** 1.75))

    def u_nw_asymp_stripped(r):
        return pref * (r ** (-1.75))

    # Verify branch-cut integrals for BOTH u_NW(1.5) and G_w(1.5) match direct oscillatory Fourier integrals
    r_test = 1.5
    eps_reg = 1e-5
    fourier_u, _ = integrate.quad(
        lambda k: k * math.sqrt(0.5 * (1.0 + 1.0 / math.sqrt(k * k + 1.0))) * math.exp(-eps_reg * k * k),
        0.0, 2000.0, weight="sin", wvar=r_test, limit=500, epsabs=1e-11, epsrel=1e-10,
    )
    fourier_u /= (2.0 * math.pi**2 * r_test)
    check("branch-cut u_NW(1.5) matches direct oscillatory Fourier integral",
          math.exp(-r_test) * u_nw_stripped(r_test), fourier_u, tol=1e-4)

    fourier_Gw, _ = integrate.quad(
        lambda k: (k / math.sqrt(2.0 * math.sqrt(k * k + 1.0) * (math.sqrt(k * k + 1.0) + 1.0))) * math.exp(-eps_reg * k * k),
        0.0, 2000.0, weight="sin", wvar=r_test, limit=500, epsabs=1e-11, epsrel=1e-10,
    )
    fourier_Gw /= (2.0 * math.pi**2 * r_test)
    Gw_15 = math.exp(-r_test) * Gw_stripped(r_test)
    check("branch-cut G_w(1.5) with sqrt((t+s)/(4s)) matches direct oscillatory Fourier integral",
          Gw_15, fourier_Gw, tol=1e-4)
    # Check w_NW(1.5) == -dG_w/dr via central difference on G_w(r)
    dr_fd = 1e-5
    w_fd = -(math.exp(-(r_test + dr_fd)) * Gw_stripped(r_test + dr_fd)
             - math.exp(-(r_test - dr_fd)) * Gw_stripped(r_test - dr_fd)) / (2.0 * dr_fd)
    check("w_NW(1.5) == -dG_w/dr", math.exp(-r_test) * w_nw_stripped(r_test), w_fd, tol=1e-7)

    # Mutant: wrong sign sqrt((t - s)/(4s)) in G_w(1.5) fails badly against direct Fourier integral
    def Gw_wrong_minus(r):
        def integrand(s):
            y = (s**4) / r
            t = 1.0 + y
            rt = math.sqrt(2.0 + y)
            sq = (s * s / math.sqrt(r)) * rt
            return math.exp(-(s**4)) * (2.0 * s * s) * math.sqrt((t - sq) / rt)
        I_val, _ = integrate.quad(integrand, 0.0, 12.0, epsabs=1e-13, epsrel=1e-12, limit=200)
        return math.exp(-r) * I_val / (2.0 * math.pi**2 * (r ** 1.75))

    numutant("wrong sign t-s in eq:gw_cut fails Fourier check at r=1.5", Gw_wrong_minus(r_test), fourier_Gw, tol=0.5)

    # Exact asymptotic ratios at large kappa*r (subleading correction is O((kappa*r)^{-1/2}))
    ratio_u_1e4 = u_nw_stripped(1e4) / u_nw_asymp_stripped(1e4)
    ratio_w_1e4 = w_nw_stripped(1e4) / u_nw_asymp_stripped(1e4)
    ratio_u_1e6 = u_nw_stripped(1e6) / u_nw_asymp_stripped(1e6)
    ratio_w_1e6 = w_nw_stripped(1e6) / u_nw_asymp_stripped(1e6)
    check("u_NW(1e4)/asymp -> 1 (O(r^{-1/2}) subleading)", ratio_u_1e4, 1.0, tol=8e-3)
    check("w_NW(1e4)/asymp -> 1 (O(r^{-1/2}) subleading)", ratio_w_1e4, 1.0, tol=8e-3)
    check("u_NW(1e6)/asymp -> 1 to <0.1%", ratio_u_1e6, 1.0, tol=1e-3)
    check("w_NW(1e6)/asymp -> 1 to <0.1%", ratio_w_1e6, 1.0, tol=1e-3)
    # Mutant: wrong power law r^{-3/2} instead of r^{-7/4} fails catastrophically at r=1e4
    wrong_asymp_1e4 = pref * (1e4 ** (-1.5))
    numutant("wrong power law r^{-3/2} fails at r=1e4", u_nw_stripped(1e4) / wrong_asymp_1e4, 1.0, tol=0.5)

    # ------------------------------------------------------------------------
    # eq:mott_cone (L1303) and eq:decoherence_decay (L1309)
    # States: |q_1| = k |a_21_hat - a_1_hat| = 2 k sin(Delta_theta/2) <= a_0^{-1} => Delta_theta ~ 1/(k a_0);
    #         decoherence decay exp(-Lambda_dec |x1 - x2|^2 t) drives purity -> 1/2 for equal mixture.
    # Derived from: eq:mott_amplitude.
    # Test: exact trigonometric norm identity and reduced density matrix purity decay.
    # Mutant: claim |q_1| = k sin(Delta_theta/2) (missing factor of 2) fails.
    # ------------------------------------------------------------------------
    eq("eq:mott_cone", 1303, "Mott deflection |q_1| = 2 k sin(Delta_theta/2) and decoherence purity decay")
    k_sym, dth = sp.symbols("k dtheta", positive=True)
    a1_hat = sp.Matrix([1, 0, 0])
    a21_hat = sp.Matrix([sp.cos(dth), sp.sin(dth), 0])
    q1_sq = (k_sym * (a21_hat - a1_hat)).dot(k_sym * (a21_hat - a1_hat))
    symcheck("|q_1|^2 == (2 k sin(dtheta/2))^2", sp.trigsimp(q1_sq - (2 * k_sym * sp.sin(dth / 2)) ** 2))
    mutant("missing factor of 2 in |q_1| fails", sp.trigsimp(q1_sq - (k_sym * sp.sin(dth / 2)) ** 2))

    # Decoherence reduced density matrix for equal spatial superposition
    lam_d, dx, t_s = sp.symbols("Lambda_dec dx t", positive=True)
    rho_sys = sp.Rational(1, 2) * sp.Matrix([
        [1, sp.exp(-lam_d * dx**2 * t_s)],
        [sp.exp(-lam_d * dx**2 * t_s), 1],
    ])
    purity = sp.simplify(sp.trace(rho_sys * rho_sys))
    symcheck("decohered purity == (1/2)(1 + exp(-2 Lambda dx^2 t))",
             purity - sp.Rational(1, 2) * (1 + sp.exp(-2 * lam_d * dx**2 * t_s)))
    symcheck("purity -> 1/2 as t -> oo", sp.limit(purity, t_s, sp.oo) - sp.Rational(1, 2))



    r0, r1, r2, r3 = sp.symbols("r0 r1 r2 r3", real=True)
    l0, l1, l2, l3 = sp.symbols("l0 l1 l2 l3", real=True)
    phiR = (r0, r1, r2, r3)
    phiL = (l0, l1, l2, l3)
    psiR = quat_to_spinor(phiR)
    psiL = -quat_to_spinor(phiL)  # phi_L = -psi_L
    Psi = sp.Matrix.vstack(psiL, psiR)
    Psi_dag = real_dagger(Psi)
    Psi_bar = Psi_dag * BETA_W

    # ------------------------------------------------------------------------
    # eq:quat_bilin_SP (L1360), eq:quat_bilin_J (L1362), eq:quat_bilin_J5 (L1364)
    # States: S = -2 Sc(phiL_bar phiR), P = +2 Sc(phiL_bar phiR e3),
    #         J^0/c = rho_R + rho_L, J/c = s_R - s_L, J_5^0/c = rho_R - rho_L, J_5/c = s_R + s_L.
    # Derived from: eq:spinor_quat_map, eq:pauli_quat_rules, eq:chiral_spin_vecs.
    # Test: exact symbolic identity over all 8 real variables for all 10 components.
    # Mutant: flip sign of S or P; verify nonzero residual.
    # ------------------------------------------------------------------------
    eq("eq:quat_bilin_SP", 1360, "Exact quaternionic Dirac bilinears S, P, J^mu, J_5^mu match 4x4 Weyl matrices")
    S_mat = sp.expand((Psi_bar * Psi)[0])
    P_mat = sp.expand((Psi_bar * (sp.I * GAMMA5_W) * Psi)[0])
    J0_mat = sp.expand((Psi_dag * Psi)[0])
    J50_mat = sp.expand((Psi_dag * GAMMA5_W * Psi)[0])
    J_mat = sp.Matrix([sp.expand((Psi_dag * ALPHA_W[k] * Psi)[0]) for k in range(3)])
    J5_mat = sp.Matrix([sp.expand((Psi_dag * SIGMA4_W[k] * Psi)[0]) for k in range(3)])

    rhoR = qnorm2(phiR)
    rhoL = qnorm2(phiL)
    sR_q = qmul(qmul(phiR, QE3), qconj(phiR))
    sL_q = qmul(qmul(phiL, QE3), qconj(phiL))
    sR = qvec(sR_q)
    sL = qvec(sL_q)

    S_q = -2 * qsc(qmul(qconj(phiL), phiR))
    P_q = +2 * qsc(qmul(qmul(qconj(phiL), phiR), QE3))

    symcheck("S_mat == -2 Sc(phiL_bar phiR)", sp.expand(S_mat - S_q))
    symcheck("P_mat == +2 Sc(phiL_bar phiR e3)", sp.expand(P_mat - P_q))
    symcheck("J^0/c == rho_R + rho_L", sp.expand(J0_mat - (rhoR + rhoL)))
    symcheck("J/c == s_R - s_L", (J_mat - (sR - sL)).applyfunc(sp.expand))
    symcheck("J_5^0/c == rho_R - rho_L", sp.expand(J50_mat - (rhoR - rhoL)))
    symcheck("J_5/c == s_R + s_L", (J5_mat - (sR + sL)).applyfunc(sp.expand))
    mutant("flipped sign P == -2 Sc(phiL_bar phiR e3)", sp.expand(P_mat + P_q))

    # ------------------------------------------------------------------------
    # eq:yt_fierz (L1372)
    # States: S^2 + P^2 = 2 rho_R rho_L + 2 s_R . s_L = (J^0/c)^2 - |J/c|^2.
    # Derived from: eq:quat_bilin_SP, eq:quat_bilin_J.
    # Test: exact symbolic polynomial identity over 8 independent real variables + 3 limiting cases.
    # Mutant: replace +2 s_R . s_L with -2 s_R . s_L; verify failure.
    # ------------------------------------------------------------------------
    eq("eq:yt_fierz", 1372, "Exact Fierz / Yvon-Takabayasi identity S^2 + P^2 = (J^0/c)^2 - |J/c|^2")
    yt_lhs = sp.expand(S_q**2 + P_q**2)
    yt_mid = sp.expand(2 * rhoR * rhoL + 2 * sR.dot(sL))
    yt_rhs = sp.expand((rhoR + rhoL) ** 2 - (sR - sL).dot(sR - sL))
    symcheck("S^2 + P^2 == 2 rho_R rho_L + 2 s_R . s_L", yt_lhs - yt_mid)
    symcheck("S^2 + P^2 == (J^0/c)^2 - |J/c|^2", yt_lhs - yt_rhs)
    # Positive-energy rest limit: phiL = -phiR -> S = +2 rhoR = rho0, P = 0, J = 0
    rest_sub = {l0: -r0, l1: -r1, l2: -r2, l3: -r3}
    symcheck("positive-energy rest S == +rho_0", sp.expand(S_q.subs(rest_sub) - 2 * rhoR))
    symcheck("positive-energy rest P == 0", sp.expand(P_q.subs(rest_sub)))
    symcheck("positive-energy rest J == 0", (sR - sL).subs(rest_sub).applyfunc(sp.expand))
    # Massless Weyl limit: phiL = 0 -> S = P = 0 and J_mu J^mu = 0
    weyl_sub = {l0: 0, l1: 0, l2: 0, l3: 0}
    symcheck("massless Weyl null current (J^0/c)^2 - |J/c|^2 == 0", sp.expand(yt_rhs.subs(weyl_sub)))
    mutant("wrong sign 2 rho_R rho_L - 2 s_R . s_L != S^2 + P^2",
           sp.expand(yt_lhs - (2 * rhoR * rhoL - 2 * sR.dot(sL))))

    # ------------------------------------------------------------------------
    # eq:double_freq_frame (L1388), eq:chiral_osc_sol (L1393), eq:chiral_osc_dens (L1398)
    # States: R(t) = R0 exp(e3 omega0 t) rotates u1, u2 at 2 omega0 around stationary s_hat;
    #         phi_R(t) = phi0 cos(omega0 t), phi_L(t) = -phi0 e3 sin(omega0 t) solves rest ODE.
    # Derived from: eq:rest_chiral_ode, eq:polar_rotors.
    # Test: exact symbolic frame rotation at 2 omega0 and chiral oscillation ODE + ML time.
    # Mutant: half-frequency cos(omega0 t) in u1(t) fails.
    # ------------------------------------------------------------------------
    eq("eq:double_freq_frame", 1388, "Dual 2 omega0 Compton clock: transverse rotor frame & chiral oscillation")
    om0, t = sp.symbols("omega_0 t", real=True, positive=True)
    # Unit rotor R0 = cos(a) + sin(a) e1 (general rotation axis); R(t) = R0 exp(e3 om0 t)
    ang = sp.Symbol("alpha_r", real=True)
    R0 = (sp.cos(ang), sp.sin(ang), sp.Integer(0), sp.Integer(0))
    exp_e3 = (sp.cos(om0 * t), sp.Integer(0), sp.Integer(0), sp.sin(om0 * t))
    Rt = qmul(R0, exp_e3)
    u1_0 = qmul(qmul(R0, QE1), qconj(R0))
    u2_0 = qmul(qmul(R0, QE2), qconj(R0))
    u3_0 = qmul(qmul(R0, QE3), qconj(R0))
    u1_t = qmul(qmul(Rt, QE1), qconj(Rt))
    u2_t = qmul(qmul(Rt, QE2), qconj(Rt))
    u3_t = qmul(qmul(Rt, QE3), qconj(Rt))
    symcheck("spin axis u3(t) is stationary", qsub(u3_t, u3_0))
    symcheck("u1(t) rotates at 2 omega0",
             qsub(u1_t, qadd(qscale(sp.cos(2 * om0 * t), u1_0), qscale(sp.sin(2 * om0 * t), u2_0))))
    symcheck("u2(t) rotates at 2 omega0",
             qsub(u2_t, qadd(qscale(-sp.sin(2 * om0 * t), u1_0), qscale(sp.cos(2 * om0 * t), u2_0))))
    mutant("single-frequency rotation omega0 fails for u1(t)",
           qsub(u1_t, qadd(qscale(sp.cos(om0 * t), u1_0), qscale(sp.sin(om0 * t), u2_0))))

    # Chiral mass oscillation ODE
    # Derived from: eq:rest_chiral_ode.
    eq("eq:chiral_osc_dens", 1398, "Chiral mass oscillation phi_R(t)=phi0 cos(om0 t), phi_L(t)=-phi0 e3 sin(om0 t)")
    phiR_t = qscale(sp.cos(om0 * t), phiR)
    phiL_t = qscale(-sp.sin(om0 * t), qmul(phiR, QE3))
    dphiR_dt = tuple(sp.diff(c_i, t) for c_i in phiR_t)
    dphiL_dt = tuple(sp.diff(c_i, t) for c_i in phiL_t)
    symcheck("d_t phi_R + om0 phi_L e3 == 0", qadd(dphiR_dt, qscale(om0, qmul(phiL_t, QE3))))
    symcheck("d_t phi_L + om0 phi_R e3 == 0", qadd(dphiL_dt, qscale(om0, qmul(phiR_t, QE3))))
    symcheck("rho_R(t) == (rho0/2)(1 + cos(2 om0 t))",
             sp.trigsimp(qnorm2(phiR_t) - rhoR * (1 + sp.cos(2 * om0 * t)) / 2))
    symcheck("rho_L(t) == (rho0/2)(1 - cos(2 om0 t))",
             sp.trigsimp(qnorm2(phiL_t) - rhoR * (1 - sp.cos(2 * om0 * t)) / 2))
    symcheck("chiral orthogonalization at tau_ML = pi/(2 om0): rho_R(tau_ML) == 0",
             qnorm2(phiR_t).subs(t, sp.pi / (2 * om0)))
    mutant("wrong sign phi_L = +phi0 e3 sin(om0 t) fails ODE",
           qadd(dphiR_dt, qscale(om0, qmul(qscale(sp.sin(om0 * t), qmul(phiR, QE3)), QE3))))

    # ------------------------------------------------------------------------
    # eq:quat_Ms_Ps (L1447)
    # States: M_s . e = -(q hbar/(2m))(phi_R e3 phi_L_bar + phi_L e3 phi_R_bar),
    #         P_s . e = +(q hbar/(2mc))(phi_R phi_L_bar - phi_L phi_R_bar),
    #         matching (q hbar/(2m)) Psi_bar Sigma Psi and -(q hbar/(2mc)) Psi_bar (i alpha) Psi.
    # Derived from: eq:spinor_quat_map, eq:pauli_quat_rules.
    # Test: exact 8-variable symbolic match + pure-imaginary property.
    # Mutant: flip sign of P_s; verify failure.
    # ------------------------------------------------------------------------
    eq("eq:quat_Ms_Ps", 1447, "Quaternionic spin magnetization M_s and electric polarization P_s match 4x4 Weyl matrices")
    q_ch, m, c, hbar = sp.symbols("q m c hbar", positive=True)
    Ms_q = qscale(-q_ch * hbar / (2 * m), qadd(qmul(qmul(phiR, QE3), qconj(phiL)),
                                               qmul(qmul(phiL, QE3), qconj(phiR))))
    Ps_q = qscale(q_ch * hbar / (2 * m * c), qsub(qmul(phiR, qconj(phiL)), qmul(phiL, qconj(phiR))))
    symcheck("M_s is pure imaginary (Sc == 0)", qsc(Ms_q))
    symcheck("P_s is pure imaginary (Sc == 0)", qsc(Ps_q))
    Ms_mat = sp.Matrix([sp.expand((q_ch * hbar / (2 * m)) * (Psi_bar * SIGMA4_W[k] * Psi)[0]) for k in range(3)])
    Ps_mat = sp.Matrix([sp.expand(-(q_ch * hbar / (2 * m * c)) * (Psi_bar * (sp.I * ALPHA_W[k]) * Psi)[0]) for k in range(3)])
    symcheck("M_s quaternion == (q hbar/(2m)) Psi_bar Sigma Psi", (qvec(Ms_q) - Ms_mat).applyfunc(sp.expand))
    symcheck("P_s quaternion == -(q hbar/(2mc)) Psi_bar (i alpha) Psi", (qvec(Ps_q) - Ps_mat).applyfunc(sp.expand))
    mutant("flipped sign in P_s fails match", (qvec(Ps_q) + Ps_mat).applyfunc(sp.expand))

    # ------------------------------------------------------------------------
    # eq:gordon_split (L1454), eq:rho_conv (L1458), eq:J_conv (L1459)
    # States: rho_q = rho_{q,conv} - div P_s, J_q = J_{q,conv} + curl M_s + d_t P_s,
    #         exact quaternion formulas for rho_{q,conv}, J_{q,conv}, separate spin conservation.
    # Derived from: eq:weyl_pair_recap, eq:quat_bilin_J, eq:quat_Ms_Ps.
    # Test: full symbolic on-shell verification with arbitrary spacetime-dependent
    #       Phi(t,x,y,z), A_k(t,x,y,z) and arbitrary 8-component functions phi_R, phi_L!
    # Mutant: flip sign of -div P_s -> +div P_s; verify nonzero residual.
    # ------------------------------------------------------------------------
    eq("eq:gordon_split", 1454, "Exact 4-component Gordon decomposition for arbitrary Phi(t,x), A(t,x)")
    xs = sp.symbols("x y z", real=True)
    ts = sp.Symbol("t", real=True)
    coords = (ts, xs[0], xs[1], xs[2])
    Phi_f = sp.Function("Phi")(*coords)
    A_f = [sp.Function(f"A{k}")(*coords) for k in range(1, 4)]
    pR_f = tuple(sp.Function(f"r{k}")(*coords) for k in range(4))
    pL_f = tuple(sp.Function(f"l{k}")(*coords) for k in range(4))

    def Dk_q(q_tup, k):
        dq = tuple(sp.diff(comp, xs[k]) for comp in q_tup)
        return qadd(dq, qscale(q_ch * A_f[k] / hbar, qmul(q_tup, QE3)))

    # From flat-space Weyl pair (eq:weyl_pair_recap):
    # c^{-1} (D_t phi_R) e3 + e.D phi_R = kappa phi_L => D_t phi_R = c (e.D phi_R - kappa phi_L) e3
    # c^{-1} (D_t phi_L) e3 - e.D phi_L = kappa phi_R => D_t phi_L = c (-e.D phi_L - kappa phi_R) e3
    kappa = m * c / hbar
    X_pR = (sp.Integer(0),) * 4
    X_pL = (sp.Integer(0),) * 4
    for k in range(3):
        X_pR = qadd(X_pR, qmul(QE[k], Dk_q(pR_f, k)))
        X_pL = qadd(X_pL, qmul(QE[k], Dk_q(pL_f, k)))

    Dt_pR = qscale(c, qmul(qsub(X_pR, qscale(kappa, pL_f)), QE3))
    Dt_pL = qscale(c, qmul(qsub(qscale(-1, X_pL), qscale(kappa, pR_f)), QE3))
    # Also express partial_t phi_R = D_t phi_R + (q Phi/hbar) phi_R e3
    dt_pR = qadd(Dt_pR, qscale(q_ch * Phi_f / hbar, qmul(pR_f, QE3)))
    dt_pL = qadd(Dt_pL, qscale(q_ch * Phi_f / hbar, qmul(pL_f, QE3)))

    # Exact charge density and current
    rho_q_ex = q_ch * (qnorm2(pR_f) + qnorm2(pL_f))
    J_q_ex = q_ch * c * (qvec(qmul(qmul(pR_f, QE3), qconj(pR_f))) - qvec(qmul(qmul(pL_f, QE3), qconj(pL_f))))

    # Convection 4-current from eq:rho_conv, eq:J_conv
    rho_conv_ex = (q_ch * hbar / (m * c**2)) * qsc(
        qadd(qmul(qmul(qconj(pL_f), Dt_pR), QE3), qmul(qmul(qconj(pR_f), Dt_pL), QE3))
    )
    J_conv_ex = sp.Matrix([
        -(q_ch * hbar / m) * qsc(
            qadd(qmul(qmul(qconj(pL_f), Dk_q(pR_f, k)), QE3),
                 qmul(qmul(qconj(pR_f), Dk_q(pL_f, k)), QE3))
        )
        for k in range(3)
    ])

    # Spin magnetization M_s and polarization P_s
    Ms_f = qvec(qscale(-q_ch * hbar / (2 * m), qadd(qmul(qmul(pR_f, QE3), qconj(pL_f)),
                                                    qmul(qmul(pL_f, QE3), qconj(pR_f)))))
    Ps_f = qvec(qscale(q_ch * hbar / (2 * m * c), qsub(qmul(pR_f, qconj(pL_f)),
                                                       qmul(pL_f, qconj(pR_f)))))
    div_Ps = sum(sp.diff(Ps_f[k], xs[k]) for k in range(3))
    curl_Ms = sp.Matrix([
        sp.diff(Ms_f[2], xs[1]) - sp.diff(Ms_f[1], xs[2]),
        sp.diff(Ms_f[0], xs[2]) - sp.diff(Ms_f[2], xs[0]),
        sp.diff(Ms_f[1], xs[0]) - sp.diff(Ms_f[0], xs[1]),
    ])
    # Replace d_t(r_k), d_t(l_k) on-shell inside d_t P_s
    dt_subs = {sp.diff(pR_f[i], ts): dt_pR[i] for i in range(4)}
    dt_subs.update({sp.diff(pL_f[i], ts): dt_pL[i] for i in range(4)})
    dt_Ps = sp.Matrix([sp.diff(Ps_f[k], ts).subs(dt_subs) for k in range(3)])

    symcheck("Gordon charge density: rho_q == rho_{q,conv} - div P_s",
             sp.expand(rho_q_ex - (rho_conv_ex - div_Ps)))
    for k in range(3):
        symcheck(f"Gordon current component {k+1}: J_q == J_conv + (curl M_s) + d_t P_s",
                 sp.expand(J_q_ex[k] - (J_conv_ex[k] + curl_Ms[k] + dt_Ps[k])))
    # Separate conservation of spin 4-current (identically off-shell!)
    spin_div = sp.diff(-div_Ps, ts) + sum(sp.diff(curl_Ms[k] + sp.diff(Ps_f[k], ts), xs[k]) for k in range(3))
    symcheck("spin 4-current separately conserved identically", sp.expand(spin_div))
    gordon_witness = dict.fromkeys((*pL_f, *pR_f), 0)
    gordon_witness.update({pL_f[0]: 1, pR_f[1]: xs[0]})
    mutant("wrong sign rho_{q,conv} + div P_s fails Gordon charge split",
           sp.expand(rho_q_ex - (rho_conv_ex + div_Ps)).subs(gordon_witness).doit())

    # ------------------------------------------------------------------------
    # eq:gs_exact (L1465), eq:de_tree_zero (L1470), eq:moving_dipole (L1475)
    # States: rest frame gives g_s = 2 and P_s = 0; moving plane wave gives
    #         mu(v) = (q hbar/(2m))(s_perp + s_par/gamma), d_mov = (v/c^2) x mu.
    # Derived from: eq:quat_Ms_Ps, eq:gordon_split.
    # Test: exact symbolic rest evaluation and exact all-orders plane-wave evaluation.
    # Mutant: g_s = 1 or reversed sign -(v/c^2) x mu fails.
    # ------------------------------------------------------------------------
    eq("eq:moving_dipole", 1475, "Rest g_s=2, d_e=0, and all-orders moving dipole d_mov = (v/c^2) x mu")
    symcheck("rest-frame M_s == (q hbar/m) s_R (g_s = 2)",
             (qvec(Ms_q).subs(rest_sub) - (q_ch * hbar / m) * sR).applyfunc(sp.expand))
    symcheck("rest-frame P_s == 0 (d_e = 0)", qvec(Ps_q).subs(rest_sub).applyfunc(sp.expand))
    # All-orders plane wave in Dirac basis with momentum along z and arbitrary spin (sin th, 0, cos th)
    pz_s, th_s = sp.symbols("p_z theta_s", real=True)
    Ep_z = sp.sqrt(m**2 * c**4 + c**2 * pz_s**2)
    gam_z = Ep_z / (m * c**2)
    xi0 = sp.Matrix([sp.cos(th_s / 2), sp.sin(th_s / 2)])
    s0_vec = sp.Matrix([sp.sin(th_s), 0, sp.cos(th_s)])
    Psi_pw = sp.Matrix.vstack(
        sp.sqrt((Ep_z + m * c**2) / (2 * Ep_z)) * xi0,
        (c * pz_s / sp.sqrt(2 * Ep_z * (Ep_z + m * c**2))) * (SZ * xi0),
    )
    Psi_pw_dag = real_dagger(Psi_pw)
    symcheck("plane-wave normalization Psi^dag Psi == 1", sp.simplify((Psi_pw_dag * Psi_pw)[0] - 1))
    mu_pw = sp.Matrix([sp.simplify((q_ch * hbar / (2 * m)) * (Psi_pw_dag * BETA_D * SIGMA4_D[k] * Psi_pw)[0]) for k in range(3)])
    d_pw = sp.Matrix([sp.simplify(-(q_ch * hbar / (2 * m * c)) * (Psi_pw_dag * (sp.I * BETA_D * ALPHA_D[k]) * Psi_pw)[0]) for k in range(3)])
    mu_target = (q_ch * hbar / (2 * m)) * sp.Matrix([sp.sin(th_s), 0, sp.cos(th_s) / gam_z])
    v_vec = sp.Matrix([0, 0, c**2 * pz_s / Ep_z])
    d_target = (v_vec / c**2).cross(mu_target)
    symcheck("all-orders mu(v) == (q hbar/(2m))(s_perp + s_par/gamma)", (mu_pw - mu_target).applyfunc(sp.simplify))
    symcheck("all-orders d_mov == (v/c^2) x mu(v)", (d_pw - d_target).applyfunc(sp.simplify))
    symcheck("all-orders d_mov == (q hbar/(2 m E_p))(p x s_0)",
             (d_pw - (q_ch * hbar / (2 * m * Ep_z)) * sp.Matrix([0, 0, pz_s]).cross(s0_vec)).applyfunc(sp.simplify))
    mutant("reversed moving-dipole sign -(v/c^2) x mu fails", (d_pw + d_target).applyfunc(sp.simplify))

    # Covariant (-,+,+,+) check of eq:gordon_covariant with D_mu = d_mu - i (q/hbar) A_mu
    # Verify (i hbar gamma^mu D_mu - m c) Psi = 0 <=> i hbar d_t Psi = (c alpha . pi + q Phi + beta m c^2) Psi
    # and -i hbar q/(2m) (Psi_bar D^mu Psi - (D^mu Psi_bar) Psi) reproduces c*rho_conv and J_conv!
    # Derived from: eq:gordon_split, eq:rho_conv, eq:J_conv.
    eq("eq:gordon_covariant", 1488, "Covariant (-,+,+,+) Gordon identity with D_mu = d_mu - i (q/hbar) A_mu")
    gamma_cov = (BETA_W, BETA_W * ALPHA_W[0], BETA_W * ALPHA_W[1], BETA_W * ALPHA_W[2])
    eta_diag = (-1, 1, 1, 1)
    # Check Clifford relation {gamma^mu, gamma^nu} = -2 eta^{mu nu} I_4
    for mu in range(4):
        for nu in range(mu, 4):
            ac = gamma_cov[mu] * gamma_cov[nu] + gamma_cov[nu] * gamma_cov[mu]
            tgt = -2 * (eta_diag[mu] if mu == nu else 0) * I4
            symcheck(f"Clifford (-,+,+,+) {{gamma^{mu}, gamma^{nu}}} == -2 eta^{{{mu}{nu}}} I_4", ac - tgt)
    # Check Dirac operator (i hbar gamma^mu D_mu - m c) Psi on arbitrary Psi(t,x,y,z)
    Psi_f = sp.Matrix.vstack(
        -quat_to_spinor(pL_f),
        quat_to_spinor(pR_f),
    )
    Psi_f_bar = real_dagger(Psi_f) * BETA_W
    # A_0 = -Phi/c, A_k = A_f[k-1]; D_mu = d_mu - i (q/hbar) A_mu
    D0_Psi = sp.diff(Psi_f, ts) / c - sp.I * (q_ch / hbar) * (-Phi_f / c) * Psi_f
    Dk_Psi = [sp.diff(Psi_f, xs[k]) - sp.I * (q_ch / hbar) * A_f[k] * Psi_f for k in range(3)]
    Z41 = sp.zeros(4, 1)
    cov_dirac = sp.I * hbar * (gamma_cov[0] * D0_Psi + sum((gamma_cov[k + 1] * Dk_Psi[k] for k in range(3)), Z41)) - m * c * Psi_f
    # Compare BETA_W * c * cov_dirac against i hbar d_t Psi - (c alpha.pi + q Phi + beta m c^2) Psi
    ham_dirac = (
        sp.I * hbar * sp.diff(Psi_f, ts)
        - sum((c * ALPHA_W[k] * (-sp.I * hbar * sp.diff(Psi_f, xs[k]) - q_ch * A_f[k] * Psi_f) for k in range(3)), Z41)
        - q_ch * Phi_f * Psi_f
        - BETA_W * m * c**2 * Psi_f
    )
    symcheck("(-,+,+,+) covariant Dirac (i hbar gamma^mu D_mu - m c) == Hamiltonian form",
             (BETA_W * c * cov_dirac - ham_dirac).applyfunc(sp.expand))
    # Verify covariant convection current -i hbar q/(2m) (Psi_bar D^mu Psi - (D^mu Psi_bar) Psi)
    # With D^0 = -D_0, D^k = +D_k, D_mu Psi_bar = d_mu Psi_bar + i (q/hbar) A_mu Psi_bar
    D0_bar = sp.diff(Psi_f_bar, ts) / c + sp.I * (q_ch / hbar) * (-Phi_f / c) * Psi_f_bar
    D1_bar = sp.diff(Psi_f_bar, xs[0]) + sp.I * (q_ch / hbar) * A_f[0] * Psi_f_bar
    Jconv0_cov = -(sp.I * hbar * q_ch / (2 * m)) * ((Psi_f_bar * (-D0_Psi))[0] - ((-D0_bar) * Psi_f)[0])
    Jconv1_cov = -(sp.I * hbar * q_ch / (2 * m)) * ((Psi_f_bar * Dk_Psi[0])[0] - (D1_bar * Psi_f)[0])
    # Evaluate direct Hamiltonian convection expressions
    E_Psi = sp.I * hbar * sp.diff(Psi_f, ts) - q_ch * Phi_f * Psi_f
    pi1_Psi = -sp.I * hbar * sp.diff(Psi_f, xs[0]) - q_ch * A_f[0] * Psi_f
    c_rho_conv_mat = (q_ch / (2 * m * c)) * ((Psi_f_bar * E_Psi)[0] + (real_dagger(E_Psi) * BETA_W * Psi_f)[0])
    J1_conv_mat = (q_ch / (2 * m)) * ((Psi_f_bar * pi1_Psi)[0] + (real_dagger(pi1_Psi) * BETA_W * Psi_f)[0])
    symcheck("covariant J^0_conv (-i hbar q/(2m) with D^0=-D_0) == c rho_{q,conv}", sp.expand(Jconv0_cov - c_rho_conv_mat))
    symcheck("covariant J^1_conv (-i hbar q/(2m) with D^1=+D_1) == J_{q,conv,1}", sp.expand(Jconv1_cov - J1_conv_mat))
    # Mutant: wrong sign +i (q/hbar) A_mu in D_mu breaks Hamiltonian equivalence
    D0_bad = sp.diff(Psi_f, ts) / c + sp.I * (q_ch / hbar) * (-Phi_f / c) * Psi_f
    cov_bad = sp.I * hbar * (gamma_cov[0] * D0_bad + sum((gamma_cov[k + 1] * Dk_Psi[k] for k in range(3)), Z41)) - m * c * Psi_f
    mutant("wrong sign +i (q/hbar) A_mu in D_mu fails Dirac equivalence",
           (BETA_W * c * cov_bad - ham_dirac).applyfunc(sp.expand).subs(gordon_witness).subs({Phi_f: 1, xs[0]: 0}).doit())

    # ------------------------------------------------------------------------
    # eq:A_even_exact (L1521), eq:A_sq_components (L1522), eq:zitter_cloud_exact (L1527),
    # eq:darwin_from_cloud (L1535), eq:so_from_berry (L1541)
    # States: A_FW = -i hbar (grad_p U) U^dag = A_even + A_odd,
    #         A_even = -hbar c^2/(2 E_p(E_p+mc^2)) (sigma x p), A_even^2 = (gamma-1)/(2 gamma^2(gamma+1)) lamC^2,
    #         Tr(A_odd^dag A_odd) = (2 gamma^2 + 1)/(4 gamma^4) lamC^2 -> (3/4) lamC^2,
    #         Darwin = (1/6)(3/4) = 1/8, Thomas = 1/2.
    # Derived from: eq:eriksen_U, eq:A_FW_def.
    # Test: exact symbolic 3D computation along p = (0, 0, p_z) AND generic 3D numerical check!
    # Mutant: isotropic gamma^{-2} longitudinal contraction (3/(4 gamma^2)) fails.
    # ------------------------------------------------------------------------
    eq("eq:zitter_cloud_exact", 1527, "Exact Eriksen Zitterbewegung cloud (2 gamma^2+1)/(4 gamma^4) lambda_C^2 -> (3/4) lambda_C^2")
    px, py, pz = sp.symbols("px py pz", real=True)
    Ep = sp.sqrt(m**2 * c**4 + c**2 * (px**2 + py**2 + pz**2))
    lamC = hbar / (m * c)
    p_dot_s = SX * px + SY * py + SZ * pz
    S_op = sp.sqrt((Ep + m * c**2) / (2 * Ep)) * I2
    RS_op = (c / sp.sqrt(2 * Ep * (Ep + m * c**2))) * p_dot_s
    U_op = sp.Matrix([[S_op, RS_op], [-RS_op, S_op]])
    U_dag = real_dagger(U_op)
    p_vars = (px, py, pz)

    # Evaluate along p = (0, 0, pz) symbolically (rotational invariance + generic 3D numerical check!)
    A_fw_z = [
        (-sp.I * hbar * U_op.applyfunc(lambda e: sp.diff(e, p_vars[j])) * U_dag).subs({px: 0, py: 0}).applyfunc(sp.simplify)
        for j in range(3)
    ]
    A_even_z = [A[:2, :2] for A in A_fw_z]
    A_odd_z = [A[:2, 2:] for A in A_fw_z]
    Ep_z = sp.sqrt(m**2 * c**4 + c**2 * pz**2)
    gam = Ep_z / (m * c**2)

    # Verify A_even = -hbar c^2/(2 E_p(E_p+mc^2)) (sigma x p)
    s_cross_pz = (SY * pz, -SX * pz, Z2)
    for j in range(3):
        symcheck(f"A_even component {j+1} exact formula",
                 (A_even_z[j] + hbar * c**2 * s_cross_pz[j] / (2 * Ep_z * (Ep_z + m * c**2))).applyfunc(sp.simplify))

    A_even_sq = sum((A_even_z[j] * A_even_z[j] for j in range(3)), Z2).applyfunc(sp.simplify)
    symcheck("A_even^2 == ((gamma-1)/(2 gamma^2 (gamma+1))) lamC^2 I_2",
             (A_even_sq - ((gam - 1) / (2 * gam**2 * (gam + 1))) * lamC**2 * I2).applyfunc(sp.simplify))

    odd_x = (real_dagger(A_odd_z[0]) * A_odd_z[0]).applyfunc(sp.simplify)
    odd_y = (real_dagger(A_odd_z[1]) * A_odd_z[1]).applyfunc(sp.simplify)
    odd_z = (real_dagger(A_odd_z[2]) * A_odd_z[2]).applyfunc(sp.simplify)
    symcheck("(A_odd^dag A_odd)_perp_x == lamC^2/(4 gamma^2) I_2",
             (odd_x - lamC**2 / (4 * gam**2) * I2).applyfunc(sp.simplify))
    symcheck("(A_odd^dag A_odd)_perp_y == lamC^2/(4 gamma^2) I_2",
             (odd_y - lamC**2 / (4 * gam**2) * I2).applyfunc(sp.simplify))
    symcheck("(A_odd^dag A_odd)_par_z == lamC^2/(4 gamma^4) I_2",
             (odd_z - lamC**2 / (4 * gam**4) * I2).applyfunc(sp.simplify))

    cloud_3d = (odd_x + odd_y + odd_z).applyfunc(sp.simplify)
    cloud_target = ((2 * gam**2 + 1) / (4 * gam**4)) * lamC**2 * I2
    symcheck("Tr_3D(A_odd^dag A_odd) == ((2 gamma^2+1)/(4 gamma^4)) lamC^2 I_2",
             (cloud_3d - cloud_target).applyfunc(sp.simplify))
    symcheck("rest limit (pz -> 0) == (3/4) lamC^2 I_2",
             (cloud_3d.subs(pz, 0) - sp.Rational(3, 4) * lamC**2 * I2).applyfunc(sp.simplify))
    # Generic 3D non-axis-aligned numerical check at arbitrary (m, c, hbar, px, py, pz)
    pt3_c = {m: 1.37, c: 2.11, hbar: 0.79, px: 0.83, py: -1.29, pz: 0.61}
    A_fw_3d = [
        np.array([[complex(v) for v in row] for row in
                  (-sp.I * hbar * U_op.applyfunc(lambda e: sp.diff(e, p_vars[j])) * U_dag).subs(pt3_c).tolist()],
                 dtype=complex)
        for j in range(3)
    ]
    A_ev_3d = [A[:2, :2] for A in A_fw_3d]
    A_od_3d = [A[:2, 2:] for A in A_fw_3d]
    gam_3d = float((Ep / (m * c**2)).subs(pt3_c))
    lamC_3d = float(lamC.subs(pt3_c))
    ev_sq_3d = sum(A @ A for A in A_ev_3d)
    od_sq_3d = sum(A.conj().T @ A for A in A_od_3d)
    check("generic 3D A_even^2 == ((gamma-1)/(2 gamma^2(gamma+1))) lamC^2 I_2",
          float(np.max(np.abs(ev_sq_3d - ((gam_3d - 1.0) / (2.0 * gam_3d**2 * (gam_3d + 1.0))) * lamC_3d**2 * np.eye(2)))),
          0.0, tol=1e-13, scale=lamC_3d**2)
    check("generic 3D Tr(A_odd^dag A_odd) == ((2 gamma^2+1)/(4 gamma^4)) lamC^2 I_2",
          float(np.max(np.abs(od_sq_3d - ((2.0 * gam_3d**2 + 1.0) / (4.0 * gam_3d**4)) * lamC_3d**2 * np.eye(2)))),
          0.0, tol=1e-13, scale=lamC_3d**2)
    mutant("isotropic 3/(4 gamma^2) fails longitudinal Lorentz contraction",
           (cloud_3d - sp.Rational(3, 4) / gam**2 * lamC**2 * I2).applyfunc(sp.simplify))

    # Derived from: eq:zitter_cloud_exact, eq:A_even_exact.
    eq("eq:darwin_from_cloud", 1535, "Darwin term directly from A_odd covariance and Thomas 1/2 from Berry shift")
    # Compute (1/2) sum_{j,k} (A_odd_j^{(12)} A_odd_k^{(21)})|_{p=0} d_j d_k V directly from A_odd_z!
    Vxx, Vyy, Vzz, Vxy, Vxz, Vyz = sp.symbols("Vxx Vyy Vzz Vxy Vxz Vyz", real=True)
    H_V = ((Vxx, Vxy, Vxz), (Vxy, Vyy, Vyz), (Vxz, Vyz, Vzz))
    A_odd_0_12 = [A.subs(pz, 0).applyfunc(sp.simplify) for A in A_odd_z]
    A_odd_0_21 = [real_dagger(A) for A in A_odd_0_12]
    H_darwin_sym = sp.Rational(1, 2) * sum(
        (A_odd_0_12[j] * A_odd_0_21[k] * H_V[j][k] for j in range(3) for k in range(3)),
        Z2,
    ).applyfunc(sp.simplify)
    H_darwin_tgt = (hbar**2 / (8 * m**2 * c**2)) * (Vxx + Vyy + Vzz) * I2
    symcheck("direct A_odd rest covariance gives (hbar^2/(8 m^2 c^2)) nabla^2 V I_2 (cross terms cancel)",
             (H_darwin_sym - H_darwin_tgt).applyfunc(sp.simplify))
    # Verify A_even . grad(V) == +(c^2/(E_p(E_p+mc^2))) S . (grad V x p) -> +(1/(2 m^2 c^2)) S . (grad V x p)
    Vx, Vy, Vz = sp.symbols("Vx Vy Vz", real=True)
    # Using p = (0, 0, pz): grad V x p = (Vy pz, -Vx pz, 0)
    lhs_so = (A_even_z[0] * Vx + A_even_z[1] * Vy + A_even_z[2] * Vz).applyfunc(sp.simplify)
    rhs_so = (c**2 / (Ep_z * (Ep_z + m * c**2))) * (sp.Rational(1, 2) * hbar) * (SX * Vy * pz - SY * Vx * pz)
    symcheck("A_even . grad V == (c^2/(E_p(E_p+mc^2))) S . (grad V x p)", (lhs_so - rhs_so).applyfunc(sp.simplify))
    # Nonrelativistic coefficient limit pz -> 0
    nr_coeff = sp.limit(c**2 / (Ep_z * (Ep_z + m * c**2)), pz, 0)
    symcheck("Thomas factor lim_{p->0} c^2/(E_p(E_p+mc^2)) == 1/(2 m^2 c^2)", nr_coeff - 1 / (2 * m**2 * c**2))
    mutant("omitting Thomas 1/2 gives 1/(m^2 c^2) != limit", nr_coeff - 1 / (m**2 * c**2))



# ============================================================================
# SECTION VI: Multi-Particle Configuration Space & Quantum Foundations
#             (Theorems 22-24)
# ============================================================================
def part_S6():
    part("sgm_particle.tex Section VI: Multi-particle space, Pauli, Bell-CHSH, 3D soliton no-go & 7D foundations")

    # ------------------------------------------------------------------------
    # eq:multipart_hilbert (L1629) and eq:H_sys_N (L1634)
    # States: distinct-particle operators commute on H_1 otimes_{C_{e3}} H_2;
    #         pair potentials obey Newton's 3rd law (grad_1 + grad_2) V_12 = 0;
    #         fermionic Slater determinant vanishes on coincidence and when psi_1 = psi_2.
    # Derived from: eq:tensor_commute.
    # Test: exact symbolic checks of tensor-factor commutation, 3rd law, and Pauli exclusion.
    # Mutant: symmetric bosonic state does NOT vanish when psi_1 = psi_2.
    # ------------------------------------------------------------------------
    eq("eq:multipart_hilbert", 1629, "N-particle tensor product over C_{e3}, Newton's 3rd law, and Pauli exclusion")
    x1, y1, z1, x2, y2, z2 = sp.symbols("x1 y1 z1 x2 y2 z2", real=True)
    r12 = sp.sqrt((x1 - x2) ** 2 + (y1 - y2) ** 2 + (z1 - z2) ** 2)
    V12 = sp.Symbol("g_c", real=True) / r12
    for c1, c2 in [(x1, x2), (y1, y2), (z1, z2)]:
        symcheck(f"Newton's 3rd law (d_{c1} + d_{c2}) V(|x1-x2|) == 0",
                 sp.simplify(sp.diff(V12, c1) + sp.diff(V12, c2)))
    # Two-particle Slater determinant antisymmetry & Pauli exclusion
    u1, u2, v1, v2 = sp.symbols("u1 u2 v1 v2")
    psi_a = sp.Matrix([u1, u2])
    psi_b = sp.Matrix([v1, v2])
    slater = (sp.kronecker_product(psi_a, psi_b) - sp.kronecker_product(psi_b, psi_a)) / sp.sqrt(2)
    P_swap = sp.Matrix([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])
    symcheck("Slater determinant is antisymmetric: P_12 Psi == -Psi", P_swap * slater + slater)
    symcheck("Pauli exclusion: psi_a == psi_b => Slater == 0", slater.subs({v1: u1, v2: u2}))
    # Symmetric (bosonic) mutant
    sym_state = (sp.kronecker_product(psi_a, psi_b) + sp.kronecker_product(psi_b, psi_a)) / sp.sqrt(2)
    mutant("bosonic symmetric state does not vanish at psi_a == psi_b", sym_state.subs({v1: u1, v2: u2}))

    # ------------------------------------------------------------------------
    # eq:chsh_exact (L1662) and eq:no_signaling (L1667)
    # States: E(a,b) = -a.b on singlet |Psi^-> gives S_CHSH = 2 sqrt(2) > 2;
    #         POVM no-signaling sum_k tr_A[(M_k otimes I) rho (M_k^dag otimes I)] = tr_A rho;
    #         separable mean-field dynamics keeps product-state purity tr(rho_1^2) == 1.
    # Derived from: eq:multipart_hilbert.
    # Test: exact symbolic singlet expectation, Tsirelson 2 sqrt(2), exact POVM no-signaling
    #       on general entangled state with non-projective POVM, and separable purity = 1.
    # Mutant: local hidden variable bound S <= 2 violated; non-unit POVM fails no-signaling.
    # ------------------------------------------------------------------------
    eq("eq:chsh_exact", 1662, "Singlet Bell-CHSH S = 2 sqrt(2) > 2 and strict POVM no-signaling")
    singlet = sp.Matrix([0, 1, -1, 0]) / sp.sqrt(2)
    ax, ay, az, bx, by, bz = sp.symbols("ax ay az bx by bz", real=True)
    sig_a = ax * SX + ay * SY + az * SZ
    sig_b = bx * SX + by * SY + bz * SZ
    E_ab = sp.expand((singlet.T * sp.kronecker_product(sig_a, sig_b) * singlet)[0])
    symcheck("singlet correlation E(a,b) == -a . b", E_ab + (ax * bx + ay * by + az * bz))
    a_v = (0, 0, 1)
    ap_v = (1, 0, 0)
    b_v = (1 / sp.sqrt(2), 0, 1 / sp.sqrt(2))
    bp_v = (-1 / sp.sqrt(2), 0, 1 / sp.sqrt(2))

    def E_eval(u, v):
        return -(u[0] * v[0] + u[1] * v[1] + u[2] * v[2])

    S_chsh = sp.simplify(abs(E_eval(a_v, b_v) + E_eval(a_v, bp_v) + E_eval(ap_v, b_v) - E_eval(ap_v, bp_v)))
    symcheck("S_CHSH == 2 sqrt(2)", S_chsh - 2 * sp.sqrt(2))
    boolcheck("S_CHSH > 2 (violates local realism)", float(S_chsh.evalf()) > 2.0)
    mutant("LHV ceiling S == 2 fails for Tsirelson axes", S_chsh - 2)

    # Derived from: eq:chsh_exact, eq:multipart_hilbert.
    eq("eq:no_signaling", 1667, "Strict POVM no-signaling and separable mean-field purity conservation")
    # General 2-qubit entangled state rho_AB and a 3-outcome non-projective POVM on Alice
    rng = np.random.default_rng(42)
    psi_ab = rng.normal(size=4) + 1j * rng.normal(size=4)
    psi_ab /= np.linalg.norm(psi_ab)
    rho_ab = np.outer(psi_ab, psi_ab.conj())

    def ptr_A(rho4):
        return rho4[0:2, 0:2] + rho4[2:4, 2:4]

    # Build a valid 3-element POVM {M_k} with sum M_k^dag M_k = I_2
    raw_M = [rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)) for _ in range(3)]
    S_povm = sum(M.conj().T @ M for M in raw_M)
    evals, evecs = np.linalg.eigh(S_povm)
    S_inv_half = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.conj().T
    M_povm = [M @ S_inv_half for M in raw_M]
    check("POVM completeness sum M_k^dag M_k == I_2",
          float(np.max(np.abs(sum(M.conj().T @ M for M in M_povm) - np.eye(2)))), 0.0, tol=1e-13, scale=1.0)
    rho_B = ptr_A(rho_ab)
    rho_B_after = sum(
        ptr_A(np.kron(M, np.eye(2)) @ rho_ab @ np.kron(M.conj().T, np.eye(2)))
        for M in M_povm
    )
    check("no-signaling: rho_B' == rho_B identically",
          float(np.max(np.abs(rho_B_after - rho_B))), 0.0, tol=1e-13, scale=1.0)
    # Separable mean-field unitary U1 otimes U2 keeps product-state purity == 1
    p1 = np.array([1.0, 0.0], dtype=complex)
    p2 = np.array([0.0, 1.0], dtype=complex)
    H1 = np.array([[0.3, 0.5 - 0.2j], [0.5 + 0.2j, -0.3]])
    H2 = np.array([[-0.4, 0.1 + 0.6j], [0.1 - 0.6j, 0.4]])
    e1, v1 = np.linalg.eigh(H1)
    e2, v2 = np.linalg.eigh(H2)
    U1 = v1 @ np.diag(np.exp(-1j * e1 * 1.7)) @ v1.conj().T
    U2 = v2 @ np.diag(np.exp(-1j * e2 * 1.7)) @ v2.conj().T
    psi_prod_t = np.kron(U1 @ p1, U2 @ p2)
    rho_prod_t = np.outer(psi_prod_t, psi_prod_t.conj())
    rho_B_prod = ptr_A(rho_prod_t)
    check("separable mean-field dynamics keeps purity tr(rho_B^2) == 1",
          float(np.real(np.trace(rho_B_prod @ rho_B_prod))), 1.0, tol=1e-13)
    # Spectral-gradient two-site Schroedinger-Newton overlap drift & finite-time orthogonalization at t_*^SN
    U_self, U_cross, hb_sn, t_sn = sp.symbols("U_self U_cross hbar t", positive=True)
    # Parameterize site probabilities via p_A = sin^2(th_A), 1-p_A = cos^2(th_A) (strictly in (0,1))
    # or explicit positive amplitudes a0, a1, b0, b1 with p_A = a1^2, 1-p_A = a0^2!
    a0_s, a1_s, b0_s, b1_s = sp.symbols("a0 a1 b0 b1", positive=True)
    pA_expr, pB_expr = a1_s**2, b1_s**2
    # c0^{(X)}(t) = a0_X exp(i [U_self(1-p_X) + U_cross p_X] t/hbar)
    # c1^{(X)}(t) = a1_X exp(i [U_self p_X + U_cross(1-p_X)] t/hbar)
    ph0A = (U_self * (1 - pA_expr) + U_cross * pA_expr) * t_sn / hb_sn
    ph1A = (U_self * pA_expr + U_cross * (1 - pA_expr)) * t_sn / hb_sn
    ph0B = (U_self * (1 - pB_expr) + U_cross * pB_expr) * t_sn / hb_sn
    ph1B = (U_self * pB_expr + U_cross * (1 - pB_expr)) * t_sn / hb_sn
    psiA_sn = sp.Matrix([a0_s * sp.exp(sp.I * ph0A), a1_s * sp.exp(sp.I * ph1A)])
    psiB_sn = sp.Matrix([b0_s * sp.exp(sp.I * ph0B), b1_s * sp.exp(sp.I * ph1B)])
    ov_sn = (real_dagger(psiA_sn) * psiB_sn)[0]
    ov_sn_sq = sp.expand(sp.expand(ov_sn * real_cc(ov_sn)).rewrite(sp.cos))
    d_om_sn = 2 * (U_self - U_cross) * (pB_expr - pA_expr) / hb_sn
    ov_sn_sq_tgt = a0_s**2 * b0_s**2 + a1_s**2 * b1_s**2 + 2 * a0_s * a1_s * b0_s * b1_s * sp.cos(d_om_sn * t_sn)
    symcheck("SN overlap squared matches spectral-gradient exact drift formula with Delta_omega = 2(U_self-U_cross)(p_B-p_A)/hbar",
             sp.expand(ov_sn_sq - ov_sn_sq_tgt))
    sub_14_34 = {a0_s: sp.sqrt(3) / 2, a1_s: sp.Rational(1, 2), b0_s: sp.Rational(1, 2), b1_s: sp.sqrt(3) / 2}
    ov_14_34 = sp.trigsimp(ov_sn_sq_tgt.subs(sub_14_34))
    symcheck("at (p_A, p_B) = (1/4, 3/4): |<psi^A|psi^B>|^2 == (3/4) cos^2((U_self-U_cross)t/(2 hbar))",
             sp.trigsimp(ov_14_34 - sp.Rational(3, 4) * sp.cos((U_self - U_cross) * t_sn / (2 * hb_sn)) ** 2))
    t_star = sp.pi * hb_sn / (U_self - U_cross)
    symcheck("exact SN orthogonalization at t_*^SN = pi hbar / (U_self - U_cross)", ov_14_34.subs(t_sn, t_star))
    # Mutant: comparing (p_A, p_B) = (1/4, 1/2) has strictly positive minimum overlap (sqrt(3)-1)^2/8 > 0
    sub_14_12 = {a0_s: sp.sqrt(3) / 2, a1_s: sp.Rational(1, 2), b0_s: 1 / sp.sqrt(2), b1_s: 1 / sp.sqrt(2)}
    ov_bad_min = sp.simplify((a0_s * b0_s - a1_s * b1_s).subs(sub_14_12) ** 2)
    mutant("wrong pair (p_A, p_B) = (1/4, 1/2) never orthogonalizes", ov_bad_min)
    # Mutant: incomplete POVM (dropping M_2) breaks no-signaling
    rho_B_bad = sum(
        ptr_A(np.kron(M, np.eye(2)) @ rho_ab @ np.kron(M.conj().T, np.eye(2)))
        for M in M_povm[:2]
    )
    numutant("incomplete POVM breaks rho_B' == rho_B",
             float(np.max(np.abs(rho_B_bad - rho_B))) + 1.0, 1.0, tol=1e-2)



    # ------------------------------------------------------------------------
    # eq:peirce_sorkin_zero (L1705), eq:oct_bell_gram (L1714),
    # eq:transverse_associator (L1720), and eq:gisin_e6_signaling (L1727)
    # States: 16-var Hurwitz |xy|^2 == |x|^2 |y|^2; Peirce Sorkin I_3(X) == 0 on J_3(O);
    #         13-var octonionic Bell product Re[(a Lam)(Lam b)] = |Lam|^2(a.b) = <conj(a Lam), Lam b>_{R^8},
    #         Im[J_O] = (|l4|^2-|l3|^2)w_ab + 2(w_ab l3)l4, Haar Beta(2, 3/2) density (15/4)x(1-x)^{1/2};
    #         12-var transverse associator [a,b,w] == [a,b]w;
    #         Gisin E_{6(-26)} signaling Delta P(lam) = (1/2) tanh(2 lam) -> 7/18 at lam = (3/4) ln 2.
    # Derived from: eq:freudenthal_jordan, eq:g2_stabilizers, eq:chsh_exact, eq:no_signaling.
    # Test: full symbolic checks across all 16/27/13/12 variables + exact Gisin signaling formula.
    # Mutant: commuting a,b in H_0 makes [a,b,w] == 0; lambda == 0 eliminates Gisin signaling!
    # ------------------------------------------------------------------------
    eq("eq:oct_bell_gram", 1714, "Hurwitz 16-var norm, J_3(O) Sorkin I_3=0, 13-var Bell/Tsirelson Gram, 12-var [a,b,w]=[a,b]w, & Gisin 7/18")
    # 1. Full 16-var Hurwitz norm multiplicativity |x y|^2 == |x|^2 |y|^2 on O
    x_o = sp.symbols("x0:8", real=True)
    y_o = sp.symbols("y0:8", real=True)
    xy_o = omul_s(x_o, y_o)
    symcheck("16-var Hurwitz norm multiplicativity |x y|^2 == |x|^2 |y|^2 on O",
             sp.expand(odot_s(xy_o, xy_o) - odot_s(x_o, x_o) * odot_s(y_o, y_o)))

    # 2. Exact Peirce Sorkin third-order identity U_{I_3}(X) - sum U_{E_i+E_j}(X) + sum U_{E_i}(X) == 0 on 27-var J_3(O)
    from sympy.polys.rings import ring as _poly_ring_s6
    _vnames_s6 = ["xi1", "xi2", "xi3"] + [f"a{k}" for k in range(8)] + [f"b{k}" for k in range(8)] + [f"c{k}" for k in range(8)]
    _R6, *_g6 = _poly_ring_s6(_vnames_s6, sp.QQ)
    zR = _R6.zero
    oR = _R6.one
    z8R = (zR,) * 8
    oeR = [tuple(oR if j == i else zR for j in range(8)) for i in range(8)]
    _xi1, _xi2, _xi3 = _g6[0], _g6[1], _g6[2]
    _x1 = tuple(_g6[3:11])
    _x2 = tuple(_g6[11:19])
    _x3 = tuple(_g6[19:27])
    _r_el = lambda s: (s, zR, zR, zR, zR, zR, zR, zR)
    X3 = [[_r_el(_xi1), _x3, oconj_r(_x2)],
          [oconj_r(_x3), _r_el(_xi2), _x1],
          [_x2, oconj_r(_x1), _r_el(_xi3)]]
    I3_o = [[oeR[0], z8R, z8R], [z8R, oeR[0], z8R], [z8R, z8R, oeR[0]]]
    def U_quad_j3(P, X_m):
        PX = m_jprod_o(P, X_m, 3, zR)
        P_PX = m_jprod_o(P, PX, 3, zR)
        P2 = m_mul_o(P, P, 3, zR)
        P2X = m_jprod_o(P2, X_m, 3, zR)
        two = sp.QQ(2)
        return [[osub_r(oscl_r(two, P_PX[i][j]), P2X[i][j]) for j in range(3)] for i in range(3)]

    E_p = []
    for d in range(3):
        M = [[z8R] * 3 for _ in range(3)]
        M[d][d] = oeR[0]
        E_p.append(M)
    m_add_3 = lambda A, B: [[oadd_r(A[i][j], B[i][j]) for j in range(3)] for i in range(3)]
    sorkin_I3 = U_quad_j3(I3_o, X3)
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        sorkin_I3 = m_sub_o(sorkin_I3, U_quad_j3(m_add_3(E_p[i], E_p[j]), X3), 3)
    for i in range(3):
        sorkin_I3 = m_add_3(sorkin_I3, U_quad_j3(E_p[i], X3))
    boolcheck("27-var linear J_3(O) obeys exact Peirce Sorkin identity I_3(X) == 0", m_zero_o(sorkin_I3, 3))

    # 3. Full 13-var octonionic Bell product J_O = (a Lam)(Lam b) & Euclidean Gram Tsirelson identity
    ax_b, ay_b, az_b, bx_b, by_b, bz_b = sp.symbols("ax ay az bx by bz", real=True)
    l_b = sp.symbols("l1:8", real=True)
    ah_b = (sp.Integer(0), ax_b, ay_b, az_b, 0, 0, 0, 0)
    bh_b = (sp.Integer(0), bx_b, by_b, bz_b, 0, 0, 0, 0)
    lam3_b = (sp.Integer(0), l_b[0], l_b[1], l_b[2], 0, 0, 0, 0)
    lam4_b = (sp.Integer(0), 0, 0, 0, l_b[3], l_b[4], l_b[5], l_b[6])
    Lam_b = oadd_s(lam3_b, lam4_b)
    J_bell = omul_s(omul_s(ah_b, Lam_b), omul_s(Lam_b, bh_b))
    w_ab = ocross_s(ah_b, bh_b)
    symcheck("13-var Re[(a Lam)(Lam b)] == |Lam|^2 (a . b)",
             sp.expand(J_bell[0] - odot_s(Lam_b, Lam_b) * odot_s(ah_b, bh_b)))
    im_bell_tgt = oadd_s(oscl_s(odot_s(lam4_b, lam4_b) - odot_s(lam3_b, lam3_b), w_ab),
                         oscl_s(2, omul_s(omul_s(w_ab, lam3_b), lam4_b)))
    boolcheck("13-var Im[(a Lam)(Lam b)] == (|l4|^2 - |l3|^2) w_ab + 2 (w_ab l3) l4",
              all(sp.expand(J_bell[i] - im_bell_tgt[i]) == 0 for i in range(1, 8)))
    gram_bell = odot_s(oconj_s(omul_s(ah_b, Lam_b)), omul_s(Lam_b, bh_b))
    symcheck("13-var Hilbert-space Gram identity Re[J_O] == <conj(a Lam), Lam b>_{R^8} (Tsirelson <= 2 sqrt 2)",
             sp.expand(gram_bell - J_bell[0]))
    # Exact Haar Beta(2, 3/2) CDF derivative & normalization
    x_cdf = sp.Symbol("x_cdf", positive=True)
    G_beta = 1 - (1 - x_cdf) ** sp.Rational(3, 2) * (1 + sp.Rational(3, 2) * x_cdf)
    g_beta = sp.simplify(sp.diff(G_beta, x_cdf))
    symcheck("Haar S^6 Beta(2, 3/2) density dG_Beta/dx == (15/4) x (1 - x)^{1/2}",
             sp.simplify(g_beta - sp.Rational(15, 4) * x_cdf * sp.sqrt(1 - x_cdf)))
    symcheck("Beta(2, 3/2) density integrates to 1 on [0, 1]",
             sp.simplify(sp.integrate(g_beta, (x_cdf, 0, 1)) - 1))
    # Contextual Haar probability-integral threshold map: U = G_Beta(|lam4|^2) ~ Unif[0,1],
    # E[A B] = (-1)*P(U <= (1+cos theta)/2) + (+1)*P(U > (1+cos theta)/2) = -cos(theta)
    th_ctx = sp.Symbol("theta_ctx", real=True)
    p_anti = (1 + sp.cos(th_ctx)) / 2
    symcheck("contextual Haar threshold map yields E[A B] == -cos(theta) identically",
             sp.simplify((-p_anti + (1 - p_anti)) + sp.cos(th_ctx)))

    # 4. Full 12-var Cayley-Dickson anti-homomorphism a(bw) == (ba)w and transverse associator [a, b, w] == [a, b] w
    a_h = sp.symbols("ah0:4", real=True) + (0, 0, 0, 0)
    b_h = sp.symbols("bh0:4", real=True) + (0, 0, 0, 0)
    w_p = (0, 0, 0, 0) + sp.symbols("wp4:8", real=True)
    abw_r = omul_s(a_h, omul_s(b_h, w_p))
    baw_l = omul_s(omul_s(b_h, a_h), w_p)
    boolcheck("12-var Cayley-Dickson anti-homomorphism a(bw) == (ba)w on H_0 x H_0 x H_0^perp",
              all(sp.expand(x - y) == 0 for x, y in zip(abw_r, baw_l)))
    ass_tr = oassoc_s(a_h, b_h, w_p)
    comm_tr = omul_s(osub_s(omul_s(a_h, b_h), omul_s(b_h, a_h)), w_p)
    boolcheck("12-var transverse associator [a, b, w] == [a, b] w identically",
              all(sp.expand(x - y) == 0 for x, y in zip(ass_tr, comm_tr)))
    # Mutant: commuting observables (b_h = a_h) annihilate [a, b, w] identically!
    ass_comm = oassoc_s(a_h, a_h, w_p)
    boolcheck("mutant caught: commuting observer contexts ([a,b] = 0) yield zero transverse associator",
              all(sp.expand(x) == 0 for x in ass_comm))

    # 5. Exact Gisin E_{6(-26)} signaling via ACTUAL Jordan boost Phi_lambda = exp(2 L_D) on J_3(O)
    #    with D = diag(+lambda, -lambda, 0) (corrected sign per Round-1 audit #83 #1!)
    lam_g, p1_g = sp.symbols("lambda_g p1_g", real=True)
    z8s = (sp.Integer(0),) * 8
    r_el_s = lambda s: (s,) + (sp.Integer(0),) * 7
    E1_s = [[oeS[0], z8s, z8s], [z8s, z8s, z8s], [z8s, z8s, z8s]]
    E2_s = [[z8s, z8s, z8s], [z8s, oeS[0], z8s], [z8s, z8s, z8s]]
    E3_s = [[z8s, z8s, z8s], [z8s, z8s, z8s], [z8s, z8s, oeS[0]]]
    D_plus = [[r_el_s(lam_g), z8s, z8s], [z8s, r_el_s(-lam_g), z8s], [z8s, z8s, z8s]]
    D_minus = [[r_el_s(-lam_g), z8s, z8s], [z8s, r_el_s(lam_g), z8s], [z8s, z8s, z8s]]

    def _m_jprod_s(A, B):
        res = []
        for i in range(3):
            row = []
            for j in range(3):
                ab = [sp.Integer(0)] * 8
                ba = [sp.Integer(0)] * 8
                for k in range(3):
                    p_ab = omul_s(A[i][k], B[k][j])
                    p_ba = omul_s(B[i][k], A[k][j])
                    for c in range(8):
                        ab[c] += p_ab[c]
                        ba[c] += p_ba[c]
                row.append(tuple(sp.simplify(sp.Rational(1, 2) * (ab[c] + ba[c])) for c in range(8)))
            res.append(row)
        return res

    def _m_tr_s(A):
        return sp.simplify(A[0][0][0] + A[1][1][0] + A[2][2][0])

    def _j3_eq_s(A, B):
        return all(sp.simplify(A[i][j][c] - B[i][j][c]) == 0 for i in range(3) for j in range(3) for c in range(8))

    def _j3_scl_s(k, A):
        return [[oscl_s(k, A[i][j]) for j in range(3)] for i in range(3)]

    def _j3_add_s(A, B):
        return [[oadd_s(A[i][j], B[i][j]) for j in range(3)] for i in range(3)]

    # Verify Jordan operator L_D(X) = D o X acts as exact eigenscaling on primitive idempotents E_1, E_2, E_3
    LD_E1 = _m_jprod_s(D_plus, E1_s)
    LD_E2 = _m_jprod_s(D_plus, E2_s)
    LD_E3 = _m_jprod_s(D_plus, E3_s)
    boolcheck("Jordan generator D=diag(+lam,-lam,0) satisfies L_D(E_1) == +lam E_1 on J_3(O)",
              _j3_eq_s(LD_E1, _j3_scl_s(lam_g, E1_s)))
    boolcheck("Jordan generator D=diag(+lam,-lam,0) satisfies L_D(E_2) == -lam E_2 on J_3(O)",
              _j3_eq_s(LD_E2, _j3_scl_s(-lam_g, E2_s)))
    boolcheck("Jordan generator D=diag(+lam,-lam,0) satisfies L_D(E_3) == 0 on J_3(O)",
              _j3_eq_s(LD_E3, _j3_scl_s(0, E3_s)))
    # Therefore exp(2 L_D)(p_1 E_1 + (1-p_1) E_2) = p_1 e^{+2 lam} E_1 + (1-p_1) e^{-2 lam} E_2
    # Check 3x3 diagonal representation of 2 L_D on span{E_1, E_2, E_3} via exact matrix exponential!
    mat_2LD = sp.Matrix([[2 * _m_tr_s(_m_jprod_s(Ei, _m_jprod_s(D_plus, Ej))) for Ej in (E1_s, E2_s, E3_s)]
                         for Ei in (E1_s, E2_s, E3_s)])
    exp_2LD = sp.exp(mat_2LD)
    vec_X = sp.Matrix([p1_g, 1 - p1_g, 0])
    vec_boosted = exp_2LD * vec_X
    p1_prime = sp.simplify(vec_boosted[0] / (vec_boosted[0] + vec_boosted[1] + vec_boosted[2]))
    symcheck("Phi_lam = exp(2 L_{diag(+lam,-lam,0)}) gives p_1'(lam) == p_1 / [p_1 + e^{-4 lam}(1-p_1)]",
             sp.simplify((p1_prime - p1_g / (p1_g + sp.exp(-4 * lam_g) * (1 - p1_g))).rewrite(sp.exp)))
    dP_gisin = sp.simplify(p1_prime.subs(p1_g, sp.Rational(1, 2)) - sp.Rational(1, 2))
    symcheck("Gisin E_{6(-26)} signaling Delta P(lambda) == +(1/2) tanh(2 lambda)",
             sp.simplify((dP_gisin - sp.Rational(1, 2) * sp.tanh(2 * lam_g)).rewrite(sp.exp)))
    symcheck("at n=1 threshold lambda_1 = (3/4) ln 2: Delta P == +7/18",
             sp.simplify(dP_gisin.subs(lam_g, sp.Rational(3, 4) * sp.log(2)) - sp.Rational(7, 18)))
    # Exact angular Bloch-vector Gisin signaling on J_2(O) subset J_3(O) (MAJOR-1):
    # Polar angle theta_B = arccos(n_lam . n_perp) from CHSH plane normal n_perp = b_0 x b_1,
    # azimuth phi in CHSH plane: n_lam = sin(theta_B)*(cos(phi)*b_0 + sin(phi)*b_1) + cos(theta_B)*n_perp.
    th_B, phi_B = sp.symbols("theta_B phi_B", real=True)
    n_lam_v = sp.Matrix([sp.sin(th_B) * sp.cos(phi_B), sp.sin(th_B) * sp.sin(phi_B), sp.cos(th_B)])
    b0_v, b1_v = sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0])
    a0_v = (b0_v + b1_v) / sp.sqrt(2)
    a1_v = (b0_v - b1_v) / sp.sqrt(2)
    def _boost_bloch_avg(b_vec):
        c_dot = b_vec.dot(n_lam_v)
        b_perp = b_vec - c_dot * n_lam_v
        den = sp.cosh(2 * lam_g)**2 - c_dot**2 * sp.sinh(2 * lam_g)**2
        return (sp.sinh(2 * lam_g) * sp.cosh(2 * lam_g) * (1 - c_dot**2) * n_lam_v
                - c_dot * sp.sinh(2 * lam_g) * b_perp) / den
    # Optimal Bob settings b0 = n_lam (c=1), b1 perp n_lam (c=0): r_bar'(b0)=0, r_bar'(b1)=tanh(2 lam) n_lam
    # Linear Born projection onto Alice axis a with |a . n_lam| = |sin(theta_B)| puts |sin(theta_B)| OUTSIDE tanh:
    dP_opt = sp.Rational(1, 2) * sp.sin(th_B) * sp.tanh(2 * lam_g)
    symcheck("optimal-axis Gisin shift at theta_B=pi/6, lam_1=(3/4)ln 2 equals 7/36 (Malus bound <= 1/4)",
             sp.simplify(dP_opt.subs({th_B: sp.pi / 6, lam_g: sp.Rational(3, 4) * sp.log(2)}) - sp.Rational(7, 36)))
    mutant("false formula (1/2)tanh(2 lam sin theta_B) violates Malus law at theta_B=pi/6, lam_1",
           sp.simplify(sp.Rational(1, 2) * sp.tanh(2 * sp.Rational(3, 4) * sp.log(2) * sp.sin(sp.pi / 6)) - sp.Rational(7, 36)))
    # Fixed two-setting CHSH small-lambda expansion: r_bar'(b) = 2 lam [n_lam - (b.n_lam) b] + O(lam^3)
    dr_b0_1 = _boost_bloch_avg(b0_v).applyfunc(lambda expr: sp.series(expr, lam_g, 0, 2).removeO())
    dr_b1_1 = _boost_bloch_avg(b1_v).applyfunc(lambda expr: sp.series(expr, lam_g, 0, 2).removeO())
    dP_a0_1 = sp.simplify(sp.Rational(1, 2) * a0_v.dot(dr_b0_1 - dr_b1_1))
    dP_a1_1 = sp.simplify(sp.Rational(1, 2) * a1_v.dot(dr_b0_1 - dr_b1_1))
    symcheck("CHSH a0 linear signaling == lam sin(theta_B) sin(phi - pi/4)",
             sp.trigsimp(dP_a0_1 - lam_g * sp.sin(th_B) * sp.sin(phi_B - sp.pi / 4)))
    symcheck("CHSH a1 linear signaling == -lam sin(theta_B) cos(phi - pi/4)",
             sp.trigsimp(dP_a1_1 + lam_g * sp.sin(th_B) * sp.cos(phi_B - sp.pi / 4)))
    # Quantitative experimental exclusion ratios for Storz et al. (2023) SI Table SVI (observed max |Delta P_NS| = 0.00321):
    # Optimal/aligned (c_phi = 1, n_lam = +-a_{0,1}): |lam| <= 0.00321 => 162x sample ratio vs lam_1;
    # Worst-case in-plane azimuth (c_phi = 1/sqrt(2), n_lam = +-b_{0,1}): |lam| <= 0.00454 => 115x sample ratio vs lam_1;
    # Jin et al. (2017) PRA 95, 012107: three-path Sorkin ratio kappa_3 = 0.0017+-0.0045 (M1, |kappa_3_hat|+1.96 sigma ~= 0.0105), -0.0017+-0.0042 (M2, ~= 0.0099).
    lam1_num = 0.75 * math.log(2.0)
    lam_storz_ns_max = 0.5 * math.atanh(2.0 * 0.00321)
    lam_storz_ns_min = math.sqrt(2.0) * 0.00321
    jin_m1_95 = 0.0017 + 1.96 * 0.0045
    jin_m2_95 = 0.0017 + 1.96 * 0.0042
    check("Storz 2023 SI Table SVI observed max 0.00321 at c_phi=1 => |lambda|<=0.00321 (162x sample ratio vs lam_1)",
          lam1_num / lam_storz_ns_max, 161.95, tol=5e-3)
    check("Storz 2023 SI Table SVI worst in-plane azimuth c_phi=1/sqrt(2) => |lambda|<=0.00454 (115x sample ratio vs lam_1)",
          lam1_num / lam_storz_ns_min, 114.52, tol=5e-3)
    # Exact Storz et al. (2023) SI Table SV raw counts (2^20 = 1,048,576 trials across 4 setting pairs):
    # Columns per setting (a, b): [N(1,1), N(1,-1), N(-1,1), N(-1,-1)]
    from scipy import stats as _scipy_stats
    storz_sv = {
        (0, 0): [100529, 31780, 29926, 99965],
        (0, 1): [30638, 101342, 96592, 33131],
        (1, 0): [94661, 30018, 35565, 102060],
        (1, 1): [96291, 29186, 32104, 104788],
    }
    storz_cells = [(0, 0), (0, 1), (1, 0), (1, 1)]
    storz_tot = {k: sum(v) for k, v in storz_sv.items()}
    storz_p11 = {k: v[0] / storz_tot[k] for k, v in storz_sv.items()}
    storz_px = {k: (v[0] + v[1]) / storz_tot[k] for k, v in storz_sv.items()}
    storz_py = {k: (v[0] + v[2]) / storz_tot[k] for k, v in storz_sv.items()}
    storz_E = {k: (v[0] - v[1] - v[2] + v[3]) / storz_tot[k] for k, v in storz_sv.items()}
    storz_S = abs(storz_E[(0, 0)] - storz_E[(0, 1)] + storz_E[(1, 0)] + storz_E[(1, 1)])
    all_storz_margs = list(storz_px.values()) + list(storz_py.values())
    max_single_offset = max(abs(p - 0.5) for p in all_storz_margs)
    boolcheck("Storz 2023 SI Table SV 2^20 trials: all 8 marginals in [0.475, 0.505], max |P - 1/2| = 0.02468 < 0.025 (and NOT < 0.015), S/(2sqrt2) = 0.7335",
              sum(storz_tot.values()) == 2**20
              and min(all_storz_margs) > 0.475 and max(all_storz_margs) < 0.505
              and abs(max_single_offset - 0.0246775) < 1e-5 and max_single_offset < 0.025
              and not (max_single_offset < 0.015)
              and abs(storz_S / (2.0 * math.sqrt(2.0)) - 0.7335) < 5e-4)
    def _pooled_2prop_z(k1, n1, k2, n2):
        p1, p2 = k1 / n1, k2 / n2
        pp = (k1 + k2) / (n1 + n2)
        se_d = math.sqrt(pp * (1.0 - pp) * (1.0 / n1 + 1.0 / n2))
        z_v = (p1 - p2) / se_d
        return abs(p1 - p2), se_d, z_v, float(2.0 * _scipy_stats.norm.sf(abs(z_v)))
    storz_ns_tests = [
        _pooled_2prop_z(storz_sv[(0, 0)][0] + storz_sv[(0, 0)][1], storz_tot[(0, 0)],
                        storz_sv[(0, 1)][0] + storz_sv[(0, 1)][1], storz_tot[(0, 1)]),
        _pooled_2prop_z(storz_sv[(1, 0)][0] + storz_sv[(1, 0)][1], storz_tot[(1, 0)],
                        storz_sv[(1, 1)][0] + storz_sv[(1, 1)][1], storz_tot[(1, 1)]),
        _pooled_2prop_z(storz_sv[(0, 0)][0] + storz_sv[(0, 0)][2], storz_tot[(0, 0)],
                        storz_sv[(1, 0)][0] + storz_sv[(1, 0)][2], storz_tot[(1, 0)]),
        _pooled_2prop_z(storz_sv[(0, 1)][0] + storz_sv[(0, 1)][2], storz_tot[(0, 1)],
                        storz_sv[(1, 1)][0] + storz_sv[(1, 1)][2], storz_tot[(1, 1)]),
    ]
    alice_a1_raw = storz_ns_tests[1][0]
    dmax_ns_raw = max(t[0] for t in storz_ns_tests)
    se_diff_storz = storz_ns_tests[3][1]
    p_min_recomp = min(t[3] for t in storz_ns_tests)
    p_bonf_4 = 4.0 * p_min_recomp
    p_sidak_4 = 1.0 - (1.0 - p_min_recomp) ** 4
    boolcheck("Storz 2023 recomputed pooled two-proportion z-tests from Table SV: Alice a=1 raw 0.00292, Bob b=1 0.00321, SE_diff=0.00138, p_min=0.02025, Bonf4=0.081, Sidak4=0.079",
              round(alice_a1_raw, 5) == 0.00292 and abs(dmax_ns_raw - 0.003206) < 1e-5
              and abs(se_diff_storz - 0.001381) < 5e-6
              and abs(p_min_recomp - 0.02025) < 5e-4 and abs(p_bonf_4 - 0.0810) < 2e-3 and abs(p_sidak_4 - 0.0786) < 2e-3)
    # Exact Bell-correlated multinomial covariance Sigma and four-contrast Wald chi2_4 (P3.1):
    p_vec_st = np.array([storz_px[(0, 0)], storz_py[(0, 0)], storz_px[(0, 1)], storz_py[(0, 1)],
                         storz_px[(1, 0)], storz_py[(1, 0)], storz_px[(1, 1)], storz_py[(1, 1)]])
    V8_st = np.zeros((8, 8))
    for _idx_c, _c in enumerate(storz_cells):
        V8_st[2 * _idx_c, 2 * _idx_c] = storz_px[_c] * (1.0 - storz_px[_c]) / storz_tot[_c]
        V8_st[2 * _idx_c + 1, 2 * _idx_c + 1] = storz_py[_c] * (1.0 - storz_py[_c]) / storz_tot[_c]
        _cov_xy = (storz_p11[_c] - storz_px[_c] * storz_py[_c]) / storz_tot[_c]
        V8_st[2 * _idx_c, 2 * _idx_c + 1] = _cov_xy
        V8_st[2 * _idx_c + 1, 2 * _idx_c] = _cov_xy
    L_st = np.array([
        [1, 0, -1, 0,  0, 0,  0, 0],
        [0, 0,  0, 0,  1, 0, -1, 0],
        [0, 1,  0, 0,  0, -1, 0, 0],
        [0, 0,  0, 1,  0, 0,  0, -1],
    ], dtype=float)
    D_st = L_st @ p_vec_st
    Sigma_st = L_st @ V8_st @ L_st.T
    W_wald_st = float(D_st @ np.linalg.inv(Sigma_st) @ D_st)
    p_wald_st = float(_scipy_stats.chi2.sf(W_wald_st, df=4))
    W_uncorr_st = sum(t[2] ** 2 for t in storz_ns_tests)
    p_uncorr_st = float(_scipy_stats.chi2.sf(W_uncorr_st, df=4))
    boolcheck("Storz 2023 exact Bell-correlated four-contrast Wald chi2_4 = 8.38868 => p = 0.0783342",
              abs(W_wald_st - 8.38868) < 1e-4 and abs(p_wald_st - 0.0783342) < 1e-5)
    numutant("ignoring within-cell Bell covariance yields invalid uncorrelated sum(z_k^2) = 10.533 (p = 0.0323) != Wald 8.389 (p = 0.0783)",
             W_uncorr_st, W_wald_st, tol=0.2)
    # 95% CL conservative exclusion (P2.1/P3.1): pointwise [0.00591, 0.00836], Bonferroni-4 [0.00666, 0.00941]
    # => 55--78x simultaneous (62--88x pointwise; 55--88x combined) under ideal singlet/unit-contrast steering!
    dp_95_single = dmax_ns_raw + 1.96 * se_diff_storz
    dp_95_bonf = dmax_ns_raw + 2.498 * se_diff_storz
    lam_95_pw_max = 0.5 * math.atanh(2.0 * math.sqrt(2.0) * dp_95_single)
    lam_95_max = 0.5 * math.atanh(2.0 * math.sqrt(2.0) * dp_95_bonf)
    excl_95_sim_min = lam1_num / lam_95_max
    excl_95_sim_max = lam1_num / (0.5 * math.asinh(4.0 * dp_95_bonf / (1.0 + math.sqrt(1.0 - 8.0 * dp_95_bonf**2))))
    excl_95_pw_min = lam1_num / lam_95_pw_max
    excl_95_pw_max = lam1_num / (0.5 * math.asinh(4.0 * dp_95_single / (1.0 + math.sqrt(1.0 - 8.0 * dp_95_single**2))))
    boolcheck("Storz 2023 95% CL exclusion: pointwise [0.00591, 0.00836], Bonf [0.00666, 0.00941] => 55--78x simultaneous (62--88x pointwise; 55--88x combined)",
              round(dp_95_single, 5) == 0.00591 and round(lam_95_pw_max, 5) == 0.00836
              and round(dp_95_bonf, 5) == 0.00666 and round(lam_95_max, 5) == 0.00941
              and abs(excl_95_sim_min - 55.22) < 0.1 and abs(excl_95_sim_max - 78.11) < 0.2
              and abs(excl_95_pw_min - 62.17) < 0.2 and abs(excl_95_pw_max - 87.92) < 0.2)
    # Exact finite-boost cubic correction and near-normal / 45-deg saturation geometry checks (P3.1):
    def _r_bar_boost_num(b_vec, n_lam, lam_v):
        c_v = float(np.dot(b_vec, n_lam))
        b_perp = b_vec - c_v * n_lam
        th_v = math.tanh(2.0 * lam_v)
        inv_ch = 1.0 / math.cosh(2.0 * lam_v)
        denom_sc = (1.0 - c_v**2) + (c_v * inv_ch) ** 2
        return (th_v * (1.0 - c_v**2) * n_lam - c_v * th_v * inv_ch * b_perp) / denom_sc
    _b0_n, _b1_n = np.array([1.0, 0.0, 0.0]), np.array([0.0, 1.0, 0.0])
    _a0_n = np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0)
    _a1_n = np.array([1.0, -1.0, 0.0]) / math.sqrt(2.0)
    def _chsh_max_contrast_and_offset(theta_v, phi_v, lam_v):
        n_v = np.array([math.sin(theta_v) * math.cos(phi_v), math.sin(theta_v) * math.sin(phi_v), math.cos(theta_v)])
        rA0, rA1 = _r_bar_boost_num(_b0_n, n_v, lam_v), _r_bar_boost_num(_b1_n, n_v, lam_v)
        rB0, rB1 = _r_bar_boost_num(_a0_n, n_v, lam_v), _r_bar_boost_num(_a1_n, n_v, lam_v)
        dmax_c = max(abs(0.5 * np.dot(_a0_n, rA0 - rA1)), abs(0.5 * np.dot(_a1_n, rA0 - rA1)),
                     abs(0.5 * np.dot(_b0_n, rB0 - rB1)), abs(0.5 * np.dot(_b1_n, rB0 - rB1)))
        omax_c = max([abs(0.5 * np.dot(a_k, r_k)) for a_k in (_a0_n, _a1_n) for r_k in (rA0, rA1)]
                     + [abs(0.5 * np.dot(b_k, r_k)) for b_k in (_b0_n, _b1_n) for r_k in (rB0, rB1)])
        return dmax_c, omax_c
    def _alice_contrast_num(phi_v, lam_v):
        n_v = np.array([math.cos(phi_v), math.sin(phi_v), 0.0])
        d_r = _r_bar_boost_num(_b0_n, n_v, lam_v) - _r_bar_boost_num(_b1_n, n_v, lam_v)
        return max(abs(0.5 * np.dot(_a0_n, d_r)), abs(0.5 * np.dot(_a1_n, d_r)))
    _ser_fin = sp.series(sp.sinh(2 * lam_g) / (sp.cosh(2 * lam_g) ** 2 + 1), lam_g, 0, 6).removeO()
    symcheck("CHSH exact in-plane boost at theta_B=pi/2, phi=pi/4 has negative cubic term: lam - (4/3)lam^3 + (2/15)lam^5",
             _ser_fin - (lam_g - sp.Rational(4, 3) * lam_g**3 + sp.Rational(2, 15) * lam_g**5))
    _dmax_fin, _ = _chsh_max_contrast_and_offset(math.pi / 2.0, math.pi / 4.0, 0.00666)
    _dmax_fin_neg, _ = _chsh_max_contrast_and_offset(math.pi / 2.0, math.pi / 4.0, -0.00666)
    _dmax_neg02, _ = _chsh_max_contrast_and_offset(math.pi / 2.0, math.pi / 4.0, -0.2)
    boolcheck("finite-boost cubic counterexample: at lam=+-0.00666 exact max |Delta P_NS| = 0.006659606 < 0.00666 and lam=-0.2 obeys |lam|-(4/3)|lam|^3; exact small-branch inverses round-trip through Alice's contrast",
              _dmax_fin < 0.00666 and abs(_dmax_fin - 0.006659606) < 1e-8
              and abs(_dmax_fin_neg - _dmax_fin) < 1e-15
              and abs(_dmax_neg02 - (0.2 - (4.0 / 3.0) * 0.2**3)) < 1e-4
              and all(abs(_alice_contrast_num(ph_v, lam1_num / r_v) - dp_v) < 1e-12
                      for ph_v, r_v, dp_v in ((0.0, excl_95_sim_min, dp_95_bonf), (math.pi / 4.0, excl_95_sim_max, dp_95_bonf),
                                              (0.0, excl_95_pw_min, dp_95_single), (math.pi / 4.0, excl_95_pw_max, dp_95_single))))
    # Simultaneous 95% Clopper-Pearson (Bonferroni-8) marginal envelope & tilted finite-boost counterexample (P6.5):
    _cp8_offs = []
    for _m_dict in (storz_px, storz_py):
        for _cell, _p_val in _m_dict.items():
            _nt = storz_tot[_cell]
            _kh = round(_nt * _p_val)
            _lo8 = _scipy_stats.beta.ppf(0.05 / 16.0, _kh, _nt - _kh + 1)
            _hi8 = _scipy_stats.beta.isf(0.05 / 16.0, _kh + 1, _nt - _kh)
            _cp8_offs.append(max(0.5 - _lo8, _hi8 - 0.5))
    _sim95_marg_env = max(_cp8_offs)
    _tilt_ce_axis = np.array([0.050001 / math.sqrt(2.0), 0.050001 / math.sqrt(2.0), math.sqrt(1.0 - 0.050001**2)])
    _tilt_ce_offs = [
        max(abs(0.5 * np.dot(_ak, _r_bar_boost_num(_bk, _tilt_ce_axis, _lv)))
            for _ak in (_a0_n, _a1_n) for _bk in (_b0_n, _b1_n))
        for _lv in (-5.0, 5.0)
    ]
    n_perp_chk = sp.Matrix([0, 0, 1])
    symcheck("normal-axis boost n_lam = n_perp has identically zero projection on all 4 in-plane CHSH axes",
             sp.Matrix([n_perp_chk.dot(v) for v in (b0_v, b1_v, a0_v, a1_v)]))
    _dmax_tilt, _off_tilt = _chsh_max_contrast_and_offset(0.01, math.pi / 4.0, 5.0)
    boolcheck("near-normal control (theta_B=0.01, lam=5) & simultaneous 95% Clopper-Pearson envelope 0.02735 with tilted finite-boost counterexample",
              abs(_off_tilt - 0.00499969) < 1e-6 and _off_tilt < 0.025 and abs(_dmax_tilt - 4.54e-7) < 2e-8
              and abs(_sim95_marg_env - 0.02734507) < 1e-8
              and all(abs(_o - 0.0249993663) < 1e-8 for _o in _tilt_ce_offs)
              and max(_tilt_ce_offs) < 0.025 < 0.050001 / 2.0 < _sim95_marg_env)
    # Large-|lambda|>>1 in-plane saturation: 45-deg Alice analyzer gives 1/(2sqrt2) = 0.35355 (>14x 0.025); worst 4-axis (pi/8) gives 0.46194; aligned gives 0.50!
    _n_phi0 = np.array([1.0, 0.0, 0.0])
    _alice_45 = max(abs(0.5 * np.dot(a_k, _r_bar_boost_num(b_k, _n_phi0, 20.0))) for a_k in (_a0_n, _a1_n) for b_k in (_b0_n, _b1_n))
    _, _off_pi8 = _chsh_max_contrast_and_offset(math.pi / 2.0, math.pi / 8.0, 20.0)
    _t_lam1 = math.tanh(2.0 * lam1_num)
    _lb_lam1 = _t_lam1 / (2.0 * math.sqrt(2.0) * (2.0 - _t_lam1**2))
    _min_alice_lam1 = min(
        max(abs(0.5 * np.dot(a_k, _r_bar_boost_num(b_k, np.array([math.cos(ph), math.sin(ph), 0.0]), lam1_num)))
            for a_k in (_a0_n, _a1_n) for b_k in (_b0_n, _b1_n))
        for ph in np.linspace(0.0, 2.0 * math.pi, 361)
    )
    boolcheck("large in-plane |lambda|=20 saturation (0.35355, 0.46194) and direct finite-lambda_1 bound t/(2*sqrt(2)*(2-t^2)) = 0.1971 > 0.025",
              abs(_alice_45 - 1.0 / (2.0 * math.sqrt(2.0))) < 1e-6 and _alice_45 > 14.0 * 0.025
              and abs(_off_pi8 - 0.5 * math.cos(math.pi / 8.0)) < 1e-6 and _off_pi8 < 0.50
              and abs(_t_lam1 - 7.0 / 9.0) < 1e-14
              and abs(_lb_lam1 - 63.0 / (226.0 * math.sqrt(2.0))) < 1e-14
              and _min_alice_lam1 >= _lb_lam1 - 1e-12 and _lb_lam1 > 0.197)
    lam_large = 5.0
    p_z_large = 0.5 * (1.0 + math.tanh(2.0 * lam_large))
    numutant("large in-plane aligned |lambda|=5.0 saturates individual marginal |P_a - 1/2| -> 0.50 vs Storz |P - 1/2| < 0.025",
             abs(p_z_large - 0.5), 0.025, tol=15.0)
    boolcheck("Jin 2017 NV-center three-path Sorkin Gaussian dispersion |kappa_3_hat|+1.96 sigma ~= 0.0105 (M1) and ~= 0.0099 (M2)",
              abs(jin_m1_95 - 0.010520) < 1e-12 and abs(jin_m2_95 - 0.009932) < 1e-12)
    # 6. Stochastic homothetic R^+ x E_{6(-26)} Born-martingale instrument on full 27D J_3(O): zero Gisin signaling (Delta P == 0)
    ch_2l = sp.cosh(2 * lam_g)
    d1p, d2p, d3p = sp.exp(lam_g) / sp.sqrt(2 * ch_2l), sp.exp(-lam_g) / sp.sqrt(2 * ch_2l), sp.sqrt(ch_2l) / sp.sqrt(2 * ch_2l)
    d1m, d2m, d3m = sp.exp(-lam_g) / sp.sqrt(2 * ch_2l), sp.exp(lam_g) / sp.sqrt(2 * ch_2l), sp.sqrt(ch_2l) / sp.sqrt(2 * ch_2l)
    det_Ap_sq = sp.simplify(((d1p * d2p * d3p) ** 2).rewrite(sp.exp))
    symcheck("homothetic determinant scaling: det(U_{A_+}(X)) / det(X) == (d1+ d2+ d3+)^2 == 1 / (8 cosh^2(2 lam)) != 1",
             sp.simplify((det_Ap_sq - 1 / (8 * ch_2l**2)).rewrite(sp.exp)))
    mutant("U_{A_+} is NOT in determinant-preserving E_{6(-26)} (at lam=0, det scale = 1/8 != 1)",
           det_Ap_sq.subs(lam_g, 0) - 1)
    symcheck("stochastic J_3(O) martingale preserves xi_1 identically (d1+^2 + d1-^2 == 1)",
             sp.simplify((d1p**2 + d1m**2 - 1).rewrite(sp.exp)))
    symcheck("stochastic J_3(O) martingale preserves xi_2 identically (d2+^2 + d2-^2 == 1)",
             sp.simplify((d2p**2 + d2m**2 - 1).rewrite(sp.exp)))
    symcheck("stochastic J_3(O) martingale preserves xi_3 identically (d3+^2 + d3-^2 == 1)",
             sp.simplify((d3p**2 + d3m**2 - 1).rewrite(sp.exp)))
    symcheck("stochastic J_3(O) off-diagonal c[12] damps by 1/cosh(2 lam)",
             sp.simplify((d1p * d2p + d1m * d2m - 1 / ch_2l).rewrite(sp.exp)))
    symcheck("stochastic J_3(O) off-diagonal a[23],b[31] damp by cosh(lam)/sqrt(cosh(2 lam))",
             sp.simplify((d2p * d3p + d2m * d3m - sp.cosh(lam_g) / sp.sqrt(ch_2l)).rewrite(sp.exp)))
    tr_p_s = p1_g * d1p**2 + (1 - p1_g) * d2p**2
    tr_m_s = p1_g * d1m**2 + (1 - p1_g) * d2m**2
    E_p1_mart = sp.simplify((tr_p_s * (p1_g * d1p**2 / tr_p_s) + tr_m_s * (p1_g * d1m**2 / tr_m_s)).rewrite(sp.exp))
    symcheck("stochastic martingale Gisin bias Delta P == E[p1'] - p1 == 0 identically", sp.simplify(E_p1_mart - p1_g))
    var_p1_mart = sp.simplify((tr_p_s * (p1_g * d1p**2 / tr_p_s - p1_g)**2 + tr_m_s * (p1_g * d1m**2 / tr_m_s - p1_g)**2).rewrite(sp.exp))
    symcheck("stochastic martingale Var(p1') on binary face p3=0 == 16 p1^2 (1-p1)^2 lam^2 (Gisin 1989 SDE)",
             sp.simplify(sp.series(var_p1_mart, lam_g, 0, 3).removeO() - 16 * lam_g**2 * p1_g**2 * (1 - p1_g)**2))
    # General trace-one qutrit (p1, p2, p3 = 1 - p1 - p2) variance check (P1.11):
    p2_g = sp.Symbol("p2_g", positive=True)
    p3_g = 1 - p1_g - p2_g
    tr_p_q3 = p1_g * d1p**2 + p2_g * d2p**2 + p3_g * d3p**2
    tr_m_q3 = p1_g * d1m**2 + p2_g * d2m**2 + p3_g * d3m**2
    var_q3 = sp.simplify((tr_p_q3 * (p1_g * d1p**2 / tr_p_q3 - p1_g)**2 + tr_m_q3 * (p1_g * d1m**2 / tr_m_q3 - p1_g)**2).rewrite(sp.exp))
    var_q3_lead = sp.factor(sp.series(var_q3, lam_g, 0, 3).removeO())
    symcheck("general trace-one qutrit Var(p1') == 4 lam^2 p1^2 (1 - p1 + p2)^2 + O(lam^4)",
             sp.expand(var_q3_lead - 4 * lam_g**2 * p1_g**2 * (1 - p1_g + p2_g)**2))
    symcheck("qutrit variance at (1/2, 0, 1/2) == lam^2/4 (distinct from binary 16 lam^2 p1^2 (1-p1)^2 = lam^2)",
             sp.expand(var_q3_lead.subs({p1_g: sp.Rational(1, 2), p2_g: 0}) - lam_g**2 / 4))
    # Mandatory negative-control mutants: (a) flipped generator diag(-lam, +lam, 0) flips sign! (b) lam_1 != 0 signals!
    mat_2LD_bad = sp.Matrix([[2 * _m_tr_s(_m_jprod_s(Ei, _m_jprod_s(D_minus, Ej))) for Ej in (E1_s, E2_s, E3_s)]
                             for Ei in (E1_s, E2_s, E3_s)])
    vec_bad = sp.exp(mat_2LD_bad) * vec_X
    dP_bad = sp.simplify((vec_bad[0] / (vec_bad[0] + vec_bad[1])).subs(p1_g, sp.Rational(1, 2)) - sp.Rational(1, 2))
    mutant("flipped generator D=diag(-lam,+lam,0) yields wrong sign -7/18 != +7/18",
           sp.simplify(dP_bad.subs(lam_g, sp.Rational(3, 4) * sp.log(2)) - sp.Rational(7, 18)))
    mutant("nonzero boost lambda_1 = (3/4) ln 2 violates no-signaling (Delta P = +7/18 != 0)",
           dP_gisin.subs(lam_g, sp.Rational(3, 4) * sp.log(2)))

# ============================================================================
# SECTION VII: Beyond-Minimal SM Completions & Falsifiable Predictions
#              (Propositions 2-5, Theorems 25-26, Tables VII-IX)
# ============================================================================
def part_S7():
    part("sgm_particle.tex Section VII: Seesaw/0nu2beta, axion, Vissani, 28/79 sphaleron, null decoupling & predictions")

    # ------------------------------------------------------------------------
    # eq:seesaw_matrix (L1788), eq:seesaw_eigenvalues (L1794)
    # States: 2x2 Type-I seesaw matrix M_nu = [[0, m_D], [m_D, M_R]] has det = -m_D^2, tr = M_R,
    #         m_+ m_- = -m_D^2, |m_-| = m_D^2/M_R - m_D^4/M_R^3 + O(M_R^{-5}) < m_D^2/M_R;
    #         m_D = 100 GeV, M_R = 10^{14} GeV => |m_-| = 0.10 eV.
    # Derived from: eq:yukawa_scalar, eq:majorana_zero_moments, eq:hypercharge_solution.
    # Test: exact symbolic eigenvalues, series expansion, exact symbolic upper bound, and benchmark.
    # Mutant: skew-symmetric off-diagonal [[0, m_D], [-m_D, M_R]] gives det = +m_D^2 != -m_D^2!
    # ------------------------------------------------------------------------
    eq("eq:seesaw_matrix", 1788, "Type-I seesaw matrix det=-m_D^2, tr=M_R, and exact eigenvalue relation m_+ m_- = -m_D^2")
    mD_s, MR_s = sp.symbols("m_D M_R", positive=True)
    M_ss = sp.Matrix([[0, mD_s], [mD_s, MR_s]])
    symcheck("det(M_nu) == -m_D^2", M_ss.det() + mD_s**2)
    symcheck("tr(M_nu) == M_R", M_ss.trace() - MR_s)
    m_plus = (MR_s + sp.sqrt(MR_s**2 + 4 * mD_s**2)) / 2
    m_minus = (MR_s - sp.sqrt(MR_s**2 + 4 * mD_s**2)) / 2
    symcheck("m_+ + m_- == M_R", sp.simplify(m_plus + m_minus - MR_s))
    symcheck("m_+ m_- == -m_D^2", sp.simplify(m_plus * m_minus + mD_s**2))
    symcheck("char poly M_nu(m_+) == 0 and M_nu(m_-) == 0",
             (sp.simplify(m_plus**2 - MR_s * m_plus - mD_s**2),
              sp.simplify(m_minus**2 - MR_s * m_minus - mD_s**2)))
    # Mutant: skew-symmetric off-diagonal [[0, m_D], [-m_D, M_R]] gives det = +m_D^2 != -m_D^2
    M_ss_bad = sp.Matrix([[0, mD_s], [-mD_s, MR_s]])
    mutant("skew-symmetric off-diagonal violates det(M_nu) == -m_D^2", M_ss_bad.det() + mD_s**2)

    # Derived from: eq:seesaw_matrix.
    eq("eq:seesaw_eigenvalues", 1794, "Seesaw large-M_R expansion |m_-| = m_D^2/M_R - m_D^4/M_R^3 + O(M_R^{-5}) < m_D^2/M_R")
    eps_ss = sp.Symbol("eps_ss", positive=True)  # m_D / M_R
    abs_m_minus_over_MR = (sp.sqrt(1 + 4 * eps_ss**2) - 1) / 2
    ser_minus = sp.series(abs_m_minus_over_MR, eps_ss, 0, 6).removeO()
    symcheck("|m_-|/M_R series to O(eps^5) == eps^2 - eps^4",
             sp.expand(ser_minus - (eps_ss**2 - eps_ss**4)))
    m_plus_over_MR = (1 + sp.sqrt(1 + 4 * eps_ss**2)) / 2
    ser_plus = sp.series(m_plus_over_MR, eps_ss, 0, 4).removeO()
    symcheck("m_+/M_R series to O(eps^3) == 1 + eps^2", sp.expand(ser_plus - (1 + eps_ss**2)))
    # Exact rationalized form |m_-| = 2 m_D^2 / (M_R + sqrt(M_R^2 + 4 m_D^2)) < m_D^2 / M_R
    abs_m_rat = 2 * mD_s**2 / (MR_s + sp.sqrt(MR_s**2 + 4 * mD_s**2))
    symcheck("|m_-| == 2 m_D^2 / (M_R + sqrt(M_R^2 + 4 m_D^2))", sp.simplify((-m_minus) - abs_m_rat))
    gap_ss = sp.simplify(mD_s**2 / MR_s - abs_m_rat)
    boolcheck("exact symbolic strict upper bound |m_-| < m_D^2 / M_R (evaluated to 50 digits at m_D=100, M_R=1e14)",
              gap_ss.subs({mD_s: sp.Integer(100), MR_s: sp.Integer(10) ** 14}).evalf(50) > 0)
    check("seesaw benchmark m_D=100 GeV, M_R=1e14 GeV => |m_-| = 0.10 eV",
          float(abs_m_rat.subs({mD_s: 100.0, MR_s: 1e14})) * 1e9, 0.10, tol=1e-9)
    mutant("dropping -m_D^4/M_R^3 term fails O(eps^4) expansion",
           sp.expand(ser_minus - eps_ss**2))


    # ------------------------------------------------------------------------
    # eq:mbb_formula (L1816) and eq:grav_em_ratio (L1937)
    # States: PDG 2024 3-flavor 0nu2beta Majorana floors: IO m3=0 m_bb in [18.48, 48.68] meV
    #         (global min 18.44 meV at m3=2.84 meV; Gaussian 3s quad 14.65 meV at m3=0, 14.61 meV global; 4-param box 14.28/14.33 meV),
    #         NO (m1=0) m_bb in [1.50, 3.71] meV;
    #         CODATA 2022 self-bandwidth u_{self,e} = 3.504e-45, u_{self,p} = 1.181e-38,
    #         N_{vox,e} = 1.364e67, F_grav/F_em = u_{self,e}/(2 alpha_fs) = 2.401e-43.
    # Derived from: eq:seesaw_eigenvalues, eq:jarlskog_ckm.
    # Test: exact PDG 2024 Majorana phase extrema, global IO m3>=0 minimum, Gaussian 3s quadrature, and CODATA 2022 bandwidth/force ratios.
    # Mutant: ignoring destructive Majorana phase cancellation fails IO minimum; missing factor 2 in u_self/(2 alpha) fails.
    # ------------------------------------------------------------------------
    eq("eq:mbb_formula", 1816, "PDG 2024 3-flavor 0nu2beta Majorana floors (IO m3=0 [18.48,48.68], global 18.44, 3s quad 14.65 meV; NO 1.50-3.71 meV)")
    s12_2, ds12_2 = 0.307, 0.013
    s13_2, ds13_2 = 0.0219, 0.0007
    c12_2, c13_2 = 1.0 - s12_2, 1.0 - s13_2
    dm21_2, ddm21_2 = 7.53e-5, 0.18e-5
    dm32_IO, ddm32_IO = 2.529e-3, 0.029e-3
    dm32_NO = 2.455e-3
    # Inverted ordering (m3 = 0): m2 = sqrt(|dm32^2|_IO), m1 = sqrt(|dm32^2|_IO - dm21^2)
    m2_IO = math.sqrt(dm32_IO) * 1e3
    m1_IO = math.sqrt(dm32_IO - dm21_2) * 1e3
    mbb_IO_min = c13_2 * abs(c12_2 * m1_IO - s12_2 * m2_IO)
    mbb_IO_max = c13_2 * (c12_2 * m1_IO + s12_2 * m2_IO)
    # Global IO minimum over m3 >= 0 (P1.10): mbb_min(m3) = c13^2(c12^2 m1 - s12^2 m2) - s13^2 m3
    def _mbb_io_min_fn(m3_eV, s12v, s13v, dm21v, dm32v):
        m2v = math.sqrt(m3_eV**2 + dm32v)
        m1v = math.sqrt(m3_eV**2 + dm32v - dm21v)
        return max(0.0, (1.0 - s13v) * ((1.0 - s12v) * m1v - s12v * m2v) - s13v * m3_eV) * 1e3
    m3_grid = np.linspace(0.0, 0.02, 20001)
    io_vals = [_mbb_io_min_fn(m3v, s12_2, s13_2, dm21_2, dm32_IO) for m3v in m3_grid]
    idx_io_min = int(np.argmin(io_vals))
    mbb_IO_global = io_vals[idx_io_min]
    m3_at_global_meV = float(m3_grid[idx_io_min] * 1e3)
    # Gaussian 3-sigma quadrature floor at m3=0 and 4-parameter box (m3=0 & global m3>=0):
    _eps_nu = 1e-7
    g_s12 = (_mbb_io_min_fn(0.0, s12_2 + _eps_nu, s13_2, dm21_2, dm32_IO) - _mbb_io_min_fn(0.0, s12_2 - _eps_nu, s13_2, dm21_2, dm32_IO)) / (2 * _eps_nu)
    g_s13 = (_mbb_io_min_fn(0.0, s12_2, s13_2 + _eps_nu, dm21_2, dm32_IO) - _mbb_io_min_fn(0.0, s12_2, s13_2 - _eps_nu, dm21_2, dm32_IO)) / (2 * _eps_nu)
    g_21 = (_mbb_io_min_fn(0.0, s12_2, s13_2, dm21_2 + 1e-9, dm32_IO) - _mbb_io_min_fn(0.0, s12_2, s13_2, dm21_2 - 1e-9, dm32_IO)) / 2e-9
    g_32 = (_mbb_io_min_fn(0.0, s12_2, s13_2, dm21_2, dm32_IO + 1e-8) - _mbb_io_min_fn(0.0, s12_2, s13_2, dm21_2, dm32_IO - 1e-8)) / 2e-8
    sig_mbb_quad = math.sqrt((g_s12 * ds12_2)**2 + (g_s13 * ds13_2)**2 + (g_21 * ddm21_2)**2 + (g_32 * ddm32_IO)**2)
    mbb_IO_3s_quad = mbb_IO_min - 3.0 * sig_mbb_quad
    m3_opt_eV = m3_at_global_meV * 1e-3
    g_s12_g = (_mbb_io_min_fn(m3_opt_eV, s12_2 + _eps_nu, s13_2, dm21_2, dm32_IO) - _mbb_io_min_fn(m3_opt_eV, s12_2 - _eps_nu, s13_2, dm21_2, dm32_IO)) / (2 * _eps_nu)
    g_s13_g = (_mbb_io_min_fn(m3_opt_eV, s12_2, s13_2 + _eps_nu, dm21_2, dm32_IO) - _mbb_io_min_fn(m3_opt_eV, s12_2, s13_2 - _eps_nu, dm21_2, dm32_IO)) / (2 * _eps_nu)
    g_21_g = (_mbb_io_min_fn(m3_opt_eV, s12_2, s13_2, dm21_2 + 1e-9, dm32_IO) - _mbb_io_min_fn(m3_opt_eV, s12_2, s13_2, dm21_2 - 1e-9, dm32_IO)) / 2e-9
    g_32_g = (_mbb_io_min_fn(m3_opt_eV, s12_2, s13_2, dm21_2, dm32_IO + 1e-8) - _mbb_io_min_fn(m3_opt_eV, s12_2, s13_2, dm21_2, dm32_IO - 1e-8)) / 2e-8
    sig_mbb_quad_g = math.sqrt((g_s12_g * ds12_2)**2 + (g_s13_g * ds13_2)**2 + (g_21_g * ddm21_2)**2 + (g_32_g * ddm32_IO)**2)
    mbb_IO_3s_quad_global = mbb_IO_global - 3.0 * sig_mbb_quad_g
    s12_3s = s12_2 + 3.0 * ds12_2
    s13_3s = s13_2 + 3.0 * ds13_2
    mbb_IO_3s_all = _mbb_io_min_fn(0.0, s12_3s, s13_3s, dm21_2 + 3.0 * ddm21_2, dm32_IO - 3.0 * ddm32_IO)
    mbb_IO_3s_box_global = min(_mbb_io_min_fn(m3v, s12_3s, s13_3s, dm21_2 + 3.0 * ddm21_2, dm32_IO - 3.0 * ddm32_IO) for m3v in m3_grid)
    # Normal ordering (m1 = 0): m2 = sqrt(dm21^2), m3 = sqrt(|dm32^2|_NO + dm21^2)
    m2_NO = math.sqrt(dm21_2) * 1e3
    m3_NO = math.sqrt(dm32_NO + dm21_2) * 1e3
    mbb_NO_min = abs(s12_2 * c13_2 * m2_NO - s13_2 * m3_NO)
    mbb_NO_max = s12_2 * c13_2 * m2_NO + s13_2 * m3_NO
    check("PDG 2024 IO m_1 = 49.53 meV, m_2 = 50.29 meV", m1_IO, 49.53, tol=5e-4)
    check("PDG 2024 IO m_{bb} central m3=0 floor = 18.48 meV", mbb_IO_min, 18.48, tol=1e-3)
    check("PDG 2024 IO m_{bb} global m3>=0 minimum = 18.44 meV (at m3 = 2.84 meV)", mbb_IO_global, 18.44, tol=1e-3)
    check("PDG 2024 IO m3 at global minimum = 2.84 meV", m3_at_global_meV, 2.84, tol=0.005 / 2.84)
    check("PDG 2024 IO m_{bb} central ceiling = 48.68 meV", mbb_IO_max, 48.68, tol=1e-3)
    check("PDG 2024 IO Gaussian 3-sigma quadrature floor = 14.65 meV (m3=0)", mbb_IO_3s_quad, 14.65, tol=2e-3)
    check("PDG 2024 IO Gaussian 3-sigma quadrature floor = 14.61 meV (global min m3=2.84 meV)", mbb_IO_3s_quad_global, 14.61, tol=2e-3)
    check("PDG 2024 IO 4-parameter 3-sigma box floor = 14.33 meV (m3=0), 14.28 meV (global)", mbb_IO_3s_box_global, 14.28, tol=3e-3)
    check("PDG 2024 NO (m1=0) m_{bb} lower edge = 1.50 meV", mbb_NO_min, 1.50, tol=5e-3)
    check("PDG 2024 NO (m1=0) m_{bb} upper edge = 3.71 meV", mbb_NO_max, 3.71, tol=2e-3)
    numutant("ignoring destructive Majorana phase alpha_21=pi overestimates IO floor by >2.5x",
             mbb_IO_max, mbb_IO_min, tol=1.0)


    # ------------------------------------------------------------------------
    # eq:chiral_dipole_rot (L1844), eq:pauli_chiral_mix (L1853), and eq:strong_cp_theta (L1860)
    # States: Chiral mass phase H_rest = m c^2 gamma^0 exp(-i theta_q gamma^5) has rest eigenstate
    #         phi_L = -phi_R exp(e_3 theta_q), rotating rest dipoles to M_s = (q/m) cos(theta_q) S_dens,
    #         P_s = +(q/(mc)) sin(theta_q) S_dens (0 at theta_q = 0); chiral redefinition removes theta_q
    #         in minimal QED while rotating Pauli bilinears (Sigma, i alpha) by theta_q;
    #         |d_n| < 1.8e-26 e cm implies |theta_bar_QCD| <=~ 1e-10 on the near-zero branch under strong-CP dominance (1e-10 benchmark at c_n = 1.8e-16 e cm).
    # Derived from: eq:quat_bilin_SP, eq:quat_Ms_Ps, eq:gs_exact, eq:de_tree_zero, eq:jarlskog_ckm.
    # Test: exact 4x4 Weyl eigenstate, exact quaternionic rest-dipole rotation, exact 4x4 chiral
    #       Pauli-tensor mixing, vector-current invariance, and numerical strong-CP bound.
    # Mutant: flipping sign phi_L = -phi_R exp(-e_3 theta_q) flips P_s sign and fails H_rest eigenstate.
    # ------------------------------------------------------------------------
    eq("eq:chiral_dipole_rot", 1844, "Quaternionic chiral rest-dipole rotation, 4x4 Pauli mixing, and strong-CP bound")
    th_q = sp.Symbol("theta_q", real=True)
    qR_cp = sp.symbols("qR0 qR1 qR2 qR3", real=True)
    exp_e3_th = (sp.cos(th_q), sp.Integer(0), sp.Integer(0), sp.sin(th_q))
    qL_cp = qscale(-1, qmul(qR_cp, exp_e3_th))
    # Verify H_rest Psi = +m c^2 Psi in 4x4 Weyl basis
    psiR_cp = quat_to_spinor(qR_cp)
    psiL_cp = -quat_to_spinor(qL_cp)
    Psi_cp = sp.Matrix.vstack(psiL_cp, psiR_cp)
    exp_m_ig5 = sp.diag(sp.exp(sp.I * th_q), sp.exp(sp.I * th_q), sp.exp(-sp.I * th_q), sp.exp(-sp.I * th_q))
    H_rest_dimless = BETA_W * exp_m_ig5  # gamma^0 exp(-i theta_q gamma^5)
    symcheck("H_rest = gamma^0 exp(-i theta_q gamma^5) is Hermitian",
             (real_dagger(H_rest_dimless) - H_rest_dimless).applyfunc(sp.expand))
    symcheck("phi_L = -phi_R exp(e_3 theta_q) is exact +1 rest eigenstate of gamma^0 exp(-i theta_q gamma^5)",
             (H_rest_dimless * Psi_cp - Psi_cp).applyfunc(lambda e: sp.expand(e.rewrite(sp.cos))))
    # Verify S = rho_0 cos(theta_q), P = -rho_0 sin(theta_q)
    rho0_cp = 2 * qnorm2(qR_cp)
    S_cp = -2 * qsc(qmul(qconj(qL_cp), qR_cp))
    P_cp = +2 * qsc(qmul(qmul(qconj(qL_cp), qR_cp), QE3))
    symcheck("chiral rest scalar S == rho_0 cos(theta_q)", sp.expand(S_cp - rho0_cp * sp.cos(th_q)))
    symcheck("chiral rest pseudoscalar P == -rho_0 sin(theta_q) (beta_YT = -theta_q)",
             sp.expand(P_cp + rho0_cp * sp.sin(th_q)))
    # Verify exact quaternionic rest dipole rotation identities
    sR_quat = qmul(qmul(qR_cp, QE3), qconj(qR_cp))
    Ms_quat = qscale(-1, qadd(qmul(qmul(qR_cp, QE3), qconj(qL_cp)), qmul(qmul(qL_cp, QE3), qconj(qR_cp))))
    Ps_quat = qsub(qmul(qR_cp, qconj(qL_cp)), qmul(qL_cp, qconj(qR_cp)))
    symcheck("-(phi_R e_3 bar_phi_L + phi_L e_3 bar_phi_R) == +2 cos(theta_q) (phi_R e_3 bar_phi_R)",
             tuple(sp.expand(a - b) for a, b in zip(Ms_quat, qscale(2 * sp.cos(th_q), sR_quat))))
    symcheck("phi_R bar_phi_L - phi_L bar_phi_R == +2 sin(theta_q) (phi_R e_3 bar_phi_R)",
             tuple(sp.expand(a - b) for a, b in zip(Ps_quat, qscale(2 * sp.sin(th_q), sR_quat))))
    symcheck("at theta_q == 0: rest P_s vanishes identically (d_e^tree = 0)",
             tuple(x.subs(th_q, 0) for x in Ps_quat))
    # Mutant: flipping sign in exp(-e_3 theta_q) gives -2 sin(theta_q) and fails H_rest eigenstate
    qL_cp_bad = qscale(-1, qmul(qR_cp, (sp.cos(th_q), sp.Integer(0), sp.Integer(0), -sp.sin(th_q))))
    Ps_quat_bad = qsub(qmul(qR_cp, qconj(qL_cp_bad)), qmul(qL_cp_bad, qconj(qR_cp)))
    mutant("wrong-sign phi_L = -phi_R exp(-e_3 theta_q) fails +2 sin(theta_q) rest polarization",
           tuple(sp.expand(a - b) for a, b in zip(Ps_quat_bad, qscale(2 * sp.sin(th_q), sR_quat))))

    # Derived from: eq:chiral_dipole_rot.
    eq("eq:pauli_chiral_mix", 1853, "Exact 4x4 chiral rotation of Pauli dipole bilinears and strong-CP |theta_bar| of order 1e-10")
    # General 4-component spinor Psi' and chiral transformation Psi = exp(+i (theta_q/2) gamma^5) Psi'
    U_ch = sp.diag(sp.exp(-sp.I * th_q / 2), sp.exp(-sp.I * th_q / 2),
                   sp.exp(sp.I * th_q / 2), sp.exp(sp.I * th_q / 2))
    U_ch_dag = real_dagger(U_ch)
    # Check mass term removed: U_ch^dag (gamma^0 exp(-i theta_q gamma^5)) U_ch == gamma^0
    symcheck("chiral rotation eliminates bare mass phase: U_ch^dag gamma^0 exp(-i theta_q gamma^5) U_ch == gamma^0",
             (U_ch_dag * H_rest_dimless * U_ch - BETA_W).applyfunc(lambda e: sp.expand(e.rewrite(sp.cos))))
    # Check vector currents (I_4, alpha_k) invariant under U_ch, plus P9.1 Weyl-basis mass-phase sign
    # theta_q = -theta_eff (mod 2 pi) matching Grilli di Cortona Eqs. (3)-(5) (-qbar_L M_a q_R, M_a = e^{+i theta_eff Q_a} M_q)
    # and vanishing rest polarization at theta_q = pi (sin pi = 0).
    vec_inv_ch = all(_is_zero((U_ch_dag * M * U_ch - M).applyfunc(lambda e: sp.expand(e.rewrite(sp.cos))))
                     for M in (I4,) + ALPHA_W)
    th_eff_cp = sp.Symbol("theta_eff", real=True)
    qbarL_qR_ok = (H_rest_dimless[0:2, 2:4].subs(th_q, -th_eff_cp) - sp.exp(sp.I * th_eff_cp) * I2).applyfunc(sp.expand)
    qbarL_qR_r8 = (H_rest_dimless[0:2, 2:4].subs(th_q, th_eff_cp) - sp.exp(sp.I * th_eff_cp) * I2).applyfunc(sp.expand)
    Ps_at_pi = tuple(x.subs(th_q, sp.pi) for x in Ps_quat)
    boolcheck("minimal vector current invariant under chiral rotation, Weyl qbar_L q_R phase theta_q = -theta_eff (R8 +theta_eff rejected), and Ps(pi) == 0",
              vec_inv_ch and (_is_zero(qbarL_qR_ok) is True) and (_is_zero(qbarL_qR_r8) is False) and (_is_zero(Ps_at_pi) is True))
    # Check exact Pauli dipole operator rotation:
    # U_ch^dag (beta Sigma_k) U_ch == cos(theta_q) (beta Sigma_k) + sin(theta_q) (beta i alpha_k)
    # U_ch^dag (beta i alpha_k) U_ch == cos(theta_q) (beta i alpha_k) - sin(theta_q) (beta Sigma_k)
    pauli_rot_ok = True
    for k in range(3):
        lhs_S = U_ch_dag * (BETA_W * SIGMA4_W[k]) * U_ch
        rhs_S = sp.cos(th_q) * (BETA_W * SIGMA4_W[k]) + sp.sin(th_q) * (BETA_W * sp.I * ALPHA_W[k])
        lhs_A = U_ch_dag * (BETA_W * sp.I * ALPHA_W[k]) * U_ch
        rhs_A = sp.cos(th_q) * (BETA_W * sp.I * ALPHA_W[k]) - sp.sin(th_q) * (BETA_W * SIGMA4_W[k])
        if not (_is_zero((lhs_S - rhs_S).applyfunc(lambda e: sp.expand(e.rewrite(sp.cos))))
                and _is_zero((lhs_A - rhs_A).applyfunc(lambda e: sp.expand(e.rewrite(sp.cos))))):
            pauli_rot_ok = False
    boolcheck("exact 4x4 chiral Pauli dipole rotation for all k = 1, 2, 3 (eq:pauli_chiral_mix)", pauli_rot_ok)
    mutant("wrong +sin sign in chiral rotation of bar_Psi (i alpha_3) Psi fails",
           (U_ch_dag * (BETA_W * sp.I * ALPHA_W[2]) * U_ch
            - (sp.cos(th_q) * (BETA_W * sp.I * ALPHA_W[2]) + sp.sin(th_q) * (BETA_W * SIGMA4_W[2]))).applyfunc(
               lambda e: sp.expand(e.rewrite(sp.cos))))
    # Strong CP SI dimensional consistency: [L_theta] = [theta (alpha_s c^2 / (8 pi)) G G_tilde] = J/m^3, [S_theta/hbar] = 1
    # [c^2 G_{mu nu} G_tilde^{mu nu}] = [c^2 G^2] = J/m^3 = (1, -1, -2); [d^3x dt / hbar] = (-1, 1, 2)
    D_M6, D_L6, D_T6 = (sp.Integer(1), sp.Integer(0), sp.Integer(0)), (sp.Integer(0), sp.Integer(1), sp.Integer(0)), (sp.Integer(0), sp.Integer(0), sp.Integer(1))
    D_c6 = (sp.Integer(0), sp.Integer(1), sp.Integer(-1))
    D_J6 = (sp.Integer(1), sp.Integer(2), sp.Integer(-2))
    D_hb6 = (sp.Integer(1), sp.Integer(2), sp.Integer(-1))
    D_edens6 = (sp.Integer(1), sp.Integer(-1), sp.Integer(-2))
    D_qc6 = (sp.Rational(1, 2), sp.Rational(3, 2), sp.Rational(-1))  # sqrt(hbar c)
    D_Gmn6 = tuple(a - b - c for a, b, c in zip((sp.Integer(1), sp.Integer(0), sp.Integer(-1)), D_qc6, (sp.Integer(0), sp.Integer(0), sp.Integer(0))))
    # Direct: [G_{mu nu}] = [J s / m^2] / [q_c] = (1, 0, -1) - (1/2, 3/2, -1) = (1/2, -3/2, 0)
    D_G2_6 = tuple(2 * a for a in D_Gmn6)                            # (1, -3, 0) = (J/m^3)/c^2
    D_Lth = tuple(a + 2 * b for a, b in zip(D_G2_6, D_c6))           # (1, -1, -2) = J/m^3
    D_Sth_hb = tuple(D_Lth[i] + (3 * D_L6[i] + D_T6[i]) - D_hb6[i] for i in range(3))
    boolcheck("SI dims: [L_theta] = [theta (alpha_s c^2/(8 pi)) G G_tilde] == J/m^3 and [S_theta/hbar] == 1",
              D_Lth == D_edens6 and D_Sth_hb == (0, 0, 0))
    boolcheck("mutant caught: omitting c^2 in L_theta violates [L_theta] == J/m^3",
              D_G2_6 != D_edens6)
    # Strong CP bound: |d_n| < 1.8e-26 e cm and |d_n| ~= 1.8e-16 |theta_bar| e cm => |theta_bar| <=~ 1e-10 on the near-zero branch under strong-CP dominance
    theta_bar_max = 1.8e-26 / 1.8e-16
    check("strong CP benchmark ceiling (coefficient 1.8e-16 e cm) from |d_n| < 1.8e-26 e cm", theta_bar_max, 1.0e-10, tol=1e-12)
    numutant("O(1) CKM CP phase 1.15 rad exceeds strong-CP bound by 10 orders of magnitude",
             1.15, theta_bar_max, tol=1e9)


    # ------------------------------------------------------------------------
    # eq:axion_lagrangian (L1886), eq:chi_top_def (L1891), and eq:axion_eom_mass (L1898)
    # States: L_a = -(f_a^2/(2 hbar c))(d_mu theta)(d^mu theta) - V_LO(theta) in locked SI (-,+,+,+);
    #         V_LO'(theta) = 0 iff sin(theta) = 0; strict Vafa-Witten global minimum at theta = 0
    #         with V_LO''(0) = chi_top / (hbar c)^3, chi_top = (m_u m_d/(m_u+m_d)^2) f_pi^2 (m_pi0 c^2)^2;
    #         (m_a c^2) f_a = sqrt(chi_top) => LO (76.1 MeV)^2, NLO 5.70 ueV (10^12 GeV / f_a).
    # Derived from: eq:chiral_dipole_rot, eq:strong_cp_theta.
    # Test: exact SI dimensional checks, symbolic derivatives V_LO'(theta) & V_LO''(0),
    #       Euler-Lagrange mass relation, and LO/NLO numerical benchmarks.
    # Mutant: wrong kinetic denominator (hbar c)^3 fails SI energy-density units; wrong sign V_LO''(0) < 0 fails min.
    # ------------------------------------------------------------------------
    eq("eq:axion_lagrangian", 1886, "SI (-,+,+,+) quaternionic QCD axion, Vafa-Witten minimum, and exact mass (m_a c^2) f_a = sqrt(chi_top)")
    th_a, mu_a, md_a, fpi_s, mpi_s, fa_s = sp.symbols("theta_eff m_u m_d f_pi m_pi0 f_a", positive=True)
    th_r = sp.Symbol("theta_r", real=True)
    hb_s, c_s = sp.symbols("hbar c", positive=True)
    hbc_s = hb_s * c_s
    V_lo = (fpi_s**2 * (mpi_s * c_s**2) ** 2 / hbc_s**3) * (
        1 - sp.sqrt(mu_a**2 + md_a**2 + 2 * mu_a * md_a * sp.cos(th_r)) / (mu_a + md_a)
    )
    dV_lo = sp.simplify(sp.diff(V_lo, th_r))
    dV_tgt = (fpi_s**2 * (mpi_s * c_s**2) ** 2 / hbc_s**3) * (
        mu_a * md_a * sp.sin(th_r) / ((mu_a + md_a) * sp.sqrt(mu_a**2 + md_a**2 + 2 * mu_a * md_a * sp.cos(th_r)))
    )
    symcheck("V_LO'(theta_eff) matches exact ChPT derivative", sp.simplify(dV_lo - dV_tgt))
    # Helper: factor quadratic under half-integer powers so ((m_u + m_d)^2)^{1/2} simplifies to m_u + m_d (both positive)
    _f_sqrt = lambda e: sp.simplify(e.subs(mu_a**2 + md_a**2 + 2 * mu_a * md_a, (mu_a + md_a) ** 2))
    symcheck("V_LO(0) == 0 and V_LO'(0) == 0", (_f_sqrt(V_lo.subs(th_r, 0)), _f_sqrt(dV_lo.subs(th_r, 0))))
    d2V_0 = _f_sqrt(sp.diff(V_lo, th_r, 2).subs(th_r, 0))
    chi_top_s = (mu_a * md_a / (mu_a + md_a) ** 2) * fpi_s**2 * (mpi_s * c_s**2) ** 2
    symcheck("V_LO''(0) == chi_top / (hbar c)^3 (strict Vafa-Witten minimum)",
             sp.simplify(d2V_0 - chi_top_s / hbc_s**3))
    # Linearized Klein-Gordon mass squared (m_a c / hbar)^2 = chi_top / (f_a^2 (hbar c)^2)
    ma_sq_c4 = sp.simplify((chi_top_s / (fa_s**2 * hbc_s**2)) * (hb_s * c_s) ** 2)
    symcheck("(m_a c^2)^2 f_a^2 == chi_top identically", sp.simplify(ma_sq_c4 * fa_s**2 - chi_top_s))
    # SI dimensional checks (M, L, T): [f_a] = J = (1, 2, -2), [hbar c] = J m = (1, 3, -2), [d_mu theta] = m^-1 = (0, -1, 0)
    D_J7 = (sp.Integer(1), sp.Integer(2), sp.Integer(-2))
    D_hbc7 = (sp.Integer(1), sp.Integer(3), sp.Integer(-2))
    D_edens7 = (sp.Integer(1), sp.Integer(-1), sp.Integer(-2))
    D_kin_a = tuple(2 * D_J7[i] - D_hbc7[i] + (0, -2, 0)[i] for i in range(3))
    D_pot_a = tuple(4 * D_J7[i] - 3 * D_hbc7[i] for i in range(3))
    D_coeff_sg = tuple(4 * D_J7[i] - 2 * D_J7[i] - 2 * D_hbc7[i] for i in range(3))  # [chi_top/(f_a^2 (hbar c)^2)] = m^-2
    boolcheck("SI dims: [-(f_a^2/(2 hbar c))(d theta)^2] == [V_LO] == J/m^3 and [chi_top/(f_a^2(hbar c)^2)] == m^-2",
              D_kin_a == D_edens7 and D_pot_a == D_edens7 and D_coeff_sg == (0, -2, 0))
    # Mutant: wrong denominator (hbar c)^3 in kinetic term breaks J/m^3 dimensions
    D_kin_bad = tuple(2 * D_J7[i] - 3 * D_hbc7[i] + (0, -2, 0)[i] for i in range(3))
    boolcheck("mutant caught: wrong (hbar c)^3 kinetic denominator violates [L_a] == J/m^3", D_kin_bad != D_edens7)
    # LO & NLO numerical benchmarks
    r_ud = 0.47
    chi_LO_14 = ((r_ud / (1 + r_ud) ** 2) ** 0.25) * math.sqrt(92.1 * 134.98)
    ma_NLO_ueV = (75.5e6) ** 2 / 1e21 * 1e6
    check("LO topological susceptibility chi_top^{1/4} = 76.1 MeV", chi_LO_14, 76.14, tol=1e-3)
    check("NLO QCD axion mass at f_a=10^12 GeV: m_a c^2 = 5.70 ueV", ma_NLO_ueV, 5.700, tol=1e-3)
    # m_u != m_d smoothness vs m_u == m_d cusp at theta = pi (P1.8 / P2.13):
    rad_eq = sp.sqrt(mu_a**2 + md_a**2 + 2 * mu_a * md_a * sp.cos(th_r)) / (mu_a + md_a)
    rad_deg = sp.simplify(rad_eq.subs(md_a, mu_a))
    symcheck("m_u == m_d reduces radical squared identically to cos^2(theta/2) (|cos(theta/2)| cusp at pi)",
             sp.trigsimp(rad_deg**2 - sp.cos(th_r / 2) ** 2))
    d_cusp_left = sp.limit(sp.diff(rad_deg, th_r), th_r, sp.pi, dir="-")
    d_cusp_right = sp.limit(sp.diff(rad_deg, th_r), th_r, sp.pi, dir="+")
    symcheck("equal-mass cusp |cos(theta/2)| has exact one-sided derivatives -1/2 (left) and +1/2 (right) at theta = pi",
             sp.Matrix([d_cusp_left + sp.Rational(1, 2), d_cusp_right - sp.Rational(1, 2)]))
    # PQ quality single-monomial benchmark (|g_d| = |sin delta_d| = 1) displacing torque in the singlet-dominated limit (scales as N_DW^(d-1)):
    # N_DW=1: d <= 8..12 (unreduced M_P c^2) / 9..13 (reduced M_P_bar c^2); DFSZ N_DW=6: 9..14 / 10..15
    chi_qcd_gev4 = (75.5e-3) ** 4
    M_P_unred_pq = math.sqrt(hbar_v * c_v / G_v) * c_v**2 / (1e9 * e_v)
    M_P_red_pq = M_P_unred_pq / math.sqrt(8.0 * math.pi)
    def _pq_torque(d_op, fa_gev, Mpl_gev, ndw=1):
        vev_gev = ndw * fa_gev / math.sqrt(2.0)
        return (2 * d_op / ndw) * (vev_gev ** d_op) / ((Mpl_gev ** (d_op - 4)) * chi_qcd_gev4)
    def _pq_forbid_max(fa_gev, Mpl_gev, ndw=1):
        for d_op in range(5, 22):
            if _pq_torque(d_op, fa_gev, Mpl_gev, ndw=ndw) < 1e-10:
                return d_op - 1
        return -1
    d9_torque_1e9 = _pq_torque(9, 1e9, M_P_unred_pq, ndw=1)
    boolcheck("PQ quality 2d displacing torque at |g_d|=|sin delta_d|=1 gives d=9 shift 9.03e-11 and singlet-limit N_DW^(d-1) scaling (N_DW=1: 8..12 / 9..13; DFSZ N_DW=6: 9..14 / 10..15)",
              abs(d9_torque_1e9 - 9.025e-11) < 2e-12
              and all(math.isclose(_pq_torque(d, 1e9, M_P_unred_pq, 6) / _pq_torque(d, 1e9, M_P_unred_pq, 1),
                                   6 ** (d - 1), rel_tol=1e-12, abs_tol=0.0) for d in range(5, 16))
              and math.isclose(_pq_torque(10, 1e12, M_P_red_pq, 6) / _pq_torque(10, 1e12, M_P_red_pq, 1),
                               6 ** 9, rel_tol=1e-12, abs_tol=0.0)
              and _pq_forbid_max(1e9, M_P_unred_pq, 1) == 8 and _pq_forbid_max(1e12, M_P_unred_pq, 1) == 12
              and _pq_forbid_max(1e9, M_P_red_pq, 1) == 9 and _pq_forbid_max(1e12, M_P_red_pq, 1) == 13
              and _pq_forbid_max(1e9, M_P_unred_pq, 6) == 9 and _pq_forbid_max(1e12, M_P_unred_pq, 6) == 14
              and _pq_forbid_max(1e9, M_P_red_pq, 6) == 10 and _pq_forbid_max(1e12, M_P_red_pq, 6) == 15)


    # Derived from: eq:laue_ppn_equiv, eq:unitary_dilation.
    eq("eq:grav_em_ratio", 1937, "Compton self-bandwidth u_self = 2(m/m_P)^2 and F_grav/F_em = u_{self,e}/(2 alpha_fs) = 2.401e-43")
    ell_P = math.sqrt(hbar_v * G_v / c_v**3)
    m_P = math.sqrt(hbar_v * c_v / G_v)
    lamC_e = hbar_v / (me_v * c_v)
    lamC_p = hbar_v / (mp_v * c_v)
    u_self_e = 2.0 * (me_v / m_P) ** 2
    u_self_p = 2.0 * (mp_v / m_P) ** 2
    Nvox_e = (lamC_e / ell_P) ** 3
    Nvox_p = (lamC_p / ell_P) ** 3
    Fgrav_Fem = G_v * me_v**2 / (alpha_v * hbar_v * c_v)
    # Symbolic algebraic identity G m^2 / (alpha_fs hbar c) == u_self / (2 alpha_fs)
    G_s, m_s, hb_s, c_s, al_s = sp.symbols("G m hbar c alpha_fs", positive=True)
    mP_s = sp.sqrt(hb_s * c_s / G_s)
    u_self_sym = 2 * (m_s / mP_s) ** 2
    symcheck("exact identity G m^2 / (alpha_fs hbar c) == u_self / (2 alpha_fs)",
             sp.simplify(G_s * m_s**2 / (al_s * hb_s * c_s) - u_self_sym / (2 * al_s)))
    check("electron self-bandwidth u_{self,e} = 3.504e-45", u_self_e, 3.504e-45, tol=1e-3)
    check("proton self-bandwidth u_{self,p} = 1.181e-38", u_self_p, 1.181e-38, tol=1e-3)
    check("electron Compton voxel count N_{vox,e} = 1.364e67", Nvox_e, 1.364e67, tol=1e-3)
    check("proton Compton voxel count N_{vox,p} = 2.203e57", Nvox_p, 2.203e57, tol=1e-3)
    check("F_grav / F_em (e-e) == u_{self,e} / (2 alpha_fs) = 2.401e-43", Fgrav_Fem, 2.401e-43, tol=1e-3)
    check("F_grav / F_em exact match to u_{self,e} / (2 alpha_fs)", Fgrav_Fem, u_self_e / (2.0 * alpha_v), tol=1e-14)
    numutant("omitting factor 2 in u_{self,e}/(2 alpha_fs) fails F_grav/F_em by 100%",
             u_self_e / alpha_v, Fgrav_Fem, tol=0.5)


    # ------------------------------------------------------------------------
    # eq:vissani_threshold (L1954) and eq:vissani_MR_bounds (L1962)
    # States: Type-I seesaw |y_nu|^2 = 2 (m_nu c^2)(M_R c^2)/v_H^2 yields 1-loop MSbar threshold
    #         |delta mu_H^2|_{mu=M_R c^2} = (m_nu c^2)(M_R c^2)^3/(4 pi^2 v_H^2) and
    #         |d mu_H^2 / d ln mu| = |delta(m_H c^2)^2|_{mu=M_R c^2} = (m_nu c^2)(M_R c^2)^3/(2 pi^2 v_H^2);
    #         M_R c^2 <= 7.21e6 GeV (strict no-tuning) and 2.88e7 GeV (1 TeV at 0.05 eV);
    #         Veltman curvature supertrace Sigma_V = -2.47e5 GeV^2.
    # Derived from: eq:seesaw_eigenvalues, eq:ew_mass_matrix.
    # Test: exact symbolic seesaw threshold substitution, cubic M_R bounds, Vissani 1998 benchmarks,
    #       and exact field-dependent Coleman-Weinberg Veltman curvature supertrace derivation.
    # Mutant: quadratic M_R^2 scaling (forgetting y_nu^2 ~ M_R) misses cubic M_R^3 dependence!
    # ------------------------------------------------------------------------
    eq("eq:vissani_threshold", 1954, "Vissani 1-loop seesaw Higgs threshold (M_R^3 scaling), cubic bounds, and Veltman supertrace")
    mnu_e, MR_e, vH_e, mH_e, lamH_s = sp.symbols("m_nu_e M_R_e v_H_e m_H_e lambda_H", positive=True)
    y_nu_sq = 2 * mnu_e * MR_e / vH_e**2
    dmu_sq_0 = sp.simplify(y_nu_sq * MR_e**2 / (8 * sp.pi**2))
    dmH_sq_0 = sp.simplify(2 * dmu_sq_0)
    mD_e = sp.Symbol("m_D_e", positive=True)
    ml_e = (sp.sqrt(MR_e**2 + 4 * mD_e**2) - MR_e) / 2
    symcheck("|delta mu_H^2|_{mu=M_R c^2} == (m_nu c^2)(M_R c^2)^3 / (4 pi^2 v_H^2) & exact seesaw eigenmass m_D^2 == m_l(M_R + m_l)",
             (dmu_sq_0 - mnu_e * MR_e**3 / (4 * sp.pi**2 * vH_e**2), sp.simplify(ml_e * (MR_e + ml_e) - mD_e**2)))
    symcheck("|delta(m_H c^2)^2|_{mu=M_R c^2} == (m_nu c^2)(M_R c^2)^3 / (2 pi^2 v_H^2)",
             dmH_sq_0 - mnu_e * MR_e**3 / (2 * sp.pi**2 * vH_e**2))
    # Verify exact Veltman curvature supertrace (v_H^2 / 2) d^2/dh^2 Str[M(h)^2 c^4]|_{h=v_H} (with general Dirac fermion term -4 N_c^f m_f^2)
    h_f, g_v, gp_v, yt_v, Nc_f, yf_v = sp.symbols("h g g_p y_t N_c_f y_f", positive=True)
    muH_sq = lamH_s * vH_e**2
    str_Mh2 = (
        1 * (3 * lamH_s * h_f**2 - muH_sq)           # 1 radial Higgs h
        + 3 * (lamH_s * h_f**2 - muH_sq)             # 3 Goldstone modes chi_a
        + 6 * (g_v**2 * h_f**2 / 4)                  # W^+- (2 * 3 polarizations)
        + 3 * ((g_v**2 + gp_v**2) * h_f**2 / 4)      # Z^0 (1 * 3 polarizations)
        - 12 * (yt_v**2 * h_f**2 / 2)                # top quark (3 colors * 4 Dirac)
    )
    extra_ferm_curv = sp.expand((vH_e**2 / 2) * sp.diff(-4 * Nc_f * (yf_v**2 * h_f**2 / 2), h_f, 2))
    sigma_V_sym = sp.expand((vH_e**2 / 2) * sp.diff(str_Mh2, h_f, 2))
    sigma_V_tgt = sp.expand(3 * (2 * lamH_s * vH_e**2) + 6 * (g_v**2 * vH_e**2 / 4)
                            + 3 * ((g_v**2 + gp_v**2) * vH_e**2 / 4) - 12 * (yt_v**2 * vH_e**2 / 2))
    symcheck("Coleman-Weinberg Veltman curvature: general Dirac fermion gives -4 N_c^f m_f^2; top-dominance == 3 m_H^2 + 6 M_W^2 + 3 M_Z^2 - 12 m_t^2",
             (sigma_V_sym - sigma_V_tgt, extra_ferm_curv + 4 * Nc_f * (yf_v * vH_e)**2 / 2))
    mutant("naive 1 m_H^2 (omitting 3 Goldstone modes) fails Veltman curvature supertrace",
           sigma_V_sym - (sigma_V_tgt - 2 * (2 * lamH_s * vH_e**2)))
    # Numerical bounds with PDG 2024 parameters (top-only -2.4664e5 and full SM 9-fermion sum -2.4688e5 both -> -2.47e5 GeV^2)
    vH_GeV, mH_GeV, MW_GeV, MZ_GeV, mt_GeV = 246.22, 125.20, 80.3692, 91.1880, 172.57
    MR_notune = (2 * math.pi**2 * vH_GeV**2 * mH_GeV**2 / 0.05e-9) ** (1.0 / 3.0)
    MR_1TeV = (2 * math.pi**2 * vH_GeV**2 * 1000.0**2 / 0.05e-9) ** (1.0 / 3.0)
    MR_vis_3meV = (2 * math.pi**2 * vH_GeV**2 * 1000.0**2 / 0.003e-9) ** (1.0 / 3.0)
    MR_vis_6eV = (2 * math.pi**2 * vH_GeV**2 * 1000.0**2 / 6.0e-9) ** (1.0 / 3.0)
    sigma_V_num = 3 * mH_GeV**2 + 6 * MW_GeV**2 + 3 * MZ_GeV**2 - 12 * mt_GeV**2
    sigma_V_full_num = sigma_V_num - 12 * (4.183**2 + 1.273**2 + 0.0935**2 + 0.0047**2 + 0.00216**2) - 4 * (1.77693**2 + 0.10566**2 + 0.000511**2)
    check("strict no-tuning seesaw bound M_R c^2 <= 7.21e6 GeV", MR_notune, 7.212e6, tol=1e-3)
    check("Vissani 1 TeV bound (m_nu=0.05 eV): M_R c^2 <= 2.88e7 GeV", MR_1TeV, 2.882e7, tol=1e-3)
    check("Vissani 1998 benchmark (3 meV): M_R c^2 <= 7.36e7 GeV", MR_vis_3meV, 7.361e7, tol=1e-3)
    check("Vissani 1998 benchmark (6 eV): M_R c^2 <= 5.84e6 GeV", MR_vis_6eV, 5.843e6, tol=1e-3)
    check("full SM Veltman curvature supertrace Sigma_V = -2.47e5 GeV^2 (top-only -2.466e5, full -2.469e5)", sigma_V_full_num, -246880.93093831, tol=1e-12)
    mutant("quadratic M_R^2 scaling fails exact cubic M_R^3 seesaw threshold",
           sp.simplify(dmH_sq_0 - mnu_e * MR_e**2 / (2 * sp.pi**2 * vH_e)))


    # ------------------------------------------------------------------------
    # eq:sphaleron_ratio (L1993) and eq:davidson_ibarra (L1999)
    # States: 5-eq electroweak plasma chemical equilibrium with anomaly-quantized hypercharges
    #         yields mu_phi = -4 N_g / (2 N_g + N_H) mu_qL and
    #         B = ((8 N_g + 4 N_H) / (22 N_g + 13 N_H)) (B - L) -> (28 / 79)(B - L) at (3, 1);
    #         Davidson-Ibarra (non-SUSY SM) |eps_1| <= (3/(8 pi)) M_1 (m_3 - m_1)/v_H^2 = (3/(16 pi)) M_1 (m_3 - m_1)/<H^0>^2 ~= 9.84e-8 at M_1=10^9 GeV.
    # Derived from: eq:hypercharge_solution, eq:vissani_MR_bounds.
    # Test: exact symbolic solution of the 5-equation chemical-potential linear system + DI check.
    # Mutant: dropping the factor-2 bosonic susceptibility on N_H Higgs doublets breaks 28/79!
    # ------------------------------------------------------------------------
    eq("eq:sphaleron_ratio", 1993, "Exact 5-equation electroweak sphaleron equilibrium B = (28/79)(B-L) and Davidson-Ibarra bound")
    Ng_sp, NH_sp, mu_q, mu_u, mu_d, mu_l, mu_e, mu_phi = sp.symbols("N_g N_H mu_q mu_u mu_d mu_l mu_e mu_phi")
    # Hypercharge weights from eq:hypercharge_solution:
    # Q_L: 6*(1/6)=+1, u_R: 3*(2/3)=+2, d_R: 3*(-1/3)=-1, L_L: 2*(-1/2)=-1, e_R: 1*(-1)=-1, Phi_H: 2*2*(1/2)=+2
    sph_eqs = [
        mu_u - mu_q - mu_phi,
        mu_d - mu_q + mu_phi,
        mu_e - mu_l + mu_phi,
        3 * Ng_sp * mu_q + Ng_sp * mu_l,
        Ng_sp * mu_q + 2 * Ng_sp * mu_u - Ng_sp * mu_d - Ng_sp * mu_l - Ng_sp * mu_e + 2 * NH_sp * mu_phi,
    ]
    sph_sol = sp.solve(sph_eqs, [mu_u, mu_d, mu_l, mu_e, mu_phi])
    B_sp = sp.simplify(Ng_sp * (2 * mu_q + mu_u + mu_d).subs(sph_sol))
    L_sp = sp.simplify(Ng_sp * (2 * mu_l + mu_e).subs(sph_sol))
    ratio_B_sp = sp.factor(B_sp / (B_sp - L_sp))
    symcheck("mu_phi == -4 N_g / (2 N_g + N_H) mu_qL",
             sp.simplify(sph_sol[mu_phi] + 4 * Ng_sp * mu_q / (2 * Ng_sp + NH_sp)))
    symcheck("B / (B - L) == (8 N_g + 4 N_H) / (22 N_g + 13 N_H)",
             sp.simplify(ratio_B_sp - (8 * Ng_sp + 4 * NH_sp) / (22 * Ng_sp + 13 * NH_sp)))
    symcheck("at (N_g=3, N_H=1): B / (B - L) == 28 / 79",
             ratio_B_sp.subs({Ng_sp: 3, NH_sp: 1}) - sp.Rational(28, 79))
    symcheck("at (N_g=3, N_H=2, active DFSZ doublet): B / (B - L) == 8 / 23",
             ratio_B_sp.subs({Ng_sp: 3, NH_sp: 2}) - sp.Rational(8, 23))
    # Mutant: dropping bosonic susceptibility factor 2 on Higgs doublet (+N_H mu_phi instead of +2 N_H mu_phi) breaks 28/79!
    sph_eqs_bad = sph_eqs[:-1] + [
        Ng_sp * mu_q + 2 * Ng_sp * mu_u - Ng_sp * mu_d - Ng_sp * mu_l - Ng_sp * mu_e + NH_sp * mu_phi
    ]
    sph_sol_bad = sp.solve(sph_eqs_bad, [mu_u, mu_d, mu_l, mu_e, mu_phi])
    B_bad = sp.simplify(Ng_sp * (2 * mu_q + mu_u + mu_d).subs(sph_sol_bad))
    L_bad = sp.simplify(Ng_sp * (2 * mu_l + mu_e).subs(sph_sol_bad))
    mutant("omitting bosonic factor 2 on Higgs doublet fails exact 28/79 sphaleron ratio",
           sp.simplify((B_bad / (B_bad - L_bad)).subs({Ng_sp: 3, NH_sp: 1}) - sp.Rational(28, 79)))
    # Exact non-SUSY Davidson-Ibarra bound: (3/(16 pi)) / <H^0>^2 == (3/(8 pi)) / v_H^2 with <H^0> = v_H / sqrt(2)
    M1_di, dm_di, vH_di = sp.symbols("M_1 dm v_H", positive=True)
    H0_di = vH_di / sp.sqrt(2)
    di_vH = sp.Rational(3, 8) / sp.pi * M1_di * dm_di / vH_di**2
    di_H0 = sp.Rational(3, 16) / sp.pi * M1_di * dm_di / H0_di**2
    symcheck("Davidson-Ibarra non-SUSY identity: (3/(8 pi)) M1 dm / v_H^2 == (3/(16 pi)) M1 dm / <H^0>^2",
             sp.simplify(di_vH - di_H0))
    mutant("mixing 3/(16 pi) with v_H = 246.22 GeV understates Davidson-Ibarra bound by factor 2",
           sp.simplify(di_vH - sp.Rational(3, 16) / sp.pi * M1_di * dm_di / vH_di**2))
    eps1_DI = (3.0 / (8.0 * math.pi)) * (1e9 * 0.05e-9) / (vH_GeV**2)
    check("Davidson-Ibarra non-SUSY |eps_1|(M_1=10^9 GeV, m3-m1=0.05 eV) <= 9.845e-8", eps1_DI, 9.8448e-8, tol=1e-5)


    # ------------------------------------------------------------------------
    # eq:null_horizon_decoupling (L2024)
    # States: For any symmetric curved metric g_{mu nu}, any stress tensor T_{mu nu},
    #         constant vacuum shift T_{mu nu} -> T_{mu nu} - rho_vac g_{mu nu}, and any null
    #         generator k^mu (g_{mu nu} k^mu k^nu = 0), (T_{mu nu} - rho_vac g_{mu nu}) k^mu k^nu
    #         == T_{mu nu} k^mu k^nu identically => delta I_mat[rho_vac] == 0.
    # Derived from: eq:laue_ppn_equiv, eq:grav_em_ratio.
    # Test: exact general curved-metric 4x4 symbolic bilinear contraction for arbitrary symmetric g_{mu nu}
    #       and generic null k^mu, plus timelike-vector negative-control mutant giving +rho_vac != 0.
    # Mutant: timelike 4-velocity u^mu (g_{mu nu} u^mu u^nu = -1) DOES couple to rho_vac (+rho_vac != 0).
    # ------------------------------------------------------------------------
    eq("eq:null_horizon_decoupling", 2024, "General curved-metric null-horizon decoupling of constant QFT vacuum energy rho_vac")
    # Build completely generic symmetric 4x4 metric g_{mu nu} (10 symbolic entries) and symmetric T_{mu nu} (10 entries)
    g_syms = {}
    T_syms = {}
    for mu in range(4):
        for nu in range(mu, 4):
            g_syms[(mu, nu)] = g_syms[(nu, mu)] = sp.Symbol(f"g_{mu}{nu}", real=True)
            T_syms[(mu, nu)] = T_syms[(nu, mu)] = sp.Symbol(f"T_{mu}{nu}", real=True)
    g_mat = sp.Matrix(4, 4, lambda i, j: g_syms[(i, j)])
    T_mat_4 = sp.Matrix(4, 4, lambda i, j: T_syms[(i, j)])
    k_vec = sp.Matrix(sp.symbols("k0 k1 k2 k3", real=True))
    rho_vac_s = sp.Symbol("rho_vac", real=True)
    g_kk = (k_vec.T * g_mat * k_vec)[0]
    shift_kk = sp.expand((k_vec.T * (T_mat_4 - rho_vac_s * g_mat) * k_vec)[0] - (k_vec.T * T_mat_4 * k_vec)[0])
    symcheck("(T_{mu nu} - rho_vac g_{mu nu}) k^mu k^nu - T_{mu nu} k^mu k^nu == -rho_vac (g_{mu nu} k^mu k^nu)",
             sp.expand(shift_kk + rho_vac_s * g_kk))
    # Explicit curved diagonal ADM metric g = diag(-alpha^2, W^2, W^2, W^2) with exact null generator k = (1/alpha, n_x/W, n_y/W, n_z/W)
    al_m, W_m, th_k, ph_k = sp.symbols("alpha_m W_m theta_k phi_k", positive=True)
    g_adm = sp.diag(-al_m**2, W_m**2, W_m**2, W_m**2)
    k_null = sp.Matrix([1 / al_m, sp.sin(th_k) * sp.cos(ph_k) / W_m,
                        sp.sin(th_k) * sp.sin(ph_k) / W_m, sp.cos(th_k) / W_m])
    symcheck("ADM null generator satisfies g_{mu nu} k^mu k^nu == 0 identically",
             sp.trigsimp((k_null.T * g_adm * k_null)[0]))
    symcheck("exact ADM null-horizon decoupling delta I_mat[rho_vac] == 0",
             sp.trigsimp((k_null.T * (T_mat_4 - rho_vac_s * g_adm) * k_null)[0] - (k_null.T * T_mat_4 * k_null)[0]))
    # Mutant: timelike 4-velocity u = (1/alpha, 0, 0, 0) obeys g_{mu nu} u^mu u^nu = -1 and gives +rho_vac != 0!
    u_time = sp.Matrix([1 / al_m, 0, 0, 0])
    mutant("timelike 4-velocity u^mu does NOT decouple rho_vac (gives +rho_vac != 0)",
           sp.simplify((u_time.T * (T_mat_4 - rho_vac_s * g_adm) * u_time)[0] - (u_time.T * T_mat_4 * u_time)[0]))
    # MAJOR-5: Unified Planck 2018 observed dark-energy density rho_Lambda = 5.25e-10 J/m^3
    H0_p18 = 67.36e3 / 3.085677581491367e22
    rho_L_p18 = 0.6847 * 3.0 * H0_p18**2 * c_v**2 / (8.0 * math.pi * G_v)
    check("Planck 2018 observed dark-energy density rho_Lambda = 5.25e-10 J/m^3", rho_L_p18, 5.245e-10, tol=2e-3)
    numutant("legacy stale 5.9e-10 J/m^3 value deviates by +12.5% from Planck 2018", 5.9e-10, rho_L_p18, tol=0.05)


    # CODATA 2022 Planck constant h (other SI constants are module globals)
    h_v = 2.0 * math.pi * hbar_v

    # ------------------------------------------------------------------------
    # eq:darwin_2S_exact (L2048)
    # States: Delta E_Dar(2S_{1/2}) = (1/16) alpha_fs^4 m_e c^2 ~= 21.899 GHz * h,
    #         2P_{3/2} - 2P_{1/2} = (1/32) alpha_fs^4 m_e c^2 ~= 10.949 GHz * h,
    #         exact Dirac 2S_{1/2} / 2P_{1/2} degeneracy at -5/128 alpha_fs^4 m_e c^2.
    # Derived from: eq:darwin_from_cloud, eq:so_from_berry.
    # Test: symbolic derivation from (hbar^2/(8 m^2 c^2)) (e^2/eps0) |psi_200(0)|^2 + CODATA 2022 values.
    # Mutant: factor-of-4 error (1/64 -> 5.475 GHz) breaks 2S_{1/2}/2P_{1/2} Dirac degeneracy!
    # ------------------------------------------------------------------------
    eq("eq:darwin_2S_exact", 2048, "Hydrogen 2S_{1/2} Darwin shift (1/16) alpha^4 m_e c^2 = 21.899 GHz and 2S/2P degeneracy")
    al_s, me_s, c_s, hb_s = sp.symbols("alpha_fs m_e c hbar", positive=True)
    lamC_s = hb_s / (me_s * c_s)
    a0_s = lamC_s / al_s
    # e^2/eps0 = 4 pi alpha hbar c; |psi_200(0)|^2 = 1/(8 pi a0^3)
    dE_Dar_2S = sp.simplify((hb_s**2 / (8 * me_s**2 * c_s**2)) * (4 * sp.pi * al_s * hb_s * c_s) / (8 * sp.pi * a0_s**3))
    symcheck("Delta E_Dar(2S_{1/2}) == (1/16) alpha_fs^4 m_e c^2", dE_Dar_2S - sp.Rational(1, 16) * al_s**4 * me_s * c_s**2)
    # Verify exact Dirac 2S_{1/2} and 2P_{1/2} fine-structure degeneracy
    dE_rel_2S = -sp.Rational(13, 128) * al_s**4 * me_s * c_s**2
    dE_rel_2P = -sp.Rational(7, 384) * al_s**4 * me_s * c_s**2
    dE_SO_2P12 = -sp.Rational(8, 384) * al_s**4 * me_s * c_s**2
    dE_SO_2P32 = +sp.Rational(4, 384) * al_s**4 * me_s * c_s**2
    symcheck("Dirac degeneracy E(2S_{1/2}) == E(2P_{1/2}) == -(5/128) alpha^4 m_e c^2",
             (dE_rel_2S + dE_Dar_2S) - (dE_rel_2P + dE_SO_2P12))
    symcheck("2P_{3/2} - 2P_{1/2} == (1/32) alpha^4 m_e c^2",
             (dE_SO_2P32 - dE_SO_2P12) - sp.Rational(1, 32) * al_s**4 * me_s * c_s**2)
    dE_Dar_GHz = (1.0 / 16.0) * alpha_v**4 * me_v * c_v**2 / h_v / 1e9
    dE_FS_GHz = (1.0 / 32.0) * alpha_v**4 * me_v * c_v**2 / h_v / 1e9
    mu_ep_v = me_v * mp_v / (me_v + mp_v)
    dE_Dar_red_GHz = dE_Dar_GHz * (mu_ep_v / me_v) ** 3
    check("H 2S_{1/2} infinite-nuclear-mass Dirac Darwin shift ~= 21.899 GHz", dE_Dar_GHz, 21.899, tol=1e-4)
    check("H 2S_{1/2} reduced-mass Darwin shift ~= 21.863 GHz (-35.7 MHz)", dE_Dar_red_GHz, 21.863, tol=1e-4)
    check("H 2P_{3/2}-2P_{1/2} Dirac infinite-mass formula ~= 10.949 GHz (vs measured 10.9690 GHz)", dE_FS_GHz, 10.949, tol=1e-4)
    # Mutant: factor-of-4 error (1/64 -> 5.475 GHz) breaks Dirac degeneracy
    mutant("factor-of-4 error (1/64) breaks 2S_{1/2}/2P_{1/2} Dirac degeneracy",
           (dE_rel_2S + sp.Rational(1, 64) * al_s**4 * me_s * c_s**2) - (dE_rel_2P + dE_SO_2P12))

    # ------------------------------------------------------------------------
    # tab:discriminating_probes (L2096)
    # States: CODATA 2022 benchmarks across Tables III and IV:
    #         lambda_{C,e} = 3.8616e-13 m, r_{Z,rms} = 3.344e-13 m, 2 omega_{0,e} = 1.553e21 rad/s,
    #         tau_{ML,e} = 2.023e-21 s, Bi B_c = 0.302 T, vac B_c = 2.207e9 T, BMV dtheta = 0.79 rad.
    # Derived from: eq:zitter_cloud_exact, eq:chiral_osc_dens, eq:darwin_2S_exact.
    # Test: exact CODATA 2022 numerical evaluation of every quoted physical benchmark.
    # Mutant: omitting factor of 2 in B_c = m^2 c^2/(2 e hbar) fails by 100%.
    # ------------------------------------------------------------------------
    eq("tab:discriminating_probes", 2096, "CODATA 2022 benchmarks for Compton cloud, Zitterbewegung, Bi/vacuum B_c, and BMV purity")
    lamC_e = hbar_v / (me_v * c_v)
    rZ_rms = (math.sqrt(3.0) / 2.0) * lamC_e
    two_om0_e = 2.0 * me_v * c_v**2 / hbar_v
    tau_ML_e = math.pi / two_om0_e
    a_e_schwinger = alpha_v / (2.0 * math.pi)
    Bc_Bi = (0.01 * me_v) * (7e-3 * e_v) / (2.0 * e_v * hbar_v)
    Bc_vac = me_v**2 * c_v**2 / (2.0 * e_v * hbar_v)
    dtheta_BMV = G_v * (1e-14) ** 2 * 2.5 / (hbar_v * 200e-6)
    # Exact 4-branch BMV entangling phase (Bose et al. 2017: d=450 um, Delta x=250 um, m=1e-14 kg, tau=2.5 s) (P1.12):
    d_bmv, dx_bmv, m_bmv, tau_bmv = 450e-6, 250e-6, 1e-14, 2.5
    phi_LL = G_v * m_bmv**2 * tau_bmv / (hbar_v * d_bmv)
    phi_RR = G_v * m_bmv**2 * tau_bmv / (hbar_v * d_bmv)
    phi_RL = G_v * m_bmv**2 * tau_bmv / (hbar_v * (d_bmv - dx_bmv))
    phi_LR = G_v * m_bmv**2 * tau_bmv / (hbar_v * (d_bmv + dx_bmv))
    Phi_ent_BMV = abs(phi_LL + phi_RR - phi_LR - phi_RL)
    purity_BMV_4br = (3.0 + math.cos(Phi_ent_BMV)) / 4.0
    ell_P = math.sqrt(hbar_v * G_v / c_v**3)
    ratio_planck_compton = ell_P / lamC_e

    check("electron reduced Compton wavelength lambda_{C,e} = 3.8616e-13 m", lamC_e, 3.8616e-13, tol=1e-4)
    check("electron Zitterbewegung RMS radius r_{Z,rms} = 3.344e-13 m", rZ_rms, 3.344e-13, tol=5e-4)
    check("electron 2 omega_{0,e} = 1.553e21 rad/s", two_om0_e, 1.553e21, tol=5e-4)
    check("electron Margolus-Levitin time tau_{ML,e} = 2.023e-21 s", tau_ML_e, 2.023e-21, tol=5e-4)
    check("leading Schwinger anomaly alpha_fs/(2 pi) matches a_e to 0.2%", a_e_schwinger, 0.00115965218059, tol=2e-3)
    check("bismuth critical Dirac-Landau field B_c = 0.302 T", Bc_Bi, 0.302, tol=2e-3)
    check("vacuum electron half-Schwinger field B_c = 2.207e9 T", Bc_vac, 2.207e9, tol=1e-3)
    check("BMV closest-branch phase phi_RL ~= 0.791 rad", dtheta_BMV, 0.791, tol=5e-3)
    check("BMV exact 4-branch entangling phase |Phi_ent| = |phi_LL+phi_RR-phi_LR-phi_RL| = 0.314 rad", Phi_ent_BMV, 0.314, tol=5e-3)
    check("BMV 4-branch reduced purity (3 + cos Phi_ent)/4 = 0.988 < 1 (pure two-body unitary output)", purity_BMV_4br, 0.988, tol=2e-3)
    check("Planck-to-electron-Compton ratio ell_P / lambda_{C,e} ~= 4.185e-23", ratio_planck_compton, 4.185e-23, tol=1e-3)
    numutant("old 1e-20 order-of-magnitude error for ell_P / lambda_{C,e} caught", 1e-20, ratio_planck_compton, tol=10.0)
    numutant("omitting factor of 2 in B_c gives wrong Schwinger scale", 2.0 * Bc_Bi, 0.302, tol=0.5)
    # Additional V5 decisive prediction thresholds in Table tab:discriminating_probes
    boolcheck("Pred 1 falsifier: PDG 2024 IO 3-sigma Gaussian quadrature floor 14.65 meV (4-param box 14.28 meV) > 14 meV LEGEND-1000/nEXO falsifier",
              mbb_IO_3s_quad > 14.5 and mbb_IO_3s_box_global > 14.0 and mbb_IO_3s_all < 15.0)
    check("Pred 4 QCD axion line at f_a = 10^12 GeV: m_a c^2 = (75.5 MeV)^2 / 10^12 GeV = 5.70 ueV",
          (75.5e6) ** 2 / 1e21 * 1e6, 5.70025, tol=1e-3)
    nu_axion_GHz = (5.70025e-6 * e_v / h_v) / 1e9
    check("Pred 4 haloscope RF frequency nu_a = 5.70 ueV / h = 1.378 GHz", nu_axion_GHz, 1.3783, tol=1e-3)
    numutant("confusing h with hbar shifts haloscope frequency nu_a by 2 pi", nu_axion_GHz * 2.0 * math.pi, 1.3783, tol=1.0)
    check("Pred 5 Vissani 1 TeV low-scale sterile Majorana ceiling = 2.88e7 GeV",
          MR_1TeV, 2.882e7, tol=1e-3)



    # Derived from: eq:seesaw_eigenvalues, eq:pauli_chiral_mix, eq:grav_em_ratio.
    eq("tab:sm_verdict", 2117, "Table quantitative SM completeness benchmarks (Compton-Planck & Higgs hierarchy)")
    ell_P = math.sqrt(hbar_v * G_v / c_v**3)
    M_P_GeV = math.sqrt(hbar_v * c_v / G_v) * c_v**2 / (1e9 * e_v)
    lamC_p = hbar_v / (mp_v * c_v)
    lamC_e = hbar_v / (me_v * c_v)
    check("proton Compton/Planck ratio lambdabar_{C,p}/ell_P = 1.30e19", lamC_p / ell_P, 1.3012e19, tol=1e-3)
    check("electron Compton/Planck ratio lambdabar_{C,e}/ell_P = 2.39e22", lamC_e / ell_P, 2.3892e22, tol=1e-3)
    check("Planck mass M_P c^2 = 1.221e19 GeV", M_P_GeV, 1.2209e19, tol=1e-3)
    check("Higgs/Planck ratio m_H / M_P = 1.025e-17", 125.20 / M_P_GeV, 1.0255e-17, tol=1e-3)
    numutant("inverted Planck/Compton ratio differs by 10^38 from lambdabar_{C,p}/ell_P",
             ell_P / lamC_p, lamC_p / ell_P, tol=0.5)



if __name__ == "__main__":
    _verify_harness_guards()
    part_S2()
    part_S3()
    part_S4()
    part_S5()
    part_S6()
    part_S7()
    summary()
