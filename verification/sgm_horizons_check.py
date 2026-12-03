#!/usr/bin/env python3
"""Equation-by-equation verification suite for papers/sgm_horizons.tex.

Run:
    uv run --python 3.12 --with sympy --with scipy --with numpy --with mpmath python3 verification/sgm_horizons_check.py
    python3 verification/dag_check.py papers/sgm_horizons.tex verification/sgm_horizons_check.py

Walks papers/sgm_horizons.tex in exact manuscript line order (all 68/68 numbered equations).
Each equation block verifies symbolic identities (symcheck), numerical/dimensional targets
(check), or structural conditions (boolcheck), together with at least one mandatory
negative-control mutant (mutant / numutant) that must reject a corrupted variant.
"""
import math
import sys
import sympy as sp
import numpy as np
from scipy import optimize, linalg, special


# ----------------------------------------------------------------------------
# Check harness (standalone, zero repository imports)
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


def _has_masked(val, _active=None, _clean=None):
    if isinstance(val, np.ma.MaskedArray):
        return True
    if isinstance(val, (list, tuple)) or (isinstance(val, np.ndarray) and val.dtype == object):
        active = set() if _active is None else _active
        clean = set() if _clean is None else _clean
        vid = id(val)
        if vid in active:
            raise ValueError("cyclic container in masked-value check")
        if vid in clean:
            return False
        active.add(vid)
        try:
            items = val.flat if isinstance(val, np.ndarray) else val
            if any(_has_masked(x, active, clean) for x in items):
                return True
        finally:
            active.remove(vid)
        clean.add(vid)
    return False


def _reject_mask_or_time(val, label, *, masked_exc=ValueError):
    if isinstance(val, np.ma.MaskedArray):
        raise masked_exc(f"{label} rejects masked arrays")
    if isinstance(val, (np.ndarray, np.generic)) and val.dtype.kind in "mM":
        raise TypeError(f"{label} rejects datetime/timedelta values")


_UNEVAL_OPS = (sp.Limit, sp.Integral, sp.Sum, sp.Product, sp.Derivative, sp.Subs)


def _is_certified_zero(arg):
    """Return True iff arg is certified 0, False iff certified nonzero, None if undecided."""
    if arg.has(sp.nan, sp.zoo, sp.oo, -sp.oo) or arg.has(*_UNEVAL_OPS):
        return None
    if arg.is_number:
        re_a, im_a = arg.as_real_imag()
        s_re = _strict_sign(_normalize_real_expr(re_a), 20)
        s_im = _strict_sign(_normalize_real_expr(im_a), 20)
        if s_re == 0 and s_im == 0:
            return True
        if s_re in (-1, 1) or s_im in (-1, 1):
            return False
        return None
    if isinstance(arg, sp.Symbol):
        return None
    try:
        simp = sp.simplify(arg)
    except Exception:
        return None
    if simp.is_zero is True:
        return True
    if simp.is_zero is False:
        return False
    return None


def _is_singular_zero_exp(exp, _simplified=False):
    if exp.has(*_UNEVAL_OPS):
        return False
    if exp.has(sp.nan, sp.zoo, sp.oo, -sp.oo):
        return True
    if exp.is_number:
        re_e, im_e = exp.as_real_imag()
        re_s = _strict_sign(_normalize_real_expr(re_e), 15)
        im_s = _strict_sign(_normalize_real_expr(im_e), 15)
        return not (re_s == 1 or (re_s == 0 and im_s == 0))
    if exp.is_negative is True:
        return True
    if _simplified or exp.is_positive is True or isinstance(exp, sp.Symbol):
        return False
    try:
        simp = sp.simplify(exp)
    except Exception:
        return False
    return _is_singular_zero_exp(simp, _simplified=True)


_CALC_OPS = (sp.Limit, sp.Integral, sp.Sum, sp.Product)
_NONFINITE = (sp.nan, sp.zoo, sp.oo, -sp.oo, sp.AccumBounds)


def _dag_has(expr, targets):
    """Memoized structural membership check safe on exponentially shared expression DAGs."""
    if not isinstance(expr, sp.Basic):
        return False
    seen = set()
    stack = [expr]
    types = tuple(t for t in targets if isinstance(t, type))
    vals = tuple(t for t in targets if not isinstance(t, type))
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        if types and isinstance(cur, types):
            return True
        if vals and any(cur == v for v in vals):
            return True
        if isinstance(cur, sp.Basic) and cur.args:
            stack.extend(cur.args)
    return False


def _is_singular_zero_arg(arg):
    if _dag_has(arg, _UNEVAL_OPS):
        return False
    if _dag_has(arg, (sp.nan, sp.zoo, sp.oo, -sp.oo)):
        return True
    if isinstance(arg, sp.sinh):
        return _is_sinh_zero_arg(arg.args[0])
    if isinstance(arg, sp.cosh):
        return _is_cosh_zero_arg(arg.args[0])
    if arg.is_number:
        re_a, im_a = arg.as_real_imag()
        re_a = _normalize_real_expr(re_a)
        im_a = _normalize_real_expr(im_a)
        return _strict_sign(re_a, 15) in (0, None) and _strict_sign(im_a, 15) in (0, None)
    if isinstance(arg, sp.Symbol):
        return False
    try:
        return sp.simplify(arg) == 0
    except Exception:
        return False


def _is_sinh_zero_arg(arg):
    if _dag_has(arg, _UNEVAL_OPS):
        return False
    if _dag_has(arg, (sp.nan, sp.zoo, sp.oo, -sp.oo)):
        return True
    if _is_singular_zero_arg(arg):
        return True
    re_a, im_a = arg.as_real_imag()
    return _is_singular_zero_arg(re_a) and _is_singular_zero_arg(sp.sin(im_a))


def _is_cosh_zero_arg(arg):
    if _dag_has(arg, _UNEVAL_OPS):
        return False
    if _dag_has(arg, (sp.nan, sp.zoo, sp.oo, -sp.oo)):
        return True
    re_a, im_a = arg.as_real_imag()
    return _is_singular_zero_arg(re_a) and _is_singular_zero_arg(sp.cos(im_a))


def _is_gamma_pole(arg):
    if _dag_has(arg, _UNEVAL_OPS):
        return False
    if _dag_has(arg, (sp.nan, sp.zoo, sp.oo, -sp.oo)):
        return True
    if _is_singular_zero_arg(arg):
        return True
    if arg.is_number:
        re_a, im_a = arg.as_real_imag()
        re_n = _normalize_real_expr(re_a)
        im_n = _normalize_real_expr(im_a)
        if _strict_sign(im_n, 15) in (0, None) and _strict_sign(re_n, 15) == -1:
            try:
                est = re_n.evalf(15)
                bits = (est._mpf_[2] + est._mpf_[3]) if isinstance(est, sp.Float) else 0
                dps = max(40, int(max(0, bits) * 0.30103) + 30)
                hi = re_n.evalf(dps)
                k = int(round(hi)) if isinstance(hi, sp.Float) else int(round(complex(hi).real))
            except Exception:
                return False
            if k <= 0 and _is_singular_zero_arg(arg - k):
                return True
        return False
    if not isinstance(arg, sp.Symbol):
        try:
            simp = sp.simplify(arg)
            if simp.is_integer is True and simp.is_nonpositive is True:
                return True
        except Exception:
            pass
    return False


def _has_function_pole(func, args):
    """Unified singularity check shared by _mark_singular_powers and _subs_preserving_singular."""
    if func is sp.Pow:
        return _is_singular_zero_exp(args[1]) and _is_singular_zero_arg(args[0])
    if func in (sp.log, sp.acsch, sp.asech, sp.DiracDelta):
        return _is_singular_zero_arg(args[0])
    if func in (sp.csc, sp.cot):
        return _is_singular_zero_arg(sp.sin(args[0]))
    if func in (sp.tan, sp.sec):
        return _is_singular_zero_arg(sp.cos(args[0]))
    if func in (sp.coth, sp.csch):
        return _is_sinh_zero_arg(args[0])
    if func in (sp.tanh, sp.sech):
        return _is_cosh_zero_arg(args[0])
    if func in (sp.atanh, sp.acoth):
        return _is_singular_zero_arg(args[0] - 1) or _is_singular_zero_arg(args[0] + 1)
    if func in (sp.gamma, sp.loggamma):
        return _is_gamma_pole(args[0])
    if func is sp.polygamma:
        return len(args) >= 2 and _is_gamma_pole(args[1])
    if func is sp.zeta:
        return _is_singular_zero_arg(args[0] - 1) or (len(args) >= 2 and _is_gamma_pole(args[1]))
    return False


_POLE_FUNCS = (
    sp.Pow, sp.log, sp.acsch, sp.asech, sp.DiracDelta,
    sp.csc, sp.cot, sp.tan, sp.sec, sp.coth, sp.csch, sp.tanh, sp.sech,
    sp.atanh, sp.acoth, sp.gamma, sp.loggamma, sp.polygamma, sp.zeta,
)


def _safe_eval_mul(args):
    big_num = sum(
        1 for a in args
        if isinstance(a, (sp.Integer, sp.Rational)) and abs(a) > 1
        and (a.p.bit_length() > 512 or a.q.bit_length() > 512)
    )
    if big_num >= 2:
        return sp.Mul(*args, evaluate=False)
    return sp.Mul(*args)


def _collapse_dag(expr):
    """Bottom-up memoized folding of finite unevaluated Add/Mul DAGs before sp.simplify."""
    memo = {}

    def fold(node):
        if not isinstance(node, sp.Basic) or not node.args:
            return node
        nid = id(node)
        if nid in memo:
            return memo[nid]
        if isinstance(node, (sp.Integral, sp.Sum, sp.Product, sp.Limit, sp.Derivative, sp.Subs, sp.Piecewise)):
            memo[nid] = node
            return node
        new_args = tuple(fold(a) for a in node.args)
        if isinstance(node, sp.Add):
            res = sp.Add(*new_args)
        elif isinstance(node, sp.Mul):
            res = _safe_eval_mul(new_args)
        elif all(na is a for na, a in zip(new_args, node.args)):
            res = node
        else:
            res = node.func(*new_args)
        memo[nid] = res
        return res

    return fold(expr)


def _mark_singular_powers(expr, _bound=frozenset(), _subs_depth=0, _memo=None):
    if _memo is None:
        _memo = {}
    if isinstance(expr, sp.MatrixBase):
        return expr.applyfunc(lambda e: _mark_singular_powers(e, _bound, _subs_depth, _memo))
    if not isinstance(expr, sp.Basic):
        return expr
    mkey = (id(expr), _bound, _subs_depth)
    if mkey in _memo:
        return _memo[mkey]

    def store(val):
        _memo[mkey] = val
        return val

    if not isinstance(expr, sp.Expr):
        if expr.args:
            new_args = tuple(_mark_singular_powers(a, _bound, _subs_depth, _memo) for a in expr.args)
            if any(a is sp.nan or _dag_has(a, (sp.nan,)) for a in new_args):
                return store(sp.nan)
            if all(na is oa for na, oa in zip(new_args, expr.args)):
                return store(expr)
            return store(expr.func(*new_args))
        return store(expr)
    if isinstance(expr, sp.Piecewise):
        pairs = []
        changed = False
        for val, cond in expr.args:
            nv = _mark_singular_powers(val, _bound, _subs_depth, _memo)
            nc = _mark_singular_powers(cond, _bound, _subs_depth, _memo)
            if nc is sp.nan or _dag_has(nc, (sp.nan,)):
                return store(sp.nan)
            if nv is not val or nc is not cond:
                changed = True
            pairs.append((nv, nc))
        return store(sp.Piecewise(*pairs) if changed else expr)
    if isinstance(expr, sp.Limit):
        new_bound = _bound | {expr.args[1]}
        new_e = _mark_singular_powers(expr.args[0], new_bound, _subs_depth, _memo)
        new_z0 = _mark_singular_powers(expr.args[2], _bound, _subs_depth, _memo)
        if _dag_has(new_z0, (sp.nan,)):
            return store(sp.nan)
        if new_e is expr.args[0] and new_z0 is expr.args[2]:
            return store(expr)
        return store(sp.Limit(new_e, expr.args[1], new_z0, *expr.args[3:]))
    if isinstance(expr, (sp.Integral, sp.Sum, sp.Product)):
        lim_bound = _bound
        rev_lims = []
        lims_changed = False
        for lim in reversed(expr.limits):
            ml = tuple(_mark_singular_powers(x, lim_bound, _subs_depth, _memo) for x in lim[1:])
            if any(_dag_has(x, (sp.nan,)) for x in ml):
                return store(sp.nan)
            if any(nx is not ox for nx, ox in zip(ml, lim[1:])):
                lims_changed = True
            rev_lims.append((lim[0],) + ml)
            lim_bound = lim_bound | {lim[0]}
        new_e = _mark_singular_powers(expr.function, lim_bound, _subs_depth, _memo)
        if new_e is expr.function and not lims_changed:
            return store(expr)
        return store(expr.func(new_e, *reversed(rev_lims)))
    if isinstance(expr, sp.Subs):
        new_bound = _bound | set(expr.variables)
        new_e = _mark_singular_powers(expr.expr, new_bound, _subs_depth, _memo)
        new_pts = tuple(_mark_singular_powers(p, _bound, _subs_depth, _memo) for p in expr.point)
        if any(_dag_has(p, (sp.nan,)) for p in new_pts):
            return store(sp.nan)
        if _subs_depth < 8 and not (_bound and (expr.free_symbols & _bound)):
            evaled = new_e.doit(deep=False) if isinstance(new_e, sp.Derivative) else new_e
            for vi, pi in zip(expr.variables, new_pts):
                evaled = _subs_preserving_singular(evaled, {vi: pi}, _subs_depth=_subs_depth + 1)
                if evaled is sp.nan or _dag_has(evaled, (sp.nan, sp.zoo, sp.oo, -sp.oo)):
                    return store(sp.nan)
        if new_e is expr.expr and all(np_ is p for np_, p in zip(new_pts, expr.point)):
            return store(expr)
        return store(sp.Subs(new_e, expr.variables, new_pts))
    if not expr.args:
        return store(expr)
    new_args = tuple(_mark_singular_powers(a, _bound, _subs_depth, _memo) for a in expr.args)
    if isinstance(expr, _POLE_FUNCS):
        check_arg = new_args[1] if (expr.func is sp.polygamma and len(new_args) >= 2) else new_args[0]
        bound_free = _bound and (
            (check_arg.free_symbols & _bound)
            or (expr.func is sp.zeta and len(new_args) >= 2 and (new_args[1].free_symbols & _bound))
        )
        if not bound_free and _has_function_pole(expr.func, new_args):
            return store(sp.nan)
        if all(na is a for na, a in zip(new_args, expr.args)):
            return store(expr)
        return store(expr.func(*new_args))
    if isinstance(expr, (sp.Add, sp.Mul)):
        if any(a is sp.nan or _dag_has(a, (sp.nan,)) for a in new_args):
            return store(sp.nan)
        if all(na is a for na, a in zip(new_args, expr.args)):
            return store(expr)
        return store(expr.func(*new_args, evaluate=False))
    if all(na is a for na, a in zip(new_args, expr.args)):
        return store(expr)
    return store(expr.func(*new_args))


def _finite_calculus(expr):
    """Evaluate calculus nodes bottom-up before enclosing arithmetic can cancel singularities."""
    memo = {}

    def checked(value):
        marked = _mark_singular_powers(value)
        if _dag_has(marked, _NONFINITE):
            raise ValueError(f"Non-finite symbolic expression: {marked}")
        return marked

    def visit(node):
        if isinstance(node, sp.MatrixBase):
            return node.applyfunc(visit)
        if not isinstance(node, sp.Basic):
            return node
        nid = id(node)
        if nid in memo:
            return memo[nid]
        if not _dag_has(node, _CALC_OPS):
            res = checked(node)
            memo[nid] = res
            return res
        if isinstance(node, sp.Limit):
            func, var, endpoint, direction = node.args
            endpoint = boundary(endpoint)
            res = checked(sp.Limit(visit(func), var, endpoint, dir=str(direction)).doit())
            memo[nid] = res
            return res
        if isinstance(node, (sp.Integral, sp.Sum, sp.Product)):
            limits = [(var, *(boundary(point) for point in ends)) for var, *ends in node.limits]
            res = checked(node.func(visit(node.function), *limits).doit())
            memo[nid] = res
            return res
        if isinstance(node, sp.Subs):
            new_pts = tuple(visit(p) for p in node.point)
            sub_map = dict(zip(node.variables, new_pts))
            if isinstance(node.expr, sp.Derivative) and _dag_has(node.expr.expr, _CALC_OPS):
                # Validate underlying calculus expression at the evaluation point before FTC cancels divergence.
                inner_probe = _subs_preserving_singular(node.expr.expr, sub_map)
                visit(inner_probe)
            new_e = node.expr if (set(node.variables) & node.expr.free_symbols) else visit(node.expr)
            res = checked(sp.Subs(new_e, node.variables, new_pts))
            memo[nid] = res
            return res
        children = tuple(visit(arg) for arg in node.args)
        res = checked(node.func(*children))
        memo[nid] = res
        return res

    def boundary(point):
        return point if point in (sp.oo, -sp.oo) else visit(point)

    return visit(expr)


def _matrix_expr_to_explicit(expr):
    """Validate concrete-dimension MatrixExpr operands and return an explicit Matrix."""
    shape = getattr(expr, "shape", None)
    if not (isinstance(shape, tuple) and len(shape) == 2):
        raise ValueError(f"unsupported matrix shape: {shape}")
    rows, cols = shape
    if not (
        isinstance(rows, (int, sp.Integer))
        and isinstance(cols, (int, sp.Integer))
        and int(rows) > 0
        and int(cols) > 0
    ):
        raise ValueError(f"non-concrete or empty matrix shape: {shape}")
    if isinstance(expr, sp.MatPow):
        base = _matrix_expr_to_explicit(expr.base) if isinstance(expr.base, sp.MatrixExpr) else sp.Matrix(expr.base)
        exp_val = _mark_singular_powers(expr.exp)
        if _dag_has(exp_val, _NONFINITE):
            raise ValueError(f"Non-finite matrix exponent: {exp_val}")
        if _is_singular_zero_exp(exp_val):
            det_val = _mark_singular_powers(base.det())
            if _dag_has(det_val, _NONFINITE) or _is_singular_zero_arg(det_val):
                raise ValueError(f"Singular matrix power: {expr}")
        try:
            expl = expr.as_explicit()
        except Exception as exc:
            raise ValueError(f"Singular matrix power: {expr}") from exc
    elif isinstance(expr, sp.HadamardPower):
        base = _matrix_expr_to_explicit(expr.base) if isinstance(expr.base, sp.MatrixExpr) else sp.Matrix(expr.base)
        exp_val = _mark_singular_powers(expr.exp)
        if _dag_has(exp_val, _NONFINITE):
            raise ValueError(f"Non-finite Hadamard exponent: {exp_val}")
        if _is_singular_zero_exp(exp_val):
            for entry in base:
                me = _mark_singular_powers(entry)
                if _dag_has(me, _NONFINITE) or _is_singular_zero_arg(me):
                    raise ValueError(f"Singular Hadamard power: {expr}")
        expl = expr.as_explicit()
    elif isinstance(expr, (sp.MatAdd, sp.MatMul)):
        for arg in expr.args:
            if isinstance(arg, sp.MatrixExpr):
                sub_m = _matrix_expr_to_explicit(arg)
                if any(_dag_has(_mark_singular_powers(e), _NONFINITE) for e in sub_m):
                    raise ValueError(f"Non-finite matrix operand: {arg}")
            elif isinstance(arg, sp.Basic):
                ma = _mark_singular_powers(arg)
                if _dag_has(ma, _NONFINITE):
                    raise ValueError(f"Non-finite matrix scalar operand: {arg}")
        expl = expr.as_explicit()
    else:
        try:
            expl = expr.as_explicit()
        except Exception as exc:
            raise ValueError(f"Cannot expand matrix expression: {expr}") from exc
    if any(_dag_has(_mark_singular_powers(e), _NONFINITE) for e in expl):
        raise ValueError(f"Non-finite matrix entry in {expr}")
    return expl


def _is_zero(expr, *, require_decision=False, _active=None, _completed=None):
    _reject_mask_or_time(expr, "symbolic check", masked_exc=TypeError)
    if isinstance(expr, (bool, np.bool_, str, bytes)) or expr is None:
        raise TypeError(f"symbolic check requires numeric/symbolic expression, got {type(expr).__name__}")
    if isinstance(expr, sp.Basic) and not isinstance(expr, (sp.Expr, sp.MatrixBase, sp.NDimArray)):
        raise TypeError(f"symbolic check requires numeric/symbolic expression, got {type(expr).__name__}")
    if isinstance(expr, float):
        if not math.isfinite(expr):
            raise ValueError(f"Non-finite floating expression: {expr}")
    elif isinstance(expr, complex):
        if not (math.isfinite(expr.real) and math.isfinite(expr.imag)):
            raise ValueError(f"Non-finite complex expression: {expr}")
    active = set() if _active is None else _active
    completed = {} if _completed is None else _completed
    if isinstance(expr, (tuple, list)) or (isinstance(expr, np.ndarray) and expr.ndim > 0):
        items = expr.flat if isinstance(expr, np.ndarray) else expr
        if len(items) == 0:
            raise ValueError("empty symbolic expression")
        vid = id(expr)
        if vid in active:
            raise ValueError("cyclic container in symbolic check")
        if vid in completed:
            return completed[vid][1]
        active.add(vid)
        try:
            result = all([_is_zero(x, require_decision=require_decision, _active=active, _completed=completed) for x in items])
            completed[vid] = (expr, result)
            return result
        finally:
            active.remove(vid)
    if isinstance(expr, sp.MatrixBase):
        if expr.rows == 0 or expr.cols == 0:
            raise ValueError("empty symbolic matrix")
        vid = id(expr)
        if vid in active:
            raise ValueError("cyclic container in symbolic check")
        if vid in completed:
            return completed[vid][1]
        active.add(vid)
        try:
            result = all([_is_zero(x, require_decision=require_decision, _active=active, _completed=completed) for x in expr])
            completed[vid] = (expr, result)
            return result
        finally:
            active.remove(vid)
    if isinstance(expr, np.ndarray):
        unwrapped = []
        try:
            while isinstance(expr, np.ndarray) and expr.ndim == 0:
                _reject_mask_or_time(expr, "symbolic check", masked_exc=TypeError)
                vid = id(expr)
                if vid in active:
                    raise ValueError("symbolic check contains a cyclic scalar wrapper")
                active.add(vid)
                unwrapped.append(vid)
                expr = expr.item()
            return _is_zero(expr, require_decision=require_decision, _active=active, _completed=completed)
        finally:
            for vid in unwrapped:
                active.remove(vid)
    if isinstance(expr, (np.floating, np.complexfloating)):
        if not np.isfinite(expr):
            raise ValueError(f"Non-finite NumPy number: {expr}")
        return bool(expr == 0)
    if isinstance(expr, np.generic):
        return _is_zero(expr.item(), require_decision=require_decision, _active=active, _completed=completed)
    if isinstance(expr, sp.MatrixExpr):
        vid = id(expr)
        if vid in active:
            raise ValueError("cyclic container in symbolic check")
        if vid in completed:
            return completed[vid][1]
        active.add(vid)
        try:
            expl = _matrix_expr_to_explicit(expr)
            result = _is_zero(expl, require_decision=require_decision, _active=active, _completed=completed)
            completed[vid] = (expr, result)
            return result
        finally:
            active.remove(vid)
    if hasattr(expr, "shape"):
        vid = id(expr)
        if vid in active:
            raise ValueError("cyclic container in symbolic check")
        if vid in completed:
            return completed[vid][1]
        active.add(vid)
        try:
            flat = list(expr)
            if not flat:
                raise ValueError("empty shaped symbolic expression")
            result = all([_is_zero(x, require_decision=require_decision, _active=active, _completed=completed) for x in flat])
            completed[vid] = (expr, result)
            return result
        finally:
            active.remove(vid)
    raw = _mark_singular_powers(sp.sympify(expr))
    raw = _mark_singular_powers(_finite_calculus(raw))
    if _dag_has(raw, _NONFINITE):
        raise ValueError(f"Non-finite symbolic expression: {raw}")
    raw = _collapse_dag(raw)
    if _dag_has(raw, _NONFINITE):
        raise ValueError(f"Non-finite symbolic expression: {raw}")
    if raw.is_number and not _dag_has(raw, (*_CALC_OPS, sp.Derivative)):
        re_r, im_r = raw.as_real_imag()
        s_re = _strict_sign(_normalize_real_expr(re_r), 20)
        s_im = _strict_sign(_normalize_real_expr(im_r), 20)
        if s_re in (-1, 1) or s_im in (-1, 1):
            return False
        if s_re == 0 and s_im == 0:
            return True
    val = sp.simplify(raw)
    if not isinstance(val, sp.Expr):
        raise TypeError(f"symbolic check requires scalar expression, got {type(val).__name__}")
    if _dag_has(val, _NONFINITE):
        raise ValueError(f"Non-finite symbolic expression: {val}")
    if require_decision and (
        val.is_zero is None
        or _dag_has(raw, (*_CALC_OPS, sp.Derivative))
    ):
        val = sp.simplify(_mark_singular_powers(raw.doit()))
        if not isinstance(val, sp.Expr):
            raise TypeError(f"symbolic check requires scalar expression, got {type(val).__name__}")
        if _dag_has(val, _NONFINITE):
            raise ValueError(f"Non-finite symbolic mutant: {val}")
    if val.is_number and not val.has(sp.Integral, sp.Sum, sp.Product, sp.Limit, sp.Derivative):
        if val == 0:
            return True
        re_v, im_v = val.as_real_imag()
        s_re = _strict_sign(_normalize_real_expr(re_v), 20)
        s_im = _strict_sign(_normalize_real_expr(im_v), 20)
        if s_re == 0 and s_im == 0:
            return True
        if s_re in (-1, 1) or s_im in (-1, 1):
            return False
        if require_decision:
            raise ValueError(f"Undecided symbolic mutant: {val}")
        return False
    if require_decision and val.is_zero is None:
        raise ValueError(f"Undecided symbolic mutant: {val}")
    return val.is_zero is True


def symcheck(name, expr):
    return _record(_is_zero(expr), name)


def _subs_preserving_singular(expr, at, _subs_depth=0):
    if isinstance(expr, sp.MatrixBase):
        return expr.applyfunc(lambda e: _subs_preserving_singular(e, at, _subs_depth))
    if not isinstance(expr, sp.Basic):
        return expr
    if expr in at:
        return _mark_singular_powers(sp.sympify(at[expr]), _subs_depth=_subs_depth)
    if isinstance(expr, sp.Piecewise):
        out_pairs = []
        for val, cond in expr.args:
            nc = _subs_preserving_singular(cond, at, _subs_depth=_subs_depth)
            if nc is sp.nan or (isinstance(nc, sp.Basic) and nc.has(sp.nan)):
                return sp.nan
            if isinstance(nc, sp.Basic):
                nc = nc.doit()
            if isinstance(nc, (sp.Eq, sp.Ne)):
                cdiff = _mark_singular_powers(nc.lhs - nc.rhs, _subs_depth=_subs_depth)
                if cdiff is sp.nan or (isinstance(cdiff, sp.Basic) and cdiff.has(sp.nan, sp.zoo, sp.oo, -sp.oo)):
                    return sp.nan
                cz = _is_certified_zero(cdiff)
                if cz is True:
                    nc = sp.true if isinstance(nc, sp.Eq) else sp.false
                elif cz is False:
                    nc = sp.false if isinstance(nc, sp.Eq) else sp.true
            if nc is sp.true or nc is True:
                out_pairs.append((_subs_preserving_singular(val, at, _subs_depth=_subs_depth), sp.true))
                break
            if nc is sp.false or nc is False:
                continue
            out_pairs.append((_subs_preserving_singular(val, at, _subs_depth=_subs_depth), nc))
        return sp.Piecewise(*out_pairs) if out_pairs else sp.nan
    if isinstance(expr, sp.Limit):
        var, endpoint = expr.args[1:3]
        fresh = sp.Dummy(getattr(var, "name", None), **var.assumptions0)
        scoped = {k: v for k, v in at.items() if not isinstance(k, sp.Basic) or not k.has(var)}
        scoped[var] = fresh
        body = _subs_preserving_singular(expr.args[0], scoped, _subs_depth=_subs_depth)
        point = _subs_preserving_singular(endpoint, at, _subs_depth=_subs_depth)
        if (isinstance(body, sp.Basic) and body.has(sp.nan)) or (
            isinstance(point, sp.Basic) and point.has(sp.nan)
        ):
            return sp.nan
        result = sp.Limit(body, fresh, point, *expr.args[3:])
        return result if result.free_symbols else _finite_calculus(result)
    if isinstance(expr, (sp.Integral, sp.Sum, sp.Product)):
        scoped = dict(at)
        limits = []
        for var, *bounds in reversed(expr.limits):
            fresh = sp.Dummy(getattr(var, "name", None), **var.assumptions0)
            endpoints = bounds if bounds else ([var] if isinstance(expr, sp.Integral) else [])
            sub_endpoints = tuple(_subs_preserving_singular(b, scoped, _subs_depth=_subs_depth) for b in endpoints)
            if any(isinstance(b, sp.Basic) and b.has(sp.nan) for b in sub_endpoints):
                return sp.nan
            limits.append((fresh, *sub_endpoints))
            scoped = {
                k: v for k, v in scoped.items()
                if not isinstance(k, sp.Basic) or var not in k.free_symbols
            }
            scoped[var] = fresh
        body = _subs_preserving_singular(expr.function, scoped, _subs_depth=_subs_depth)
        if isinstance(body, sp.Basic) and body.has(sp.nan):
            return sp.nan
        result = expr.func(body, *reversed(limits))
        return result if result.free_symbols else _finite_calculus(result)
    if isinstance(expr, sp.Subs):
        func_at = {k: v for k, v in at.items() if isinstance(k, sp.core.function.UndefinedFunction)}
        val_at = {k: v for k, v in at.items() if k not in func_at}
        res = expr.subs(func_at) if func_at else expr
        if not isinstance(res, sp.Subs):
            return _subs_preserving_singular(res, val_at, _subs_depth=_subs_depth)
        bound = set(res.variables)
        inner_at = {k: v for k, v in val_at.items() if not isinstance(k, sp.Basic) or not (k.free_symbols & bound)}
        captured = any(isinstance(v, sp.Basic) and (v.free_symbols & bound) for v in inner_at.values())
        if captured:
            vars_out = tuple(sp.Dummy(getattr(v, "name", None), **v.assumptions0) for v in res.variables)
            base_expr = res.expr.xreplace(dict(zip(res.variables, vars_out)))
        else:
            vars_out = res.variables
            base_expr = res.expr
        new_e = _subs_preserving_singular(base_expr, inner_at, _subs_depth=_subs_depth) if inner_at else base_expr
        new_pts = tuple(_subs_preserving_singular(p, val_at, _subs_depth=_subs_depth) for p in res.point)
        if (isinstance(new_e, sp.Basic) and new_e.has(sp.nan)) or any(
            isinstance(p, sp.Basic) and p.has(sp.nan) for p in new_pts
        ):
            return sp.nan
        return _mark_singular_powers(sp.Subs(new_e, vars_out, new_pts), _subs_depth=_subs_depth)
    if isinstance(expr, sp.Derivative):
        func_at = {k: v for k, v in at.items() if isinstance(k, sp.core.function.UndefinedFunction)}
        val_at = {k: v for k, v in at.items() if k not in func_at}
        res = expr.subs(func_at) if func_at else expr
        if not isinstance(res, sp.Derivative):
            return _subs_preserving_singular(res, val_at, _subs_depth=_subs_depth)
        bound = set(res.variables)
        inner_at = {k: v for k, v in val_at.items() if k not in bound}
        outer_at = {k: v for k, v in val_at.items() if k in bound}
        dep_at = {
            k: v for k, v in inner_at.items()
            if isinstance(k, sp.Basic) and (k.free_symbols & bound)
        }
        indep_at = {k: v for k, v in inner_at.items() if k not in dep_at}
        captured = any(
            isinstance(v, sp.Basic) and (v.free_symbols & bound)
            for v in indep_at.values()
        )
        if captured:
            uniq_vars = tuple(dict.fromkeys(res.variables))
            rename = {v: sp.Dummy(getattr(v, "name", None), **v.assumptions0) for v in uniq_vars}
            base_expr = res.expr.xreplace(rename)
            if dep_at:
                renamed_dep = {
                    k.xreplace(rename): (v.xreplace(rename) if isinstance(v, sp.Basic) else v)
                    for k, v in dep_at.items()
                }
                base_expr = _subs_preserving_singular(base_expr, renamed_dep, _subs_depth=_subs_depth)
            new_e = _subs_preserving_singular(base_expr, indep_at, _subs_depth=_subs_depth) if indep_at else base_expr
            if new_e is sp.nan or (isinstance(new_e, sp.Basic) and new_e.has(sp.nan, sp.zoo, sp.oo, -sp.oo)):
                return sp.nan
            new_vc = tuple((rename[v], c) for v, c in res.variable_count)
            rebuilt = sp.Derivative(new_e, *new_vc)
            pts = tuple(outer_at.get(v, v) for v in uniq_vars)
            return _mark_singular_powers(sp.Subs(rebuilt, tuple(rename[v] for v in uniq_vars), pts), _subs_depth=_subs_depth)
        new_e = _subs_preserving_singular(res.expr, inner_at, _subs_depth=_subs_depth) if inner_at else res.expr
        if new_e is sp.nan or (isinstance(new_e, sp.Basic) and new_e.has(sp.nan, sp.zoo, sp.oo, -sp.oo)):
            return sp.nan
        rebuilt = sp.Derivative(new_e, *res.variable_count)
        if outer_at:
            rebuilt = rebuilt.subs(outer_at, simultaneous=True)
        return _mark_singular_powers(rebuilt, _subs_depth=_subs_depth)
    if not expr.args:
        return expr
    new_args = tuple(_subs_preserving_singular(a, at, _subs_depth=_subs_depth) for a in expr.args)
    if isinstance(expr, _POLE_FUNCS):
        if _has_function_pole(expr.func, new_args):
            return sp.nan
        if isinstance(expr, sp.Pow) and any(_dag_has(a, _CALC_OPS) for a in new_args):
            return sp.Pow(*new_args, evaluate=False)
        return expr.func(*new_args)
    if not isinstance(expr, sp.Expr) and any(
        a is sp.nan or _dag_has(a, (sp.nan, sp.zoo)) for a in new_args
    ):
        return sp.nan
    if isinstance(expr, (sp.Add, sp.Mul)) and any(_dag_has(a, _CALC_OPS) for a in new_args):
        rebuilt = expr.func(*new_args, evaluate=False)
    else:
        rebuilt = expr.func(*new_args)
    if expr.func in at:
        return _mark_singular_powers(rebuilt.subs({expr.func: at[expr.func]}), _subs_depth=_subs_depth)
    return rebuilt


def _eval_mutant_expr(expr, *, at=None):
    if at is not None:
        expr = _subs_preserving_singular(_mark_singular_powers(sp.sympify(expr)), dict(at))
        expr = _finite_calculus(_mark_singular_powers(expr)).doit()
        expr = _mark_singular_powers(expr)
    return not _is_zero(expr, require_decision=True)


def mutant(name, expr, *, at=None):
    return _record(_eval_mutant_expr(expr, at=at), "mutant caught: " + name)


def boolcheck(name, cond):
    if not isinstance(cond, (bool, np.bool_)) and cond is not sp.true and cond is not sp.false:
        raise TypeError(f"boolcheck requires a boolean, got {type(cond).__name__}")
    return _record(bool(cond), name)


def _to_finite_complex(val, label, *, real_only=False):
    seen = set()
    while isinstance(val, np.ndarray) and val.ndim == 0:
        _reject_mask_or_time(val, label)
        if id(val) in seen:
            raise ValueError(f"{label} contains a cyclic scalar wrapper")
        seen.add(id(val))
        val = val.item()
    _reject_mask_or_time(val, label)
    if isinstance(val, (bool, np.bool_, str, bytes)) or val is None:
        raise ValueError(f"{label} must be a finite scalar")
    if hasattr(val, "shape") and getattr(val, "shape") != ():
        raise ValueError(f"{label} must be a finite scalar")
    if isinstance(val, (complex, np.complexfloating)):
        if real_only:
            raise ValueError(f"{label} must be real")
        return _to_finite_complex(val.real, label) + sp.I * _to_finite_complex(val.imag, label)
    if isinstance(val, (int, np.integer)):
        return sp.Integer(int(val))
    if isinstance(val, (float, np.floating)):
        if not np.isfinite(val):
            raise ValueError(f"{label} must be finite")
        return sp.Rational(*val.as_integer_ratio())
    if not isinstance(val, sp.Basic) and hasattr(val, "as_integer_ratio"):
        try:
            return sp.Rational(*val.as_integer_ratio())
        except (ValueError, OverflowError) as exc:
            raise ValueError(f"{label} must be finite") from exc
    expr = sp.sympify(val, strict=True)
    if not isinstance(expr, sp.Expr) or expr.is_number is not True or expr.is_finite is not True or expr.has(sp.AccumBounds):
        raise ValueError(f"{label} must be a finite scalar")
    return expr.xreplace({part: sp.Rational(part) for part in expr.atoms(sp.Float)})


def _eval_strict_real(expr, digits=15, maxn=60):
    if expr == 0:
        return sp.Integer(0)
    try:
        val = expr.evalf(digits, maxn=maxn, strict=True)
        return val if (isinstance(val, sp.Number) and val.is_real is True and val != 0) else None
    except sp.core.evalf.PrecisionExhausted:
        return None


def _strict_sign(expr, digits=20, maxns=(60, 250, 1000)):
    if expr == 0:
        return 0
    if isinstance(expr, sp.Rational):
        return 1 if expr > 0 else -1
    for maxn in maxns:
        val = _eval_strict_real(expr, digits, maxn)
        if val is not None and val != 0:
            return 1 if val > 0 else -1
    return None


def _normalize_real_expr(expr):
    if expr == 0:
        return sp.Integer(0)
    if isinstance(expr, sp.Number):
        return expr
    val = _eval_strict_real(expr, 15, 60)
    if val is not None and val != 0:
        return expr
    if expr.has(sp.CRootOf) and expr.has(sp.re, sp.im):
        return expr
    cand = sp.sqrtdenest(expr) if expr.has(sp.Pow) else expr
    if cand == 0:
        return sp.Integer(0)
    if cand.has(sp.log):
        cand = cand.replace(
            lambda a: (
                isinstance(a, sp.log)
                and isinstance(a.args[0], sp.Rational)
                and a.args[0] > 0
                and max(int(a.args[0].p), int(a.args[0].q)) <= 10**18
            ),
            lambda a: (
                sum(exp * sp.log(p) for p, exp in sp.factorint(int(a.args[0].p), limit=10**6).items())
                - sum(exp * sp.log(p) for p, exp in sp.factorint(int(a.args[0].q), limit=10**6).items())
            ),
        )
        cand = sp.trigsimp(sp.expand(cand))
        return sp.Integer(0) if cand == 0 else cand
    simp = sp.simplify(cand)
    return sp.Integer(0) if simp == 0 else simp


def _validate_positive_real(val, label):
    result = _to_finite_complex(val, label, real_only=True)
    re_res, im_res = result.as_real_imag()
    im_res = _normalize_real_expr(im_res)
    if im_res != 0:
        raise ValueError(f"{label} must be a finite positive real number")
    re_res = _normalize_real_expr(re_res)
    if _strict_sign(re_res, 15) != 1:
        raise ValueError(f"{label} must be a finite positive real number")
    return re_res


def _decide_lt(lhs_expr, rhs_expr):
    delta = lhs_expr - rhs_expr
    sgn = _strict_sign(delta, 20)
    if sgn is not None:
        return sgn < 0
    delta_n = _normalize_real_expr(delta)
    sgn = _strict_sign(delta_n, 20)
    if sgn is not None:
        return sgn < 0
    raise ValueError(f"undecided numerical inequality: {lhs_expr} < {rhs_expr}")


def _decide_ratio_lt(re_diff, im_diff, denom_sq, tol_sq):
    if re_diff == 0 and im_diff == 0:
        return True
    num_sq = re_diff**2 + im_diff**2
    rhs_sq = tol_sq * denom_sq
    if isinstance(num_sq, sp.Rational) and isinstance(rhs_sq, sp.Rational):
        return bool(num_sq < rhs_sq)
    bound = sp.sqrt(rhs_sq)
    if im_diff == 0 or re_diff == 0:
        d = re_diff if im_diff == 0 else im_diff
        lo_s = _strict_sign(bound + d, 20)
        hi_s = _strict_sign(bound - d, 20)
        if lo_s == 1 and hi_s == 1:
            return True
        if lo_s in (-1, 0) or hi_s in (-1, 0):
            return False
    for maxn in (60, 250, 1000):
        b_val = _eval_strict_real(bound, 20, maxn)
        if b_val is None or b_val <= 0:
            continue
        re_val = sp.Integer(0) if re_diff == 0 else _eval_strict_real(re_diff, 20, maxn)
        im_val = sp.Integer(0) if im_diff == 0 else _eval_strict_real(im_diff, 20, maxn)
        if (re_val is not None and abs(re_val) >= b_val and (
            _strict_sign(bound - re_diff, 20, (maxn,)) in (-1, 0)
            or _strict_sign(bound + re_diff, 20, (maxn,)) in (-1, 0)
        )) or (im_val is not None and abs(im_val) >= b_val and (
            _strict_sign(bound - im_diff, 20, (maxn,)) in (-1, 0)
            or _strict_sign(bound + im_diff, 20, (maxn,)) in (-1, 0)
        )):
            return False
        if re_val is not None and im_val is not None:
            delta = _eval_strict_real(num_sq - rhs_sq, 20, maxn)
            if delta is not None and delta != 0:
                return bool(delta < 0)
            r2 = re_val**2 + im_val**2
            b2 = b_val**2
            if r2 < b2 * sp.Rational(10**12 - 1, 10**12):
                return True
            if r2 > b2 * sp.Rational(10**12 + 1, 10**12):
                return False
        elif re_val is None and im_val is not None and abs(im_val) < b_val:
            rem_sq = _eval_strict_real(rhs_sq - im_diff**2, 15, maxn)
            if rem_sq is not None and rem_sq > 0:
                margin = sp.sqrt(rhs_sq - im_diff**2) / 2
                lo_ok = _eval_strict_real(margin + re_diff, 15, maxn)
                hi_ok = _eval_strict_real(margin - re_diff, 15, maxn)
                if lo_ok is not None and hi_ok is not None and lo_ok > 0 and hi_ok > 0:
                    return True
        elif im_val is None and re_val is not None and abs(re_val) < b_val:
            rem_sq = _eval_strict_real(rhs_sq - re_diff**2, 15, maxn)
            if rem_sq is not None and rem_sq > 0:
                margin = sp.sqrt(rhs_sq - re_diff**2) / 2
                lo_ok = _eval_strict_real(margin + im_diff, 15, maxn)
                hi_ok = _eval_strict_real(margin - im_diff, 15, maxn)
                if lo_ok is not None and hi_ok is not None and lo_ok > 0 and hi_ok > 0:
                    return True
        elif re_val is None and im_val is None:
            half_b = bound / 2
            vals = (
                _eval_strict_real(half_b + re_diff, 15, maxn),
                _eval_strict_real(half_b - re_diff, 15, maxn),
                _eval_strict_real(half_b + im_diff, 15, maxn),
                _eval_strict_real(half_b - im_diff, 15, maxn),
            )
            if all(v is not None and v > 0 for v in vals):
                return True
    return _decide_lt(num_sq, rhs_sq)


def _compare_scalars(lhs, rhs, tol, scale):
    tol = _validate_positive_real(tol, "tolerance")
    lhs = _to_finite_complex(lhs, "lhs")
    rhs = _to_finite_complex(rhs, "rhs")
    re_rhs, im_rhs = rhs.as_real_imag()
    re_rhs = _normalize_real_expr(re_rhs)
    im_rhs = _normalize_real_expr(im_rhs)
    if re_rhs == 0 and im_rhs == 0:
        if scale is None:
            raise ValueError("zero target requires finite positive scale")
        denom_sq = _validate_positive_real(scale, "scale")**2
        rhs_norm = sp.Integer(0)
    elif _strict_sign(re_rhs, 15) in (-1, 1) or _strict_sign(im_rhs, 15) in (-1, 1):
        if scale is not None:
            raise ValueError("scale only applies to a zero target")
        denom_sq = re_rhs**2 + im_rhs**2
        rhs_norm = re_rhs + sp.I * im_rhs
    else:
        raise ValueError("undecided zero target in comparison")
    re_diff, im_diff = (lhs - rhs_norm).as_real_imag()
    re_diff = _normalize_real_expr(re_diff)
    im_diff = _normalize_real_expr(im_diff)
    ratio_sq = (re_diff**2 + im_diff**2) / denom_sq
    return re_diff, im_diff, denom_sq, ratio_sq, tol**2


def validate_comparison(lhs, rhs, tol, scale):
    _, _, _, ratio_sq, tol_sq = _compare_scalars(lhs, rhs, tol, scale)
    return ratio_sq, tol_sq


def check(name, lhs, rhs, tol=1e-9, scale=None):
    re_diff, im_diff, denom_sq, ratio_sq, tol_sq = _compare_scalars(lhs, rhs, tol, scale)
    ok = _decide_ratio_lt(re_diff, im_diff, denom_sq, tol_sq)
    err_disp = sp.Integer(0) if (re_diff == 0 and im_diff == 0) else sp.sqrt(ratio_sq).evalf(4, maxn=400)
    return _record(ok, name, f"relative error: {err_disp}")


def numutant(name, lhs, rhs, tol=1e-9, scale=None):
    re_diff, im_diff, denom_sq, ratio_sq, tol_sq = _compare_scalars(lhs, rhs, tol, scale)
    ok = not _decide_ratio_lt(re_diff, im_diff, denom_sq, tol_sq)
    err_disp = sp.Integer(0) if (re_diff == 0 and im_diff == 0) else sp.sqrt(ratio_sq).evalf(4, maxn=400)
    return _record(ok, "mutant caught: " + name, f"relative difference: {err_disp}")


def summary():
    if not results:
        raise ValueError("no checks recorded")
    n, k = len(results), sum(results)
    print()
    print("=" * 78)
    print(f"SUMMARY: {k}/{n} checks passed.")
    for f in _failures:
        print("  FAILED: " + f)
    print("=" * 78)
    sys.exit(0 if k == n else 1)


def _harness_selftest():
    """Uncounted startup probes exercising R14/R15/R16 singularity, capture, calculus, and DAG guards."""
    xh, yh, zh = sp.symbols("x_h y_h z_h")
    xrh = sp.Symbol("xr_h", real=True)
    fh = sp.Function("f_h")
    uh = sp.sin(1)**2 + sp.cos(1)**2 - 1
    div_i = sp.Integral(1 / xrh, (xrh, 0, 1))

    def refuses(fn):
        try:
            fn()
            return False
        except ValueError:
            return True

    probes = [
        ("Piecewise undecided default", lambda: refuses(lambda: _eval_mutant_expr(sp.Piecewise((0, xrh > 0), (1, True)), at={yh: 1}))),
        ("Piecewise Eq singular cond", lambda: refuses(lambda: _eval_mutant_expr(sp.Piecewise((0, sp.Eq(1 / xh, 0)), (1, True)), at={xh: uh}))),
        ("Piecewise Gt singular cond", lambda: refuses(lambda: _eval_mutant_expr(sp.Piecewise((0, sp.Gt(1 / xh, 0)), (1, True)), at={xh: uh}))),
        ("nested Integral exact zero", lambda: _eval_mutant_expr(sp.Integral(1, (xh, 0, yh), (yh, 0, 2)) - 2, at={yh: 3}) is False),
        ("Limit capture", lambda: _eval_mutant_expr(sp.Limit(yh - xh, xh, 0) - xh, at={yh: xh}) is False),
        ("Derivative AppliedUndef capture", lambda: _eval_mutant_expr(sp.Derivative(fh(xh, yh), xh) - xh, at={fh(xh, yh): xh * yh, yh: xh}) is False),
        ("canceling Derivative at pole", lambda: refuses(lambda: _eval_mutant_expr(sp.Add(1, sp.Derivative(1 / xh, xh), -sp.Derivative(1 / xh, xh), evaluate=False), at={xh: uh}))),
        ("nested Subs pole", lambda: refuses(lambda: _is_zero(sp.Add(sp.Subs(sp.Subs(1 / xh, xh, yh), yh, uh), -sp.Subs(sp.Subs(1 / xh, xh, yh), yh, uh), evaluate=False)))),
        ("coth/gamma/atanh poles", lambda: all(refuses(lambda e=e: _is_zero(sp.Add(e, -e, evaluate=False))) for e in (sp.coth(uh), sp.gamma(-2 + uh), sp.atanh(1 + uh)))),
        ("indefinite Integral cancel pole", lambda: refuses(lambda: _eval_mutant_expr(sp.Add(sp.Integral(1 / xh, xh), -sp.Integral(1 / xh, xh), evaluate=False), at={xh: uh}))),
        ("mutant inv/zero-mul/pow0 divergent Integral", lambda: refuses(lambda: _eval_mutant_expr(1 + sp.Pow(div_i, -1, evaluate=False), at={})) and refuses(lambda: _eval_mutant_expr(1 + sp.Mul(0, div_i, evaluate=False), at={})) and refuses(lambda: _eval_mutant_expr(sp.Pow(div_i, 0, evaluate=False), at={}))),
        ("canceling Derivative of divergent Integral", lambda: refuses(lambda: _eval_mutant_expr(sp.Add(1, sp.Derivative(div_i * xh, xh), -sp.Derivative(div_i * xh, xh), evaluate=False), at={})) and refuses(lambda: _eval_mutant_expr(sp.Derivative(sp.Integral(1 / yh, (yh, 0, xh)), xh), at={xh: 1}))),
        ("concrete MatrixExpr valid & singular twins", lambda: _is_zero(sp.MatPow(sp.ImmutableMatrix([[0]]), 2, evaluate=False)) is True and _is_zero(sp.HadamardPower(sp.ImmutableMatrix([[0]]), 2)) is True and _is_zero(sp.MatPow(sp.ImmutableMatrix([[1, 0], [0, 1]]), 2, evaluate=False)) is False and refuses(lambda: _is_zero(sp.MatPow(sp.ImmutableMatrix([[0]]), -1, evaluate=False))) and refuses(lambda: _is_zero(sp.MatPow(sp.ImmutableMatrix([[uh]]), -1, evaluate=False))) and refuses(lambda: _is_zero(sp.HadamardPower(sp.ImmutableMatrix([[0]]), -1))) and refuses(lambda: _is_zero(sp.HadamardPower(sp.ImmutableMatrix([[uh]]), -1))) and refuses(lambda: _is_zero(sp.MatMul(sp.Integer(0), sp.MatPow(sp.ImmutableMatrix([[0]]), -1, evaluate=False), evaluate=False))) and refuses(lambda: _is_zero(sp.MatPow(sp.MatrixSymbol("A_h", sp.Symbol("n_h", integer=True, positive=True), sp.Symbol("n_h", integer=True, positive=True)), 2)))),
        ("oscillatory AccumBounds vs convergent Limit", lambda: refuses(lambda: _is_zero(sp.Mul(0, sp.Limit(sp.sin(1 / xrh), xrh, 0), evaluate=False))) and _is_zero(sp.Mul(0, sp.Limit(sp.sin(xrh) / xrh, xrh, 0), evaluate=False)) is True),
        ("extra special-function & large-gamma poles", lambda: all(refuses(lambda e=e: _is_zero(sp.Add(e, -e, evaluate=False))) for e in (sp.sech(sp.I * sp.pi / 2 + uh), sp.acoth(1 + uh), sp.acsch(uh), sp.asech(uh), sp.digamma(uh), sp.zeta(1 + uh), sp.loggamma(-2 + uh), sp.gamma(-10**40 + uh)))),
        ("convergent improper calculus positive", lambda: _is_zero(sp.Integral(sp.exp(-xh), (xh, 0, sp.oo)) - 1) is True and _is_zero(sp.Sum(sp.Rational(1, 2)**xh, (xh, 1, sp.oo)) - 1) is True and _is_zero(sp.Limit(1 / xh, xh, sp.oo)) is True),
        ("convergent Integral reciprocal positive", lambda: _is_zero(1 / sp.Integral(xh, (xh, 0, 1)) - 2) is True and _eval_mutant_expr(1 / sp.Integral(xh, (xh, 0, 1)) - 3) is True),
    ]
    bad = []
    for pname, fn in probes:
        try:
            ok = fn()
        except Exception as exc:
            ok = False
            pname += f" ({type(exc).__name__}: {exc})"
        if ok is not True:
            bad.append(pname)
    if bad:
        raise AssertionError("harness self-test failed: " + "; ".join(bad))
    dag_add = xh
    dag_mul = 1 / uh
    for _ in range(60):
        dag_add = sp.Add(dag_add, dag_add, evaluate=False)
        dag_mul = sp.Mul(dag_mul, dag_mul, evaluate=False)
    if not (_is_zero(sp.Add(dag_add, -(2**60) * xh, evaluate=False)) is True and refuses(lambda: _is_zero(sp.Add(dag_mul, -dag_mul, evaluate=False)))):
        raise AssertionError("harness self-test failed: shared DAG 60-deep Add & Mul pole")


_harness_selftest()


# ----------------------------------------------------------------------------
# Shared SI dimension vectors over (kg, m, s, A, K) and CODATA 2022 constants
# ----------------------------------------------------------------------------
def dim(kg=0, m=0, s=0, A=0, K=0):
    return sp.Matrix([kg, m, s, A, K])


D_ZERO = dim()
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
D_W = dim(kg=1, m=2, s=-3)

# CODATA 2022 values
C_SI = 299_792_458.0
H_SI = 6.626_070_15e-34
HBAR_SI = H_SI / (2.0 * math.pi)
KB_SI = 1.380_649e-23
E_CHG = 1.602_176_634e-19
G_SI = 6.674_30e-11
DG_REL = 1.5e-15 / G_SI
ALPHA_FS = 7.297_352_5643e-3
DALPHA_REL = 1.1e-12 / ALPHA_FS
M_E = 9.109_383_7139e-31
DME_REL = 2.8e-40 / M_E
M_P = 1.672_621_925_95e-27
M_SUN = 1.98847e30
MPC_M = 3.085_677_581_491_3673e22

LP_SI = math.sqrt(HBAR_SI * G_SI / C_SI**3)
TP_SI = LP_SI / C_SI
MP_SI = math.sqrt(HBAR_SI * C_SI / G_SI)
EP_SI = MP_SI * C_SI**2
TP_K = EP_SI / KB_SI
LP_W = C_SI**5 / G_SI
UP_SI = EP_SI / LP_SI**3
PHIVAC_SI = LP_SI**2 * C_SI
ETA_SI = 1.0 / (4.0 * LP_SI**2)

# Common positive symbols
hbar, c, G, kB, M, m, r, R, H = sp.symbols("hbar c G kB M m r R H", positive=True)
lP = sp.sqrt(hbar * G / c**3)
tP = lP / c
mP = sp.sqrt(hbar * c / G)
Rs = 2 * G * M / c**2
rg = G * M / c**2
Phi_vac = lP**2 * c
eta = 1 / (4 * lP**2)


# ============================================================================
part("SECTION 2: HOLOGRAPHIC GAUSS'S LAW, SCOPE BOUNDARIES & CELL-RELAY UNIQUENESS")
# ============================================================================

# eq:planck_scales_recap (sgm_horizons.tex L102)
# States: Fundamental Planck scales, vacuum bandwidth Phi_vac, and capacity eta in SI units.
# Derived from: CODATA2022Constants, HutchisonFields2026
# Test: Symbolic identities, SI dimensions, and CODATA 2022 numerical values.
# Mutant: Corrupt factor 4 -> 2 in eta = c/(4 Phi_vac).
eq("eq:planck_scales_recap", 102, "Planck scales, Phi_vac = l_P^2 c, eta = 1/(4 l_P^2)")
symcheck("Phi_vac = hbar*G/c^2", Phi_vac - hbar * G / c**2)
symcheck("eta = c/(4*Phi_vac) = c^3/(4*hbar*G)", eta - c / (4 * Phi_vac))
symcheck("eta = c^3/(4*hbar*G)", eta - c**3 / (4 * hbar * G))
symcheck("dim(l_P) = m", sp.Rational(1, 2) * (D_HBAR + D_G - 3 * D_C) - D_M)
symcheck("dim(Phi_vac) = m^3/s", 2 * D_M + D_C - (3 * D_M - D_S))
symcheck("dim(L_P) = W", 5 * D_C - D_G - D_W)
check("l_P numerical", LP_SI, 1.616255e-35, tol=1e-5)
check("t_P numerical", TP_SI, 5.391246e-44, tol=1e-5)
check("m_P numerical", MP_SI, 2.176434e-8, tol=1e-5)
check("T_P numerical", TP_K, 1.416784e32, tol=1e-5)
check("L_P numerical", LP_W, 3.628255e52, tol=1e-5)
check("eta numerical", ETA_SI, 9.5702e68, tol=1e-4)
mutant("wrong factor 2 in eta", eta - c / (2 * Phi_vac))

# eq:kugelblitz_recap (sgm_horizons.tex L113)
# States: Minimal kugelblitz horizon floor M_min, R_{s,min}, A_min, C_{holo,min}, S_min.
# Derived from: eq:planck_scales_recap, HutchisonFields2026
# Test: Verify Compton self-saturation u_self(M_min) = 1 and C_holo = 2 pi nats.
# Mutant: Drop sqrt(2) from M_min -> m_P.
eq("eq:kugelblitz_recap", 113, "Minimal kugelblitz horizon floor (2 pi nats)")
M_min = mP / sp.sqrt(2)
Rs_min = 2 * G * M_min / c**2
A_min = 4 * sp.pi * Rs_min**2
C_min = eta * A_min
symcheck("R_{s,min} = sqrt(2)*l_P", Rs_min - sp.sqrt(2) * lP)
symcheck("R_{s,min} = lambda_C(M_min)", Rs_min - hbar / (M_min * c))
symcheck("A_min = 8*pi*l_P^2", A_min - 8 * sp.pi * lP**2)
symcheck("C_{holo,min} = 2*pi", C_min - 2 * sp.pi)
check("M_min numerical", MP_SI / math.sqrt(2), 1.53897e-8, tol=1e-4)
check("R_{s,min} numerical", math.sqrt(2) * LP_SI, 2.28573e-35, tol=1e-4)
mutant("M_min = m_P breaks C_min = 2*pi", eta * 4 * sp.pi * (2 * G * mP / c**2)**2 - 2 * sp.pi)

# eq:four_way_gauss (sgm_horizons.tex L136)
# States: Four-way holographic Gauss-Komar boundary-flux identity.
# Derived from: eq:planck_scales_recap, Bekenstein1981Universal, Jackson1999Classical
# Test: Verify l_P^2/lambda_C = r_g, Komar flux = 4 pi r_g, D = d alpha / dr_prop, u = R_s/r = 1 - alpha^2.
# Mutant: Replace proper gradient alpha*d alpha/dr by coordinate d alpha/dr.
eq("eq:four_way_gauss", 136, "Four-way holographic Gauss-Komar identity")
lC_M = hbar / (M * c)
alpha_schw = sp.sqrt(1 - Rs / r)
d_alpha_dr_prop = sp.simplify(alpha_schw * sp.diff(alpha_schw, r))
Phi_grav = sp.simplify(4 * sp.pi * r**2 * d_alpha_dr_prop)
I_Bek = 2 * sp.pi * r * (M * c**2) / (hbar * c)
C_holo = eta * 4 * sp.pi * r**2
symcheck("l_P^2 / lC(M) = r_g", lP**2 / lC_M - rg)
symcheck("d alpha / dr_prop = GM/(c^2 r^2)", d_alpha_dr_prop - rg / r**2)
symcheck("Phi_grav = 4*pi*r_g (r-independent)", Phi_grav - 4 * sp.pi * rg)
symcheck("u(r) = I_Bek/C_holo = R_s/r", I_Bek / C_holo - Rs / r)
symcheck("u(r) = 1 - alpha^2", I_Bek / C_holo - (1 - alpha_schw**2))
symcheck("dim(Phi_grav) = m", D_G + D_KG - 2 * D_C - D_M)
# Theorem 1(ii) transient causal throughput: i_max = eta/t_P = c/(4 l_P^3), C_dot_max = pi c r^2 / l_P^3
i_max_sym = eta / tP
C_dot_max_sym = i_max_sym * 4 * sp.pi * r**2
symcheck("i_max = eta/t_P = c/(4 l_P^3)", i_max_sym - c / (4 * lP**3))
symcheck("i_max = c^2/(4 Phi_vac l_P)", i_max_sym - c**2 / (4 * Phi_vac * lP))
symcheck("C_dot_max = pi c r^2 / l_P^3", C_dot_max_sym - sp.pi * c * r**2 / lP**3)
unit_m, unit_s, unit_kg = sp.symbols("unit_m unit_s unit_kg", positive=True)
si_units = {
    hbar: unit_kg * unit_m**2 / unit_s,
    G: unit_m**3 / (unit_kg * unit_s**2),
    c: unit_m / unit_s,
}
symcheck("dim(i_max) = m^-2 s^-1", 4 * i_max_sym.subs(si_units) * unit_m**2 * unit_s - 1)
symcheck("dim(c/(4 l_P^3)) = m^-2 s^-1", 4 * (c / (4 * lP**3)).subs(si_units) * unit_m**2 * unit_s - 1)
symcheck("dim(C_dot_max) = s^-1", C_dot_max_sym.subs({**si_units, r: unit_m}) * unit_s - sp.pi)
mutant("wrong i_max = eta*c has dimension m^-1 s^-1 != m^-2 s^-1", 4 * (eta * c).subs(si_units) * unit_m**2 * unit_s - 1, at={unit_m: 2})
mutant("coordinate d alpha/dr fails r-independence", sp.simplify(4 * sp.pi * r**2 * sp.diff(alpha_schw, r)) - 4 * sp.pi * rg, at={G: 1, M: 1, c: 1, r: 4})

# eq:bek_to_bh_sat (sgm_horizons.tex L146)
# States: Exact Bekenstein-to-BH saturation S_Bek/k_B = (A/(4 l_P^2))(1 - alpha^2) -> A/(4 l_P^2).
# Derived from: eq:four_way_gauss, Bekenstein1981Universal, Casini2008Relative
# Test: Symbolic equality for arbitrary r > R_s and limit as r -> R_s^+.
# Mutant: Drop factor 1/4 from A/(4 l_P^2).
eq("eq:bek_to_bh_sat", 146, "Bekenstein-to-BH saturation without quantized gravitons")
rhs_bek = (4 * sp.pi * r**2 / (4 * lP**2)) * (1 - alpha_schw**2)
symcheck("I_Bek = (A/(4 l_P^2))(1 - alpha^2)", I_Bek - rhs_bek)
symcheck("limit r -> R_s gives A(R_s)/(4 l_P^2)", sp.limit(rhs_bek, r, Rs) - 4 * sp.pi * Rs**2 / (4 * lP**2))
mutant("missing 1/4 breaks saturation", I_Bek - (4 * sp.pi * r**2 / lP**2) * (1 - alpha_schw**2))

# eq:wgc_accessibility (sgm_horizons.tex L156)
# States: Holographic weak-gravity accessibility bounds alpha_int >= alpha_G (extremal) and alpha_int >= 2 alpha_G (Schwarzschild).
# Derived from: eq:four_way_gauss, ArkaniHamed2007String
# Test: Exact ratio identities and numerical electron ratio alpha_fs/alpha_G.
# Mutant: Confuse extremal RN factor 1 with Schwarzschild factor 2.
eq("eq:wgc_accessibility", 156, "Weak-gravity accessibility bounds (1x extremal vs 2x Schwarzschild)")
ap = sp.Symbol("alpha_int_srime", positive=True)
r_int = ap * hbar / (m * c)
alpha_G_sym = G * m**2 / (hbar * c)
symcheck("r_int / r_g(m) = alpha' / alpha_G", r_int / (G * m / c**2) - ap / alpha_G_sym)
symcheck("r_int / R_s(m) = alpha' / (2 alpha_G)", r_int / (2 * G * m / c**2) - ap / (2 * alpha_G_sym))
symcheck("alpha_G = (m/m_P)^2", alpha_G_sym - (m / mP)**2)
ratio_e = ALPHA_FS / (M_E / MP_SI)**2
check("electron alpha_fs / alpha_G", ratio_e, 4.166e42, tol=1e-3)
check("electron q/(m sqrt(4 pi eps0 G))", math.sqrt(ratio_e), 2.041e21, tol=1e-3)
mutant("confuse R_s with r_g", r_int / (2 * G * m / c**2) - ap / alpha_G_sym)

# eq:relay_utilization (sgm_horizons.tex L196)
# States: Discrete cell-relay per-cell utilization U = D A_cell / (r^2 alpha) with explicit 1/Delta_tau rate-denominator cancellation.
# Derived from: def:cell_relay
# Test: Verify explicit 1/Delta_tau rate denominators cancel and U is dimensionless from operand SI units.
# Mutant: Drop 1/alpha factor from proper-time clock supply.
eq("eq:relay_utilization", 196, "Cell-relay utilization U = D A_cell / (r^2 alpha)")
D_dem, A_cell, dtau, alp, l_c, s_share, kappa_c = sp.symbols(
    "D A_cell dtau alp l_c s kappa_c", positive=True
)
U_raw = (D_dem / dtau) / ((r**2 / A_cell) * (alp / dtau))
symcheck("explicit 1/Delta_tau denominators cancel in U", U_raw - D_dem * A_cell / (r**2 * alp))
U_with_demand = U_raw.subs(D_dem, s_share * M * c**2 * dtau / hbar)
relay_units = {**si_units, M: unit_kg, dtau: unit_s, r: unit_m, A_cell: unit_m**2}
symcheck("dim(U) = 1 from operand SI units", U_with_demand.subs(relay_units) - s_share / alp)
mutant("dropping alpha changes U", U_raw - D_dem * A_cell / r**2, at={alp: sp.Rational(1, 2)})

# eq:relay_profile (sgm_horizons.tex L210)
# States: Exact integrated cell-relay profile alpha^2 = 1 - r_star/r.
# Derived from: eq:relay_utilization
# Test: Verify alpha*d(alpha)/dr = D A_cell / (l_c r^2) and alpha(infty) = 1.
# Mutant: Drop factor 2 in r_star = 2 D A_cell / l_c.
eq("eq:relay_profile", 210, "Integrated relay profile alpha^2 = 1 - r_star/r")
D_mass = s_share * (M * c**2 / hbar) * dtau
r_star = 2 * D_mass * A_cell / l_c
alpha_rel = sp.sqrt(1 - r_star / r)
symcheck("ODE alpha*alpha' = D A_cell/(l_c r^2)", sp.simplify(alpha_rel * sp.diff(alpha_rel, r) - D_mass * A_cell / (l_c * r**2)))
symcheck("asymptotic alpha(infty) = 1", sp.limit(alpha_rel, r, sp.oo) - 1)
mutant("missing factor 2 fails ODE", sp.simplify(sp.sqrt(1 - (r_star / 2) / r) * sp.diff(sp.sqrt(1 - (r_star / 2) / r), r) - D_mass * A_cell / (l_c * r**2)))

# eq:relay_G_cell (sgm_horizons.tex L216)
# States: Bekenstein saturation r_star = r_B fixes Delta_tau = l_c/(4 s c) and A_cell = 4 l_P^2.
# Derived from: eq:relay_profile, eq:four_way_gauss
# Test: Solve r_star = r_B for dtau and r_B = 2 G M / c^2 for A_cell, verifying s and kappa_c cancel.
# Mutant: Wrong factor 2 instead of 4 in Delta_tau.
eq("eq:relay_G_cell", 216, "Bekenstein saturation fixes Delta_tau and A_cell = 4 l_P^2")
r_B = M * c * A_cell / (2 * hbar)
dtau_sol = sp.solve(sp.Eq(r_star, r_B), dtau)[0]
symcheck("Delta_tau = l_c/(4 s c)", dtau_sol - l_c / (4 * s_share * c))
A_cell_sol = sp.solve(sp.Eq(r_B, 2 * G * M / c**2), A_cell)[0]
symcheck("A_cell = 4 l_P^2", A_cell_sol - 4 * lP**2)
symcheck("G = c^3 A_cell / (4 hbar)", sp.solve(sp.Eq(A_cell, 4 * hbar * G / c**3), G)[0] - c**3 * A_cell / (4 * hbar))
# Verify U(r) = R_s l_P / (r^2 alpha) at kappa_c = 1, l_c = 2 l_P, A_cell = 4 l_P^2
U_square = sp.simplify((D_mass * A_cell / (r**2 * alp)).subs({dtau: dtau_sol, A_cell: 4 * lP**2, l_c: 2 * lP}))
symcheck("U_square = R_s l_P / (r^2 alpha)", U_square - Rs * lP / (r**2 * alp))
mutant("wrong factor 2 in Delta_tau", dtau_sol - l_c / (2 * s_share * c))

# eq:ppn_beta_b2 (sgm_horizons.tex L223)
# States: PPN beta_PPN = b_2 + 3/2 and Mercury perihelion ratio (5 - 2 b_2)/6 across four relay rules.
# Derived from: eq:relay_profile, Will2014Confrontation
# Test: Expand alpha^2(U) with u = U - U^2 and check all four ODE solutions + Komar-Gauss flux.
# Mutant: Neglect areal-to-isotropic shift u -> U - U^2 (would give beta_PPN = b_2 + 1/2).
eq("eq:ppn_beta_b2", 223, "PPN beta_PPN = b_2 + 3/2 and four-rule Komar-Gauss uniqueness")
u_s, U_s, b2 = sp.symbols("u_s U_s b2", real=True)
alpha_sq_iso = sp.series((1 - (U_s - U_s**2) + b2 * (U_s - U_s**2)**2)**2, U_s, 0, 3).removeO()
beta_expr = sp.Rational(1, 2) * sp.expand(alpha_sq_iso).coeff(U_s, 2)
symcheck("beta_PPN = b_2 + 3/2", beta_expr - (b2 + sp.Rational(3, 2)))
symcheck("perihelion ratio = (5 - 2 b_2)/6", (2 + 2 - beta_expr) / 3 - (5 - 2 * b2) / 6)
four_rules = [
    ("Schwarzschild", sp.sqrt(1 - 2 * u_s), -sp.Rational(1, 2), sp.Integer(1), sp.Integer(1), sp.Integer(1)),
    ("Proper-dist", (1 - 3 * u_s)**sp.Rational(1, 3), sp.Integer(-1), sp.Rational(1, 2), sp.Rational(7, 6), (1 - 3 * u_s)**(-sp.Rational(1, 3))),
    ("Proper-time", 1 - u_s, sp.Integer(0), sp.Rational(3, 2), sp.Rational(5, 6), 1 - u_s),
    ("Areal-exp", sp.exp(-u_s), sp.Rational(1, 2), sp.Integer(2), sp.Rational(2, 3), sp.exp(-2 * u_s)),
]
for rname, expr, b2_exp, beta_exp, peri_exp, flux_exp in four_rules:
    c2 = sp.series(expr, u_s, 0, 3).removeO().coeff(u_s, 2)
    symcheck(f"{rname} b2", c2 - b2_exp)
    symcheck(f"{rname} beta_PPN", (c2 + sp.Rational(3, 2)) - beta_exp)
    symcheck(f"{rname} perihelion", (5 - 2 * c2) / 6 - peri_exp)
    symcheck(f"{rname} Komar-Gauss flux/r_g", -expr * sp.diff(expr, u_s) - flux_exp)
# Exhaustive 2^3 = 8 binary relay classification: k = 1_prop_step + 1_coord_time - 1_mult
k_counts = {}
for prop_step in (0, 1):
    for coord_time in (0, 1):
        for mult_update in (0, 1):
            k_val = prop_step + coord_time - mult_update
            k_counts[k_val] = k_counts.get(k_val, 0) + 1
boolcheck("2^3 = 8 binary relay rules partition into k in {2:1, 1:3, 0:3, -1:1}", k_counts == {2: 1, 1: 3, 0: 3, -1: 1})
mutant("neglecting u = U - U^2 shifts beta by -1", beta_expr - (b2 + sp.Rational(1, 2)))

# eq:stretched_quartic (sgm_horizons.tex L229)
# States: Exact stretched-horizon quartic equation r_bar^3 (r_bar - 1) = lP_bar^2.
# Derived from: eq:relay_utilization, eq:relay_G_cell
# Test: Verify U(r) = 1 <-> r_bar^3 (r_bar - 1) = lP_bar^2 and f'(r_bar) >= 1 on [1, infty).
# Mutant: Wrong exponent r_bar^2 (r_bar - 1) = lP_bar^2.
eq("eq:stretched_quartic", 229, "Stretched-horizon quartic r_bar^3 (r_bar - 1) = lP_bar^2")
rbar, lpbar = sp.symbols("rbar lpbar", positive=True)
U_rbar = lpbar / (rbar**2 * sp.sqrt(1 - 1 / rbar))
symcheck("U^2 = 1 <-> rbar^3*(rbar - 1) = lpbar^2", sp.simplify(rbar**3 * (rbar - 1) * (1 / U_rbar**2) - (rbar**3 * (rbar - 1))**2 / lpbar**2))
# Cleaner direct equivalence: (rbar^2 sqrt(1 - 1/rbar))^2 - rbar^3 (rbar - 1) = 0
symcheck("(rbar^2 sqrt(1 - 1/rbar))^2 = rbar^3*(rbar - 1)", sp.simplify(rbar**4 * (1 - 1 / rbar) - rbar**3 * (rbar - 1)))
f_quart = rbar**3 * (rbar - 1)
symcheck("f'(rbar) = rbar^2*(4*rbar - 3)", sp.diff(f_quart, rbar) - rbar**2 * (4 * rbar - 3))
mutant("cubic instead of quartic", sp.simplify(rbar**4 * (1 - 1 / rbar) - rbar**2 * (rbar - 1)), at={rbar: 2})

# eq:stretched_enclosure (sgm_horizons.tex L235)
# States: Exact two-sided root enclosure 1 + lpbar^2/(1+lpbar^2)^3 < r_sat < 1 + lpbar^2.
# Derived from: eq:stretched_quartic
# Test: Numerically solve across M_min, m_P, M_sun and verify strict enclosure.
# Mutant: Reverse upper bound r_sat > 1 + lpbar^2 fails.
eq("eq:stretched_enclosure", 235, "Strict two-sided enclosure of stretched-horizon root r_sat")
import mpmath as mp
mp.mp.dps = 220
for lbl, M_val in [("M_min", MP_SI / math.sqrt(2)), ("m_P", MP_SI), ("M_sun", M_SUN)]:
    Rs_val = 2 * G_SI * M_val / C_SI**2
    lpb = LP_SI / Rs_val
    lpb2_mp = mp.mpf(lpb) ** 2
    y_mp = mp.mpf(1) - 3 * lpb2_mp if lpb2_mp < mp.mpf("0.1") else mp.mpf("0.5")
    for _ in range(12):
        f_val = (1 + y_mp * lpb2_mp) ** 3 * y_mp - 1
        df_val = (1 + y_mp * lpb2_mp) ** 2 * (1 + 4 * y_mp * lpb2_mp)
        y_mp = y_mp - f_val / df_val
    delta_mp = y_mp * lpb2_mp
    lo_mp = lpb2_mp / (1 + lpb2_mp) ** 3
    hi_mp = lpb2_mp
    boolcheck(f"{lbl}: lo < delta < hi (220-digit mpmath)", bool(lo_mp < delta_mp < hi_mp))
    if lbl == "M_min":
        check("M_min r_sat/Rs", float(1 + delta_mp), 1.2537249582, tol=1e-7)
        lpb2_mmin = float(lpb2_mp)
        r_hi_mmin = 1.0 + lpb2_mmin
    if lbl == "M_sun":
        check("M_sun delta/lpb^2", float(y_mp), 1.0, tol=1e-12)
        check("M_sun lpb^2", lpb**2, 2.994974e-77, tol=1e-4)
numutant("upper endpoint 1 + lpbar^2 strictly overshoots quartic RHS at M_min",
         r_hi_mmin**3 * (r_hi_mmin - 1.0), lpb2_mmin, tol=1e-1)

# eq:stretched_clearance_tolman (sgm_horizons.tex L241)
# States: Stretched-horizon proper clearance l_prop -> 2 l_P and Tolman temperature T_Tol = (T_P/(4 pi)) r_bar^2.
# Derived from: eq:stretched_enclosure, SusskindThorlaciusUglum1993
# Test: Exact algebraic identity for T_Tol(r_sat) and numerical checks for M_sun and M_min.
# Mutant: Drop factor r_bar^2 from exact T_Tol at M_min.
eq("eq:stretched_clearance_tolman", 241, "Stretched-horizon clearance 2 l_P and Tolman (T_P/(4 pi)) r_bar^2")
T_Haw_sym = hbar * c / (4 * sp.pi * kB * Rs)
T_P_sym = mP * c**2 / kB
alpha_sat_sym = (lP / Rs) / rbar**2
symcheck("T_Haw/alpha_sat = (T_P/(4 pi)) r_bar^2", sp.simplify(T_Haw_sym / alpha_sat_sym - (T_P_sym / (4 * sp.pi)) * rbar**2))
# Numerical check at M_sun and M_min
for lbl, M_val, exp_lp, exp_T in [
    ("M_sun", M_SUN, 2.0, 1.0),
    ("M_min", MP_SI / math.sqrt(2), 1.48285023, 1.57182627),
]:
    Rs_val = 2 * G_SI * M_val / C_SI**2
    lpb = LP_SI / Rs_val
    y_sol = optimize.brentq(lambda y: (1 + y * lpb**2)**3 * y - 1.0, 0.0, 1.0, xtol=1e-15, rtol=1e-14)
    delta_val = y_sol * lpb**2
    alpha_s = math.sqrt(delta_val / (1.0 + delta_val))
    l_prop_val = Rs_val * (alpha_s * (1.0 + delta_val) + math.atanh(alpha_s))
    T_tol_val = (HBAR_SI * C_SI / (4 * math.pi * KB_SI * Rs_val)) / alpha_s
    check(f"{lbl} l_prop / l_P", l_prop_val / LP_SI, exp_lp, tol=1e-6)
    check(f"{lbl} T_Tol / (T_P/(4 pi))", T_tol_val / (TP_K / (4 * math.pi)), exp_T, tol=1e-6)
    if lbl == "M_min":
        T_tol_mmin_ratio = T_tol_val / (TP_K / (4 * math.pi))
numutant("dropping rbar^2 fails at M_min", 1.0, T_tol_mmin_ratio, tol=1e-3)

# eq:canonical_uncertainty_invariance (sgm_horizons.tex L286)
# States: Same-chart canonical uncertainty invariance Delta r * Delta p_r = Delta x_loc * Delta p_loc >= hbar/2 and Delta t * Delta E_inf = Delta tau * Delta E_loc >= hbar/2.
# Derived from: Robertson1929Uncertainty, Sakurai2020Modern
# Test: Symbolic lapse cancellation for Dr = alpha Dx, Dp_r = Dp/alpha, Dt = Dtau/alpha, DE_inf = alpha DE.
# Mutant: Wrong scaling Dp_r = alpha Dp introduces alpha^2 instead of cancelling.
eq("eq:canonical_uncertainty_invariance", 286, "Same-chart canonical uncertainty invariance under static lapse")
dx_loc, dp_loc, dtau_u, dE_loc = sp.symbols("dx_loc dp_loc dtau_u dE_loc", positive=True)
dr_u = alp * dx_loc
dpr_u = dp_loc / alp
dt_u = dtau_u / alp
dEinf_u = alp * dE_loc
symcheck("Delta r * Delta p_r = Delta x_loc * Delta p_loc", dr_u * dpr_u - dx_loc * dp_loc)
symcheck("Delta t * Delta E_inf = Delta tau * Delta E_loc", dt_u * dEinf_u - dtau_u * dE_loc)
mutant("wrong scaling p_r = alpha p_loc breaks invariance", dr_u * (alp * dp_loc) - dx_loc * dp_loc, at={alp: sp.Rational(1, 2)})

# eq:mixed_frame_uncertainty (sgm_horizons.tex L293)
# States: Mixed-frame gravitational uncertainty bounds Delta r * Delta p_loc >= (hbar/2) alpha, Delta tau * Delta E_inf >= (hbar/2) alpha, Delta x_loc * Delta p_inf >= (hbar/2) alpha.
# Derived from: eq:canonical_uncertainty_invariance, Robertson1929Uncertainty, Sakurai2020Modern
# Test: Exact factor of alpha, null escaping momentum p_inf = alpha p_loc, and weak-field linearization overshoot (1% at GM/(c^2 r) = 0.12, spurious hbar/4 at horizon).
# Mutant: Linearization 1 - GM/(c^2 r) strictly exceeds sqrt(1 - 2GM/(c^2 r)) for all GM/(c^2 r) > 0.
eq("eq:mixed_frame_uncertainty", 293, "Mixed-frame gravitational uncertainty redshift bound")
dpinf_u = alp * dp_loc
symcheck("Delta r * Delta p_loc / (Delta x_loc * Delta p_loc) = alpha", (dr_u * dp_loc) / (dx_loc * dp_loc) - alp)
symcheck("Delta tau * Delta E_inf / (Delta tau * Delta E_loc) = alpha", (dtau_u * dEinf_u) / (dtau_u * dE_loc) - alp)
symcheck("Delta x_loc * Delta p_inf / (Delta x_loc * Delta p_loc) = alpha", (dx_loc * dpinf_u) / (dx_loc * dp_loc) - alp)
w_lin = 0.12
exact_alp_012 = math.sqrt(1.0 - 2.0 * w_lin)
lin_alp_012 = 1.0 - w_lin
boolcheck("linearization within 1% at GM/(c^2 r) = 0.12", abs(lin_alp_012 - exact_alp_012) / exact_alp_012 < 0.01)
w_hor = 0.5
boolcheck("linearization strictly exceeds exact at horizon (spurious 1/2 -> hbar/4)",
          (1.0 - w_hor) > math.sqrt(1.0 - 2.0 * w_hor) and abs((1.0 - w_hor) - 0.5) < 1e-15)
mutant("linearized 1 - w != sqrt(1 - 2 w) at w = 0.5", (1 - sp.Rational(1, 2)) - sp.sqrt(1 - 2 * sp.Rational(1, 2)))


# ============================================================================
part("SECTION 3: FINITE-PATCH RAYCHAUDHURI CONTROL & FIXED-VOLUME MVEH")
# ============================================================================

# eq:fubini_area_change (sgm_horizons.tex L330)
# States: Future-horizon Fubini area-change expansion delta A = int_P dA int_0^lam0 lam R_kk dlam + O(lam0^4 L^-4 A_P).
# Derived from: eq:sachs_system, Jacobson1995Thermodynamics
# Test: Verify exact Fubini weight for linear profile R_kk(s) = c0 + c1*s and check SI units.
# Mutant: Wrong weight (lam0 - s) instead of s fails for non-constant c1 != 0.
eq("eq:fubini_area_change", 330, "Future-horizon Fubini area-change expansion")
lam, s_var, lam0, c0, c1, b_ric = sp.symbols("lam s_var lam0 c0 c1 b_ric", positive=True)
Rkk_lin = c0 + c1 * s_var
lhs_fub = sp.integrate(sp.integrate(Rkk_lin, (s_var, lam, lam0)), (lam, 0, lam0))
rhs_fub = sp.integrate(s_var * Rkk_lin, (s_var, 0, lam0))
symcheck("Fubini equality on linear R_kk(s)", lhs_fub - rhs_fub)
A_P_sym = sp.Symbol("A_P_sym", positive=True)
fubini_units = {A_P_sym: unit_m**2, lam0: unit_m, c0: unit_m**(-2), c1: unit_m**(-3)}
symcheck("dim(int dA int lam R_kk dlam) = m^2 from operand SI units",
         (A_P_sym * rhs_fub).subs(fubini_units) / unit_m**2 - sp.Rational(5, 6))
mutant("wrong weight (lam0 - s)", lhs_fub - sp.integrate((lam0 - s_var) * Rkk_lin, (s_var, 0, lam0)))

# eq:raychaudhuri_exact_benchmark (sgm_horizons.tex L341)
# States: Exact constant-Ricci Raychaudhuri solution theta = 2 b tan(b(lam0-lam)), Delta A/A(lam0) = sin^2(b lam0).
# Derived from: eq:fubini_area_change
# Test: Direct ODE differentiation + area ODE + Taylor expansion matching b^2 lam0^2 and quartic terms.
# Mutant: Wrong sign in -1/2 theta^2 -> +1/2 theta^2 breaks ODE.
eq("eq:raychaudhuri_exact_benchmark", 341, "Exact constant-Ricci Raychaudhuri benchmark")
theta_ex = 2 * b_ric * sp.tan(b_ric * (lam0 - lam))
A_ex = sp.cos(b_ric * (lam0 - lam))**2
ode_res = sp.simplify(sp.diff(theta_ex, lam) + sp.Rational(1, 2) * theta_ex**2 + 2 * b_ric**2)
symcheck("theta' = -(1/2) theta^2 - 2 b^2", ode_res)
symcheck("theta(lam0) = 0", theta_ex.subs(lam, lam0))
symcheck("A'/A = theta", sp.simplify(sp.diff(A_ex, lam) / A_ex - theta_ex))
symcheck("(A(lam0)-A(0))/A(lam0) = sin^2(b lam0)", sp.simplify(1 - A_ex.subs(lam, 0) - sp.sin(b_ric * lam0)**2))
sin2_ser = sp.series(sp.sin(b_ric * lam0)**2, lam0, 0, 6).removeO()
tan2_ser = sp.series(sp.tan(b_ric * lam0)**2, lam0, 0, 6).removeO()
symcheck("sin^2 series = b^2 lam0^2 - (1/3) b^4 lam0^4", sin2_ser - (b_ric**2 * lam0**2 - sp.Rational(1, 3) * b_ric**4 * lam0**4))
symcheck("tan^2 series = b^2 lam0^2 + (2/3) b^4 lam0^4", tan2_ser - (b_ric**2 * lam0**2 + sp.Rational(2, 3) * b_ric**4 * lam0**4))
mutant("wrong sign +1/2 theta^2 fails ODE", sp.simplify(sp.diff(theta_ex, lam) - sp.Rational(1, 2) * theta_ex**2 + 2 * b_ric**2), at={b_ric: 1, lam0: 1, lam: sp.Rational(1, 2)})

# eq:finite_patch_mismatch (sgm_horizons.tex L350)
# States: Normalized finite-patch Clausius mismatch identity S_kk_bar = M(lam0, P) + O(lam0^2 |Rm|^2).
# Derived from: eq:fubini_area_change, eq:planck_scales_recap
# Test: Verify exact triple cancellation in T_U * delta S = (a c^2/(8 pi G)) delta A and unit average weight.
# Mutant: Wrong normalization factor 1/8 instead of 1/16 breaks weight normalization.
eq("eq:finite_patch_mismatch", 350, "Normalized finite-patch Clausius mismatch identity")
a_acc, dA_sym = sp.symbols("a_acc dA_sym", positive=True)
T_U_sym = hbar * a_acc / (2 * sp.pi * kB * c)
dS_sym = kB * eta * dA_sym
symcheck("T_U * dS = (a c^2 / (8 pi G)) dA", T_U_sym * dS_sym - a_acc * c**2 / (8 * sp.pi * G) * dA_sym)
norm_wt = (2 / lam0**2) * sp.integrate(lam, (lam, 0, lam0))
symcheck("affine weight integrates to 1", norm_wt - 1)
symcheck("ratio (a c^2/(8 pi G)) / (a/c^2) = c^4/(8 pi G)", (a_acc * c**2 / (8 * sp.pi * G)) / (a_acc / c**2) - c**4 / (8 * sp.pi * G))
mutant("wrong normalization 1/lam0^2 instead of 2/lam0^2", (1 / lam0**2) * sp.integrate(lam, (lam, 0, lam0)) - 1)

# eq:fubini_interchange (sgm_horizons.tex L362)
# States: Exact triangle Fubini interchange int_0^lam0 (int_lam^lam0 f(s) ds) dlam = int_0^lam0 s f(s) ds.
# Derived from: eq:fubini_area_change
# Test: Check on arbitrary polynomial f(s) = c0 + c1*s + c2*s^2.
# Mutant: Swapping upper/lower inner limits negates integral.
eq("eq:fubini_interchange", 362, "Exact triangle Fubini interchange")
c2_p = sp.Symbol("c2_p", real=True)
f_poly = c0 + c1 * s_var + c2_p * s_var**2
symcheck("Fubini interchange on quadratic polynomial",
         sp.integrate(sp.integrate(f_poly, (s_var, lam, lam0)), (lam, 0, lam0)) - sp.integrate(s_var * f_poly, (s_var, 0, lam0)))
mutant("reversed inner limits negate integral",
       sp.integrate(sp.integrate(f_poly, (s_var, lam0, lam)), (lam, 0, lam0)) - sp.integrate(s_var * f_poly, (s_var, 0, lam0)), at={c2_p: 1})

# eq:geodesic_ball_AV (sgm_horizons.tex L386)
# States: Geodesic 3-ball area A(ell) = 4 pi ell^2 (1 - R3 ell^2/18) and volume V(ell) = (4 pi/3) ell^3 (1 - R3 ell^2/30).
# Derived from: Jacobson2016Entanglement
# Test: Exact expansion on S^3(a0) where R3 = 6/a0^2.
# Mutant: Wrong denominator 1/12 in A(ell).
eq("eq:geodesic_ball_AV", 386, "Geodesic 3-ball A(ell) and V(ell) expansions on S^3")
ell, a0_curv, R3_sym = sp.symbols("ell a0_curv R3_sym", positive=True)
A_s3 = 4 * sp.pi * a0_curv**2 * sp.sin(ell / a0_curv)**2
V_s3 = sp.integrate(A_s3, (ell, 0, ell))
A_s3_ser = sp.series(A_s3, ell, 0, 5).removeO().subs(a0_curv**(-2), R3_sym / 6)
V_s3_ser = sp.series(V_s3, ell, 0, 6).removeO().subs(a0_curv**(-2), R3_sym / 6)
symcheck("A(ell) expansion", A_s3_ser - 4 * sp.pi * ell**2 * (1 - R3_sym * ell**2 / 18))
symcheck("V(ell) expansion", V_s3_ser - sp.Rational(4, 3) * sp.pi * ell**3 * (1 - R3_sym * ell**2 / 30))
mutant("wrong coeff -1/12 in A(ell)", A_s3_ser - 4 * sp.pi * ell**2 * (1 - R3_sym * ell**2 / 12))

# eq:mveh_area_deficit (sgm_horizons.tex L392)
# States: Fixed-volume area deficit delta A|_V = -(2 pi/15) ell^4 delta R3 = -(4 pi/15) ell^4 (G_uu - lam_MS).
# Derived from: eq:geodesic_ball_AV, Jacobson2016Entanglement
# Test: Solve delta V = 0 for delta ell, substitute into delta A, and insert Gauss-Codazzi R3 = 2 G_uu.
# Mutant: Forget radius shift delta ell (gives -2 pi/9 instead of -2 pi/15).
eq("eq:mveh_area_deficit", 392, "Fixed-volume S^3 area deficit -(2 pi/15) ell^4 delta R3")
dR3, dell, Guu, lamMS = sp.symbols("dR3 dell Guu lamMS", real=True)
dV_eq = 4 * sp.pi * ell**2 * dell - sp.Rational(4, 3) * sp.pi * ell**5 * dR3 / 30
dell_sol = sp.solve(dV_eq, dell)[0]
symcheck("delta ell = ell^3 dR3 / 90", dell_sol - ell**3 * dR3 / 90)
dA_V = sp.simplify((8 * sp.pi * ell * dell - 4 * sp.pi * ell**4 * dR3 / 18).subs(dell, dell_sol))
symcheck("delta A|_V = -(2 pi/15) ell^4 dR3", dA_V + sp.Rational(2, 15) * sp.pi * ell**4 * dR3)
symcheck("Gauss-Codazzi -(4 pi/15) ell^4 (G_uu - lam_MS)",
         dA_V.subs(dR3, 2 * (Guu - lamMS)) + sp.Rational(4, 15) * sp.pi * ell**4 * (Guu - lamMS))
mutant("forgetting delta ell gives wrong coeff", -4 * sp.pi * ell**4 * dR3 / 18 + sp.Rational(2, 15) * sp.pi * ell**4 * dR3, at={dR3: 1})

# eq:cft_modular_ball (sgm_horizons.tex L399)
# States: Leading smooth central-density term in the small-ball CFT modular variation: delta S_IR ~ (2 pi k_B/(hbar c)) (4 pi/15) ell^4 delta T_uu.
# Derived from: CasiniHuertaMyers2011, Jacobson2016Entanglement
# Test: Direct integration of leading constant-density weight (4 pi/15) ell^4 and nonzero (x^1)^2 gradient moment (4 pi/105) ell^6, plus SI units [J/K].
# Mutant: Wrong weight (ell - r) instead of (ell^2 - r^2)/(2 ell).
eq("eq:cft_modular_ball", 399, "Leading small-ball CFT modular-Hamiltonian entropy variation")
I_mod = sp.integrate((ell**2 - r**2) / (2 * ell) * 4 * sp.pi * r**2, (r, 0, ell))
th_mod = sp.Symbol("th_mod", real=True)
I_quad = sp.integrate((ell**2 - r**2) / (2 * ell) * (r * sp.cos(th_mod))**2 * 2 * sp.pi * r**2 * sp.sin(th_mod), (th_mod, 0, sp.pi), (r, 0, ell))
symcheck("modular integral = (4 pi/15) ell^4 & (x^1)^2 gradient = (4 pi/105) ell^6", [I_mod - sp.Rational(4, 15) * sp.pi * ell**4, I_quad - sp.Rational(4, 105) * sp.pi * ell**6])
symcheck("dim(delta S_IR) = J/K", D_KB - (D_HBAR + D_C) + 4 * D_M + (D_J - 3 * D_M) - (D_J - D_K))
mutant("wrong linear weight (ell - r)", sp.integrate((ell - r) * 4 * sp.pi * r**2, (r, 0, ell)) - sp.Rational(4, 15) * sp.pi * ell**4)

# eq:mveh_timelike_einstein (sgm_horizons.tex L405)
# States: MVEH equilibrium yields (G_uu + lam_MS g_uu - (8 pi G/c^4) T_uu) u^u u^v = 0 for all timelike u.
# Derived from: eq:mveh_area_deficit, eq:cft_modular_ball, eq:planck_scales_recap
# Test: Verify exact cancellation of k_B, hbar, ell^4, 4 pi/15 AND verify 10 unit timelike probes force M_{mu nu} = 0.
# Mutant: Wrong sign in delta S_UV + delta S_IR flips sign of G.
eq("eq:mveh_timelike_einstein", 405, "MVEH quadruple cancellation and timelike tensor uniqueness")
Tuu = sp.Symbol("Tuu", real=True)
dS_UV = (kB / (4 * lP**2)) * (-sp.Rational(4, 15) * sp.pi * ell**4 * (Guu - lamMS))
dS_IR = (2 * sp.pi * kB / (hbar * c)) * (sp.Rational(4, 15) * sp.pi * ell**4) * Tuu
mveh_eq = sp.simplify((dS_UV + dS_IR) / (kB * sp.Rational(4, 15) * sp.pi * ell**4) * (-4 * lP**2))
symcheck("quadruple cancellation -> G_uu - lam_MS - (8 pi G/c^4) T_uu", mveh_eq - (Guu - lamMS - 8 * sp.pi * G / c**4 * Tuu))
# Verify 10 symmetric 4x4 entries forced to 0 by M_{mu nu} u^mu u^nu = 0 on unit timelike vectors
M_entries = sp.symbols("m00 m01 m02 m03 m11 m12 m13 m22 m23 m33")
M_mat = sp.Matrix([
    [M_entries[0], M_entries[1], M_entries[2], M_entries[3]],
    [M_entries[1], M_entries[4], M_entries[5], M_entries[6]],
    [M_entries[2], M_entries[5], M_entries[7], M_entries[8]],
    [M_entries[3], M_entries[6], M_entries[8], M_entries[9]],
])
s2, s3 = sp.sqrt(2), sp.sqrt(3)
u_vecs = [
    sp.Matrix([1, 0, 0, 0]),
    sp.Matrix([s2, 1, 0, 0]), sp.Matrix([s2, -1, 0, 0]),
    sp.Matrix([s2, 0, 1, 0]), sp.Matrix([s2, 0, -1, 0]),
    sp.Matrix([s2, 0, 0, 1]), sp.Matrix([s2, 0, 0, -1]),
    sp.Matrix([s3, 1, 1, 0]), sp.Matrix([s3, 1, 0, 1]), sp.Matrix([s3, 0, 1, 1]),
]
eqs_M = [sp.expand((v.T * M_mat * v)[0]) for v in u_vecs]
sol_M = sp.solve(eqs_M, M_entries)
symcheck("10 unit timelike vectors force M_{mu nu} = 0", [sol_M[e] for e in M_entries])
mutant("wrong sign flips G", sp.simplify((dS_UV - dS_IR) / (kB * sp.Rational(4, 15) * sp.pi * ell**4) * (-4 * lP**2)) - (Guu - lamMS - 8 * sp.pi * G / c**4 * Tuu), at={Tuu: 1})

# eq:mveh_deficit_algebra (sgm_horizons.tex L418)
# States: Explicit fraction reduction 8 pi/90 - 4 pi/18 = 4 pi/45 - 10 pi/45 = -2 pi/15.
# Derived from: eq:geodesic_ball_AV
# Test: Exact rational arithmetic check.
# Mutant: Sign error 4/45 + 10/45.
eq("eq:mveh_deficit_algebra", 418, "Exact rational reduction 8 pi/90 - 4 pi/18 = -2 pi/15")
symcheck("8/90 - 4/18 = -2/15", sp.Rational(8, 90) - sp.Rational(4, 18) + sp.Rational(2, 15))
mutant("sign error 4/45 + 10/45", sp.Rational(4, 45) + sp.Rational(10, 45) + sp.Rational(2, 15))

# eq:modular_integral_eval (sgm_horizons.tex L428)
# States: Explicit antiderivative evaluation (2 pi/ell)(ell^5/3 - ell^5/5) = (4 pi/15) ell^4.
# Derived from: eq:cft_modular_ball
# Test: Verify primitive derivative matches integrand and evaluates to (4 pi/15) ell^4.
# Mutant: Wrong antiderivative power r^4/4 instead of r^5/5.
eq("eq:modular_integral_eval", 428, "Explicit modular-weight primitive evaluation")
F_prim = (2 * sp.pi / ell) * (ell**2 * r**3 / 3 - r**5 / 5)
symcheck("dF/dr = (ell^2 - r^2)/(2 ell) * 4 pi r^2", sp.diff(F_prim, r) - (ell**2 - r**2) / (2 * ell) * 4 * sp.pi * r**2)
symcheck("F(ell) - F(0) = (4 pi/15) ell^4", F_prim.subs(r, ell) - F_prim.subs(r, 0) - sp.Rational(4, 15) * sp.pi * ell**4)
mutant("wrong primitive r^4/4", (2 * sp.pi / ell) * (ell**5 / 3 - ell**5 / 4) - sp.Rational(4, 15) * sp.pi * ell**4)

# eq:mveh_cancel_display (sgm_horizons.tex L434)
# States: Explicit side-by-side cancellation display of delta S_UV + delta S_IR = 0.
# Derived from: eq:mveh_deficit_algebra, eq:modular_integral_eval
# Test: Confirm exact algebraic identity with eq:mveh_timelike_einstein.
# Mutant: Omit factor 4 in 4 l_P^2.
eq("eq:mveh_cancel_display", 434, "Side-by-side cancellation display in MVEH balance")
symcheck("dS_UV + dS_IR matches eq:mveh_timelike_einstein",
         dS_UV + dS_IR + (kB * sp.Rational(4, 15) * sp.pi * ell**4 / (4 * lP**2)) * (Guu - lamMS - 8 * sp.pi * G / c**4 * Tuu))
mutant("dropping factor 4 in 4 l_P^2",
       (kB / lP**2) * (-sp.Rational(4, 15) * sp.pi * ell**4 * (Guu - lamMS)) + dS_IR
       + (kB * sp.Rational(4, 15) * sp.pi * ell**4 / (4 * lP**2)) * (Guu - lamMS - 8 * sp.pi * G / c**4 * Tuu), at={Guu: 1, lamMS: 0})


# ============================================================================
part("SECTION 4: HUBBLE-SPHERE THERMODYNAMICS, KUGELBLITZ BRIDGE & CONDITIONAL H1")
# ============================================================================

RH = c / H
VH = sp.Rational(4, 3) * sp.pi * RH**3
AH = 4 * sp.pi * RH**2
rho_c = 3 * H**2 / (8 * sp.pi * G)
MH = sp.simplify(rho_c * VH)
SBH_H = kB * eta * AH
TGH = hbar * H / (2 * sp.pi * kB)
S_min_sym = 2 * sp.pi * kB

# eq:hubble_dual_sat (sgm_horizons.tex L462)
# States: M_H = c^3/(2 G H), R_s(M_H) = R_H, u(R_H) = 1.
# Derived from: eq:four_way_gauss, EastherLowe1999
# Test: Symbolic identities and SI dimensions.
# Mutant: Factor 4 instead of 2 in M_H.
eq("eq:hubble_dual_sat", 462, "Hubble sphere exact Schwarzschild and Bekenstein saturation")
symcheck("M_H = c^3/(2 G H)", MH - c**3 / (2 * G * H))
symcheck("2 G M_H / c^2 = R_H", 2 * G * MH / c**2 - RH)
symcheck("u(R_H) = I_Bek(R_H)/C_holo(R_H) = 1", (2 * sp.pi * RH * MH * c / hbar) / (eta * AH) - 1)
symcheck("dim(M_H) = kg", 3 * D_C - D_G - (-D_S) - D_KG)
mutant("wrong factor 4 in M_H", 2 * G * (c**3 / (4 * G * H)) / c**2 - RH)

# eq:kugelblitz_hubble_bridge (sgm_horizons.tex L471)
# States: T_GH S_min = hbar H, P_{min,cell} = hbar H^2, N_cells = A_H/A_min = S_BH/S_min = (1/2)(R_H/l_P)^2 = M_H c^2/(hbar H).
# Derived from: eq:kugelblitz_recap, eq:hubble_dual_sat, Gibbons1977Cosmological
# Test: Exact cancellation of 2 pi k_B and four-way equality for N_cells.
# Mutant: Replace S_min = 2 pi k_B by pi k_B.
eq("eq:kugelblitz_hubble_bridge", 471, "Minimal-kugelblitz-to-Hubble Landauer and cell-count identities")
symcheck("T_GH * S_min = hbar H", TGH * S_min_sym - hbar * H)
symcheck("T_GH * S_min * H = hbar H^2", TGH * S_min_sym * H - hbar * H**2)
symcheck("A_H / A_min = (1/2)(R_H/l_P)^2", AH / A_min - sp.Rational(1, 2) * (RH / lP)**2)
symcheck("S_BH / S_min = (1/2)(R_H/l_P)^2", SBH_H / S_min_sym - sp.Rational(1, 2) * (RH / lP)**2)
symcheck("M_H c^2 / (hbar H) = (1/2)(R_H/l_P)^2", MH * c**2 / (hbar * H) - sp.Rational(1, 2) * (RH / lP)**2)
mutant("wrong S_min = pi k_B breaks T_GH S_min = hbar H", TGH * (sp.pi * kB) - hbar * H)

# eq:hubble_planck_power (sgm_horizons.tex L476)
# States: P_H = M_H c^2 H = N_cells (hbar H^2) = S_BH T_GH H = c^5/(2 G) = L_P/2.
# Derived from: eq:kugelblitz_hubble_bridge, eq:planck_scales_recap, Gibbons2002Maximum
# Test: Exact H, hbar, k_B, pi cancellation and numerical value 1.8141e52 W.
# Mutant: Missing factor 1/2 gives L_P instead of L_P/2.
eq("eq:hubble_planck_power", 476, "Exact Dyson-Gibbons Planck-luminosity cosmic horizon power")
symcheck("M_H c^2 H = c^5/(2 G)", MH * c**2 * H - c**5 / (2 * G))
symcheck("S_BH T_GH H = c^5/(2 G)", SBH_H * TGH * H - c**5 / (2 * G))
symcheck("N_cells * hbar H^2 = c^5/(2 G)", (AH / A_min) * hbar * H**2 - c**5 / (2 * G))
check("L_P/2 numerical", LP_W / 2.0, 1.814127e52, tol=1e-5)
mutant("missing 1/2 gives L_P", MH * c**2 * H - c**5 / G)

# eq:cosmic_potential_census (sgm_horizons.tex L482)
# States: Interior cosmic potential census chi_cosmo = 2 pi G rho_c R_H^2 / c^2 = 3/4 identically (G_dot = 0).
# Derived from: eq:hubble_dual_sat, Sciama1953Origin
# Test: Direct radial integral 0..R_H cancels G and H identically.
# Mutant: Integrate up to R_H/2 gives 3/16 != 3/4.
eq("eq:cosmic_potential_census", 482, "Epoch-independent cosmic potential census = 3/4")
chi_int = (G / c**2) * sp.integrate(4 * sp.pi * rho_c * r, (r, 0, RH))
symcheck("chi_cosmo = 3/4", chi_int - sp.Rational(3, 4))
symcheck("c^2 R_H / (2 M_H) = G", c**2 * RH / (2 * MH) - G)
mutant("upper limit R_H/2 fails 3/4", (G / c**2) * sp.integrate(4 * sp.pi * rho_c * r, (r, 0, RH / 2)) - sp.Rational(3, 4))

# eq:ng_ml_horizon_refresh (sgm_horizons.tex L490)
# States: Scale-invariant Ng-Margolus-Levitin refresh laws: nu_max^2/N_BH = (ln 2/pi^3) t_P^-2, (S_BH/k_B)/N_ops = pi^2.
# Derived from: eq:planck_scales_recap, Margolus1998Maximum, Lloyd2000Ultimate, Ng2001
# Test: Verify exact R cancellation and numerical constant 0.022355.
# Mutant: Drop factor 2 in Margolus-Levitin rate 2 E / (pi hbar).
eq("eq:ng_ml_horizon_refresh", 490, "Scale-invariant Ng-Margolus-Levitin horizon refresh laws")
E_BH_R = R * c**4 / (2 * G)
nu_max_R = 2 * E_BH_R / (sp.pi * hbar)
N_BH_R = sp.pi * R**2 / (lP**2 * sp.log(2))
N_ops_R = nu_max_R * (R / c)
symcheck("nu_max^2 / N_BH = (ln 2 / pi^3) t_P^-2", nu_max_R**2 / N_BH_R - sp.log(2) / (sp.pi**3 * tP**2))
symcheck("(S_BH/k_B) / N_ops(R, R/c) = pi^2", (sp.pi * R**2 / lP**2) / N_ops_R - sp.pi**2)
symcheck("k_B T_GH / hbar = H/(2 pi)", kB * TGH / hbar - H / (2 * sp.pi))
check("ln(2)/pi^3 numerical", math.log(2) / math.pi**3, 0.022355, tol=1e-5)
mutant("drop factor 2 in nu_max", (E_BH_R / (sp.pi * hbar))**2 / N_BH_R - sp.log(2) / (sp.pi**3 * tP**2))

# eq:per_nat_great_circle (sgm_horizons.tex L500)
# States: Per-nat mass m_nat = hbar/(2 pi R_H c), lambda_C(m_nat) = 2 pi R_H, (S_BH/k_B) m_nat = M_H.
# Derived from: eq:hubble_dual_sat, Gibbons1977Cosmological
# Test: Exact symbolic identities and SI dimensions.
# Mutant: Drop 2 pi in great circle.
eq("eq:per_nat_great_circle", 500, "Per-nat horizon mass and great-circle thermal wavelength")
m_nat = kB * TGH / c**2
symcheck("m_nat = hbar/(2 pi R_H c)", m_nat - hbar / (2 * sp.pi * RH * c))
symcheck("lambda_C(m_nat) = 2 pi R_H", hbar / (m_nat * c) - 2 * sp.pi * RH)
symcheck("(S_BH/k_B) m_nat = M_H", (SBH_H / kB) * m_nat - MH)
symcheck("dim(m_nat) = kg", D_HBAR - D_M - D_C - D_KG)
mutant("drop 2 pi gives R_H instead of 2 pi R_H", hbar / (m_nat * c) - RH)

# eq:uP_rho_c_cells (sgm_horizons.tex L506)
# States: u_P / (rho_c c^2) = (8 pi/3)(R_H/l_P)^2 = (8/3)(S_BH/k_B) = (16 pi/3) N_cells(R_H).
# Derived from: eq:kugelblitz_hubble_bridge, eq:hubble_dual_sat
# Test: Exact three-way equality.
# Mutant: Wrong factor 8 pi/3 instead of 16 pi/3 on N_cells.
eq("eq:uP_rho_c_cells", 506, "Planck-to-critical energy density ratio via kugelblitz cells")
uP_sym = mP * c**2 / lP**3
N_cells_sym = AH / A_min
symcheck("u_P/(rho_c c^2) = (8 pi/3)(R_H/l_P)^2", uP_sym / (rho_c * c**2) - sp.Rational(8, 3) * sp.pi * (RH / lP)**2)
symcheck("u_P/(rho_c c^2) = (8/3)(S_BH/k_B)", uP_sym / (rho_c * c**2) - sp.Rational(8, 3) * (SBH_H / kB))
symcheck("u_P/(rho_c c^2) = (16 pi/3) N_cells", uP_sym / (rho_c * c**2) - sp.Rational(16, 3) * sp.pi * N_cells_sym)
mutant("wrong factor 8 pi/3 on N_cells", uP_sym / (rho_c * c**2) - sp.Rational(8, 3) * sp.pi * N_cells_sym)

# eq:horizon_avg_marginal_tperp (sgm_horizons.tex L529)
# States: Average E_H/N_BH = k_B T_GH ln 2 vs marginal dE_H/dN_BH = (1/2) k_B T_GH ln 2, equipartition E_eq = 2 E_H, and 1-bit ML bound t_ML = (pi^2 / ln 2) H^-1.
# Derived from: eq:hubble_dual_sat, eq:kugelblitz_hubble_bridge, Trivedi2024Landauer, Padmanabhan2010Thermodynamics, Verlinde2011Origin
# Test: Differentiate E_H(H) and N_BH(H) with respect to H, verify exact factor 1/2 and equipartition factor 2, plus numerical t_ML = 206.7 Gyr at Planck 2018 H_0 = 67.36.
# Mutant: Confusing marginal derivative with average misses factor of 2.
eq("eq:horizon_avg_marginal_tperp", 529, "Average vs marginal horizon energy/bit, equipartition 2 E_H, and 1-bit ML bound")
EH_sym = MH * c**2
NBH_H_sym = SBH_H / (kB * sp.log(2))
dEH_dNBH = sp.simplify(sp.diff(EH_sym, H) / sp.diff(NBH_H_sym, H))
E_eq_sym = sp.Rational(1, 2) * (AH / lP**2) * kB * TGH
t_perp_sym = sp.pi * hbar / (2 * kB * TGH * sp.log(2))
symcheck("average E_H/N_BH = k_B T_GH ln 2", EH_sym / NBH_H_sym - kB * TGH * sp.log(2))
symcheck("marginal dE_H/dN_BH = (1/2) k_B T_GH ln 2", dEH_dNBH - sp.Rational(1, 2) * kB * TGH * sp.log(2))
symcheck("d ln E_H / d ln S_BH = 1/2", sp.simplify((sp.diff(EH_sym, H) / EH_sym) / (sp.diff(SBH_H, H) / SBH_H)) - sp.Rational(1, 2))
symcheck("equipartition E_eq = 2 S_BH T_GH = 2 E_H", E_eq_sym - 2 * EH_sym)
symcheck("1-bit ML bound t_ML = (pi^2 / ln 2) H^-1", t_perp_sym - sp.pi**2 / (sp.log(2) * H))
symcheck("1-kugelblitz-quantum ML bound = (pi / 2) H^-1", sp.pi * hbar / (2 * hbar * H) - sp.pi / (2 * H))
check("pi^2 / ln 2 numerical", math.pi**2 / math.log(2), 14.238829, tol=1e-5)
YR_S_TMP = 365.25 * 86400.0
H0_p18_sec41 = 67.36 * 1000.0 / MPC_M
check("one-bit ML bound at Planck18 [Gyr]", (math.pi**2 / math.log(2)) / H0_p18_sec41 / (1e9 * YR_S_TMP), 206.690, tol=1e-4)
check("kugelblitz quantum ML bound at Planck18 [Gyr]", (math.pi / 2.0) / H0_p18_sec41 / (1e9 * YR_S_TMP), 22.801, tol=1e-4)
mutant("confusing marginal with average misses factor of 2", dEH_dNBH - kB * TGH * sp.log(2))

# eq:holo_bridge_cube_root (sgm_horizons.tex L549)
# States: Entropy-saturation cube-root voxel cutoff a_S and bare bridge l_br = (l_P^2 R)^(1/3).
# Derived from: eq:planck_scales_recap, SaleckerWigner1958, NgVanDam2005
# Test: Exact pi cancellation, 2D=1D ratio l_br^2/l_P^2 = R/l_br, and Wigner-Salecker mass cancellation.
# Mutant: Wrong exponent (l_P R^2)^(1/3) breaks 2D=1D equality.
eq("eq:holo_bridge_cube_root", 549, "Entropy-saturation cube-root bridge l_br = (l_P^2 R)^(1/3)")
s0 = sp.Symbol("s0", positive=True)
a_S = (sp.Rational(4, 3) * s0 * sp.log(2) * lP**2 * R)**sp.Rational(1, 3)
symcheck("s0 * V(R) / a_S^3 = N_BH(R)", s0 * (sp.Rational(4, 3) * sp.pi * R**3) / a_S**3 - N_BH_R)
l_br = (lP**2 * R)**sp.Rational(1, 3)
symcheck("l_br^2 / l_P^2 = R / l_br", l_br**2 / lP**2 - R / l_br)
# Wigner-Salecker + Schwarzschild mass cancellation
symcheck("(2 hbar R / (m c)) * (2 G m / c^2) = 4 l_P^2 R", (2 * hbar * R / (m * c)) * (2 * G * m / c**2) - 4 * lP**2 * R)
mutant("wrong exponent (l_P R^2)^(1/3)", ((lP * R**2)**sp.Rational(1, 3))**2 / lP**2 - R / ((lP * R**2)**sp.Rational(1, 3)), at={G: 1, hbar: 1, c: 1, R: 8})

# eq:bridge_freq_mass_cubic (sgm_horizons.tex L555)
# States: Exact cubic frequency/mass bridge omega_S^3 = omega_P^2 H_R, m_S^3 = hbar^2 H_R / (G c).
# Derived from: eq:holo_bridge_cube_root
# Test: Symbolic verification and Weinberg Hubble-scale evaluation (~59.8-61.5 MeV).
# Mutant: Wrong exponent omega_P H_R^2.
eq("eq:bridge_freq_mass_cubic", 555, "Exact cubic bridge frequency and mass relations")
omega_S = c / l_br
m_S = hbar / (c * l_br)
omega_P = c / lP
H_R = c / R
symcheck("omega_S^3 = omega_P^2 H_R", omega_S**3 - omega_P**2 * H_R)
symcheck("m_S^3 = hbar^2 H_R / (G c)", m_S**3 - hbar**2 * H_R / (G * c))
H0_p18 = 67.36 * 1000.0 / MPC_M
mS_p18_MeV = (HBAR_SI**2 * H0_p18 / (G_SI * C_SI))**(1.0 / 3.0) * C_SI**2 / (E_CHG * 1e6)
check("m_S(Planck18) in MeV", mS_p18_MeV, 59.83, tol=1e-3)
mutant("wrong exponent omega_P H_R^2", omega_S**3 - omega_P * H_R**2, at={G: 1, hbar: 1, c: 1, R: 8})

# eq:ckn_pi_free_ceiling (sgm_horizons.tex L563)
# States: CKN thermal non-collapse cutoff a_E and exact pi-free entropy ceiling S_rad^max / k_B = (2/3)(4 g_*/45)^(1/4)(S_BH/k_B)^(3/4).
# Derived from: eq:planck_scales_recap, Cohen1999Effective
# Test: Solve V u_rad = E_BH for a_E, substitute into S_rad = (4/3) E_BH / T_max, and confirm pi cancels.
# Mutant: Drop factor 4/3 from radiation entropy S = (4/3) E / T.
eq("eq:ckn_pi_free_ceiling", 563, "CKN thermal cutoff and pi-free entropy ceiling")
g_s = sp.Symbol("g_s", positive=True)
aE_rad = (4 * sp.pi**3 * g_s / 45)**sp.Rational(1, 4) * sp.sqrt(lP * R)
u_rad_max = sp.pi**2 * g_s / 30 * (hbar * c) / aE_rad**4
symcheck("V(R) u_rad(T_max) = E_BH(R)", sp.Rational(4, 3) * sp.pi * R**3 * u_rad_max - E_BH_R)
S_rad_max = sp.Rational(4, 3) * E_BH_R / (hbar * c / aE_rad)
SBH_R_nat = sp.pi * (R / lP)**2
symcheck("S_rad^max/k_B (R/l_P form)", S_rad_max - sp.Rational(2, 3) * (4 * sp.pi**3 * g_s / 45)**sp.Rational(1, 4) * (R / lP)**sp.Rational(3, 2))
symcheck("S_rad^max/k_B (pi-free S_BH form)", S_rad_max - sp.Rational(2, 3) * (4 * g_s / 45)**sp.Rational(1, 4) * SBH_R_nat**sp.Rational(3, 4))
# Related-fields vs horizons CKN convention bridge at H0 = 67.4 km/s/Mpc
H0_674_si = 67.4 * 1000.0 / MPC_M
EP_SI_ckn = MP_SI * C_SI**2
Lam_E_fields_meV = math.sqrt(EP_SI_ckn * HBAR_SI * H0_674_si) / (E_CHG * 1e-3)
aE_sph_674 = (8.0 * math.pi / 3.0)**0.25 * math.sqrt(LP_SI * C_SI / H0_674_si)
E_sph_674_meV = HBAR_SI * C_SI / aE_sph_674 / (E_CHG * 1e-3)
Lam_S_fields_MeV = (math.pi * EP_SI_ckn**2 * HBAR_SI * H0_674_si)**(1.0 / 3.0) / (E_CHG * 1e6)
E_lbr_674_MeV = HBAR_SI * C_SI / (LP_SI**2 * C_SI / H0_674_si)**(1.0 / 3.0) / (E_CHG * 1e6)
check("Fields Lam_E / Horizons E_sph = (8 pi/3)^(1/4)", Lam_E_fields_meV / E_sph_674_meV, (8.0 * math.pi / 3.0)**0.25, tol=1e-12)
check("Fields Lam_S / Horizons E_lbr = pi^(1/3)", Lam_S_fields_MeV / E_lbr_674_MeV, math.pi**(1.0 / 3.0), tol=1e-12)
check("Fields Lam_E(67.4) [meV]", Lam_E_fields_meV, 4.190, tol=5e-4)
check("Horizons E_sph(67.4) [meV]", E_sph_674_meV, 2.463, tol=5e-4)
check("Fields Lam_S(67.4) [MeV]", Lam_S_fields_MeV, 87.645, tol=5e-4)
check("Horizons E_lbr(67.4) [MeV]", E_lbr_674_MeV, 59.842, tol=5e-4)
mutant("missing 4/3 gives 1/2 instead of 2/3", S_rad_max - sp.Rational(1, 2) * (4 * g_s / 45)**sp.Rational(1, 4) * SBH_R_nat**sp.Rational(3, 4))

# eq:holder_subadditivity (sgm_horizons.tex L569)
# States: Multi-scale Holder subadditivity sum S_rad(V_j, E_j) <= S_rad^max(R) and sum S_BH(M_j) <= S_BH(R).
# Derived from: eq:ckn_pi_free_ceiling, eq:young_holder_explicit, BanksDraper2020Remarks, BlinovDraper2021
# Test: Numerical non-uniform vs uniform sub-ball tests + 1 fm local CKN cutoff = 1.552e9 GeV >> 14 TeV.
# Mutant: Non-uniform partition fails strict equality.
eq("eq:holder_subadditivity", 569, "Multi-scale Holder subadditivity and collider consistency")
V_arr = np.array([0.1, 0.25, 0.4, 0.25])
E_nonunif = np.array([0.4, 0.1, 0.2, 0.3])
E_unif = V_arr.copy()
lhs_nonunif = float(np.sum(V_arr**0.25 * E_nonunif**0.75))
lhs_unif = float(np.sum(V_arr**0.25 * E_unif**0.75))
boolcheck("non-uniform partition strictly below ceiling", lhs_nonunif < 1.0 - 1e-2)
check("uniform partition achieves exact equality", lhs_unif, 1.0, tol=1e-14)
M_arr = np.array([0.2, 0.3, 0.5])
boolcheck("BH entropy superadditivity sum M_j^2 < (sum M_j)^2", float(np.sum(M_arr**2)) < float(np.sum(M_arr))**2)
E_ckn_1fm_GeV = (HBAR_SI * C_SI / math.sqrt(LP_SI * 1e-15)) / (E_CHG * 1e9)
check("local CKN cutoff at 1 fm in GeV", E_ckn_1fm_GeV, 1.552e9, tol=1e-3)
numutant("non-uniform partition violates equality", lhs_nonunif, 1.0, tol=1e-2)

# eq:cosmic_entropy_ladder (sgm_horizons.tex L578)
# States: Strict five-rung cosmic entropy ladder inside V_H: N_b << S_{CMB+nu} << S_rad^max << S_SMBH << S_BH(R_H).
# Derived from: eq:hubble_dual_sat, eq:ckn_pi_free_ceiling, EganLineweaver2010
# Test: Evaluate all Table 2 entries and Egan-Lineweaver Table 1 densities inside V(R_H) at Planck18 H0 = 67.36.
# Mutant: Reversing S_rad^max and S_SMBH violates observed hierarchy.
eq("eq:cosmic_entropy_ladder", 578, "Five-rung cosmic entropy hierarchy inside V_H at Planck 2018 H_0")
RH_p18 = C_SI / H0_p18
VH_p18 = (4.0 / 3.0) * math.pi * RH_p18**3
MH_p18 = C_SI**3 / (2 * G_SI * H0_p18)
Nb_p18 = 0.0493 * MH_p18 / M_P
SBH_p18 = math.pi * (RH_p18 / LP_SI)**2
Srad_p18 = (2.0 / 3.0) * (8.0 / 45.0)**0.25 * SBH_p18**0.75
SCMB_nu = (1.478e9 + 1.411e9) * VH_p18
SSMBH = 8.4e23 * VH_p18
check("V_H(Planck18) [m^3]", VH_p18, 1.085e79, tol=1e-3)
check("S_{CMB+nu}(R_H)/k_B", SCMB_nu, 3.13e88, tol=1e-2)
check("S_SMBH(R_H)/k_B", SSMBH, 9.11e102, tol=1e-2)
check("R_H(Planck18)", RH_p18, 1.3733e26, tol=1e-4)
check("S_BH(Planck18)/k_B", SBH_p18, 2.268e122, tol=1e-3)
check("S_rad^max(Planck18)/k_B", Srad_p18, 2.530e91, tol=1e-3)
check("N_b(Planck18)", Nb_p18, 2.725e78, tol=1e-3)
# Verify ALL remaining Table 2 (tab:hubble_census) cells across H0 = 67.36, 68.7505, 73.04
aE_rad_p18 = (4 * math.pi**3 * 2 / 45.0)**0.25 * math.sqrt(LP_SI * RH_p18)
check("a_E^(rad)(g*=2, Planck18) [um]", aE_rad_p18 * 1e6, 72.19, tol=1e-3)
check("hbar c / a_E^(rad)(g*=2, Planck18) [meV]", (HBAR_SI * C_SI / aE_rad_p18) / (E_CHG * 1e-3), 2.73, tol=2e-3)
table2_expected = [
    ("Planck18", 67.36, 1.3733e26, 2.268e122, 3.610e121, 3.298, 59.83, 80.15, 2.46, 2.530e91, 2.725e78),
    ("H0*", 68.7505, 1.3455e26, 2.177e122, 3.465e121, 3.276, 60.24, 79.34, 2.49, 2.454e91, 2.670e78),
    ("SH0ES", 73.04, 1.2665e26, 1.929e122, 3.070e121, 3.210, 61.47, 76.97, 2.56, 2.241e91, 2.513e78),
]
for col, h_km, rh_e, sbh_e, nc_e, lbr_e, mlbr_e, ae_e, mae_e, srad_e, nb_e in table2_expected:
    h_si = h_km * 1000.0 / MPC_M
    rh = C_SI / h_si
    sbh = math.pi * (rh / LP_SI)**2
    nc = 0.5 * (rh / LP_SI)**2
    lbr = (LP_SI**2 * rh)**(1.0 / 3.0)
    ae = (8.0 * math.pi / 3.0)**0.25 * math.sqrt(LP_SI * rh)
    srad = (2.0 / 3.0) * (8.0 / 45.0)**0.25 * sbh**0.75
    nb = 0.0493 * (C_SI**3 / (2 * G_SI * h_si)) / M_P
    check(f"Tab2 {col} R_H", rh, rh_e, tol=1e-3)
    check(f"Tab2 {col} S_BH/k_B", sbh, sbh_e, tol=1e-3)
    check(f"Tab2 {col} N_cells", nc, nc_e, tol=1e-3)
    check(f"Tab2 {col} l_br [fm]", lbr * 1e15, lbr_e, tol=1e-3)
    check(f"Tab2 {col} hbar c/l_br [MeV]", (HBAR_SI * C_SI / lbr) / (E_CHG * 1e6), mlbr_e, tol=1e-3)
    check(f"Tab2 {col} a_E^(sph) [um]", ae * 1e6, ae_e, tol=1e-3)
    check(f"Tab2 {col} hbar c/a_E^(sph) [meV]", (HBAR_SI * C_SI / ae) / (E_CHG * 1e-3), mae_e, tol=5e-3)
    check(f"Tab2 {col} S_rad^max/k_B", srad, srad_e, tol=1e-3)
    check(f"Tab2 {col} N_b", nb, nb_e, tol=1e-3)
# Verify related-fields UV-IR geometric conversion factors pi^(1/3) and (8 pi/3)^(1/4) dynamically at Planck 2018 H_0 = 67.36
E_lbr_p18_MeV = (HBAR_SI * C_SI / ((LP_SI**2 * RH_p18)**(1.0 / 3.0))) / (E_CHG * 1e6)
E_sph_p18_meV = (HBAR_SI * C_SI / ((8.0 * math.pi / 3.0)**0.25 * math.sqrt(LP_SI * RH_p18))) / (E_CHG * 1e-3)
check("Fields Lambda_S = pi^(1/3) * E_lbr(Planck18) [MeV]", E_lbr_p18_MeV * (math.pi**(1.0 / 3.0)), 87.63, tol=1e-3)
check("Fields Lambda_E = (8 pi/3)^(1/4) * E_sph(Planck18) [meV]", E_sph_p18_meV * ((8.0 * math.pi / 3.0)**0.25), 4.188, tol=0.0005 / 4.188)
boolcheck("strict 5-step hierarchy", Nb_p18 < SCMB_nu < Srad_p18 < SSMBH < SBH_p18)
numutant("SMBH exceeds non-collapsed S_rad^max", SSMBH, Srad_p18, tol=1.0)

# eq:conditional_H0_Lambda (sgm_horizons.tex L632)
# States: Conditional Hypothesis H1 closure for R_H*, H_0* = 68.7505 +/- 0.0015 km/s/Mpc, Lambda_dS* = (12/pi^2) l_P^4 / r_e^6.
# Derived from: hyp:em_bridge, eq:planck_scales_recap, CODATA2022Constants, Beck2009Axiomatic
# Test: Exact symbolic equivalence + CODATA 2022 evaluation + error propagation + convention table audit.
# Mutant: Beck coefficient 1 instead of 12/pi^2 gives 62.35 != 68.7505.
eq("eq:conditional_H0_Lambda", 632, "Conditional EM holographic bridge H_0* and Lambda_dS*")
a_fs_s, m_e_s = sp.symbols("a_fs_s m_e_s", positive=True)
re_s = a_fs_s * hbar / (m_e_s * c)
k_h_s = (sp.pi / 2)**sp.Rational(1, 3)
re_holo_s = k_h_s * re_s
RH_star_s = re_holo_s**3 / lP**2
H0_star_s = c / RH_star_s
Lam_dS_s = 3 * H0_star_s**2 / c**2
symcheck("2 (R_H*/r_e)^3 = pi (R_H*/l_P)^2", 2 * (RH_star_s / re_s)**3 - sp.pi * (RH_star_s / lP)**2)
symcheck("H_0* = Phi_vac / re_holo^3", H0_star_s - Phi_vac / re_holo_s**3)
symcheck("H_0* = 2 G m_e^3 c / (pi alpha^3 hbar^2)", H0_star_s - 2 * G * m_e_s**3 * c / (sp.pi * a_fs_s**3 * hbar**2))
symcheck("Lambda_dS* = (12/pi^2) l_P^4 / r_e^6", Lam_dS_s - 12 / sp.pi**2 * lP**4 / re_s**6)
symcheck("Lambda_dS* = (12/pi^2) G^2 m_e^6 / (alpha^6 hbar^4)", Lam_dS_s - 12 / sp.pi**2 * G**2 * m_e_s**6 / (a_fs_s**6 * hbar**4))

r_e_SI = ALPHA_FS * HBAR_SI / (M_E * C_SI)
re_holo_SI = (math.pi / 2.0)**(1.0 / 3.0) * r_e_SI
RH_star_SI = re_holo_SI**3 / LP_SI**2
H0_star_SI = C_SI / RH_star_SI
H0_star_km = H0_star_SI * MPC_M / 1000.0
u_me_alpha_sq = (3 * DME_REL)**2 + (3 * DALPHA_REL)**2 + 2 * 3 * (-3) * (-0.99999) * DME_REL * DALPHA_REL
dH0_rel = math.sqrt(DG_REL**2 + u_me_alpha_sq)
dH0_km = H0_star_km * dH0_rel
Lam_dS_SI = 3.0 * H0_star_SI**2 / C_SI**2
check("R_H* numerical", RH_star_SI, 1.34554e26, tol=1e-4)
check("H_0* numerical (km/s/Mpc)", H0_star_km, 68.7505, tol=1e-5)
check("delta H_0* (km/s/Mpc)", dH0_km, 0.001545, tol=2e-2)
check("(m_e, alpha_fs) part of u_r(H_0*) with CODATA r = -0.99999", math.sqrt(u_me_alpha_sq), 3 * (DME_REL + DALPHA_REL), tol=1e-4)
numutant("r(m_e, alpha_fs) = +0.99999 nearly cancels EM uncertainty", 3 * abs(DME_REL - DALPHA_REL), math.sqrt(u_me_alpha_sq), tol=1e-1)
numutant("uncorrelated r = 0 underestimates EM uncertainty", 3 * math.hypot(DME_REL, DALPHA_REL), math.sqrt(u_me_alpha_sq), tol=1e-1)
check("Lambda_dS* numerical", Lam_dS_SI, 1.65703e-52, tol=1e-4)
H0_Beck = C_SI * math.sqrt((LP_SI**4 / r_e_SI**6) / 3.0) * MPC_M / 1000.0
Lam_Beck = LP_SI**4 / r_e_SI**6
check("Beck coeff-1 Lambda", Lam_Beck, 1.3629e-52, tol=1e-3)
check("Beck coeff-1 de Sitter asymptotic rate", H0_Beck, 62.35, tol=1e-3)
# Verify Table 3 (tab:bridge_conventions) all 8 counting rows derived directly from volume/surface/k-space integrals
# For bulk count N_bulk = c_b (L/r_e)^3 equated to boundary count N_bdry = c_s (L/l_P)^2, k^3 = R_H l_P^2 / r_e^3 = c_s / c_b
n_pol = 2.0
V_ball = 4.0 * math.pi / 3.0
S_sph_coeff = math.pi          # 4 pi / 4
S_cube6_coeff = 6.0 / 4.0      # 6 L^2 / (4 l_P^2)
kspace_pref = n_pol * V_ball * (4.0 * math.pi / 3.0) / (2.0 * math.pi)**3  # n_pol * V_ball * (4pi/3)/(2pi)^3
conv_rows = [
    ("Ball/ball (1 nat)", S_sph_coeff / (n_pol * (V_ball / V_ball)), 68.75),
    ("Ball/ball (1 bit)", (S_sph_coeff / math.log(2.0)) / (n_pol * (V_ball / V_ball)), 47.65),
    ("Ball/cube", S_sph_coeff / (n_pol * (V_ball / 1.0)), 287.98),
    ("Cube/ball", S_sph_coeff / (n_pol * (1.0 / V_ball)), 16.41),
    ("Cube/cube 6-face", S_cube6_coeff / (n_pol * 1.0), 143.99),
    ("k-space 1/r_e", S_sph_coeff / (kspace_pref * 1.0**3), 4.86),
    ("k-space pi/r_e", S_sph_coeff / (kspace_pref * math.pi**3), 150.79),
    ("k-space 2pi/r_e", S_sph_coeff / (kspace_pref * (2.0 * math.pi)**3), 1206.29),
]
h_vals_conv = []
for cname, k3_val, h_exp in conv_rows:
    h_imp = (math.pi / (2.0 * k3_val)) * H0_star_km
    h_vals_conv.append(h_imp)
    check(f"Tab3 {cname} H_0", h_imp, h_exp, tol=2e-3)
check("Tab3 total span 248x", max(h_vals_conv) / min(h_vals_conv), 248.0, tol=5e-3)
SIG_TRGB_COMB = math.hypot(1.22, 1.33, 0.70)
check("Combined HST+JWST TRGB quadrature uncertainty", SIG_TRGB_COMB, 1.94, tol=0.005 / 1.94)
check("Combined HST+JWST TRGB residual (-0.85 sigma)", (H0_star_km - 70.39) / SIG_TRGB_COMB, -0.85, tol=0.005 / 0.85)
check("JWST TRGB residual (-0.03 sigma)", (H0_star_km - 68.81) / 2.22, -0.0268, tol=2e-2)
check("Planck18 residual (+2.6 sigma)", (H0_star_km - 67.36) / 0.54, 2.575, tol=2e-2)
check("DESI DR2+CMB residual (+2.1 sigma)", (H0_star_km - 68.17) / 0.28, 2.073, tol=2e-2)
check("SH0ES residual (-4.1 sigma)", (H0_star_km - 73.04) / 1.04, -4.125, tol=2e-2)
Lam_LCDM_P18 = 3.0 * 0.6847 * H0_p18**2 / C_SI**2
check("Lambda_Beck / Lambda_LCDM_P18", Lam_Beck / Lam_LCDM_P18, 1.251, tol=2e-3)
check("Lambda_dS* / Lambda_LCDM_P18", Lam_dS_SI / Lam_LCDM_P18, 1.521, tol=2e-3)
check("H_infty = sqrt(Omega_L) H0_p18", math.sqrt(0.6847) * 67.36, 55.74, tol=1e-3)
# Moresco et al. (2022) Table 1 (32 cosmic chronometer points) diagonal chi^2 against constant H(z) = H0*
moresco_pts = [
    (0.07, 69.0, 19.6), (0.09, 69.0, 12.0), (0.12, 68.6, 26.2), (0.17, 83.0, 8.0),
    (0.179, 75.0, 4.0), (0.199, 75.0, 5.0), (0.2, 72.9, 29.6), (0.27, 77.0, 14.0),
    (0.28, 88.8, 36.6), (0.352, 83.0, 14.0), (0.38, 83.0, 13.5), (0.4, 95.0, 17.0),
    (0.4004, 77.0, 10.2), (0.425, 87.1, 11.2), (0.445, 92.8, 12.9), (0.47, 89.0, 49.6),
    (0.4783, 80.9, 9.0), (0.48, 97.0, 62.0), (0.593, 104.0, 13.0), (0.68, 92.0, 8.0),
    (0.75, 98.8, 33.6), (0.781, 105.0, 12.0), (0.875, 125.0, 17.0), (0.88, 90.0, 40.0),
    (0.9, 117.0, 23.0), (1.037, 154.0, 20.0), (1.3, 168.0, 17.0), (1.363, 160.0, 33.6),
    (1.43, 177.0, 18.0), (1.53, 140.0, 14.0), (1.75, 202.0, 40.0), (1.965, 186.5, 50.4),
]
chi2_mor_H0star = sum(((hi - H0_star_km) / si) ** 2 for _, hi, si in moresco_pts)
chi2_mor_best = sum(((hi - (sum(h / s**2 for _, h, s in moresco_pts) / sum(1.0 / s**2 for _, _, s in moresco_pts))) / si) ** 2 for _, hi, si in moresco_pts)
check("Moresco 32-pt diagonal chi^2 (best-fit const H)", chi2_mor_best, 122.69, tol=0.005 / 122.69)
check("Moresco 32-pt diagonal chi^2 (const H = H_0*)", chi2_mor_H0star, 200.99, tol=0.005 / 200.99)
# DESI DR2 Table IV Alcock-Paczynski D_M/D_H (F_AP = z for pure de Sitter) vs observations
desi_dr2_fap = [
    ("LRG1", 0.510, 0.622, 0.017), ("LRG2", 0.706, 0.892, 0.021),
    ("LRG3+ELG1", 0.934, 1.223, 0.019), ("ELG2", 1.321, 1.948, 0.045),
    ("QSO", 1.484, 2.386, 0.136), ("Lya", 2.330, 4.518, 0.097),
]
desi_ds_sigmas = [abs(f_obs - z_eff) / df for _, z_eff, f_obs, df in desi_dr2_fap]
desi_exp_sigmas = [6.588, 8.857, 15.211, 13.933, 6.632, 22.557]
for (tracer, _, _, _), sig_val, sig_exp in zip(desi_dr2_fap, desi_ds_sigmas, desi_exp_sigmas, strict=True):
    check(f"DESI DR2 {tracer} pure-dS tension", sig_val - sig_exp, 0.0, tol=0.0005, scale=1.0)
# Coasting F_AP = (1+z) ln(1+z) vs DESI DR2 Lya at z = 2.330 -> ~5.3 sigma
f_ap_coast_lya = (1.0 + 2.330) * math.log(1.0 + 2.330)
check("DESI DR2 Lya coasting tension (~5.3 sigma)", abs(4.518 - f_ap_coast_lya) / 0.097, 5.29, tol=5e-2)
numutant("Beck coeff-1 differs from H_0*", H0_Beck, H0_star_km, tol=1e-2)

# eq:N_hierarchy (sgm_horizons.tex L641)
# States: alpha_G(m_e) = (k_holo alpha_fs)^2 / N_holo = (k_holo alpha_fs)^3 eps_H and u_P/(rho_c* c^2) = (8 pi/3) N_holo^3.
# Derived from: eq:conditional_H0_Lambda, eq:uP_rho_c_cells
# Test: Exact symbolic identities and factor equality R_H*/l_P = (re_holo/l_P)^3 = N_holo^(3/2).
# Mutant: Wrong power N_holo^2 instead of N_holo^3 in density ratio.
eq("eq:N_hierarchy", 641, "Single-number hierarchy alpha_G and two-factor N_holo^3 density ratio")
N_holo_s = re_holo_s**2 / lP**2
lC_e_s = hbar / (m_e_s * c)
eps_H_s = lC_e_s / RH_star_s
aG_e_s = G * m_e_s**2 / (hbar * c)
symcheck("N_holo = R_H* / re_holo", N_holo_s - RH_star_s / re_holo_s)
symcheck("alpha_G = (k_holo alpha_fs)^2 / N_holo", aG_e_s - (k_h_s * a_fs_s)**2 / N_holo_s)
symcheck("alpha_G = (k_holo alpha_fs)^3 eps_H", aG_e_s - (k_h_s * a_fs_s)**3 * eps_H_s)
symcheck("(R_H*/l_P) * (re_holo/l_P)^3 = N_holo^3", (RH_star_s / lP) * (re_holo_s / lP)**3 - N_holo_s**3)
N_num = re_holo_SI**2 / LP_SI**2
check("N_holo numerical", N_num, 4.10762e40, tol=1e-4)
check("u_P/(rho_c c^2) at H_0*", UP_SI / ((3.0 * H0_star_SI**2 / (8.0 * math.pi * G_SI)) * C_SI**2), 5.806e122, tol=0.0005 / 5.806)
mutant("wrong N_holo^2 power in density ratio", (RH_star_s / lP) * (re_holo_s / lP)**3 - N_holo_s**2, at={a_fs_s: 1, c: 1, hbar: 1, G: 1, m_e_s: 1})

# eq:holographic_bridge_extracted (sgm_horizons.tex L653)
# States: Extracted 3D/2D/1D holographic bridge re_holo^3 = l_P^2 R_H*.
# Derived from: eq:conditional_H0_Lambda
# Test: Symbolic equivalence, 2D-to-1D ratio equality, and 2:1 log-space weighted geometric mean.
# Mutant: Wrong exponent l_P R_H*^2 fails dimensional and numerical match.
eq("eq:holographic_bridge_extracted", 653, "Extracted 3D/2D/1D holographic bridge re_holo^3 = l_P^2 R_H*")
symcheck("re_holo^3 = l_P^2 R_H*", re_holo_s**3 - lP**2 * RH_star_s)
symcheck("2D/1D ratio re_holo^2/l_P^2 = R_H*/re_holo", re_holo_s**2 / lP**2 - RH_star_s / re_holo_s)
check("log-space 2:1 weighted geometric mean", math.log(re_holo_SI), (2.0 * math.log(LP_SI) + math.log(RH_star_SI)) / 3.0, tol=1e-14)
mutant("wrong exponent l_P R_H*^2", re_holo_s**3 - lP * RH_star_s**2, at={a_fs_s: 1, c: 1, hbar: 1, G: 1, m_e_s: 1})

# eq:qci_fundamental (sgm_horizons.tex L699)
# States: Quantum-cosmological identity hbar G = H_0* c^2 re_holo^3 and its four physical dimensional partitions (specific power c^2 H_0*, rest-energy volume c^2 re_holo^3 = hbar G t_H*, volumetric flow H_0* re_holo^3 = Phi_vac).
# Derived from: eq:holographic_bridge_extracted, eq:hubble_planck_power
# Test: Symbolic equivalence of all four partitions, SI dimensions, and numerical values.
# Mutant: Missing factor c^2 on RHS fails QCI.
eq("eq:qci_fundamental", 699, "Quantum-cosmological identity and four dimensional partitions")
symcheck("QCI hbar G = H_0* c^2 re_holo^3", hbar * G - H0_star_s * c**2 * re_holo_s**3)
MH_star_s = c**3 / (2 * G * H0_star_s)
tH_star_s = 1 / H0_star_s
symcheck("specific power c^2 H_0* = L_P / (2 M_H*)", c**2 * H0_star_s - (c**5 / G) / (2 * MH_star_s))
symcheck("rest-energy volume c^2 re_holo^3 = hbar G t_H*", c**2 * re_holo_s**3 - hbar * G * tH_star_s)
symcheck("volumetric flow H_0* re_holo^3 = Phi_vac = l_P^2 c", H0_star_s * re_holo_s**3 - lP**2 * c)
symcheck("dim(hbar G) = m^5 s^-3", D_HBAR + D_G - (5 * D_M - 3 * D_S))
check("c^2 H_0* [W/kg]", C_SI**2 * H0_star_SI, 0.20025, tol=1e-4)
check("c^2 re_holo^3 [m^5 s^-2]", C_SI**2 * re_holo_SI**3, 3.1591e-27, tol=1e-4)
check("H_0* re_holo^3 = Phi_vac [m^3/s]", H0_star_SI * re_holo_SI**3, LP_SI**2 * C_SI, tol=1e-13)
check("c H_0* [m/s^2]", C_SI * H0_star_SI, 6.6795e-10, tol=1e-4)
mutant("dropping c^2 breaks QCI", hbar * G - H0_star_s * re_holo_s**3, at={c: 2})

# eq:zitter_hubble_bridge (sgm_horizons.tex L706)
# States: Exact Zitterbewegung-to-Hubble relation omega_Z / H_0* = 2 k_holo alpha_fs N_holo = 2 / epsilon_H.
# Derived from: eq:conditional_H0_Lambda, eq:N_hierarchy, HutchisonWavefn2026
# Test: Exact symbolic identity and numerical evaluation 6.9688e38.
# Mutant: Dropping factor 2 from omega_Z = 2 m_e c^2 / hbar misses 2 / epsilon_H.
eq("eq:zitter_hubble_bridge", 706, "Zitterbewegung-to-Hubble frequency ratio omega_Z / H_0*")
omega_Z_s = 2 * m_e_s * c**2 / hbar
symcheck("omega_Z / H_0* = 2 k_holo alpha_fs N_holo", omega_Z_s / H0_star_s - 2 * k_h_s * a_fs_s * N_holo_s)
symcheck("omega_Z / H_0* = 2 / epsilon_H", omega_Z_s / H0_star_s - 2 * RH_star_s / lC_e_s)
omega_Z_SI = 2.0 * M_E * C_SI**2 / HBAR_SI
check("omega_Z [rad/s]", omega_Z_SI, 1.5527e21, tol=1e-4)
check("omega_Z / H_0*", omega_Z_SI / H0_star_SI, 6.9688e38, tol=1e-4)
mutant("dropping factor 2 from omega_Z breaks bridge", (m_e_s * c**2 / hbar) / H0_star_s - 2 * k_h_s * a_fs_s * N_holo_s)

# eq:alpha_from_bridge (sgm_horizons.tex L715)
# States: Closed-form geometric fine-structure constant alpha_fs = (1/k_holo)(l_P/lbar_Ce)^(2/3)(R_H*/lbar_Ce)^(1/3) = (2 G m_e^3 c/(pi hbar^2 H_0*))^(1/3) = (1/k_holo)(m_e/m_S(R_H*)).
# Derived from: eq:holographic_bridge_extracted, eq:qci_fundamental, eq:bridge_freq_mass_cubic, Freedman2025Status, DESI2025DR2, Planck2020Cosmology, Feynman1985QED, Weinberg1972Gravitation
# Test: Exact symbolic equivalence of all four closed forms, decade cancellation across 60.920 decades, log coordinates (1/3 and 0.3684), Weinberg m_S(R_H*), Beck 1/sqrt(3) contrast, delta R_H*, and independent TRGB/DESI/Planck checks.
# Mutant: Swapping exponents (1/3, 2/3) destroys alpha_fs.
eq("eq:alpha_from_bridge", 715, "Closed-form geometric fine-structure constant from holographic bridge")
lC_holo_s = k_h_s * lC_e_s
mS_RH_star_s = (hbar**2 * H0_star_s / (G * c))**sp.Rational(1, 3)
symcheck("alpha_fs = (l_P/lC_holo)^(2/3)(R_H*/lC_holo)^(1/3)", a_fs_s - (lP / lC_holo_s)**sp.Rational(2, 3) * (RH_star_s / lC_holo_s)**sp.Rational(1, 3))
symcheck("alpha_fs = (1/k_holo)(l_P/lC_e)^(2/3)(R_H*/lC_e)^(1/3)", a_fs_s - (1 / k_h_s) * (lP / lC_e_s)**sp.Rational(2, 3) * (RH_star_s / lC_e_s)**sp.Rational(1, 3))
symcheck("alpha_fs = (2 G m_e^3 c / (pi hbar^2 H_0*))^(1/3)", a_fs_s - (2 * G * m_e_s**3 * c / (sp.pi * hbar**2 * H0_star_s))**sp.Rational(1, 3))
symcheck("alpha_fs = (1/k_holo)(m_e / m_S(R_H*))", a_fs_s - (1 / k_h_s) * (m_e_s / mS_RH_star_s))
lC_e_SI = HBAR_SI / (M_E * C_SI)
lC_holo_SI = (math.pi / 2.0)**(1.0 / 3.0) * lC_e_SI
check("lbar_holo_Ce [m]", lC_holo_SI, 4.48890e-13, tol=1e-5)
check("l_P / lbar_Ce", LP_SI / lC_e_SI, 4.1855e-23, tol=1e-4)
check("R_H* / lbar_Ce", RH_star_SI / lC_e_SI, 3.4844e38, tol=1e-4)
check("l_P / lbar_holo_Ce", LP_SI / lC_holo_SI, 3.6006e-23, tol=1e-4)
check("R_H* / lbar_holo_Ce", RH_star_SI / lC_holo_SI, 2.9975e38, tol=1e-4)
# Remark rem:alpha_feynman_interpretation decade-cancellation and log-coordinate audit
check("total decades log10(R_H*/l_P)", math.log10(RH_star_SI / LP_SI), 60.920, tol=1e-4)
check("(l_P/lbar_Ce)^(2/3)", (LP_SI / lC_e_SI)**(2.0 / 3.0), 1.2055e-15, tol=1e-4)
check("log10((l_P/lbar_Ce)^(2/3))", (2.0 / 3.0) * math.log10(LP_SI / lC_e_SI), -14.919, tol=1e-4)
check("log10(l_P/lbar_Ce)", math.log10(LP_SI / lC_e_SI), -22.378, tol=1e-4)
check("(R_H*/lbar_Ce)^(1/3)", (RH_star_SI / lC_e_SI)**(1.0 / 3.0), 7.0368e12, tol=1e-4)
check("log10((R_H*/lbar_Ce)^(1/3))", (1.0 / 3.0) * math.log10(RH_star_SI / lC_e_SI), 12.847, tol=1e-4)
check("log10(R_H*/lbar_Ce)", math.log10(RH_star_SI / lC_e_SI), 38.542, tol=1e-4)
raw_gmean = (LP_SI / lC_e_SI)**(2.0 / 3.0) * (RH_star_SI / lC_e_SI)**(1.0 / 3.0)
check("raw (2/3,1/3) geometric mean", raw_gmean, 8.4828e-3, tol=1e-4)
check("log10(raw geometric mean)", math.log10(raw_gmean), -2.071, tol=5e-4)
check("k_holo^(-1) = (2/pi)^(1/3)", (2.0 / math.pi)**(1.0 / 3.0), 0.86025, tol=1e-4)
check("log10(alpha_fs)", math.log10(ALPHA_FS), -2.137, tol=5e-4)
check("(l_P/lbar_holo_Ce)^(2/3)", (LP_SI / lC_holo_SI)**(2.0 / 3.0), 1.0904e-15, tol=1e-4)
check("log10((l_P/lbar_holo_Ce)^(2/3))", (2.0 / 3.0) * math.log10(LP_SI / lC_holo_SI), -14.962, tol=1e-4)
check("(R_H*/lbar_holo_Ce)^(1/3)", (RH_star_SI / lC_holo_SI)**(1.0 / 3.0), 6.6925e12, tol=1e-4)
check("log10((R_H*/lbar_holo_Ce)^(1/3))", (1.0 / 3.0) * math.log10(RH_star_SI / lC_holo_SI), 12.826, tol=1e-4)
check("normalized log-coord of r_e_holo = 1/3", math.log(re_holo_SI / LP_SI) / math.log(RH_star_SI / LP_SI), 1.0 / 3.0, tol=1e-14)
check("normalized log-coord of lbar_holo_Ce", math.log(lC_holo_SI / LP_SI) / math.log(RH_star_SI / LP_SI), 0.3684, tol=1e-4)
mS_RH_star_MeV = (HBAR_SI**2 * H0_star_SI / (G_SI * C_SI))**(1.0 / 3.0) * C_SI**2 / (E_CHG * 1e6)
check("Weinberg m_S(R_H*) [MeV/c^2]", mS_RH_star_MeV, 60.24, tol=1e-4)
check("2/pi vs Beck 1/sqrt(3) prefactors", 2.0 / math.pi, 0.6366, tol=2e-4)
check("Beck prefactor 1/sqrt(3)", 1.0 / math.sqrt(3.0), 0.5774, tol=2e-4)
check("delta R_H* [m]", RH_star_SI * dH0_rel, 3.03e21, tol=5e-3)
for obs_name, h_obs, dh_obs, ainv_exp, dainv_exp, sig_exp in [
    ("Combined HST+JWST TRGB", 70.39, SIG_TRGB_COMB, 138.12, 1.27, 0.85),
    ("JWST TRGB", 68.81, 2.22, 137.08, 1.47, 0.03),
    ("DESI DR2+CMB", 68.17, 0.28, 136.65, 0.19, -2.07),
    ("Planck 2018", 67.36, 0.54, 136.11, 0.36, -2.56),
]:
    h_obs_si = h_obs * 1000.0 / MPC_M
    a_inv_obs = (math.pi * HBAR_SI**2 * h_obs_si / (2.0 * G_SI * M_E**3 * C_SI))**(1.0 / 3.0)
    da_inv_obs = a_inv_obs * (1.0 / 3.0) * (dh_obs / h_obs)
    check(f"alpha^-1({obs_name})", a_inv_obs, ainv_exp, tol=2e-4)
    check(f"delta alpha^-1({obs_name})", da_inv_obs, dainv_exp, tol=0.005 / dainv_exp)
    check(f"alpha^-1 sigma ({obs_name})", (a_inv_obs - 1.0 / ALPHA_FS) / da_inv_obs - sig_exp, 0.0, tol=0.005, scale=1.0)
mutant("swapping 2/3 and 1/3 exponents fails alpha_fs", a_fs_s - (1 / k_h_s) * (lP / lC_e_s)**sp.Rational(1, 3) * (RH_star_s / lC_e_s)**sp.Rational(2, 3), at={a_fs_s: 1, c: 1, hbar: 1, G: 1, m_e_s: 1})

# eq:N_power_ladder_identities (sgm_horizons.tex L751)
# States: Unified N_holo-power ladder (N^(1/2), N^1, N^(3/2), N^2) including the Kepler planetoid-rounding scale R_K = sqrt(r_e_holo R_H*) = l_P N_holo and Weyl-Eddington-Dirac 10^40/10^80 hierarchies.
# Derived from: eq:holographic_bridge_extracted, eq:N_hierarchy, eq:alpha_from_bridge, eq:cosmic_potential_census, LineweaverNorman2010Potato, Weyl1919Erweiterung, Eddington1931Preliminary, Dirac1937Cosmological, Dicke1961Cosmology, CarrRees1979Anthropic
# Test: Symbolic identities for every rung of Eq. (eq:N_power_ladder_identities) and Table tab:N_power_ladder + Kepler scale R_K hydrostatic-rounding dimensional scaling + exact CODATA 2022 and flat-LCDM particle-horizon baryon census.
# Mutant: Wrong exponent N_holo^1 instead of N_holo^2 in 2 M_H* / m_S(R_H*).
eq("eq:N_power_ladder_identities", 751, "Kepler scale and Weyl-Eddington-Dirac 10^40 / 10^80 power ladder from N_holo")
mP_s = sp.sqrt(hbar * c / G)
mp_s, Ob_s = sp.symbols("mp_s Ob_s", positive=True)
RK_s = sp.sqrt(re_holo_s * RH_star_s)
a0_s = lC_e_s / a_fs_s
aG_p_s = G * mp_s**2 / (hbar * c)
R_ion_s = sp.sqrt(a_fs_s**2 * m_e_s * c**2 * a0_s**3 / (G * mp_s**2))
symcheck("r_e_holo / l_P = N_holo^(1/2)", re_holo_s / lP - sp.sqrt(N_holo_s))
symcheck("R_H* / r_e_holo = N_holo", RH_star_s / re_holo_s - N_holo_s)
symcheck("Kepler scale R_K = sqrt(r_e_holo R_H*) = l_P N_holo", RK_s - lP * N_holo_s)
symcheck("R_K / l_P = N_holo", RK_s / lP - N_holo_s)
symcheck("alpha_G(m_p) = (m_p/m_e)^2 (k_holo alpha_fs)^2 / N_holo", aG_p_s - (mp_s / m_e_s)**2 * (k_h_s * a_fs_s)**2 / N_holo_s)
symcheck("bare atomic ionization scale = (m_e/m_p) k_holo^(-2) alpha_fs^(-5/2) R_K", R_ion_s - (m_e_s / mp_s) / (k_h_s**2 * a_fs_s**sp.Rational(5, 2)) * RK_s)
symcheck("alpha_fs / alpha_G(m_e) = N_holo / (k_holo^2 alpha_fs)", a_fs_s / aG_e_s - N_holo_s / (k_h_s**2 * a_fs_s))
symcheck("R_H* / l_P = N_holo^(3/2)", RH_star_s / lP - N_holo_s**sp.Rational(3, 2))
symcheck("2 M_H* / m_P = N_holo^(3/2)", 2 * MH_star_s / mP_s - N_holo_s**sp.Rational(3, 2))
symcheck("(R_H* / r_e_holo)^2 = N_holo^2", (RH_star_s / re_holo_s)**2 - N_holo_s**2)
symcheck("2 M_H* / m_S(R_H*) = N_holo^2", 2 * MH_star_s / mS_RH_star_s - N_holo_s**2)
symcheck("M_H* / m_p = (m_S / (2 m_p)) N_holo^2", MH_star_s / mp_s - (mS_RH_star_s / (2 * mp_s)) * N_holo_s**2)
symcheck("N_b = (Omega_b m_S / (2 m_p)) N_holo^2", Ob_s * MH_star_s / mp_s - (Ob_s * mS_RH_star_s / (2 * mp_s)) * N_holo_s**2)
symcheck("alpha_G(m_e) = (m_e / M_H*)(R_H* / (2 lbar_Ce))", aG_e_s - (m_e_s / MH_star_s) * (RH_star_s / (2 * lC_e_s)))
symcheck("m_e / m_P = k_holo alpha_fs N_holo^(-1/2)", m_e_s / mP_s - k_h_s * a_fs_s / sp.sqrt(N_holo_s))
symcheck("sqrt(l_P R_H*) / r_e_holo = N_holo^(1/4)", sp.sqrt(lP * RH_star_s) / re_holo_s - N_holo_s**sp.Rational(1, 4))
MH_star_SI = C_SI**3 / (2.0 * G_SI * H0_star_SI)
mS_RH_star_SI = HBAR_SI / (C_SI * re_holo_SI)
aG_e_SI = G_SI * M_E**2 / (HBAR_SI * C_SI)
aG_ep_SI = G_SI * M_E * M_P / (HBAR_SI * C_SI)
RK_SI = math.sqrt(re_holo_SI * RH_star_SI)
a0_SI = lC_e_SI / ALPHA_FS
R_ion_SI = math.sqrt(ALPHA_FS**2 * M_E * C_SI**2 * a0_SI**3 / (G_SI * M_P**2))
check("N_holo^(1/4)", N_num**0.25, 1.424e10, tol=1e-3)
check("N_holo^(1/2)", N_num**0.5, 2.027e20, tol=1e-3)
check("Kepler scale R_K = sqrt(r_e_holo R_H*) [km]", RK_SI / 1e3, 663.9, tol=1e-4)
check("R_ion / R_K prefactor = 88.6", R_ion_SI / RK_SI, 88.60, tol=1e-3)
check("silicate hydrostatic rounding (100 MPa, 3000 kg/m^3) [km]", math.sqrt(3.0 * 100e6 / (2.0 * math.pi * G_SI * 3000.0**2)) / 1e3, 281.9, tol=2e-3)
check("silicate hydrostatic rounding (500 MPa, 3000 kg/m^3) [km]", math.sqrt(3.0 * 500e6 / (2.0 * math.pi * G_SI * 3000.0**2)) / 1e3, 630.4, tol=2e-3)
check("R_H* / r_e", RH_star_SI / r_e_SI, 4.775e40, tol=1e-3)
check("alpha_fs / alpha_G(m_e)", ALPHA_FS / aG_e_SI, 4.166e42, tol=1e-3)
check("F_e / F_g (e,p)", ALPHA_FS / aG_ep_SI, 2.269e39, tol=1e-3)
check("N_holo^(3/2)", N_num**1.5, 8.325e60, tol=1e-3)
check("M_H* / m_P", MH_star_SI / MP_SI, 4.163e60, tol=1e-3)
check("N_holo^2", N_num**2, 1.687e81, tol=1e-3)
check("M_H* / m_S(R_H*)", MH_star_SI / mS_RH_star_SI, 8.436e80, tol=1e-3)
check("m_S(R_H*) / m_p", mS_RH_star_SI / M_P, 0.06420, tol=1e-3)
check("M_H* / m_p", MH_star_SI / M_P, 5.416e79, tol=1e-3)
check("N_b(R_H*)", 0.0493 * MH_star_SI / M_P, 2.670e78, tol=1e-3)
from scipy import integrate as _sci_int
_r_obs_ratio, _ = _sci_int.quad(lambda zz: 1.0 / math.sqrt(9.2e-5 * (1.0 + zz)**4 + 0.3153 * (1.0 + zz)**3 + 0.6847), 0.0, 1e6)
check("V_obs / V(R_H*) flat LCDM", _r_obs_ratio**3, 32.1, tol=2e-3)
check("N_b(V_obs) at H_0*", 0.0493 * (MH_star_SI / M_P) * (_r_obs_ratio**3), 8.58e79, tol=5e-3)
check("N_holo^(9/4)", N_num**2.25, 2.402e91, tol=1e-3)
check("S_rad^max(R_H*, g*=2)/k_B via N^(9/4)", (2.0 / 3.0) * (8.0 * math.pi**3 / 45.0)**0.25 * N_num**2.25, 2.454e91, tol=1e-3)
mutant("wrong N_holo^1 instead of N_holo^2 for 2 M_H*/m_S", 2 * MH_star_s / mS_RH_star_s - N_holo_s, at={a_fs_s: 1, c: 1, hbar: 1, G: 1, m_e_s: 1})

# eq:vacuum_catastrophe_N3 (sgm_horizons.tex L765)
# States: Unconditional Hubble-to-Planck area-ratio two-factor decomposition u_P/(rho_c c^2) = ((V_H/l_P^3)/N_cells)(E_P/(hbar H)) = (8 pi/3)(R_H/l_P)^2 = (8/3) S_BH/k_B and conditional N_holo^3 horizon-state-count identities.
# Derived from: eq:uP_rho_c_cells, eq:ng_ml_horizon_refresh, eq:ckn_pi_free_ceiling, eq:N_power_ladder_identities, Weinberg1989Cosmological, Adler1995Vacuum
# Test: Unconditional symbolic factorization for arbitrary H > 0 + conditional N^3 identities + numerical checks for area ratio, square root, fourth root, and 3D cutoff suppression factors.
# Mutant: Wrong coefficient 4/3 instead of 8/3, and linear R_H/l_P instead of squared (R_H/l_P)^2 misses u_P/(rho_c c^2) by 61 decades.
eq("eq:vacuum_catastrophe_N3", 765, "Vacuum catastrophe as Hubble-to-Planck area ratio (R_H/l_P)^2 = N_holo^3 and two-factor overcount")
RH_arb_s = c / H
VH_arb_s = sp.Rational(4, 3) * sp.pi * RH_arb_s**3
AH_arb_s = 4 * sp.pi * RH_arb_s**2
Ncells_arb_s = sp.Rational(1, 2) * (RH_arb_s / lP)**2
EP_s = sp.sqrt(hbar * c**5 / G)
uP_s = c**7 / (hbar * G**2)
rhoc_arb_c2_s = 3 * c**2 * H**2 / (8 * sp.pi * G)
SBH_arb_s = sp.pi * (RH_arb_s / lP)**2
symcheck("uncond (V_H/l_P^3)/N_cells = (8 pi/3)(R_H/l_P)", (VH_arb_s / lP**3) / Ncells_arb_s - (8 * sp.pi / 3) * (RH_arb_s / lP))
symcheck("uncond E_P/(hbar H) = R_H/l_P", EP_s / (hbar * H) - RH_arb_s / lP)
symcheck("uncond u_P/(rho_c c^2) = ((V_H/l_P^3)/N_cells)(E_P/(hbar H))", uP_s / rhoc_arb_c2_s - ((VH_arb_s / lP**3) / Ncells_arb_s) * (EP_s / (hbar * H)))
symcheck("uncond u_P/(rho_c c^2) = (8 pi/3)(R_H/l_P)^2", uP_s / rhoc_arb_c2_s - (8 * sp.pi / 3) * (RH_arb_s / lP)**2)
symcheck("uncond area ratio A_H/(4 pi l_P^2) = (R_H/l_P)^2", AH_arb_s / (4 * sp.pi * lP**2) - (RH_arb_s / lP)**2)
symcheck("uncond u_P/(rho_c c^2) = (8/3) S_BH/k_B", uP_s / rhoc_arb_c2_s - sp.Rational(8, 3) * SBH_arb_s)
eta_arb_s = 1 / (4 * lP**2)
TGH_arb_s = hbar * H / (2 * sp.pi * kB)
symcheck("bandwidth equipartition S_BH T_GH / V_H = 3 k_B eta T_GH / R_H = rho_c c^2", (kB * SBH_arb_s * TGH_arb_s / VH_arb_s) - rhoc_arb_c2_s)
symcheck("area cancels in S_BH T_GH / V_H = 3 k_B eta T_GH / R_H", (3 * kB * eta_arb_s * TGH_arb_s / RH_arb_s) - rhoc_arb_c2_s)
d_dim = sp.Symbol("d_dim", positive=True)
boolcheck("d*(d-1)/2 = d uniquely selects d = 3 among positive integers", sp.solve(sp.Eq(d_dim * (d_dim - 1) / 2, d_dim), d_dim) == [3])
SBH_star_s = sp.pi * (RH_star_s / lP)**2
Nops_star_s = (RH_star_s / lP)**2 / sp.pi
rhoc_star_c2_s = 3 * c**2 * H0_star_s**2 / (8 * sp.pi * G)
symcheck("S_BH(R_H*)/k_B = pi N_holo^3", SBH_star_s - sp.pi * N_holo_s**3)
symcheck("N_ops^ML(R_H*) = N_holo^3 / pi", Nops_star_s - N_holo_s**3 / sp.pi)
symcheck("Lambda_dS* l_P^2 = 3 pi / (S_BH/k_B) = 3 N_holo^(-3)", Lam_dS_s * lP**2 - 3 / N_holo_s**3)
symcheck("u_P/(rho_c* c^2) = (8/3) S_BH/k_B", uP_s / rhoc_star_c2_s - sp.Rational(8, 3) * SBH_star_s)
symcheck("u_P/(rho_c* c^2) = (8 pi/3) N_holo^3", uP_s / rhoc_star_c2_s - (8 * sp.pi / 3) * N_holo_s**3)
symcheck("u_P/(rho_c* c^2) = (8 pi/3)(R_H*/l_P)(r_e_holo/l_P)^3", uP_s / rhoc_star_c2_s - (8 * sp.pi / 3) * (RH_star_s / lP) * (re_holo_s / lP)**3)
symcheck("(l_P / r_e_holo)^4 = N_holo^(-2)", (lP / re_holo_s)**4 - N_holo_s**(-2))
symcheck("(l_P / sqrt(l_P R_H*))^4 = N_holo^(-3)", (lP / sp.sqrt(lP * RH_star_s))**4 - N_holo_s**(-3))
check("N_holo^3 = (R_H*/l_P)^2", N_num**3, 6.931e121, tol=1e-3)
check("S_BH(R_H*)/k_B = pi N^3", math.pi * N_num**3, 2.177e122, tol=1e-3)
check("N_ops^ML(R_H*) = N^3/pi", N_num**3 / math.pi, 2.206e121, tol=1e-3)
check("1/(Lambda_dS* l_P^2) = (1/3) N^3", N_num**3 / 3.0, 2.310e121, tol=1e-3)
symcheck("Fields action S_Lambda* / hbar = (1/3) N_holo^3", (c**3 / (G * Lam_dS_s)) / hbar - N_holo_s**3 / 3)
check("Fields S_Lambda(obs)/hbar at Planck 2018", (C_SI**3 / (G_SI * (3.0 * 0.6847 * H0_p18**2 / C_SI**2))) / HBAR_SI, 3.515e121, tol=2e-3)
check("Lambda_dS* l_P^2 = 3 N^(-3)", 3.0 / N_num**3, 4.329e-122, tol=1e-3)
check("fourth-root energy ratio (8 pi/3)^(1/4) N^(3/4)", (8.0 * math.pi / 3.0)**0.25 * N_num**0.75, 4.91e30, tol=2e-3)
check("(l_P/r_e_holo)^4 = N^(-2)", N_num**(-2), 5.93e-82, tol=2e-3)
check("decades N^(-2)", math.log10(N_num**(-2)), -81.2, tol=1e-3)
check("(l_P/sqrt(l_P R_H*))^4 = N^(-3)", N_num**(-3), 1.44e-122, tol=3e-3)
check("decades N^(-3)", math.log10(N_num**(-3)), -121.8, tol=1e-3)
# Remark rem:vac_catastrophe_conventions audit: literature 10^120-10^123 conventions & R_H_obs vs R_Lambda_obs
uP_SI = C_SI**7 / (HBAR_SI * G_SI**2)
Om_Lam_p18 = 0.6847
rhoc_p18_c2_SI = 3.0 * H0_p18**2 * C_SI**2 / (8.0 * math.pi * G_SI)
rhoLam_p18_c2_SI = Om_Lam_p18 * rhoc_p18_c2_SI
Lam_obs_p18_SI = 3.0 * Om_Lam_p18 * H0_p18**2 / C_SI**2
RH_p18_SI = C_SI / H0_p18
RH_trgb_SI = C_SI / (68.81 * 1000.0 / MPC_M)
RLam_obs_SI = math.sqrt(3.0 / Lam_obs_p18_SI)
hbar_c_GeV_m = HBAR_SI * C_SI / (1e9 * E_CHG)
rhoLam_GeV4 = rhoLam_p18_c2_SI / (1e9 * E_CHG) * hbar_c_GeV_m**3
check("Planck 2018 rho_Lam c^2 [J/m^3]", rhoLam_p18_c2_SI, 5.245e-10, tol=1e-3)
check("Planck 2018 rho_Lam [GeV^4]", rhoLam_GeV4, 2.515e-47, tol=1e-3)
check("u_P / (rho_c_obs c^2) [Planck 2018]", uP_SI / rhoc_p18_c2_SI, 6.048e122, tol=1e-3)
check("u_P / (rho_Lam_obs c^2) [raw u_P]", uP_SI / rhoLam_p18_c2_SI, 8.834e122, tol=1e-3)
check("(u_P/(16 pi^2)) / (rho_Lam_obs c^2) [1-mode ZPE]", (uP_SI / (16.0 * math.pi**2)) / rhoLam_p18_c2_SI, 5.594e120, tol=1e-3)
check("(u_P/(8 pi)^2) / (rho_Lam_obs c^2) [reduced Planck 10^120]", (uP_SI / (8.0 * math.pi)**2) / rhoLam_p18_c2_SI, 1.399e120, tol=1e-3)
check("(u_P/(1024 pi^4)) / (rho_Lam_obs c^2) [combined 10^118]", (uP_SI / (1024.0 * math.pi**4)) / rhoLam_p18_c2_SI, 8.856e117, tol=1e-3)
check("naive 10^120 inverted R [m] misses R_H* by 24x", LP_SI * math.sqrt(3.0 / (8.0 * math.pi) * 1e120), 5.584e24, tol=1e-3)
check("R_H_TRGB / R_H*", RH_trgb_SI / RH_star_SI, 0.9991, tol=1e-3)
check("R_H_Planck / R_H*", RH_p18_SI / RH_star_SI, 1.0206, tol=1e-3)
check("R_Lam_obs = sqrt(3/Lam_obs) [m]", RLam_obs_SI, 1.660e26, tol=1e-3)
check("R_Lam_obs / R_H* = 1.233", RLam_obs_SI / RH_star_SI, 1.2335, tol=1e-3)
check("H_inf = c / R_Lam_obs [km/s/Mpc]", (C_SI / RLam_obs_SI) * MPC_M / 1000.0, 55.74, tol=1e-3)
check("Lambda_dS* / Lambda_obs = 1.521", (3.0 / RH_star_SI**2) / Lam_obs_p18_SI, 1.5214, tol=1e-3)
mutant("wrong coeff 4/3 instead of 8/3 in u_P/(rho_c* c^2)", uP_s / rhoc_star_c2_s - sp.Rational(4, 3) * SBH_star_s)
mutant("linear R_H/l_P instead of squared (R_H/l_P)^2 fails u_P/(rho_c c^2)", uP_s / rhoc_arb_c2_s - (8 * sp.pi / 3) * (RH_arb_s / lP), at={c: 1, G: 1, hbar: 1, H: sp.Rational(1, 2)})


# ============================================================================
part("SECTION 5: ALL-ORDERS WEYL-FRAME FLAT-SPACE COSMOLOGY")
# ============================================================================

t_s = sp.Symbol("t_s", real=True)
tp = sp.Function("tp")(t_s)
c0_s = sp.Symbol("c0_s", positive=True)

# eq:weyl_flrw_metric (sgm_horizons.tex L821)
# States: Exact Weyl-rescaled flat FLRW metric d s_tilde^2 = tau'^2 (-c0^2 dt^2 + dx^2) = -c0^2 d tau^2 + a^2 dx^2.
# Derived from: Wetterich2014Eternal
# Test: Substitute d tau = tau' dt and a = tau' into metric components.
# Mutant: Scaling time alone (without spatial ruler contraction) breaks FLRW metric.
eq("eq:weyl_flrw_metric", 821, "Exact Weyl-frame equivalence to spatially flat FLRW")
dt_s, dx_s = sp.symbols("dt_s dx_s", real=True)
dtau_s = tp * dt_s
ds2_weyl = tp**2 * (-c0_s**2 * dt_s**2 + dx_s**2)
ds2_flrw = -c0_s**2 * dtau_s**2 + tp**2 * dx_s**2
symcheck("Weyl metric = flat FLRW metric", ds2_weyl - ds2_flrw)
mutant("scaling time without ruler contraction breaks FLRW", (-c0_s**2 * dtau_s**2 + dx_s**2) - ds2_flrw, at={tp: 2, dx_s: 1})

# eq:weyl_observables (sgm_horizons.tex L835)
# States: Exact kinematic observables 1+z, D_C, D_A, D_L = (1+z)^2 D_A, H = tau''/tau'^2, q = 1 - tau''' tau'/tau''^2.
# Derived from: eq:weyl_flrw_metric, Etherington1933, Alcock1979Evolution
# Test: Verify Etherington duality, H, q, de Sitter q = -1, and coasting q = 0.
# Mutant: Wrong sign q = -1 + tau''' tau' / tau''^2 gives +1 for de Sitter.
eq("eq:weyl_observables", 835, "All-orders Weyl cosmological observables (H, q, Etherington)")
z_s, DC_s = sp.symbols("z_s DC_s", positive=True)
DA_s = DC_s / (1 + z_s)
DL_s = (1 + z_s) * DC_s
symcheck("Etherington duality D_L = (1+z)^2 D_A", DL_s - (1 + z_s)**2 * DA_s)
H_weyl = sp.diff(tp, t_s) / tp**2
dH_dtau = sp.diff(H_weyl, t_s) / tp
q_weyl = sp.simplify(-1 - dH_dtau / H_weyl**2)
symcheck("q = 1 - tau''' tau' / tau''^2", q_weyl - (1 - sp.diff(tp, t_s, 2) * tp / sp.diff(tp, t_s)**2))
# Check de Sitter tau'(t) = -1/(H t) and coasting tau'(t) = exp(H t)
tp_dS = -1 / (H * t_s)
tp_coast = sp.exp(H * t_s)
symcheck("de Sitter q = -1", sp.simplify(1 - sp.diff(tp_dS, t_s, 2) * tp_dS / sp.diff(tp_dS, t_s)**2) + 1)
symcheck("coasting q = 0", sp.simplify(1 - sp.diff(tp_coast, t_s, 2) * tp_coast / sp.diff(tp_coast, t_s)**2))
# Differential proper-time dilation dtau_o = (1+z) dtau_e and exact flat de Sitter two-pulse interval
P_rest, dv_s, tp_o_s, tp_e_s = sp.symbols("P_rest dv_s tp_o_s tp_e_s", positive=True)
dt_emit = P_rest / tp_e_s
P_obs_s = tp_o_s * dt_emit
z_weyl_s = tp_o_s / tp_e_s - 1
# Flat de Sitter (a_o=1, a_e=1/500000, exp(-H P)=1-1e-6): exact conformal interval match yields H Q = ln 2 != 0.5
emission_span = sp.integrate(sp.exp(-t_s), (t_s, -sp.log(500000), -sp.log(500000) - sp.log(1 - sp.Rational(1, 10**6))))
reception_span = sp.integrate(sp.exp(-t_s), (t_s, 0, sp.log(2)))
symcheck("differential period dilation and exact flat de Sitter two-pulse interval",
         [P_obs_s - (1 + z_weyl_s) * P_rest, reception_span - emission_span])
half_split = dv_s / (2 * c)
doppler_red = sp.sqrt((1 + half_split) / (1 - half_split))
doppler_blue = 1 / doppler_red
z_plus = (1 + z_weyl_s) * doppler_red - 1
z_minus = (1 + z_weyl_s) * doppler_blue - 1
normalized_split = (z_plus - z_minus) / (1 + z_weyl_s)
# General inclined rotating disk: total rest-frame speed v_rot and line-of-sight split dv
v_rot_s = sp.Symbol("v_rot_s", positive=True)
gamma_rot = 1 / sp.sqrt(1 - v_rot_s**2 / c**2)
z_plus_inc = (1 + z_weyl_s) * gamma_rot * (1 + half_split) - 1
z_minus_inc = (1 + z_weyl_s) * gamma_rot * (1 - half_split) - 1
inclined_gen = (z_plus_inc - z_minus_inc) / (1 + z_weyl_s)
# Symbolic (-,+,+,+) four-velocity contraction for arbitrary line-of-sight speed l <= v_rot
los_s = sp.Symbol("los_s", positive=True)
trans_s = sp.sqrt(v_rot_s**2 - los_s**2)
eta4_d = sp.diag(-1, 1, 1, 1)
k_null = sp.Matrix([1, 0, 0, 1])
u_rec_s = gamma_rot * sp.Matrix([1, trans_s / c, 0, -los_s / c])
u_app_s = gamma_rot * sp.Matrix([1, -trans_s / c, 0, los_s / c])
inclined_contract_gen = ((-(k_null.T * eta4_d * u_rec_s)[0]) - (-(k_null.T * eta4_d * u_app_s)[0])).subs(los_s, dv_s / 2)
# Concrete (-,+,+,+) four-velocity contraction at v_rot = 4c/5, dv/(2c) = 10^-6 (gamma = 5/3)
los_w = sp.Rational(1, 10**6)
trans_w = sp.sqrt(sp.Rational(16, 25) - los_w**2)
gamma_w = 1 / sp.sqrt(1 - trans_w**2 - los_w**2)
u_rec = gamma_w * sp.Matrix([1, trans_w, 0, -los_w])
u_app = gamma_w * sp.Matrix([1, -trans_w, 0, los_w])
inclined_split = (-(k_null.T * eta4_d * u_rec)[0]) - (-(k_null.T * eta4_d * u_app)[0])
symcheck("nonrelativistic disk skew, exact gamma(v_rot) remainder, and inclined witness",
         [sp.diff(normalized_split, dv_s).subs(dv_s, 0) - 1 / c,
          sp.diff(normalized_split, dv_s, 3).subs(dv_s, 0) - sp.Rational(3, 4) / c**3,
          normalized_split.subs(dv_s, 10 * c / 13) - sp.Rational(5, 6),
          (u_rec_s.T * eta4_d * u_rec_s)[0] + 1,
          (u_app_s.T * eta4_d * u_app_s)[0] + 1,
          (k_null.T * eta4_d * k_null)[0],
          inclined_contract_gen - gamma_rot * dv_s / c,
          inclined_gen - inclined_contract_gen,
          sp.diff(inclined_contract_gen / (dv_s / c), v_rot_s, 2).subs(v_rot_s, 0) - 1 / c**2,
          inclined_split - sp.Rational(1, 300000)])
mutant("wrong sign in q gives +1 for de Sitter", sp.simplify(-1 + sp.diff(tp_dS, t_s, 2) * tp_dS / sp.diff(tp_dS, t_s)**2) + 1)

# eq:weyl_momentum_redshift (sgm_horizons.tex L842)
# States: Free-particle momentum redshift gamma v ~ 1/tau' and matter temperature T_matter ~ 1/tau'^2.
# Derived from: eq:weyl_flrw_metric
# Test: Derive canonical momentum p = dL/dv from L = -m tau' c0^2 sqrt(1 - v^2/c0^2) and check scaling.
# Mutant: Omitting tau' from rest mass gives constant gamma v (no redshift).
eq("eq:weyl_momentum_redshift", 842, "Free-particle momentum redshift from Weyl action")
v_s = sp.Symbol("v_s", positive=True)
L_free = -m * tp * c0_s**2 * sp.sqrt(1 - v_s**2 / c0_s**2)
p_can = sp.simplify(sp.diff(L_free, v_s))
gam_s = 1 / sp.sqrt(1 - v_s**2 / c0_s**2)
symcheck("p_can = m tau' gamma v", p_can - m * tp * gam_s * v_s)
# With p_can = p0 constant, physical momentum p_phys = p_can / tau' = m gamma v scales as 1/tau'
p0_s = sp.Symbol("p0_s", positive=True)
symcheck("p_phys = p0 / tau'", (p0_s / tp) * tp - p0_s)
mutant("dropping tau' eliminates redshift", sp.simplify(sp.diff(-m * c0_s**2 * sp.sqrt(1 - v_s**2 / c0_s**2), v_s)) - m * tp * gam_s * v_s, at={tp: 2, c0_s: 2, v_s: 1})

# eq:propagation_deceleration (sgm_horizons.tex L848)
# States: Propagation-deceleration gauge dc/dtau = -c H, dc/dr = -H, Unruh-Davies T_U(c0 H0) = T_GH.
# Derived from: eq:weyl_observables, Unruh1976Notes, Gibbons1977Cosmological
# Test: Differentiate c(tau) = c0 / tau'(t) via d/dtau = (1/tau') d/dt.
# Mutant: Missing minus sign gives +H instead of -H.
eq("eq:propagation_deceleration", 848, "Propagation-deceleration gauge dc/dr = -H and T_U = T_GH")
c_tau = c0_s / tp
dc_dtau = sp.simplify(sp.diff(c_tau, t_s) / tp)
symcheck("dc/dtau = -c(tau) H(tau)", dc_dtau + c_tau * H_weyl)
symcheck("dc/dr = (1/c) dc/dtau = -H(tau)", sp.simplify(dc_dtau / c_tau + H_weyl))
symcheck("Unruh-Davies T_U(c0 H) = T_GH", hbar * (c0_s * H) / (2 * sp.pi * kB * c0_s) - TGH)
# Verify unconditional Section 5 differential 2 H_0 ranging exclusions (Planck 2018: 153-861x; [67.36, 73.04]: 153-934x)
YR_S = 365.25 * 86400.0
two_H0_p18_yr = 2.0 * H0_p18 * YR_S
two_H0_sh_yr = 2.0 * (73.04 * 1000.0 / MPC_M) * YR_S
check("2 H_0(Planck18) [yr^-1]", two_H0_p18_yr, 1.3778e-10, tol=1e-3)
check("2 H_0(Planck18) / LLR (9e-13/yr) = 153x", two_H0_p18_yr / 9e-13, 153.1, tol=2e-3)
check("2 H_0(Planck18) / Mars (1.6e-13/yr) = 861x", two_H0_p18_yr / 1.6e-13, 861.1, tol=2e-3)
check("2 H_0(SH0ES) / Mars (1.6e-13/yr) = 934x", two_H0_sh_yr / 1.6e-13, 933.7, tol=2e-3)
mutant("wrong sign +H", sp.simplify(dc_dtau / c_tau - H_weyl), at={tp: sp.exp(t_s)})

# eq:weyl_q_derivation (sgm_horizons.tex L861)
# States: Explicit derivative identity dH/dtau = (tau''' tau' - 2 tau''^2)/tau'^4.
# Derived from: eq:weyl_observables
# Test: Direct symbolic differentiation check.
# Mutant: Wrong coefficient -1 instead of -2 in numerator.
eq("eq:weyl_q_derivation", 861, "Explicit dH/dtau derivative chain")
symcheck("dH/dtau explicit", dH_dtau - (sp.diff(tp, t_s, 2) * tp - 2 * sp.diff(tp, t_s)**2) / tp**4)
mutant("wrong coeff -1 in dH/dtau", dH_dtau - (sp.diff(tp, t_s, 2) * tp - sp.diff(tp, t_s)**2) / tp**4, at={tp: sp.exp(t_s)})

# eq:weyl_drift_age (sgm_horizons.tex L878)
# States: Exact Sandage-Loeb redshift drift dz/dt_o = (1+z)[tau''(t_o)/tau'(t_o) - tau''(t_e)/tau'(t_e)] <=> dz/dtau_o = (1+z) H_0 - H(z), and proper lookback time tau(0)-tau(z).
# Derived from: eq:weyl_observables, Sandage1962Change, Loeb1998Direct
# Test: Differentiate ln(1+z) = ln tau'(t_o) - ln tau'(t_e) with dt_e = dt_o, check coasting zero drift/finite age and de Sitter drift = z H_0 & finite lookback ln(1+z)/H.
# Mutant: Adding instead of subtracting the emission-epoch rate breaks zero drift for coasting.
eq("eq:weyl_drift_age", 878, "Sandage-Loeb redshift drift, proper lookback time, and reading-vs-history separation")
tpo_s, tpe_s, tppo_s, tppe_s = sp.symbols("tpo_s tpe_s tppo_s tppe_s", positive=True)
z_sl = tpo_s / tpe_s - 1
H_o_sl = tppo_s / tpo_s**2
H_e_sl = tppe_s / tpe_s**2
dz_dto = (1 + z_sl) * (tppo_s / tpo_s - tppe_s / tpe_s)
# At present normalization tau'(t_o) = 1: dz/dt_o = dz/dtau_o = (1+z) H_0 - H(z)
symcheck("Sandage-Loeb dz/dt_o = (1+z) H_0 - H(z) at tau'(t_o)=1",
         sp.simplify(dz_dto.subs(tpo_s, 1) - ((1 + z_sl.subs(tpo_s, 1)) * H_o_sl.subs(tpo_s, 1) - H_e_sl)))
# Coasting tau'(t) = exp(H t): d ln tau' / dt = H (constant) => dz/dt_o = 0 identically
t_o_s, t_e_s = sp.symbols("t_o_s t_e_s", real=True)
ln_rate_coast_o = sp.diff(sp.log(sp.exp(H * t_o_s)), t_o_s)
ln_rate_coast_e = sp.diff(sp.log(sp.exp(H * t_e_s)), t_e_s)
symcheck("coasting history has identically zero redshift drift", ln_rate_coast_o - ln_rate_coast_e)
# de Sitter tau'(t) = -1/(H t) (t < 0): H(z) = H_0 => dz/dtau_o = z H_0, finite lookback ln(1+z)/H; coasting finite age 1/(H(1+z))
zp_age = sp.Dummy("zprime", nonnegative=True)
ds_lookback = sp.integrate(1 / (H * (1 + zp_age)), (zp_age, 0, z_s))
coast_age = sp.integrate(1 / (H * (1 + zp_age)**2), (zp_age, z_s, sp.oo))
symcheck("de Sitter drift, finite lookback, and coasting finite age", [
    (1 + z_s) * H - H - z_s * H,
    sp.expand_log(ds_lookback, force=True) - sp.log(1 + z_s) / H,
    sp.simplify(coast_age - 1 / (H * (1 + z_s))),
])
# 3D conformal Ricci scalar R^(3) = -4 Omega^(-3) Laplacian(Omega) + 2 Omega^(-4) |grad Omega|^2 on h_ij = Omega^2 delta_ij:
# (a) purely temporal Omega = tau'(t) has R^(3) = 0; (b) isotropic k = +/-1 slice Omega(r) = a/(1 + k r^2/4) has R^(3) = 6 k / a^2 != 0
r_iso_s, k_curv_s, a_sl_s = sp.symbols("r_iso_s k_curv_s a_sl_s", real=True, positive=True)
k_s_real = sp.Symbol("k_s_real", real=True)
Om_curv = a_sl_s / (1 + k_s_real * r_iso_s**2 / 4)
lap_Om = sp.simplify(sp.diff(r_iso_s**2 * sp.diff(Om_curv, r_iso_s), r_iso_s) / r_iso_s**2)
R3_curv = sp.simplify(-4 * lap_Om / Om_curv**3 + 2 * sp.diff(Om_curv, r_iso_s)**2 / Om_curv**4)
symcheck("curved isotropic 3-slice Omega = a/(1 + k r^2/4) gives R^(3) = 6 k / a^2", R3_curv - 6 * k_s_real / a_sl_s**2)
symcheck("purely temporal conformal 3-slice (k = 0) gives R^(3) = 0", R3_curv.subs(k_s_real, 0))
mutant("wrong plus sign in Sandage-Loeb breaks coasting null drift", ln_rate_coast_o + ln_rate_coast_e)

# eq:conformal_friedmann_clock (sgm_horizons.tex L884)
# States: Conformal-frame flat Friedmann clock-rate ODE (tau'')^2 = (8 pi G / 3)(rho_{r,0} + rho_{m,0} tau') + (Lambda c_0^2 / 3) (tau')^4.
# Derived from: eq:weyl_observables, Flanagan2004Conformal, Faraoni2007Pseudoissue, Wetterich2014Eternal
# Test: Multiply H^2 = (tau''/tau'^2)^2 = (8 pi G/3)(rho_{r,0} tau'^-4 + rho_{m,0} tau'^-3) + Lambda c_0^2 / 3 by tau'^4; verify pure-Lambda de Sitter solution tau' = -1/(H t).
# Mutant: Wrong power tau'^2 instead of tau'^4 for the Lambda term breaks de Sitter closure.
eq("eq:conformal_friedmann_clock", 884, "Conformal-frame Friedmann clock-rate ODE and quartic Lambda map")
rhor0_s, rhom0_s, Lam_s = sp.symbols("rhor0_s rhom0_s Lam_s", positive=True)
tpp_sym = sp.Symbol("tpp_sym", positive=True)
fried_atomic = (tpp_sym / tp**2)**2 - (8 * sp.pi * G / 3 * (rhor0_s / tp**4 + rhom0_s / tp**3) + Lam_s * c0_s**2 / 3)
fried_conf = tpp_sym**2 - (8 * sp.pi * G / 3 * (rhor0_s + rhom0_s * tp) + Lam_s * c0_s**2 / 3 * tp**4)
symcheck("conformal Friedmann = tau'^4 * atomic Friedmann", sp.simplify(tp**4 * fried_atomic - fried_conf))
# Verify pure-Lambda de Sitter solution tau'(t) = -1/(H t) with Lambda = 3 H^2 / c0^2
symcheck("pure-Lambda de Sitter solves conformal Friedmann",
         sp.simplify(sp.diff(tp_dS, t_s)**2 - (3 * H**2 / c0_s**2) * c0_s**2 / 3 * tp_dS**4))
mutant("wrong tau'^2 power fails de Sitter closure",
       sp.simplify(sp.diff(tp_dS, t_s)**2 - (3 * H**2 / c0_s**2) * c0_s**2 / 3 * tp_dS**2), at={H: 1, t_s: -2})

# eq:horizon_bl_first_law (sgm_horizons.tex L893)
# States: Horizon Bekenstein-Landauer break-even ODE dU_cell/dtau = hbar H^2 - H U_cell => U_cell* = hbar H = T_GH S_min, U_tot* = S_BH T_GH = (hbar H / 2)(R_H/l_P)^2 = c^5/(2 G H) = M_H c^2 (= (1/2) N_holo^3 hbar H_0* under H1).
# Derived from: eq:kugelblitz_hubble_bridge, eq:hubble_planck_power, eq:vacuum_catastrophe_N3
# Test: Verify cell fixed point, total horizon first law, and N_holo^3 identity from qci.tex.
# Mutant: Wrong factor 1/4 instead of 1/2 in (hbar H / 2)(R_H/l_P)^2 breaks M_H c^2 match.
eq("eq:horizon_bl_first_law", 893, "Horizon-scale Bekenstein-Landauer equilibrium and integrated horizon first law")
U_cell_star = hbar * H
symcheck("cell BL ODE stationary at U_cell* = hbar H", hbar * H**2 - H * U_cell_star)
symcheck("U_cell* = T_GH S_min", U_cell_star - TGH * (2 * sp.pi * kB))
N_cells_sym = sp.Rational(1, 2) * (RH / lP)**2
SBH_H_sym = sp.pi * kB * (RH / lP)**2
MH_sym = c**3 / (2 * G * H)
symcheck("U_tot* = N_cells U_cell* = S_BH T_GH", N_cells_sym * U_cell_star - SBH_H_sym * TGH)
symcheck("S_BH T_GH = (hbar H / 2)(R_H / l_P)^2", SBH_H_sym * TGH - (hbar * H / 2) * (RH / lP)**2)
symcheck("S_BH T_GH = c^5 / (2 G H) = M_H c^2", SBH_H_sym * TGH - MH_sym * c**2)
# Under Hypothesis H1: R_H / l_P = N_holo^(3/2) => S_BH T_GH = pi N^3 kB * (hbar H / (2 pi kB)) = (1/2) N^3 hbar H
N_h_sym = sp.Symbol("N_h_sym", positive=True)
symcheck("H1 N_holo^3 first law: pi N^3 kB * (hbar H / (2 pi kB)) = (1/2) N^3 hbar H",
         (sp.pi * N_h_sym**3 * kB) * (hbar * H / (2 * sp.pi * kB)) - sp.Rational(1, 2) * N_h_sym**3 * hbar * H)
mutant("wrong factor 1/4 breaks M_H c^2", (hbar * H / 4) * (RH / lP)**2 - MH_sym * c**2)

# eq:bulk_relaxation_firas (sgm_horizons.tex L904)
# States: Exact volume-consistent comoving bulk-erasure relaxation U_gamma(tau) = U_gamma* + (U_gamma(tau_0) - U_gamma*)/a(tau), T(z)^4 = T_0^4 (1+z)^3 [f + (1-f)(1+z)], Noterdaeme CO bound f < 0.288, COBE/FIRAS 253-527x exclusion.
# Derived from: eq:weyl_observables, eq:horizon_bl_first_law, Noterdaeme2011Evolution, Fixsen1996Spectrum
# Test: Verify exact ODE integration for arbitrary a(tau), H-cancellation, T_{*,0}, f, Noterdaeme 5-point chi^2, and FIRAS ratio.
# Mutant: Wrong (1+z)^2 prefactor instead of (1+z)^3 fails adiabatic T(z) = T_0(1+z) at f = 0.
eq("eq:bulk_relaxation_firas", 904, "Volume-consistent bulk Landauer relaxation ODE and COBE/FIRAS audit")
a_fn = sp.Function("a_fn", positive=True)(t_s)
U_star_s, U_0_s, f_s, T0_s, Ne_s, th_bit_s = sp.symbols("U_star_s U_0_s f_s T0_s Ne_s th_bit_s", positive=True)
U_sol = U_star_s + (U_0_s - U_star_s) / a_fn
H_fn = sp.diff(a_fn, t_s) / a_fn
symcheck("exact ODE dU_gamma/dtau = H U_gamma* - H U_gamma for arbitrary a(tau)",
         sp.simplify(sp.diff(U_sol, t_s) - (H_fn * U_star_s - H_fn * U_sol)))
# Verify H cancels identically from U_gamma* = P_waste / H = N_e (2 m_e c^2 / (hbar theta_bit)) (hbar H / (2 pi)) ln 2 / H
P_waste_sym = Ne_s * (2 * m * c**2 / (hbar * th_bit_s)) * (hbar * H / (2 * sp.pi)) * sp.log(2)
symcheck("H cancels identically from U_gamma* = P_waste / H",
         sp.simplify(P_waste_sym / H - Ne_s * m * c**2 * sp.log(2) / (sp.pi * th_bit_s)))
# Verify T(z)^4 scaling from u_gamma(z) = U_sol / (V0 a^3) with a = 1/(1+z), f = U_star / U_0
u_ratio_z = sp.simplify((U_sol.subs(a_fn, 1 / (1 + z_s)) / (1 / (1 + z_s))**3) / U_0_s).subs(U_star_s, f_s * U_0_s)
symcheck("T(z)^4 / T_0^4 = (1+z)^3 [f + (1-f)(1+z)]",
         sp.simplify(u_ratio_z - (1 + z_s)**3 * (f_s + (1 - f_s) * (1 + z_s))))
# Numerical checks: T_{*,0}, f, FIRAS exclusion (253-527x), and Noterdaeme et al. (2011) 5-pt CO chi^2
T0_cmb = 2.7255
a_rad_val = math.pi**2 * KB_SI**4 / (15.0 * HBAR_SI**3 * C_SI**3)
u_cmb0 = a_rad_val * T0_cmb**4
n_e_p18 = (0.0493 * (3.0 * H0_p18**2 / (8.0 * math.pi * G_SI)) / M_P) * (1.0 - 0.245 / 2.0)
H0_star_si = 68.7505 * 1000.0 / MPC_M
n_e_star = (0.0493 * (3.0 * H0_star_si**2 / (8.0 * math.pi * G_SI)) / M_P) * (1.0 - 0.245 / 2.0)
u_star_low = n_e_p18 * M_E * C_SI**2 * math.log(2.0) / (2.0 * math.pi**2)
u_star_high = n_e_star * M_E * C_SI**2 * math.log(2.0) / (math.pi**2)
T_star_low = (u_star_low / a_rad_val)**0.25
T_star_high = (u_star_high / a_rad_val)**0.25
f_low = u_star_low / u_cmb0
f_high = u_star_high / u_cmb0
check("T_{*,0} low (Planck 2018, theta=2pi) [K]", T_star_low, 0.9567, tol=1e-3)
check("T_{*,0} high (H0*, theta=pi) [K]", T_star_high, 1.1494, tol=1e-3)
check("f_low / 6e-5 (COBE/FIRAS exclusion low)", f_low / 6e-5, 253.0, tol=5e-3)
check("f_high / 6e-5 (COBE/FIRAS exclusion high)", f_high / 6e-5, 527.1, tol=5e-3)
noterdaeme_pts = [(1.7293, 7.5, 1.6, 1.2), (1.7738, 7.8, 0.7, 0.6), (2.0377, 8.6, 1.1, 1.0), (2.4184, 9.15, 0.7, 0.7), (2.6896, 10.5, 0.8, 0.6)]
def _noterdaeme_chi2(f_val):
    tot = 0.0
    for z_i, T_i, ep_i, em_i in noterdaeme_pts:
        Tp = T0_cmb * ((1.0 + z_i)**3 * (f_val + (1.0 - f_val) * (1.0 + z_i)))**0.25
        tot += ((Tp - T_i) / (ep_i if Tp > T_i else em_i))**2
    return tot
check("Noterdaeme 5-pt CO chi^2(f=0)", _noterdaeme_chi2(0.0), 0.870, tol=5e-3)
check("Noterdaeme 5-pt CO chi^2(f=1) excludes saturation", _noterdaeme_chi2(1.0), 57.95, tol=5e-3)
boolcheck("Noterdaeme 2-sigma bound f < 0.288 (Delta chi^2 = 4)", _noterdaeme_chi2(0.2876) - _noterdaeme_chi2(0.0) < 4.01 and _noterdaeme_chi2(0.288) - _noterdaeme_chi2(0.0) > 4.0)
mutant("wrong (1+z)^2 factor breaks adiabatic limit at f=0", (1 + z_s)**2 * (0 + (1 - 0) * (1 + z_s)) - (1 + z_s)**4)


# ============================================================================
part("SECTION 6: THERMODYNAMIC, INFORMATION-FLUX & MULTI-PARTICLE RADIATIVE BOUNDARY")
# ============================================================================

# eq:reeb_wolf_boundary (sgm_horizons.tex L938)
# States: Exact Reeb-Wolf finite-size Landauer equality beta Delta Q_B = -Delta S_A + I(A':B') + D(rho_B' || rho_B).
# Derived from: Landauer1961Irreversibility, ArakiLieb1970, ReebWolf2014Improved
# Test: Exact numerical verification on an explicit 2-qubit unitary swap/partial-swap with Gibbs bath.
# Mutant: Flip sign of -Delta S_A -> +Delta S_A violates equality on non-trivial erasure.
eq("eq:reeb_wolf_boundary", 938, "Exact Reeb-Wolf Landauer equality on concrete 2-qubit unitary")
def vN_entropy(rho):
    if _has_masked(rho):
        raise ValueError("density matrix must not contain masked values")
    arr = np.asarray(rho)
    if arr.dtype.kind not in "fiuc":
        raise ValueError("density matrix must be a real or complex numeric array")
    if arr.size == 0 or arr.ndim != 2 or arr.shape[0] != arr.shape[1] or not np.all(np.isfinite(arr)):
        raise ValueError("empty, non-square, or non-finite density matrix")
    if arr.dtype.kind in "iu":
        if not np.array_equal(arr, arr.T):
            raise ValueError("non-Hermitian density matrix")
    elif not np.allclose(arr, arr.conj().T, rtol=0, atol=1e-13):
        raise ValueError("non-Hermitian density matrix")
    if not np.isclose(np.trace(arr, dtype=np.result_type(arr.dtype, np.float64)), 1.0, rtol=0, atol=1e-13):
        raise ValueError("unnormalized density matrix")
    work = arr.astype(np.complex128 if arr.dtype.kind == "c" else np.float64, copy=False)
    if not np.all(np.isfinite(work)):
        raise ValueError("density matrix overflows float64/complex128 eigensolver")
    evs = np.linalg.eigvalsh(work)
    if evs.size == 0 or not np.all(np.isfinite(evs)):
        raise ValueError("empty or non-finite eigenvalues")
    if np.any(evs < -32 * np.finfo(float).eps):
        raise ValueError("density matrix has a negative eigenvalue")
    pos = evs[evs > 0]
    return float(-np.dot(pos, np.log(pos)))

def rel_entropy(rho, sig):
    # All Gibbs references in this finite-temperature experiment are faithful.
    if _has_masked(rho) or _has_masked(sig):
        raise ValueError("density matrices must not contain masked values")
    arr_r = np.asarray(rho)
    arr_s = np.asarray(sig)
    if arr_r.dtype.kind not in "fiuc" or arr_s.dtype.kind not in "fiuc":
        raise ValueError("density matrices must be real or complex numeric arrays")
    if arr_s.size == 0 or arr_s.ndim != 2 or arr_s.shape[0] != arr_s.shape[1] or not np.all(np.isfinite(arr_s)):
        raise ValueError("empty, non-square, or non-finite reference")
    if arr_r.shape != arr_s.shape or not np.all(np.isfinite(arr_r)):
        raise ValueError("mismatched or non-finite density matrix")
    vN_entropy(arr_s)
    ent_r = vN_entropy(arr_r)
    if np.array_equal(arr_s, np.diag(np.diag(arr_s))):
        dtype = np.result_type(arr_r.real.dtype, arr_s.real.dtype, np.float64)
        reference = np.diag(arr_s).real.astype(dtype, copy=False)
        if np.any(reference <= 0):
            raise ValueError("relative entropy helper requires a faithful Gibbs reference")
        weights = np.diag(arr_r).real.astype(dtype, copy=False)
        return float(-ent_r - np.dot(weights, np.log(reference)))
    work_s = arr_s.astype(np.complex128 if arr_s.dtype.kind == "c" else np.float64, copy=False)
    work_r = arr_r.astype(np.complex128 if arr_r.dtype.kind == "c" else np.float64, copy=False)
    w_s, v_s = np.linalg.eigh(work_s)
    if w_s.size == 0 or not np.all(np.isfinite(w_s)) or np.any(w_s <= 0):
        raise ValueError("strictly positive reference spectrum unresolved at eigensolver precision")
    weights = np.real(np.diag(v_s.conj().T @ work_r @ v_s))
    return float(-ent_r - np.dot(weights, np.log(w_s)))

beta_num = 1.7
H_B = np.diag([0.0, 1.0])
Z_B = float(np.trace(linalg.expm(-beta_num * H_B)))
rho_B_i = linalg.expm(-beta_num * H_B) / Z_B
rho_A_i = np.diag([0.5, 0.5])  # maximally mixed 1-bit register to be partially erased
rho_AB_i = np.kron(rho_A_i, rho_B_i)
# Partial SWAP unitary U(theta) = cos(theta) I + i sin(theta) SWAP
SWAP = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=complex)
theta_sw = 1.15
U_AB = math.cos(theta_sw) * np.eye(4) + 1j * math.sin(theta_sw) * SWAP
rho_AB_f = U_AB @ rho_AB_i @ U_AB.conj().T
# Partial traces
rho_A_f = np.trace(rho_AB_f.reshape(2, 2, 2, 2), axis1=1, axis2=3)
rho_B_f = np.trace(rho_AB_f.reshape(2, 2, 2, 2), axis1=0, axis2=2)
dS_A = vN_entropy(rho_A_f) - vN_entropy(rho_A_i)
dS_B = vN_entropy(rho_B_f) - vN_entropy(rho_B_i)
I_AB_f = vN_entropy(rho_A_f) + vN_entropy(rho_B_f) - vN_entropy(rho_AB_f)
D_B = rel_entropy(rho_B_f, rho_B_i)
dQ_B = float(np.real(np.trace(H_B @ (rho_B_f - rho_B_i))))
check("global unitarity S(AB_f) = S(AB_i)", vN_entropy(rho_AB_f), vN_entropy(rho_AB_i), tol=1e-13)
check("Delta S_A + Delta S_B = I(A':B')", dS_A + dS_B, I_AB_f, tol=1e-13)
check("Reeb-Wolf beta Delta Q_B = -Delta S_A + I + D", beta_num * dQ_B, -dS_A + I_AB_f + D_B, tol=1e-13)
boolcheck("erasure regime dS_A < 0 forces beta dQ_B >= -dS_A > 0", dS_A < -0.1 and beta_num * dQ_B >= -dS_A)
numutant("flipped sign +dS_A breaks Reeb-Wolf", beta_num * dQ_B, +dS_A + I_AB_f + D_B, tol=1e-2)

# eq:isentropic_redshift (sgm_horizons.tex L950)
# States: Free-streaming blackbody photon entropy S_gamma = (4/3) a_rad T^3 V is strictly invariant (dS_gamma/dt = 0).
# Derived from: eq:weyl_flrw_metric, Fixsen1996Spectrum
# Test: Differentiate S_gamma(t) with T(t) = T0/tau'(t), V(t) = V0 tau'(t)^3, and check s/n = 2 pi^4/(45 zeta(3)).
# Mutant: T ~ 1/tau'^2 (non-adiabatic cooling) fails dS/dt = 0.
eq("eq:isentropic_redshift", 950, "Strict isentropicity of free-streaming cosmological redshift")
T0_s, V0_s, arad_s = sp.symbols("T0_s V0_s arad_s", positive=True)
S_gam = sp.Rational(4, 3) * arad_s * (T0_s / tp)**3 * (V0_s * tp**3)
symcheck("dS_gamma/dt = 0", sp.diff(S_gam, t_s))
# Verify entropy per photon: s_gam / n_gam = [(4 pi^2/45) (kT/(hbar c))^3] / [(2 zeta(3)/pi^2) (kT/(hbar c))^3]
symcheck("s_gam/(k_B n_gam) = 2 pi^4 / (45 zeta(3))", (4 * sp.pi**2 / 45) / (2 * sp.zeta(3) / sp.pi**2) - 2 * sp.pi**4 / (45 * sp.zeta(3)))
check("COBE/FIRAS 4|y| ceiling", 4 * 1.5e-5, 6e-5, tol=1e-14)
check("COBE/FIRAS equiv blackbody temp [K]", 2.7255 * (6e-5) ** 0.25, 0.24, tol=1e-2)
mutant("wrong scaling T ~ 1/tau'^2 violates isentropicity", sp.diff(sp.Rational(4, 3) * arad_s * (T0_s / tp**2)**3 * (V0_s * tp**3), t_s), at={tp: sp.exp(t_s)})

# eq:landauer_content_indep (sgm_horizons.tex L968)
# States: Merged-bijection SBNI coproduct and content-independent Landauer optimum Q_bar/(k_B T) = -Delta S_A + chi_fib + D(rho_B_bar || rho_B_i) -> Q(x) = k_B T ln m_y.
# Derived from: eq:reeb_wolf_boundary, Turgut2009Entropies, ReebWolf2014Improved
# Test: Explicit finite-set SBNI coproduct check, exact eq:landauer_content_indep decomposition with chi_fib > 0 on a faithful 384-level infinite Gibbs isometry, exact 96x96 unitary swap ladder, and finite-bath near-perfect reset U_n verifying uniform-in-d_B Araki-Lieb/Fannes/Gibbs bounds (ln Z_{n,y} <= e_n, decomp_err <= e_n) despite full-rank non-orthogonal bath outputs.
# Mutant: Biased initial bath weight q_1 = 0.75 strictly exceeds Landauer minimum and leaks input content into Q(x).
eq("eq:landauer_content_indep", 968, "Merged-bijection SBNI coproduct and content-independent Landauer optimum")
# (i) Coproduct SBNI check on X1={0,1}, X2={2,3}, Y={a,b}
f1_map = {0: "a", 1: "b"}
f2_map = {2: "a", 3: "b"}
h_coprod = {**f1_map, **f2_map}
boolcheck("coproduct h is surjective onto Y", set(h_coprod.values()) == {"a", "b"})
boolcheck("coproduct h is non-injective (|X1 u X2| > |Y|)", len(h_coprod) > len(set(h_coprod.values())))
# (ia) Gibbs bath with p(n)=2^(-1-n), beta E(n)=n ln(2), n=0,1,...
# V0|n>=|2n>, V1|n>=|2n+1>, V2=I. The exact model has orthogonal
# isometric images within fiber {0,1}. Sum its first 384 output levels.
# Omitted probability in each image is <= 2^-192, and its first
# moment is <= 387 * 2^-192. Both are below floating-point precision here.
level = np.arange(384)
gibbs = np.exp2(-1.0 - level)
conditional = np.zeros((3, len(level)))
conditional[0, ::2] = gibbs[:192]
conditional[1, 1::2] = gibbs[:192]
conditional[2] = gibbs
fiber = (conditional[0] + conditional[1]) / 2
mean_bath = conditional.mean(axis=0)
def diagonal_D(p, q):
    if _has_masked(p) or _has_masked(q):
        raise ValueError("probability vectors must not contain masked values")
    p_arr, q_arr = np.asarray(p), np.asarray(q)
    if p_arr.dtype.kind not in "fiu" or q_arr.dtype.kind not in "fiu":
        raise ValueError("probability vectors must be real numeric arrays")
    dtype = np.result_type(p_arr.dtype, q_arr.dtype, np.float64)
    p_arr, q_arr = p_arr.astype(dtype, copy=False), q_arr.astype(dtype, copy=False)
    if p_arr.ndim != 1 or p_arr.shape != q_arr.shape or p_arr.size == 0:
        raise ValueError("invalid probability vector shape")
    for vec in (p_arr, q_arr):
        if not np.all(np.isfinite(vec)) or np.any(vec < 0) or not np.isclose(vec.sum(), 1.0, rtol=0, atol=1e-13):
            raise ValueError("invalid probability vector")
    occupied = p_arr > 0
    if np.any(q_arr[occupied] == 0):
        raise ValueError("reference has zero weight on occupied support")
    p, q = p_arr, q_arr
    return float(np.dot(p[occupied], np.log(p[occupied]) - np.log(q[occupied])))
chi_fib_iso = (2 * diagonal_D(fiber, mean_bath) + diagonal_D(gibbs, mean_bath)) / 3
D_Bbar_iso = diagonal_D(mean_bath, gibbs)
Q_bar_iso = np.dot(mean_bath - gibbs, level * math.log(2))
neg_dSA_iso = 2 * math.log(2) / 3
boolcheck("distinct output-fiber mixtures have positive Holevo information", chi_fib_iso > 0.05)
check("eq:landauer_content_indep physical isometries: heat equals logical loss plus both penalties",
      Q_bar_iso, neg_dSA_iso + chi_fib_iso + D_Bbar_iso, tol=1e-13)
# (ib) Finite-bath near-perfect reset unitary U_n = cos(1/n) SWAP + i sin(1/n) I (d_A = d_B = 2):
# proves orthogonal bath-support projectors fail (both rho_B^(f)(x) are full-rank), while the uniform-in-d_B
# Araki-Lieb + Audenaert-Fannes + Gibbs-variational bounds ln Z_{n,y} <= e_n and |decomp_err| <= e_n hold strictly.
for n_rst in (8, 32, 128):
    U_n = math.cos(1.0 / n_rst) * SWAP + 1j * math.sin(1.0 / n_rst) * np.eye(4, dtype=complex)
    check(f"U_n (n={n_rst}) strictly unitary",
          float(np.linalg.norm(U_n.conj().T @ U_n - np.eye(4))), 0.0, tol=1e-13, scale=1.0)
    rho_Bn_i = np.diag([1.0 - 1.0 / n_rst, 1.0 / n_rst]).astype(complex)
    H_Bn = np.diag([-math.log(1.0 - 1.0 / n_rst), -math.log(1.0 / n_rst)])
    proj0 = np.diag([1.0, 0.0]).astype(complex)
    eps_list = []
    Qn_list = []
    rho_Bn_f_list = []
    min_ev_list = []
    for x_bit in (0, 1):
        rho_Ax = np.zeros((2, 2), dtype=complex)
        rho_Ax[x_bit, x_bit] = 1.0
        rho_AB_nf = U_n @ np.kron(rho_Ax, rho_Bn_i) @ U_n.conj().T
        rho_An_f = np.trace(rho_AB_nf.reshape(2, 2, 2, 2), axis1=1, axis2=3)
        rho_Bn_f = np.trace(rho_AB_nf.reshape(2, 2, 2, 2), axis1=0, axis2=2)
        eps_x = 0.5 * float(np.sum(np.linalg.svd(rho_An_f - proj0, compute_uv=False)))
        eps_list.append(eps_x)
        rho_Bn_f_list.append(rho_Bn_f)
        min_ev_list.append(float(np.min(np.linalg.eigvalsh(rho_Bn_f))))
        Qn_list.append(float(np.real(np.trace(H_Bn @ (rho_Bn_f - rho_Bn_i)))))
    eps_n = max(eps_list)
    e_n = -(eps_n * math.log(eps_n) + (1.0 - eps_n) * math.log(1.0 - eps_n))  # d_A = 2 => ln(d_A - 1) = 0
    ln_Zn = math.log(math.exp(-Qn_list[0]) + math.exp(-Qn_list[1]))
    rho_Bn_bar = 0.5 * (rho_Bn_f_list[0] + rho_Bn_f_list[1])
    Q_n_bar = 0.5 * (Qn_list[0] + Qn_list[1])
    decomp_err = abs(Q_n_bar - (math.log(2.0) + rel_entropy(rho_Bn_bar, rho_Bn_i)))
    boolcheck(f"U_n (n={n_rst}) full-rank bath outputs (min eig > 0) obey uniform ln Z_n <= e_n & decomp_err <= e_n",
              min(min_ev_list) > 0.0 and ln_Zn <= e_n + 1e-12 and decomp_err <= e_n + 1e-12)
# (ii) Genuine finite-dimensional unitary N-step swap ladder on C^3 x (C^2)^N realizing the unbalanced
# 3-to-2 SBNI map f(0)=f(1)=y0 (m0=2, q0=2/3), f(2)=y1 (m1=1, q1=1/3) asymptotically exactly (Reeb-Wolf Sec. 6):
# On the |2> subspace (m1=1), U acts as identity -> zero heat; on the 2D fiber {|0>, |1>}, step k=1..N
# swaps the fiber qubit with thermal bath qubit B_k of ground-state weight q_k ramping from 1/2 to 1-eps.
# First build an EXACT explicit 96x96 unitary matrix for N=5 (dim = 3 * 2^5 = 96) and verify U^dag U = I,
# global entropy conservation, and exact Reeb-Wolf + double-mixing identities on the true physical heat!
N_exact = 5
q_ramp_5 = np.linspace(0.5 + 0.45 / N_exact, 0.95, N_exact)
E_ramp_5 = np.log(q_ramp_5 / (1.0 - q_ramp_5))  # beta * E_k (beta = 1)
dim_B5 = 2**N_exact
dim_tot5 = 3 * dim_B5

def _build_fiber_swap_unitary(N_steps):
    dB = 2**N_steps
    U_tot = np.eye(3 * dB, dtype=complex)
    for k in range(N_steps):
        Uk = np.zeros((3 * dB, 3 * dB), dtype=complex)
        bit_mask = 1 << (N_steps - 1 - k)
        for a in range(3):
            for b in range(dB):
                idx_in = a * dB + b
                if a == 2:
                    idx_out = idx_in
                else:
                    bk = 1 if (b & bit_mask) else 0
                    b_new = (b | bit_mask) if a == 1 else (b & ~bit_mask)
                    idx_out = bk * dB + b_new
                Uk[idx_out, idx_in] = 1.0
        U_tot = Uk @ U_tot
    return U_tot

U_ladder5 = _build_fiber_swap_unitary(N_exact)
check("N=5 swap ladder is strictly unitary ||U^dag U - I||_F = 0",
      float(np.linalg.norm(U_ladder5.conj().T @ U_ladder5 - np.eye(dim_tot5))), 0.0, tol=1e-13, scale=1.0)
# Build exact thermal Gibbs bath state rho_Bi5 and bath Hamiltonian H_B5 on (C^2)^5
rho_Bi5 = np.array([[1.0]], dtype=complex)
H_B5_diag = np.zeros(dim_B5)
for k in range(N_exact):
    rho_k = np.diag([q_ramp_5[k], 1.0 - q_ramp_5[k]])
    rho_Bi5 = np.kron(rho_Bi5, rho_k)
    bit_mask = 1 << (N_exact - 1 - k)
    for b in range(dim_B5):
        if b & bit_mask:
            H_B5_diag[b] += E_ramp_5[k]
H_B5 = np.diag(H_B5_diag)
# Compute exact conditional post-unitary bath states rho_B^(f)(x) and physical heats beta Q(x)
rho_Bf_x = []
Q_phys_x = []
for x_in in range(3):
    rho_Ax = np.zeros((3, 3), dtype=complex)
    rho_Ax[x_in, x_in] = 1.0
    rho_AB_f = U_ladder5 @ np.kron(rho_Ax, rho_Bi5) @ U_ladder5.conj().T
    rho_Bx = np.trace(rho_AB_f.reshape(3, dim_B5, 3, dim_B5), axis1=0, axis2=2)
    rho_Bf_x.append(rho_Bx)
    Q_phys_x.append(float(np.real(np.trace(H_B5 @ (rho_Bx - rho_Bi5)))))
# Verify exact Reeb-Wolf identity on uniform input rho_A^(i) = I_3 / 3
rho_A_unif = np.eye(3, dtype=complex) / 3.0
rho_AB_unif_f = U_ladder5 @ np.kron(rho_A_unif, rho_Bi5) @ U_ladder5.conj().T
rho_A_unif_f = np.trace(rho_AB_unif_f.reshape(3, dim_B5, 3, dim_B5), axis1=1, axis2=3)
rho_B_unif_f = np.trace(rho_AB_unif_f.reshape(3, dim_B5, 3, dim_B5), axis1=0, axis2=2)
dSA_5 = vN_entropy(rho_A_unif_f) - vN_entropy(rho_A_unif)
I_AB_5 = vN_entropy(rho_A_unif_f) + vN_entropy(rho_B_unif_f) - vN_entropy(rho_AB_unif_f)
D_B_5 = rel_entropy(rho_B_unif_f, rho_Bi5)
Q_bar_5 = sum(Q_phys_x) / 3.0
check("N=5 exact unitary Reeb-Wolf beta Q_bar = -dS_A + I(A':B') + D(rho_B_f || rho_B_i)",
      Q_bar_5, -dSA_5 + I_AB_5 + D_B_5, tol=1e-12)
check("N=5 injective branch x=2 has identically zero physical heat", Q_phys_x[2], 0.0, tol=1e-13, scale=1.0)
# Exact product-state tracking of the same unitary swap ladder up to N = 4000 (asymptotically exact reset eps -> 0):
def _swap_ladder_heats(N_steps, q_start, q_end):
    qs = np.linspace(q_start, q_end, N_steps)
    bEs = np.log(qs / (1.0 - qs))
    # After N swaps: B_1 receives |x>, B_k (k>=2) receives rho_{B_{k-1}}^(i), and A receives rho_{B_N}^(i)
    q_tail = float(np.sum(bEs[1:] * (qs[1:] - qs[:-1])))
    Q0 = float(bEs[0] * (0.0 - (1.0 - qs[0])) + q_tail)
    Q1 = float(bEs[0] * (1.0 - (1.0 - qs[0])) + q_tail)
    Q2 = 0.0
    return Q0, Q1, Q2

# Cross-check product-state formula against exact 96x96 unitary matrix at N = 5
Q0_f5, Q1_f5, Q2_f5 = _swap_ladder_heats(N_exact, q_ramp_5[0], q_ramp_5[-1])
check("product-state heat matches 96x96 exact unitary for x=0", Q0_f5, Q_phys_x[0], tol=1e-13)
check("product-state heat matches 96x96 exact unitary for x=1", Q1_f5, Q_phys_x[1], tol=1e-13)
# Asymptotically exact Landauer optimum at N = 4000 (reset error eps = 1e-4, q_1 = 0.5 + 1e-4):
Q0_opt, Q1_opt, Q2_opt = _swap_ladder_heats(4000, 0.5 + 1e-4, 1.0 - 1e-4)
check("asymptotic unitary Landauer optimum beta Q(x=0) -> ln 2", Q0_opt, math.log(2.0), tol=3e-3)
check("asymptotic unitary Landauer optimum beta Q(x=1) -> ln 2", Q1_opt, math.log(2.0), tol=3e-3)
check("asymptotic content independence |Q(1) - Q(0)| -> 0", abs(Q1_opt - Q0_opt), 0.0, tol=1e-3, scale=math.log(2.0))
check("asymptotic fiber-average matches -Delta S_A = (2/3) ln 2", (Q0_opt + Q1_opt + Q2_opt) / 3.0, (2.0 / 3.0) * math.log(2.0), tol=3e-3)
# Mutant: starting the first bath qubit at biased Gibbs weight q_1 = 0.75 != 0.5 strictly exceeds ln 2 and leaks x into Q(x)
Q0_bad, Q1_bad, _ = _swap_ladder_heats(4000, 0.75, 1.0 - 1e-4)
numutant("biased initial bath weight q_1 = 0.75 strictly exceeds Landauer minimum",
         0.5 * (Q0_bad + Q1_bad), math.log(2.0), tol=0.05)
numutant("biased initial bath weight q_1 = 0.75 breaks content independence",
         abs(Q1_bad - Q0_bad), 0.0, tol=1.0, scale=math.log(2.0))

# eq:rad_export_bounds (sgm_horizons.tex L997)
# States: Continuum radiative entropy-export ceilings N_er^out <= (4/(3 ln 2))(...) Rtil^(5/4) Ttil^(1/4) and Rtil^(1/2) Ttil.
# Derived from: eq:planck_scales_recap, Pendry1983, Bekenstein1984, BekensteinMayo2001
# Test: Re-derive directly from outgoing hemispherical Stefan-Boltzmann flux and check both bounds match at Ttil=Rtil, a_lum=1/2.
# Mutant: Wrong Stefan-Boltzmann denominator 60 instead of 120 breaks hemispherical factor 1/4.
eq("eq:rad_export_bounds", 997, "Two spacing-free continuum radiative entropy-export ceilings")
Rtil, Ttil, alum = sp.symbols("Rtil Ttil alum", positive=True)
A_R = 4 * sp.pi * (Rtil * lP)**2
P_lum = alum * c**5 / G
Sdot_kB = sp.Rational(4, 3) * (sp.pi**2 * g_s * A_R / (120 * hbar**3 * c**2))**sp.Rational(1, 4) * P_lum**sp.Rational(3, 4)
N_er_P = sp.simplify(Sdot_kB * (Ttil * tP) / sp.log(2))
N_er_P_paper = sp.Rational(4, 3) / sp.log(2) * (sp.pi**3 * g_s / 30)**sp.Rational(1, 4) * alum**sp.Rational(3, 4) * Rtil**sp.Rational(1, 2) * Ttil
N_er_E_paper = sp.Rational(4, 3) / sp.log(2) * (sp.pi**3 * g_s / 240)**sp.Rational(1, 4) * Rtil**sp.Rational(5, 4) * Ttil**sp.Rational(1, 4)
symcheck("luminosity bound derived from SB flux", N_er_P - N_er_P_paper)
symcheck("energy bound equals luminosity bound at alum = Rtil/(2 Ttil)", N_er_P_paper.subs(alum, Rtil / (2 * Ttil)) - N_er_E_paper)
check("strong-field photon-sphere factor (27/4)^(1/4)", (27.0 / 4.0)**0.25, 1.6118549, tol=1e-5)
mutant("wrong SB denominator 60 instead of 120",
       sp.simplify(sp.Rational(4, 3) * (sp.pi**2 * g_s * A_R / (60 * hbar**3 * c**2))**sp.Rational(1, 4) * P_lum**sp.Rational(3, 4) * (Ttil * tP) / sp.log(2)) - N_er_P_paper)

# eq:rad_ckn_ratio (sgm_horizons.tex L1002)
# States: Exact parameter-free ratio N_er^out,ceiling(Ttil=Rtil) / N_CKN = (3/4)^(1/4) ~ 0.930605.
# Derived from: eq:rad_export_bounds, eq:ckn_pi_free_ceiling
# Test: Exact symbolic ratio cancellation of g_*, pi, ln 2, Rtil.
# Mutant: Wrong ratio (1/2)^(1/4).
eq("eq:rad_ckn_ratio", 1002, "Exact (3/4)^(1/4) ratio of radiative export to CKN thermal cap")
N_CKN_sym = sp.Rational(2, 3) / sp.log(2) * (4 * sp.pi**3 * g_s / 45)**sp.Rational(1, 4) * Rtil**sp.Rational(3, 2)
symcheck("N_er_E(Ttil=Rtil) / N_CKN = (3/4)^(1/4)", sp.simplify(N_er_E_paper.subs(Ttil, Rtil) / N_CKN_sym) - sp.Rational(3, 4)**sp.Rational(1, 4))
symcheck("N_er_P(Ttil=Rtil, alum=1/2) / N_CKN = (3/4)^(1/4)", sp.simplify(N_er_P_paper.subs({Ttil: Rtil, alum: sp.Rational(1, 2)}) / N_CKN_sym) - sp.Rational(3, 4)**sp.Rational(1, 4))
check("(3/4)^(1/4) numerical", (3.0 / 4.0)**0.25, 0.930604859, tol=1e-6)
mutant("wrong ratio (1/2)^(1/4)", sp.simplify(N_er_E_paper.subs(Ttil, Rtil) / N_CKN_sym) - sp.Rational(1, 2)**sp.Rational(1, 4))

# eq:mandatory_asymptotic_rev (sgm_horizons.tex L1010)
# States: Mandatory asymptotic logical reversibility ceiling eta_er_bar <= (pi^2/(f_ML ln 2))(Rtil/Ttil) + ... Rtil^(-1/2).
# Derived from: eq:rad_export_bounds, eq:ng_ml_horizon_refresh
# Test: Divide N_BH + N_er_P by N_ops = (f_ML/pi) Rtil Ttil and check R=1 m numbers for g_*=2 and g_*=4.
# Mutant: Missing factor pi from N_ops = (f_ML/pi) Rtil Ttil.
eq("eq:mandatory_asymptotic_rev", 1010, "Mandatory asymptotic logical reversibility ceiling")
f_ML = sp.Symbol("f_ML", positive=True)
N_BH_til = sp.pi * Rtil**2 / sp.log(2)
N_ops_til = (f_ML / sp.pi) * Rtil * Ttil
eta_bar = sp.simplify((N_BH_til + N_er_P_paper) / N_ops_til)
eta_bar_paper = (sp.pi**2 / (f_ML * sp.log(2))) * (Rtil / Ttil) + (4 * sp.pi / (3 * sp.log(2) * f_ML)) * (sp.pi**3 * g_s / 30)**sp.Rational(1, 4) * alum**sp.Rational(3, 4) * Rtil**(-sp.Rational(1, 2))
symcheck("eta_er_bar exact match", eta_bar - eta_bar_paper)
R1_til = 1.0 / LP_SI
asymp_g2 = (4 * math.pi / (3 * math.log(2))) * (math.pi**3 * 2 / 30)**0.25 * (0.5)**0.75 * R1_til**(-0.5)
asymp_g4 = asymp_g2 * 2.0**0.25
check("R=1m g*=2 bits/op", asymp_g2, 1.73215e-17, tol=1e-4)
check("R=1m g*=4 bits/op", asymp_g4, 2.05988e-17, tol=1e-4)
mutant("dropping pi from N_ops", (N_BH_til + N_er_P_paper) / (f_ML * Rtil * Ttil) - eta_bar_paper, at={Rtil: 2, Ttil: 3, alum: sp.Rational(1, 2), g_s: 2})

# eq:rad_lum_step (sgm_horizons.tex L1022)
# States: Intermediate algebra step canceling hbar, c, l_P/t_P into Rtil^(1/2) Ttil.
# Derived from: eq:rad_export_bounds
# Test: Direct symbolic cancellation check.
# Mutant: Wrong exponent t_P^5 instead of t_P^6 in denominator.
eq("eq:rad_lum_step", 1022, "Intermediate Stefan-Boltzmann Planck-unit cancellation step")
step_expr = sp.Rational(4, 3) / sp.log(2) * ((sp.pi**3 * g_s * Rtil**2 * lP**2) / (30 * hbar**3 * c**2) * (alum**3 * hbar**3 / tP**6))**sp.Rational(1, 4) * Ttil * tP
symcheck("intermediate step equals N_er_P", step_expr - N_er_P_paper)
mutant("wrong t_P^5 breaks cancellation",
       sp.Rational(4, 3) / sp.log(2) * ((sp.pi**3 * g_s * Rtil**2 * lP**2) / (30 * hbar**3 * c**2) * (alum**3 * hbar**3 / tP**5))**sp.Rational(1, 4) * Ttil * tP - N_er_P_paper, at={G: 1, hbar: 1, c: 2})

# eq:grav_backpressure_ceilings (sgm_horizons.tex L1043)
# States: Exact GR gravitational back-pressure ceilings: Israel thin shell <= 1/2 (x=3/4, w=1/4), photon-sphere clock <= 2/(3 sqrt 3) (x=2/3), Schwarzschild constant-density interior (Buchdahl bound) I_alpha < 1 and peaks 0.436608, 0.334633, 0.280502 (exact x_ctr = (52 - 4 sqrt 7)/81).
# Derived from: eq:ng_ml_horizon_refresh, Israel1966, Schwarzschild1916Interior, Buchdahl1959
# Test: Exact symbolic calculus for shell, test-clock, and central-clock extrema + numerical optimization and strict 6-tier ordering on (0, 8/9).
# Mutant: Omitting redshift factor sqrt(1-x) lets Israel shell reach 2 > 1.
eq("eq:grav_backpressure_ceilings", 1043, "Exact GR gravitational back-pressure ceilings (Israel shell, photon sphere, Schwarzschild interior)")
x_bp = sp.Symbol("x_bp", positive=True)
f_shell = 2 * sp.sqrt(1 - x_bp) * (1 - sp.sqrt(1 - x_bp))
w_shell_s = (1 - sp.sqrt(1 - x_bp)) / (4 * sp.sqrt(1 - x_bp))
x_shell_star = sp.solve(sp.diff(f_shell, x_bp), x_bp)[0]
symcheck("Israel shell peaks at x* = 3/4", x_shell_star - sp.Rational(3, 4))
symcheck("Israel shell peak = 1/2", f_shell.subs(x_bp, x_shell_star) - sp.Rational(1, 2))
symcheck("Israel shell w(3/4) = 1/4", w_shell_s.subs(x_bp, x_shell_star) - sp.Rational(1, 4))
symcheck("Israel shell DEC w = 1 at x = 24/25", w_shell_s.subs(x_bp, sp.Rational(24, 25)) - 1)
f_test = x_bp * sp.sqrt(1 - x_bp)
x_test_star = sp.solve(sp.diff(f_test, x_bp), x_bp)[0]
symcheck("surface test clock peaks at photon sphere x* = 2/3", x_test_star - sp.Rational(2, 3))
symcheck("surface test clock peak = 2/(3 sqrt 3)", sp.simplify(f_test.subs(x_bp, x_test_star) - 2 / (3 * sp.sqrt(3))))
check("2/(3 sqrt 3) numerical", 2.0 / (3.0 * math.sqrt(3.0)), 0.38490018, tol=1e-6)
f_ctr_s = x_bp * (sp.Rational(3, 2) * sp.sqrt(1 - x_bp) - sp.Rational(1, 2))
x_ctr_exact = (52 - 4 * sp.sqrt(7)) / 81
x_ctr_ext = (52 + 4 * sp.sqrt(7)) / 81
symcheck("Schwarzschild-interior central clock d/dx = 0 at (52 - 4 sqrt 7)/81", sp.simplify(sp.diff(f_ctr_s, x_bp).subs(x_bp, x_ctr_exact)))
symcheck("unsquared condition 3(2 - 3x) = 2 sqrt(1-x) holds at x*_ctr", sp.simplify(3 * (2 - 3 * x_ctr_exact) - 2 * sp.sqrt(1 - x_ctr_exact)))
boolcheck("second quadratic root (52 + 4 sqrt 7)/81 lies in (2/3, 8/9) and is extraneous (d/dx = -1 != 0)",
          2.0 / 3.0 < float(x_ctr_ext) < 8.0 / 9.0 and abs(float(sp.diff(f_ctr_s, x_bp).subs(x_bp, x_ctr_ext)) + 1.0) < 1e-14)
# Exact analytic proof of the entire 6-tier ordering on (0, 8/9): h_V'(theta) > 0 and G_ord'(theta) > 0
th_bp = sp.Symbol("th_bp", positive=True)
h_V_sym = 3 * (th_bp - sp.cos(th_bp) * sp.sin(th_bp)) - 2 * sp.sin(th_bp)**3
G_ord_sym = (2 / sp.cos(th_bp) + 8 - sp.cos(th_bp)) * sp.sin(th_bp) - 9 * th_bp
symcheck("analytic h_V'(theta) = 6 sin^2(theta) (1 - cos(theta))",
         sp.trigsimp(sp.diff(h_V_sym, th_bp) - 6 * sp.sin(th_bp)**2 * (1 - sp.cos(th_bp))))
symcheck("analytic G_ord'(theta) = 2 (1 - cos)^2 (1 + 2 cos - cos^2) / cos^2",
         sp.trigsimp(sp.diff(G_ord_sym, th_bp) - 2 * (1 - sp.cos(th_bp))**2 * (1 + 2 * sp.cos(th_bp) - sp.cos(th_bp)**2) / sp.cos(th_bp)**2))
check("Schwarzschild-interior x*_ctr numerical", float(x_ctr_exact), 0.511321, tol=1e-5)
check("Schwarzschild-interior central peak numerical", float(f_ctr_s.subs(x_bp, x_ctr_exact)), 0.280502, tol=1e-5)
def _gamma_V(xv):
    return special.hyp2f1(0.5, 1.5, 2.5, xv)
def _I_alpha(xv):
    return 1.5 * math.sqrt(1.0 - xv) * _gamma_V(xv) - 0.5
res_prop = optimize.minimize_scalar(lambda t: -(t * _I_alpha(t)), bounds=(1e-6, 8.0 / 9.0 - 1e-6), method="bounded")
res_avg = optimize.minimize_scalar(lambda t: -(t * _I_alpha(t) / _gamma_V(t)), bounds=(1e-6, 8.0 / 9.0 - 1e-6), method="bounded")
check("Schwarzschild interior x*_prop", res_prop.x, 0.671323, tol=1e-5)
check("Schwarzschild interior peak_prop", -res_prop.fun, 0.436608, tol=1e-5)
check("Schwarzschild interior x*_avg", res_avg.x, 0.594224, tol=1e-5)
check("Schwarzschild interior peak_avg", -res_avg.fun, 0.334633, tol=1e-5)
# Continuity at x = 0, small-x Taylor (1 + 3x/10 + O(x^2)), and strict ordering on (0, 8/9)
xs_grid = np.linspace(0.01, 8.0 / 9.0 - 1e-4, 200)
boolcheck("gamma_V(0)=1, small-x accuracy, and strict ordering ctr < avg < prop < shell < ADM < 1 on (0, 8/9)",
          bool(abs(_gamma_V(0.0) - 1.0) < 1e-15
               and abs(_gamma_V(1e-12) - (1.0 + 3e-13)) < 1e-14
               and abs(_gamma_V(1e-18) - 1.0) < 1e-14
               and all((xv * (1.5 * math.sqrt(1 - xv) - 0.5) < xv * _I_alpha(xv) / _gamma_V(xv) < xv * _I_alpha(xv) < 2 * math.sqrt(1 - xv) * (1 - math.sqrt(1 - xv)) < xv < 1.0) and (_I_alpha(xv) < 1.0) for xv in xs_grid)))
numutant("unredshifted shell energy 2(1-sqrt(1-x)) exceeds 1 at x = 0.9", max(0.0, 2.0 * (1.0 - math.sqrt(0.1)) - 1.0), 0.0, tol=0.3, scale=1.0)

# eq:hawking_ml_budget (sgm_horizons.tex L1056)
# States: Evaporation-integrated Hawking-lifetime ML budget N_ops^ML,Haw = (3/4) nu_max t_Haw^BB = 480 (R/l_P)^4 = (480 (ln 2)^2 / pi^2) N_BH^2 ~ 23.3664 N_BH^2.
# Derived from: eq:ng_ml_horizon_refresh, Hawking1975Particle, Page1976
# Test: Exact integral int_0^1 (1-u)^(1/3) du = 3/4, symbolic Hawking lifetime 640 pi R^3/(c l_P^2), and N_BH^2 prefactor 23.3664.
# Mutant: Constant-mass product omits 3/4 factor and gives 640 instead of 480.
eq("eq:hawking_ml_budget", 1056, "Evaporation-integrated Hawking-lifetime Margolus-Levitin budget")
u_evap = sp.Symbol("u_evap", positive=True)
int_mass_loss = sp.integrate((1 - u_evap)**sp.Rational(1, 3), (u_evap, 0, 1))
symcheck("int_0^1 (1-u)^(1/3) du = 3/4", int_mass_loss - sp.Rational(3, 4))
M0_haw = R * c**2 / (2 * G)
t_Haw_BB = 5120 * sp.pi * G**2 * M0_haw**3 / (hbar * c**4)
symcheck("t_Haw^BB = 640 pi R^3 / (c l_P^2)", t_Haw_BB - 640 * sp.pi * R**3 / (c * lP**2))
N_ops_Haw = sp.simplify(int_mass_loss * nu_max_R * t_Haw_BB)
symcheck("N_ops^ML,Haw = 480 (R/l_P)^4", N_ops_Haw - 480 * (R / lP)**4)
symcheck("N_ops^ML,Haw = (480 (ln 2)^2 / pi^2) N_BH^2", N_ops_Haw - (480 * sp.log(2)**2 / sp.pi**2) * N_BH_R**2)
check("480 (ln 2)^2 / pi^2 numerical", 480.0 * math.log(2)**2 / math.pi**2, 23.366433, tol=1e-5)
mutant("omitting 3/4 factor gives 640 instead of 480", sp.simplify(nu_max_R * t_Haw_BB - 480 * (R / lP)**4))

# eq:huygens_shell_conservation (sgm_horizons.tex L1103)
# States: Outgoing massless Huygens carrier Psi = (r0/r) chi(t - r/c) obeys wave PDE and 4 pi r^2 |Psi|^2 = const.
# Derived from: Jackson1999Classical
# Test: Direct substitution into spherical 3+1 wave equation and spherical-shell flux identity.
# Mutant: 1/r^2 decay violates massless 3+1 wave PDE.
eq("eq:huygens_shell_conservation", 1103, "Huygens retarded carrier PDE and spherical-shell flux conservation")
r0_s = sp.Symbol("r0_s", positive=True)
chi_fn = sp.Function("chi")
tau_ret = t_s - r / c
Psi_huy = (r0_s / r) * chi_fn(tau_ret)
lap_Psi = sp.simplify(sp.diff(r**2 * sp.diff(Psi_huy, r), r) / r**2)
wave_res = sp.simplify(sp.diff(Psi_huy, t_s, 2) / c**2 - lap_Psi)
symcheck("3+1 massless wave PDE satisfied", wave_res)
symcheck("spherical shell flux r-independent", sp.simplify(4 * sp.pi * r**2 * Psi_huy**2 - 4 * sp.pi * r0_s**2 * chi_fn(tau_ret)**2))
# Verify massive Klein-Gordon retarded Green's function wake factor of c via exact spatial integral:
# int_{R^3} G_ret^(kappa)(r, tau) d^3r = (c / kappa) sin(c kappa tau)
from scipy import integrate, special
c_test, kap_test, tau_test = 2.99792458, 1.37, 0.83
lc_term = c_test**2 * tau_test  # int d^3r (1/(4 pi r)) delta(tau - r/c) = c^2 tau
wake_int, _ = integrate.quad(
    lambda rr: 4 * math.pi * rr**2 * (-c_test * kap_test / (4 * math.pi * math.sqrt((c_test * tau_test)**2 - rr**2)))
               * special.j1(kap_test * math.sqrt((c_test * tau_test)**2 - rr**2)),
    0.0, c_test * tau_test, epsabs=1e-13, epsrel=1e-13
)
target_kg = (c_test / kap_test) * math.sin(c_test * kap_test * tau_test)
check("massive KG spatial integral with c-factor = (c/kappa) sin(c kappa tau)", lc_term + wake_int, target_kg, tol=1e-11)
numutant("dropping c from massive KG wake breaks spatial integral", lc_term + wake_int / c_test, target_kg, tol=1e-2)
# Also verify piecewise Schwarzschild radiative lensing across R > R_s
check("lensing A_eff/(4 pi R^2) at R = 2 R_s", 1.0 / (1.0 - 0.5), 2.0, tol=1e-14)
check("lensing A_eff/(4 pi R^2) at R = 1.5 R_s (continuity)", 1.0 / (1.0 - 2.0 / 3.0), (27.0 / 4.0) * (2.0 / 3.0)**2, tol=1e-14)
check("lensing global sup at R -> R_s^+", (27.0 / 4.0)**0.25, 1.611854898, tol=1e-8)
Psi_bad = (r0_s / r)**2 * chi_fn(tau_ret)
mutant("1/r^2 decay violates wave PDE", sp.simplify(sp.diff(Psi_bad, t_s, 2) / c**2 - sp.diff(r**2 * sp.diff(Psi_bad, r), r) / r**2), at={chi_fn: sp.Lambda(s_var, 1)})

# eq:bell_chsh_local_ceiling (sgm_horizons.tex L1111)
# States: Exhaustive local hidden-variable Bell-CHSH ceiling |S_CHSH| <= 2 < 2 sqrt(2) vs BMV Bell state attaining 2 sqrt(2).
# Derived from: Bell1964EPR, Clauser1969Proposed, Fine1982, Tsirelson1980Quantum, Bose2017Spin
# Test: Exhaustive check over all 16 deterministic assignments {-1, +1}^4 AND explicit 2-qubit BMV controlled-phase gate U_grav(pi) -> S = 2 sqrt(2).
# Mutant: Unconstrained PR-box achieves 4 > 2 sqrt(2).
eq("eq:bell_chsh_local_ceiling", 1111, "Exhaustive local CHSH <= 2 vs BMV shared-phase 2 sqrt(2)")
vals_16 = [
    abs(a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1)
    for a0 in (-1, 1) for a1 in (-1, 1) for b0 in (-1, 1) for b1 in (-1, 1)
]
boolcheck("all 16 deterministic local assignments have |S| = 2", all(v == 2 for v in vals_16))
boolcheck("2 < 2 sqrt(2)", 2.0 < 2.0 * math.sqrt(2.0))
# Explicit BMV pair-phase gate U_grav(Delta_theta = pi) on |+>|+> prepares maximal Bell state
plus_state = np.array([1.0, 1.0], dtype=complex) / math.sqrt(2.0)
psi_0 = np.kron(plus_state, plus_state)
U_grav_pi = np.diag([1.0, 1.0, 1.0, -1.0])  # CZ at Delta_theta_grav = pi
psi_bmv = U_grav_pi @ psi_0
# Reduced purity of particle 1 at Delta_theta = pi equals 1/2 (maximally entangled)
rho_bmv = np.outer(psi_bmv, psi_bmv.conj())
rho_1 = np.trace(rho_bmv.reshape(2, 2, 2, 2), axis1=1, axis2=3)
psi_p3 = psi_0 * np.array([1.0, 1.0, 1.0, np.exp(1j * math.pi / 3.0)])
rho_p3 = psi_p3.reshape(2, 2) @ psi_p3.reshape(2, 2).conj().T
psi_2pi = psi_0 * np.array([1.0, 1.0, 1.0, np.exp(1j * 2.0 * math.pi)])
rho_2pi = psi_2pi.reshape(2, 2) @ psi_2pi.reshape(2, 2).conj().T
boolcheck(
    "BMV reduced purity at pi (1/2), pi/3 (7/8), and 2pi coherent null (1)",
    bool(
        abs(np.trace(rho_1 @ rho_1) - 0.5) < 1e-14
        and abs(np.trace(rho_p3 @ rho_p3) - 7.0 / 8.0) < 1e-14
        and abs(np.trace(rho_2pi @ rho_2pi) - 1.0) < 1e-14
    ),
)
# Rotate second qubit by Hadamard to get |Phi+> = (|00>+|11>)/sqrt(2) and measure CHSH
H_gate = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / math.sqrt(2.0)
psi_bell = np.kron(np.eye(2), H_gate) @ psi_bmv
sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
A0, A1 = sz, sx
B0, B1 = (sz + sx) / math.sqrt(2.0), (sz - sx) / math.sqrt(2.0)
S_op = np.kron(A0, B0) + np.kron(A0, B1) + np.kron(A1, B0) - np.kron(A1, B1)
S_bmv = float(np.real(psi_bell.conj() @ S_op @ psi_bell))
check("BMV shared-phase state attains Tsirelson 2 sqrt(2)", S_bmv, 2.0 * math.sqrt(2.0), tol=1e-14)
numutant("exhaustively computed local CHSH ceiling fails to reach Tsirelson 2 sqrt(2)", float(max(vals_16)), S_bmv, tol=0.1)


# ============================================================================
part("APPENDIX A: SACHS RICCATI BARRIER & YOUNG-HOLDER PROOF")
# ============================================================================

# eq:sachs_system (sgm_horizons.tex L1237)
# States: Sachs optical equations and shifted Riccati barrier Y'(s) = (3/2) Y^2 + 2 K_curv -> Y(s) = sqrt(4 K_curv/3) tan(sqrt(3 K_curv) s + arctan(sqrt(3/(4 K_curv)) y0)) with O((y0 + K_curv s)^2 s) cubic remainder.
# Derived from: Wald1984General
# Test: Exact ODE differentiation of shifted Riccati barrier Y(s), exact O(eps^3) expansion for independent y0 and K_curv, SI dimension m^-1, and K_curv -> 0^+ limit y0/(1 - (3/2) y0 s) at fixed y0 > 0.
# Mutant: Wrong barrier coefficient 2 instead of 3/2 breaks ODE.
eq("eq:sachs_system", 1237, "Sachs optical equations and shifted Riccati Gronwall barrier")
K_curv, y0_sh, eps_sh = sp.symbols("K_curv y0_sh eps_sh", positive=True)
Y_bar = sp.sqrt(4 * K_curv / 3) * sp.tan(sp.sqrt(3 * K_curv) * s_var)
Y_bar_shift = sp.sqrt(4 * K_curv / 3) * sp.tan(sp.sqrt(3 * K_curv) * s_var + sp.atan(sp.sqrt(3 / (4 * K_curv)) * y0_sh))
symcheck("Y'(s) = (3/2) Y^2 + 2 K_curv", sp.simplify(sp.diff(Y_bar, s_var) - (sp.Rational(3, 2) * Y_bar**2 + 2 * K_curv)))
symcheck("shifted Y_shift'(s) = (3/2) Y_shift^2 + 2 K_curv", sp.simplify(sp.diff(Y_bar_shift, s_var) - (sp.Rational(3, 2) * Y_bar_shift**2 + 2 * K_curv)))
symcheck("shifted Y_shift(0) = y0", sp.simplify(Y_bar_shift.subs(s_var, 0) - y0_sh))
symcheck("Y(0) = 0", Y_bar.subs(s_var, 0))
symcheck("Y(s) = 2 K_curv s + 2 K_curv^2 s^3 + O(s^5)", sp.series(Y_bar, s_var, 0, 4).removeO() - (2 * K_curv * s_var + 2 * K_curv**2 * s_var**3))
Y_shift_scaled = Y_bar_shift.subs({y0_sh: eps_sh * y0_sh, s_var: eps_sh * s_var})
Y_shift_ser = sp.series(Y_shift_scaled, eps_sh, 0, 4).removeO()
Y_shift_cubic = s_var * (sp.Rational(3, 2) * y0_sh**2 + 3 * y0_sh * K_curv * s_var + 2 * K_curv**2 * s_var**2)
symcheck("shifted Y_shift O(eps^3) remainder = s ((3/2) y0^2 + 3 y0 K_curv s + 2 K_curv^2 s^2)",
         sp.simplify(Y_shift_ser - (y0_sh + 2 * K_curv * s_var) * eps_sh - Y_shift_cubic * eps_sh**3))
symcheck("dim(shifted cubic remainder) = m^-1",
         Y_shift_cubic.subs({K_curv: unit_m**(-2), s_var: unit_m, y0_sh: unit_m**(-1)}) * unit_m - sp.Rational(13, 2))
symcheck("K_curv -> 0^+ limit of Y_shift = y0 / (1 - (3/2) y0 s)",
         sp.limit(sp.expand_trig(Y_bar_shift), K_curv, 0, "+") - y0_sh / (1 - sp.Rational(3, 2) * y0_sh * s_var))
mutant("wrong coeff 2 Y^2 breaks Riccati barrier", sp.simplify(sp.diff(Y_bar, s_var) - (2 * Y_bar**2 + 2 * K_curv)), at={K_curv: sp.Rational(1, 3), s_var: sp.pi / 4})

# eq:young_holder_explicit (sgm_horizons.tex L1252)
# States: Explicit Young-Holder inequality sum a_j b_j <= (1/4) sum a_j^4 + (3/4) sum b_j^(4/3) = 1.
# Derived from: eq:ckn_pi_free_ceiling
# Test: Verify pointwise Young inequality x y <= (1/4) x^4 + (3/4) y^(4/3) with strict minimum at x^4 = y^(4/3).
# Mutant: Swap weights (3/4) x^4 + (1/4) y^(4/3) violates Young's inequality at x = 0.5, y = 2.0.
eq("eq:young_holder_explicit", 1252, "Pointwise Young inequality behind Holder subadditivity")
x_y, y_y = sp.symbols("x_y y_y", positive=True)
# Substitute u = x^4, v = y^(4/3) => f(u,v) = u/4 + 3v/4 - u^(1/4) v^(3/4) >= 0 by AM-GM
# Check explicitly for v = 1 and t = x > 0: g(t) = t^4/4 + 3/4 - t = (t - 1)^2 (t^2 + 2t + 3)/4
t_y = sp.Symbol("t_y", positive=True)
symcheck("t^4/4 + 3/4 - t = (t - 1)^2 (t^2 + 2t + 3)/4",
         t_y**4 / 4 + sp.Rational(3, 4) - t_y - (t_y - 1)**2 * (t_y**2 + 2 * t_y + 3) / 4)
check("strict positivity at t = 2: g(2) = 11/4", 2.0**4 / 4.0 + 0.75 - 2.0, 2.75, tol=1e-14)
# Mutant: swapped weights (3/4) x^4 + (1/4) y^(4/3) < x y at x = 0.5, y = 2.0
x_m, y_m = 0.5, 2.0
numutant("swapped weights violate Young at (0.5, 2.0)",
         max(0.0, x_m * y_m - (0.75 * x_m**4 + 0.25 * y_m**(4.0 / 3.0))),
         0.0, tol=0.3, scale=x_m * y_m)

summary()
