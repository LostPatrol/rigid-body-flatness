#!/usr/bin/env python3
"""Reproduce rotor-force histories and checks from the original A, B and J wrench equations."""

import argparse
from functools import lru_cache
from pathlib import Path
import json
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.spatial.transform import Rotation
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="Destination for figures and numerical data")
ROOT = parser.parse_args().output
DATA = ROOT / "data"
FIG = ROOT / "figures"
DATA.mkdir(parents=True, exist_ok=True)
FIG.mkdir(parents=True, exist_ok=True)
# Common mass, gravitational magnitude and oriented thrust direction in SI units.
m = 1.2
g = 9.81
a = np.array([0.0, 0.0, 1.0])
gravity = -g * a


def hat(v):
    """Return the skew matrix for the cross product with v."""
    x, y, z = v
    return np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def vee(X):
    """Extract the angular vector of a matrix's antisymmetric part."""
    X = (X - X.T) / 2
    return np.array([X[2, 1], X[0, 2], X[1, 0]])


def allocation(A, B, C):
    """Recover the signed wrench coordinates and verify the specified coupling."""
    H = np.vstack((a @ A, B))
    assert np.linalg.matrix_rank(B) == 3
    assert np.linalg.matrix_rank(np.vstack((A, B))) == 4
    assert np.allclose(A @ np.linalg.inv(H), np.column_stack((a, C)), atol=1e-12)
    return H


def rhs_original(A, B, J, inputs):
    """Build the Newton--Euler right-hand side for the raw allocation."""

    def f(t, x):
        """Evaluate the wrench on the current integrated state."""
        v, R, w = x[3:6], x[6:15].reshape(3, 3), x[15:18]
        u = inputs(t)
        return np.r_[
            v,
            gravity + R @ (A @ u) / m,
            (R @ hat(w)).ravel(),
            np.linalg.solve(J, B @ u - np.cross(w, J @ w)),
        ]

    return f


def integrate_reference(t, ref, inputs, A, B, J):
    """Propagate in both time directions and compare with the reconstructed reference."""
    x0 = ref(0.0)
    fun = rhs_original(A, B, J, inputs)
    # Split integration at the centre; use the same centre initial conditions.
    lo = solve_ivp(
        fun, (0.0, float(t[0])), x0, method="DOP853", rtol=2e-12, atol=2e-13, dense_output=True
    )
    hi = solve_ivp(
        fun, (0.0, float(t[-1])), x0, method="DOP853", rtol=2e-12, atol=2e-13, dense_output=True
    )
    assert lo.success and hi.success
    X = np.array([lo.sol(s) if s < 0 else hi.sol(s) for s in t])
    refX = np.array([ref(s) for s in t])
    errp = np.linalg.norm(X[:, :3] - refX[:, :3], axis=1)
    errR = np.linalg.norm(X[:, 6:15] - refX[:, 6:15], axis=1)
    return errp, errR


def write_csv(name, header, arr):
    """Write a table of sample results with its physical quantity names."""
    np.savetxt(DATA / name, arr, delimiter=",", header=",".join(header), comments="", fmt="%.16g")


# A. A positive-thrust intrinsic singularity with an exact adjoint.
alpha = 4.0
Omega = 10.0
J = np.diag([0.0092, 0.0092, 0.0174])
gamma = J[2, 2] / m
h0 = g / (gamma * alpha * Omega)
S0, T0 = 0.28, 0.96
q0 = 0.02
rad = np.array([[1.0, 0, 0], [0, 1.0, 0], [-1.0, 0, 0], [0, -1.0, 0]]).T
sig = np.array([1.0, -1, 1, -1.0])
A = S0 * rad + T0 * a[:, None]
B = (S0 / alpha) * rad + q0 * a[:, None] * sig
C = alpha * (np.eye(3) - np.outer(a, a))
H = allocation(A, B, C)
Hi = np.linalg.inv(H)
def mu(s):
    """Effective thrust history of the constant-spin singular reference."""
    return g / (1 + h0 * s)


def ui(s):
    """Allocate the effective thrust at zero body torque."""
    return Hi @ np.r_[m * mu(s), 0.0, 0.0, 0.0]


def sing_ref(s):
    """Closed-form intrinsic reference translated and rotated from the center."""
    x = 1 + h0 * s
    pz = g / h0**2 * (x * np.log(x) - x + 1) - g * s * s / 2
    vz = g / h0 * np.log(x) - g * s
    R = Rotation.from_rotvec(Omega * s * a).as_matrix()
    return np.r_[a * pz, a * vz, R.ravel(), Omega * a]


ss = np.linspace(-0.02, 0.02, 201)
us = np.array([ui(s) for s in ss])
pe, re = integrate_reference(ss, sing_ref, ui, A, B, J)
# Direct implementation of the force variation and its conserved scalar.
T = C @ J / m
E = -gamma * alpha * Omega * hat(a)
n = np.array([1.0, 0, 0])
lam1 = h0 * n
# Nonzero arbitrary attitude and velocity variations, specified independently.
def eta(s):
    """A free inertial attitude variation for the conserved-scalar check."""
    return np.array([0.03 + 0.2 * s, 0.02 - 0.1 * s + 0.5 * s * s, 0.0])


def deta(s):
    """Time derivative of the chosen inertial attitude variation."""
    return np.array([0.2, -0.1 + s, 0.0])
ddeta = np.array([0.0, 1.0, 0.0])


def vrhs(s, x):
    """Evolve the free translation variation for the chosen angular variation."""
    return np.r_[x[3:], T @ ddeta + E @ deta(s) - mu(s) * hat(a) @ eta(s)]


var0 = np.r_[np.array([0.015, 0.0, 0.0]), np.array([0.27, 0.11, 0.0])]
vl = solve_ivp(vrhs, (0, ss[0]), var0, method="DOP853", rtol=2e-12, atol=2e-13, dense_output=True)
vh = solve_ivp(vrhs, (0, ss[-1]), var0, method="DOP853", rtol=2e-12, atol=2e-13, dense_output=True)
I = []
hmu = []
heta = []
for s in ss:
    d = vl.sol(s) if s < 0 else vh.sol(s)
    lam = (1 + h0 * s) * n
    zv = d[:3] - T @ eta(s)
    vz = d[3:] - T @ deta(s) - E @ eta(s)
    I.append(lam @ vz - lam1 @ zv)
    hmu.append(lam @ a)
    heta.append(np.linalg.norm((-mu(s) * hat(a)).T @ lam - E.T @ lam1))
I = np.array(I)
heta = np.array(heta)
assert np.max(heta) < 1e-11 and np.ptp(I) < 1e-9 and us.min() > 0 and us.max() < 6
assert vl.success and vh.success and abs(I[len(ss) // 2]) > 1e-6
assert pe.max() < 1e-8 and re.max() < 1e-8
write_csv(
    "positive_intrinsic.csv",
    [
        "t_s",
        "mu_m_s2",
        "u1_N",
        "u2_N",
        "u3_N",
        "u4_N",
        "I",
        "h_mu",
        "norm_h_eta",
        "pos_error_m",
        "R_error_F",
    ],
    np.column_stack((ss, [mu(s) for s in ss], us, I, hmu, heta, pe, re)),
)
results = {
    "intrinsic": {
        "m": m,
        "J": J.tolist(),
        "A": A.tolist(),
        "B": B.tolist(),
        "C": C.tolist(),
        "rotor_positions": np.cross(A.T, B.T).tolist(),
        "reaction_lengths": np.sum(A * B, axis=0).tolist(),
        "alpha": alpha,
        "Omega": Omega,
        "h": h0,
        "interval": [-0.02, 0.02],
        "mu_range": [float(min(map(mu, ss))), float(max(map(mu, ss)))],
        "rotor_range": [float(us.min()), float(us.max())],
        "max_position_error_m": float(pe.max()),
        "max_attitude_matrix_error_F": float(re.max()),
        "adjoint_residual_max": float(heta.max()),
        "I_at_0": float(I[len(ss) // 2]),
        "max_I_drift": float(np.max(abs(I - I[len(ss) // 2]))),
        "det_allocation": float(np.linalg.det(H)),
    }
}
# Exact finite-prefix certificate orders for simple polynomial slope perturbations.
# The added monomials first alter the attitude at N+2 and match through N+1.
rows = []
for N in (2, 4, 8, 12):
    degrees = sorted([0, 1, N + 2, N + 3, N + 5, N + 6])
    rows.append([N, N + 1, max(degrees), N + 3, *degrees])
write_csv(
    "prefix_certificates.csv",
    [
        "N",
        "matched_attitude_order",
        "first_full_axis_prefix_K",
        "lower_bound_Q_min",
        "degree1",
        "degree2",
        "degree3",
        "degree4",
        "degree5",
        "degree6",
    ],
    rows,
)

# B. Exact boundary-family chart; prescribe FOUR free output functions.
# Analytic expressions for F,d2 and their derivatives are evaluated via SymPy.
# Differentiate the scalar implicit equation by IFT, not by finite differences.
k = 0.1
beta = -k
J = np.diag([0.012, 0.020, 0.008])
C = m * beta * hat(a) @ np.linalg.inv(J)
delta = 2 * J[2, 2] / (J[0, 0] + J[2, 2])
eps = 0.0
signs = [(-1, -1), (-1, 1), (1, -1), (1, 1)]
A = np.array([[3 * s / 13, 4 * t / 13, 12 / 13] for s, t in signs]).T
B = np.array([[-t * (4 / 13) / 10, s * (3 / 13) / 6, 0.02 * s * t + 0.01 * s] for s, t in signs]).T
H = allocation(A, B, C)
Hi = np.linalg.inv(H)
# The construction below places all lever arms in the x-z plane.
r0 = np.cross(A.T, B.T)
lever = r0 - (r0[:, 1] / A[1, :])[:, None] * A.T
assert np.max(abs(lever[:, 1])) < 1e-15
reaction = np.sum(A * B, axis=0)
assert np.allclose(np.cross(lever, A.T).T + A * reaction, B)
# Outputs q and psi=e1^T d2. The zero-amplitude output is the steady hover jet.
s, theta = sp.symbols("s theta", real=True)
q = sp.Matrix(
    [
        sp.Rational(7, 100) * s**4,
        -sp.Rational(45, 1000) * s**4 + sp.Rational(2, 100) * s**5,
        sp.Rational(2, 100) * s**4,
    ]
)
psi = sp.Rational(1, 5) * s**3
F = q.diff(s, 2) + sp.Matrix([0, 0, sp.Rational(981, 100)])
# d2=(psi,y,z), F dot d2=0 and norm(d2)=1, choose y>0 near centre.
Fx, Fy, Fz = F
L = Fy**2 + Fz**2
c0 = -Fx * psi
R0 = sp.sqrt((1 - psi**2) * L - c0**2)
d2 = sp.Matrix([psi, (c0 * Fy + Fz * R0) / L, (c0 * Fz - Fy * R0) / L])
# Orthogonal basis in d2-perp; evaluate basis and derivatives numerically.
base_expr = [F, F.diff(s), F.diff(s, 2), d2, d2.diff(s), d2.diff(s, 2), d2.diff(s, 3), q, q.diff(s)]
base_fun = sp.lambdify(s, base_expr, "numpy", cse=True)


# Compute F, d2 jets and normalize F with ordinary second derivative formula.
def base(s0):
    """Evaluate force, mass normal and their derivatives on the chosen branch."""
    f, fd, fdd, n, nd, ndd, nddd, qq, qd = [np.asarray(v, dtype=float).reshape(3) for v in base_fun(s0)]
    norm = np.linalg.norm(f)
    nf = f @ fd / norm
    nff = (fd @ fd + f @ fdd - nf * nf) / norm
    b0 = f / norm
    b0d = (fd - nf * b0) / norm
    b0dd = (fdd - nff * b0 - 2 * nf * b0d) / norm
    c = np.cross(n, b0)
    cd = np.cross(nd, b0) + np.cross(n, b0d)
    cdd = np.cross(ndd, b0) + 2 * np.cross(nd, b0d) + np.cross(n, b0dd)
    return f, fd, fdd, n, nd, ndd, nddd, qq, qd, b0, b0d, b0dd, c, cd, cdd


# For G(s,theta) use analytic partial derivatives of vector factors.
# At fixed theta: b=b0 cos+ c sin, d1=c cos-b0 sin. theta derivatives b_theta=d1, d1_theta=-b.
def reconstruct(s0):
    """Solve the second attitude coordinate and reconstruct the original wrench."""
    f, fd, fdd, n, nd, ndd, nddd, qq, qd, b0, b0d, b0dd, c, cd, cdd = base(s0)

    def evaluate(th, full=False):
        """Evaluate the implicit equation or differentiate it twice on its root."""
        co, si = np.cos(th), np.sin(th)
        b = b0 * co + c * si
        d = c * co - b0 * si
        bs = b0d * co + cd * si
        ds = cd * co - b0d * si
        bss = b0dd * co + cdd * si
        dss = cdd * co - b0dd * si
        # omega1=b dot nd, omega3=-d dot nd (theta treated independent).
        x = b @ nd
        z = -d @ nd
        xs = bs @ nd + b @ ndd
        zs = -ds @ nd - d @ ndd
        xss = bss @ nd + 2 * bs @ ndd + b @ nddd
        zss = -dss @ nd - 2 * ds @ ndd - d @ nddd
        # theta derivatives x_th=-z,z_th=x
        G = f @ d - beta * delta * x * z
        if not full:
            return G
        Gs = fd @ d + f @ ds - beta * delta * (xs * z + x * zs)
        Gth = -f @ b - beta * delta * (x * x - z * z)
        Gss = fdd @ d + 2 * fd @ ds + f @ dss - beta * delta * (xss * z + 2 * xs * zs + x * zss)
        Gsth = -fd @ b - f @ bs - beta * delta * (2 * x * xs - 2 * z * zs)
        Gthth = -f @ d + 4 * beta * delta * x * z
        thd = -Gs / Gth
        thdd = -(Gss + 2 * Gsth * thd + Gthth * thd**2) / Gth
        bd = bs + d * thd
        dd = ds - b * thd
        bdd = bss + 2 * ds * thd + d * thdd - b * thd**2
        ddd = dss - 2 * bs * thd - b * thdd - d * thd**2
        R = np.column_stack((d, n, b))
        Rd = np.column_stack((dd, nd, bd))
        Rdd = np.column_stack((ddd, ndd, bdd))
        w = vee(R.T @ Rd)
        wd = vee(Rd.T @ Rd + R.T @ Rdd)
        tau = J @ wd + np.cross(w, J @ w)
        mu = f @ b + beta * (w[0] ** 2 + w[1] ** 2)
        u = Hi @ np.r_[m * mu, tau]
        p = qq - beta * b
        v = qd - beta * bd
        qdd = f + gravity
        pdd = qdd - beta * bdd
        res = np.linalg.norm(pdd - (gravity + R @ (A @ u) / m))
        xstate = np.r_[p, v, R.ravel(), w]
        return xstate, u, Gth, G, res, abs(n[0] - float(psi.subs(s, s0))), abs(np.linalg.det(R) - 1), mu

    th = brentq(evaluate, -0.35, 0.35, xtol=5e-15)
    return evaluate(th, True)


# Avoid repeated recomputation in solver, with exact floating time key.
rec = lru_cache(maxsize=4096)(reconstruct)
ss2 = np.linspace(-0.25, 0.25, 201)
runs = [rec(float(t)) for t in ss2]
rotor = np.array([r[1] for r in runs])
jac = np.array([r[2] for r in runs])
Gres = np.array([r[3] for r in runs])
pres = np.array([r[4] for r in runs])
mval = np.array([r[7] for r in runs])
ep, er = integrate_reference(ss2, lambda t: rec(float(t))[0], lambda t: rec(float(t))[1], A, B, J)
assert rotor.min() > 0 and rotor.max() < 6 and jac.max() < 0 and pres.max() < 1e-10 and ep.max() < 1e-8
assert er.max() < 1e-8 and np.abs(Gres).max() < 1e-10
write_csv(
    "boundary_chart.csv",
    [
        "t_s",
        "mu_m_s2",
        "u1_N",
        "u2_N",
        "u3_N",
        "u4_N",
        "minus_G_theta",
        "G_residual",
        "accel_residual_m_s2",
        "pos_error_m",
        "R_error_F",
    ],
    np.column_stack((ss2, mval, rotor, -jac, Gres, pres, ep, er)),
)
results["boundary"] = {
    "m": m,
    "J": J.tolist(),
    "A": A.tolist(),
    "B": B.tolist(),
    "C": C.tolist(),
    "beta": beta,
    "rotor_positions": lever.tolist(),
    "reaction_lengths": reaction.tolist(),
    "interval": [-0.25, 0.25],
    "rotor_range": [float(rotor.min()), float(rotor.max())],
    "mu_range": [float(mval.min()), float(mval.max())],
    "min_minus_G_theta": float(-jac.max()),
    "max_G_residual": float(abs(Gres).max()),
    "max_accel_residual": float(pres.max()),
    "max_position_error_m": float(ep.max()),
    "max_attitude_matrix_error_F": float(er.max()),
    "max_analysis_scalar_error": float(max(r[5] for r in runs)),
    "max_det_R_error": float(max(r[6] for r in runs)),
    "det_allocation": float(np.linalg.det(H)),
}

# Publication figure: preserve the full force range and resolve the individual
# sampled histories in a detail inset. Numerical data and reconstruction above
# are unchanged from the supplied v11 script.
plt.rcParams.update({"font.size": 9, "axes.labelsize": 9,
                     "axes.titlesize": 10, "legend.fontsize": 8,
                     "font.family": "serif", "font.serif": ["DejaVu Serif"],
                     "mathtext.fontset": "stix", "pdf.fonttype": 42,
                     "ps.fonttype": 42, "axes.unicode_minus": False})
blue, orange, gray = "#2878A5", "#B65E30", "#777777"
fig, axs = plt.subplots(1, 2, figsize=(7.15, 2.85), sharey=True,
                        constrained_layout=True)
for ax, t in zip(axs, (ss, ss2)):
    ax.fill_between(t, 0, 6, color="#eeeeee")
    ax.axhline(6, color=gray, ls="--", lw=0.8)
    ax.axhline(0, color=gray, lw=0.8)
    ax.set(xlabel="Time (s)", ylim=(-0.12, 6.3), yticks=[0, 2, 4, 6])
    ax.tick_params(direction="out", length=3)
axs[0].plot(ss, us[:, 0], color=orange, lw=1.6, label="all four rotors")
axs[0].set(ylabel="Rotor force (N)", title="(a) Intrinsic singularity")
axs[0].legend(loc="upper right", bbox_to_anchor=(1, 0.95), frameon=False)
axs[1].fill_between(ss2, rotor.min(axis=1), rotor.max(axis=1),
                    color=blue, alpha=0.34)
axs[1].plot(ss2, rotor.mean(axis=1), color=blue, lw=0.9)
axs[1].set(title="(b) Planar reconstruction")
# The inset uses the same 201 samples as the full-range envelope.
detail = axs[1].inset_axes([0.16, 0.14, 0.78, 0.30])
colors = ["#205B82", "#B65E30", "#47794D", "#794377"]
styles = ["-", "--", "-.", ":"]
handles = []
for i, (color, style) in enumerate(zip(colors, styles)):
    handle, = detail.plot(ss2, rotor[:, i], color=color, ls=style,
                          lw=1.05, label=rf"$u_{i + 1}$")
    handles.append(handle)
detail.set(xlim=(-0.25, 0.25), ylim=(3.12, 3.28),
           xticks=[-0.25, 0, 0.25], yticks=[3.14, 3.20, 3.26])
detail.set_title("Sampled rotor forces (N)", fontsize=7.5, pad=3)
detail.tick_params(axis="both", labelsize=7, length=2, pad=2)
detail.grid(axis="y", color="#dddddd", linewidth=0.45)
for spine in detail.spines.values():
    spine.set_color(gray)
    spine.set_linewidth(0.65)
axs[1].indicate_inset_zoom(detail, edgecolor=gray, linewidth=0.65, alpha=0.65)
axs[1].legend(handles=handles, loc="upper center", bbox_to_anchor=(0.5, 0.95),
              ncol=4, frameon=False,
              handlelength=1.7, columnspacing=0.9, handletextpad=0.45)
fig.savefig(FIG / "new_witnesses.pdf", bbox_inches="tight")
fig.savefig(FIG / "new_witnesses.png", dpi=300, bbox_inches="tight")
plt.close(fig)
(DATA / "results.json").write_text(json.dumps(results, indent=2) + "\n")
print(json.dumps(results, indent=2))
