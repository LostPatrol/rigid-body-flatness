"""Verify the skew rotor design, analytic singular spin and its regular continuation."""

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp


MASS = sp.Rational(6, 5)  # Vehicle mass in kg.
INERTIA = sp.diag(46, 46, 87)/5000  # Body principal moments in kg m^2.
GRAVITY = sp.Rational(981, 100)  # Gravitational acceleration in m/s^2.
CENTER_SPIN = 10  # Angular speed in rad/s at the common initial condition.
WINDOW = sp.Rational(3, 1000)  # Half-width of the tested time interval in seconds.
AXIS = sp.eye(3)[:, 2]  # Positive effective thrust axis.


def hat(v):
    """Represent cross product by v in body or inertial coordinates."""
    x, y, z = v
    return sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def allocation():
    """Check mount realization, raw rank, basis covariance and axis orientation."""
    radial = sp.Matrix([[1, 0, -1, 0], [0, 1, 0, -1], [0, 0, 0, 0]])
    force = (7*radial + 24*AXIS*sp.ones(1, 4))/25
    moment = -sp.Rational(7, 100)*hat(AXIS)*radial + AXIS*sp.Matrix([[1, -1, 1, -1]])/50
    for i in range(4):
        direction, wrench = force[:, i], moment[:, i]
        lever, reaction = direction.cross(wrench), direction.dot(wrench)
        assert direction.dot(direction) == 1
        assert lever.cross(direction)+reaction*direction == wrench
    transform = (AXIS.T*force).col_join(moment)
    projection = sp.eye(3)-AXIS*AXIS.T
    coupling = projection*force*moment.T*(moment*moment.T).inv()
    assert moment.rank() == 3 and force.col_join(moment).rank() == 4
    assert transform.det() == -sp.Rational(294, 390625)
    assert coupling == 4*hat(AXIS) and force*transform.inv() == AXIS.row_join(coupling)
    reversed_transform = (-AXIS.T*force).col_join(moment)
    assert force*reversed_transform.inv() == (-AXIS).row_join(coupling)
    rotation = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    a, b, c = rotation*AXIS, rotation*moment, rotation*force
    rotated = (sp.eye(3)-a*a.T)*c*b.T*(b*b.T).inv()
    assert rotated == rotation*coupling*rotation.T
    print(f"PASS physical columns, signed allocation and rotated frame; det H = {transform.det()}")
    return force, moment, coupling


def exact_spin(coupling):
    """Derive T, L, K and the formal certificate from the original angular variation."""
    s, h, spin = sp.symbols("s h Omega0", real=True)
    gamma = INERTIA[2, 2]/MASS
    weight = 1+h**2*s**2
    omega = spin/sp.sqrt(weight)
    mu = 4*gamma*spin*h/weight**sp.Rational(3, 2)
    projection = sp.eye(3)-AXIS*AXIS.T
    w = omega*AXIS
    angular = -INERTIA*hat(w)-hat(INERTIA*w)+hat(w)*INERTIA
    # All matrices here commute with rotations about the constant thrust axis.
    shear = coupling*INERTIA/MASS
    drift = coupling*angular/MASS
    force_matrix = -mu*hat(AXIS)-drift.diff(s)
    assert shear == 4*INERTIA[0, 0]*hat(AXIS)/MASS
    assert (drift-4*gamma*omega*projection).applyfunc(sp.simplify).is_zero_matrix
    adjoint = sp.Matrix([1, h*s, 0])
    assert adjoint.dot(AXIS) == 0
    angular_row = force_matrix.T*adjoint-drift.T*adjoint.diff(s)
    assert angular_row.applyfunc(sp.simplify).is_zero_matrix
    assert (INERTIA*w.diff(s)+w.cross(INERTIA*w)).subs(s, 0).is_zero_matrix
    assert sp.diff(mu.subs(s, 0), h) == 4*gamma*spin

    h0 = GRAVITY/(4*gamma*CENTER_SPIN)
    trim = MASS*GRAVITY/(4*sp.Rational(24, 25))
    torque_width = INERTIA[2, 2]*CENTER_SPIN*h0**2*WINDOW/(4*sp.Rational(1, 50))
    lower = trim/(1+(h0*WINDOW)**2)**sp.Rational(3, 2)-torque_width
    upper = trim+torque_width
    assert lower > sp.Rational(118, 100) and upper < sp.Rational(494, 100)
    print(f"PASS Taylor certificate and zero center torque; trim {float(trim):.6f} N, "
          f"interval enclosure [{float(lower):.6f}, {float(upper):.6f}] N")
    return float(h0)


def integrate_spin(force, moment, h):
    """Integrate the original 12-state wrench dynamics and compare all state components."""
    force, moment, inertia = (np.array(x, dtype=float) for x in (force, moment, INERTIA))
    mass, gravity = float(MASS), float(GRAVITY)
    a = np.array([0.0, 0.0, 1.0])
    signs = np.array([1, -1, 1, -1])

    def reference(s):
        """Closed-form position, velocity, rotation and rate, starting from rest in translation."""
        root = np.sqrt(1+(h*s)**2)
        angle = CENTER_SPIN*np.arcsinh(h*s)/h
        rotation = np.array([[np.cos(angle), -np.sin(angle), 0],
                             [np.sin(angle), np.cos(angle), 0], [0, 0, 1]])
        position = gravity*(s*s/(root+1) - s*s/2)*a
        velocity = gravity*(s/root-s)*a
        return np.r_[position, velocity, rotation.ravel(), CENTER_SPIN*a/root]

    def dynamics(s, state):
        """Use only A, B, J and rotor forces in the Newton--Euler equations."""
        weight = 1+(h*s)**2
        mu = gravity/weight**1.5
        rate_derivative = -CENTER_SPIN*h*h*s/weight**1.5
        rotors = mass*mu/(4*0.96) + signs*inertia[2, 2]*rate_derivative/(4*0.02)
        rotation, w = state[6:15].reshape(3, 3), state[15:18]
        x, y, z = w
        skew = np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])
        acceleration = -gravity*a+rotation@force@rotors/mass
        angular = np.linalg.solve(inertia, moment@rotors-np.cross(w, inertia@w))
        return np.r_[state[3:6], acceleration, (rotation@skew).ravel(), angular]

    maxima = np.zeros(4)
    for end in [-float(WINDOW), float(WINDOW)]:
        times = np.linspace(0, end, 101)
        solution = solve_ivp(dynamics, (0, end), reference(0), method="DOP853",
                             t_eval=times, rtol=2e-12, atol=2e-13)
        assert solution.success
        error = solution.y.T-np.array([reference(s) for s in times])
        for i, group in enumerate([slice(0, 3), slice(3, 6), slice(6, 15), slice(15, 18)]):
            maxima[i] = max(maxima[i], np.linalg.norm(error[:, group], axis=1).max())
    assert np.all(maxima < 1e-9)
    print("PASS original A,B integration at 201 points; peak p,v,R,omega errors "
          + ", ".join(f"{x:.3e}" for x in maxima))


def check_regular_center(force, moment):
    """Solve the constrained center equations exactly before and after a physical perturbation."""
    n, tangent = sp.eye(3)[:, 0], sp.eye(3)[:, 1]
    h = sp.symbols("h")
    w = sp.Matrix(sp.symbols("w1:4"))
    center = CENTER_SPIN*AXIS
    substitutions = dict(zip(w, center))
    # Both moment-row tolerances and inertial products break the ideal skew symmetry.
    moment_change = sp.diag(sp.Rational(101, 100), sp.Rational(99, 100), 1)
    inertia_change = sp.Matrix([[0, 1, 0], [1, -1, 1], [0, 1, 1]])/20000
    for label, b, j in [("nominal", moment, INERTIA),
                        ("perturbed", moment_change*moment, INERTIA+inertia_change)]:
        assert (j.trace()*sp.eye(3)/2-j).is_positive_definite
        transform = (AXIS.T*force).col_join(b)
        assert b.rank() == 3 and transform.det() != 0 and b*sp.ones(4, 1) == sp.zeros(3, 1)
        momentum = (sp.eye(3)-AXIS*AXIS.T)*force*b.T*(b*b.T).inv()*j/MASS
        quad = momentum*j.inv()*w.cross(j*w)-w.cross(momentum*w)
        hessians = [sp.hessian(entry, tuple(w)) for entry in quad]
        lam1 = h*tangent
        dn, dn1 = lam1-center.cross(n), -center.cross(lam1)
        hn = hessians[0]
        hdn = sum((component*mat for component, mat in zip(dn, hessians)), sp.zeros(3))
        pi = hn*center-momentum.T*lam1
        e0 = (quad.subs(substitutions).cross(n)-(momentum*center).cross(lam1)
              +pi.cross(center)-hdn*center+momentum.T*dn1)
        # Second derivative of the moving constraint imposes tangent.dot(Dw)=0 here.
        matrix = (-hn*n).row_join(-hn*AXIS).row_join(tangent)
        solution = -matrix.inv()*e0
        multiplier = sp.expand(solution[2])
        derivative = sp.diff(multiplier, h)
        assert derivative != 0
        if label == "nominal":
            assert derivative == 4*INERTIA[2, 2]*CENTER_SPIN/MASS
            assert hn.extract([0, 2], [0, 2]).det() == -(4*INERTIA[2, 2]/MASS)**2
        selected = (GRAVITY-multiplier.subs(h, 0))/derivative
        assert multiplier.subs(h, selected) == GRAVITY
        acceleration = (solution[0]*n+solution[1]*AXIS).subs(h, selected)
        torque = j*acceleration+center.cross(j*center)
        rotors = transform.inv()*sp.Matrix([MASS*GRAVITY, *torque])
        assert all(0 < u < 6 for u in rotors)
        if label == "perturbed":
            assert momentum+momentum.T != sp.zeros(3) and torque != sp.zeros(3, 1)
        print(f"PASS {label} regular center: dmu/dh={float(derivative):.7f}, "
              f"h={float(selected):.7f}, force range {float(min(rotors)):.6f}.."
              f"{float(max(rotors)):.6f} N")


if __name__ == "__main__":
    a_matrix, b_matrix, c_matrix = allocation()
    slope = exact_spin(c_matrix)
    integrate_spin(a_matrix, b_matrix, slope)
    check_regular_center(a_matrix, b_matrix)
