"""Check the geometric identities, weighted ranks and perturbation minors in v8."""

import sympy as sp


TIME = sp.symbols("s", real=True)  # Taylor coordinate about the motion center.
AXIS = sp.Matrix([0, 0, 1])  # Oriented thrust direction in the adapted body frame.


def hat(vector):
    """Return the matrix acting by left cross product."""
    x, y, z = vector
    return sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def verify_planar_geometry():
    """Recover the cubic, axis-angle boundary and local zero-thrust chart."""
    jx, jz, jxz, beta = sp.symbols("Jx Jz Jxz beta", nonzero=True)
    x, y, z = sp.symbols("x y z")
    inertia = sp.Matrix([[jx, 0, jxz], [0, jx+jz, 0], [jxz, 0, jz]])
    momentum = beta*hat(AXIS)
    rate = sp.Matrix([x, y, z])
    quadratic = momentum*inertia.inv()*rate.cross(inertia*rate) - rate.cross(momentum*rate)
    delta, epsilon = 2*jz/(jx+jz), jxz/(jx+jz)
    binary = delta*x*z + epsilon*(x**2-z**2)
    assert (quadratic - beta*sp.Matrix([binary, 0, -x**2-y**2])).applyfunc(sp.cancel).is_zero_matrix
    assert sp.cancel(sp.Matrix([x, y, 0]).dot(quadratic) - beta*x*binary) == 0

    # Twice the planar principal product minus the axis inertia times their sum.
    discriminant = 2*(jx*jz-jxz**2) - jz*(jx+jz)
    assert sp.expand(discriminant - (jz*(jx-jz)-2*jxz**2)) == 0
    small, large = sp.symbols("Jminus Jplus", positive=True)
    sine_squared = small/(small+large)
    boundary = small*(1-sine_squared) + large*sine_squared
    assert sp.simplify(boundary - 2*small*large/(small+large)) == 0
    assert sp.simplify(boundary.subs(large, small) - small) == 0

    # At zero thrust and constant normal spin, synthesize the observed axis again.
    spin = sp.symbols("Omega", nonzero=True, real=True)
    axis = sp.Matrix([sp.sin(spin*TIME), 0, sp.cos(spin*TIME)])
    shifted_force = beta*axis.diff(TIME, 2)
    scale = -beta*spin**2
    assert (shifted_force/scale - axis).applyfunc(sp.simplify).is_zero_matrix
    assert sp.simplify(shifted_force.dot(axis) + beta*spin**2) == 0
    # A prescribed translating-frame displacement cancels in both acceleration reconstructions.
    shift = sp.Matrix([sp.exp(TIME), sp.sin(TIME), TIME**4])
    assert ((beta*axis+shift).diff(TIME, 2)-shift.diff(TIME, 2)-shifted_force).is_zero_matrix
    print("PASS planar cubic, harmonic-mean and equal-moment boundary, zero-thrust chart, prescribed drift")


def verify_weighted_ranks():
    """Compute exact ranks of the two variational blocks for polynomial slopes."""
    # Normalizing (f1,f2,1) multiplies both blocks by a unit Taylor series.
    histories = [(0, 0), (TIME, 0), (TIME, TIME**2), (TIME**2, TIME**4),
                 (TIME+TIME**3, 2*TIME**2+TIME**5), (TIME**5, TIME**9)]
    cases = set()
    count = 0
    for slope1, slope2 in histories:
        polynomials = [sp.Poly(f, TIME) for f in [slope1, slope2, 1]]
        last = int(max(p.degree() for p in polynomials))

        def coefficient(degree):
            """Taylor column, including a zero column outside the support."""
            if degree < 0:
                return sp.zeros(3, 1)
            return sp.Matrix([p.nth(degree) for p in polynomials])

        thrust_rows = [coefficient(j).T.row_join(coefficient(j-1).T)
                       for j in range(max(16, last+3))]
        axis_index = next((j for j in range(last+2)
                           if sp.Matrix.vstack(*thrust_rows[:j+1]).rank() == 6), sp.oo)
        for k in [0, 1, 2, 3, 5, 7, sp.oo]:
            result = sp.oo
            for q in range(2, len(thrust_rows)+1):
                rows = thrust_rows[:q]
                if k != sp.oo:
                    rows += [hat(coefficient(j-k)).row_join(hat(coefficient(j-k-1)))
                             for j in range(q-2)]
                if sp.Matrix.vstack(*rows).rank() == 6:
                    result = q
                    break
            if k == sp.oo:
                expected = axis_index+1
                cases.add("zero series, finite K" if axis_index != sp.oo else "both infinite")
            elif axis_index <= k+1:
                expected = axis_index+1
                cases.add("early axis rank")
            else:
                dimension = sp.Matrix.hstack(*(coefficient(j) for j in range(k+2))).rank()
                expected = k+3 if dimension == 3 else k+4
                cases.add("three directions" if dimension == 3 else "fewer directions")
            assert result == expected, (slope1, slope2, k, result, expected)
            if k == 0:
                assert result == 4
            count += 1
    assert len(cases) == 5
    print(f"PASS all five order cases in {count} exact tests, including both infinite-series ranks")


def verify_perturbation_minors():
    """Use exact Taylor coefficients to test generic and constant reference axes."""
    amplitude = sp.symbols("epsilon")
    for n in [2, 4, 8, 12]:
        degrees = [0, 1, n+2, n+3, n+5, n+6]
        for original in [False, True]:
            # Nonconstant reference tails exercise cancellation at isolated amplitudes.
            slopes = [sum((1+i*j+j**3)*TIME**j for j in range(n+7)) if original else 0
                      for i in (1, 3)]
            f = slopes[0] + amplitude*TIME**(n+2)
            g = slopes[1] + amplitude*TIME**(n+5)
            series = [sp.Poly(v, TIME) for v in [1, TIME, f, TIME*f, g, TIME*g]]
            minor = sp.Matrix([[v.nth(j) for v in series] for j in degrees])
            determinant = sp.Poly(minor.det(), amplitude)
            assert determinant.degree() == 4 and determinant.LC() == 1
            if not original:
                rows = [[v.nth(j).subs(amplitude, 1) for v in series] for j in range(n+7)]
                assert sp.Matrix(rows[:-1]).rank() == 5 and sp.Matrix(rows).rank() == 6
    print("PASS monic degree-four perturbation minors and K=N+6 for the constant reference")


def verify_matched_variation():
    """Evaluate the two variational rows on the same tilted, full-axis-rank perturbation."""
    # Dimensionless strict-inertia member of the plotted family: J=I, C=P, m=Omega=1.
    e1, e2 = sp.eye(3)[:, 0], sp.eye(3)[:, 1]
    projection = sp.eye(3)-AXIS*AXIS.T
    adjoint = (1+TIME)*e1
    for n in [2, 4]:
        degree = n+2

        def cut(matrix):
            """Keep just the certified polynomial jet after each matrix product."""
            def truncate(entry):
                """Discard coefficients strictly above the available Taylor order."""
                return sum(c*TIME**j for (j,), c in sp.Poly(entry, TIME).terms() if j <= degree)
            return matrix.applyfunc(truncate)

        # For slopes (s^(N+2),s^(N+5)), the shortest rotation from a to b
        # is I+s^(N+2) hat(e2) through the degree used in the force variation.
        cosine = sp.cos(TIME).series(TIME, 0, degree+1).removeO()
        sine = sp.sin(TIME).series(TIME, 0, degree+1).removeO()
        axial_rotation = sp.Matrix([[cosine, -sine, 0], [sine, cosine, 0], [0, 0, 1]])
        rotation = cut((sp.eye(3)+TIME**degree*hat(e2))*axial_rotation)
        body_skew = cut(rotation.T*rotation.diff(TIME))
        rate = sp.Matrix([body_skew[2, 1], body_skew[0, 2], body_skew[1, 0]])
        mu = sum((-TIME)**j for j in range(degree+1))
        axis = rotation*AXIS
        shear = cut(rotation*projection*rotation.T)
        drift = cut(-rotation*projection*hat(rate)*rotation.T)-2*shear.diff(TIME)
        force = cut(axis*mu + rotation*projection*rate.diff(TIME))
        angular = -hat(force)-shear.diff(TIME, 2)-drift.diff(TIME)
        h_mu = sp.Poly(adjoint.dot(axis), TIME)
        h_eta = cut(angular.T*adjoint-drift.T*e1)
        assert all(h_mu.nth(j) == 0 for j in range(n+2)) and h_mu.nth(n+2) == 1
        assert all(sp.Poly(entry, TIME).nth(j) == 0 for entry in h_eta for j in range(n))
    print("PASS coupled perturbed plant: same affine pair in ker V_(N+2), with full axis rank")


if __name__ == "__main__":
    verify_planar_geometry()
    verify_weighted_ranks()
    verify_perturbation_minors()
    verify_matched_variation()
