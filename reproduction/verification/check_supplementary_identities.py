"""Exact algebra checks for selected new supplementary derivations.

These are coefficient identities, not numerical validation of the theorems.
They do not replace the proofs or test the full classification.
"""
import sympy as S


def eq(a,b):
    if isinstance(a,S.MatrixBase):
        assert (a-b).applyfunc(S.simplify).is_zero_matrix, (a,b)
    else:
        assert S.simplify(a-b)==0,(a,b)


def hat(v):
    x,y,z=v
    return S.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])


e1,e2,a=[S.eye(3)[:,i] for i in range(3)]
P=S.diag(1,1,0); Ha=hat(a)
x,y,z=S.symbols('x y z',real=True); w=S.Matrix([x,y,z])
alpha,beta,Jx,Jz,Jxz=S.symbols('alpha beta Jx Jz Jxz',real=True)
J=S.Matrix([[Jx,0,Jxz],[0,Jx+Jz,0],[Jxz,0,Jz]])
delta,eps=2*Jz/(Jx+Jz),Jxz/(Jx+Jz)
F0=delta*x*z+eps*(x*x-z*z)
f=S.Matrix([-y*z,x*z-F0,x*y]); M=alpha*P+beta*Ha
Q=S.Matrix([beta*F0,-alpha*F0,-beta*(x*x+y*y)])
eq(J*f,w.cross(J*w)); eq(M*f-w.cross(M*w),Q)
print('PASS planar Euler components and quadratic coupling (S2)')
# Pure-axis spin with n on the unit circle. Rational parametrization
# verifies the identity on an open dense set without trigonometric simplification.
r,v,X,Z=S.symbols('r v X Z',real=True)
n=S.Matrix([(1-r*r)/(1+r*r),2*r/(1+r*r),0]); t=Ha*n
nx,ny=n[:2]; Bn=beta*nx-alpha*ny; Bt=-beta*ny-alpha*nx
H0=S.Matrix([[2*eps,0,delta],[0,0,0],[delta,0,-2*eps]])
rate=v*a; accel=X*n+Z*a
pi=Bn*H0*rate; dp=Bn*H0*accel-v*Bt*H0*rate
E=Q.subs({x:0,y:0,z:v}).cross(n)+pi.cross(rate)-dp
Astar=2*eps*nx*X+delta*Z
eq(n.dot(E),delta*v*v*(Bt*nx-Bn*ny)-Bn*nx*Astar)
eq(a.dot(E),-eps*v*v*Bt-Bn*(delta*nx*X-2*eps*Z))
eq(t.dot(E),-delta*v*v*(Bn*nx+Bt*ny)+Bn*ny*Astar)
eq(-(-delta*v*v*(Bn*nx+Bt*ny)+ny*delta*v*v*(Bt-Bn*ny/nx)),delta*v*v*Bn/nx)
# remaining skew case
Qb=Q.subs(alpha,0); rate=S.Matrix([x,0,z]); pi=beta*H0*rate
normal=e2.dot(Qb.subs(y,0).cross(e1)+pi.cross(rate))
eq(-normal,beta*((1-delta)*x*x+4*eps*x*z+delta*z*z))
print('PASS both nondegenerate planar multiplier identities (S2)')
# Case II boundary: a=e3; physical equality forces J3=J1+J2.
Jb=S.diag(Jx,Jz,Jx+Jz); s1,s2=S.symbols('s1 s2')
Mb=S.Matrix([[s1,s2,0],[s2,-s1,0],[0,0,0]])
fb=Jb.inv()*w.cross(Jb*w)
eq(fb.jacobian(w).subs({x:0,y:0,z:1}),-Ha)
eq(P*(Mb*fb-w.cross(Mb*w)),S.zeros(3,1))
print('PASS Case II boundary anti-commutation and transverse cancellation (S3)')
# Case III(a), use n=e1, t=e2 without loss in its adapted frame.
k,c1,c2,A11,A12,A21,A22,dz=S.symbols('k c1 c2 A11 A12 A21 A22 dz')
Mc=S.Matrix([[A11,A12,c1],[A21,A22,c2],[0,0,0]])
Dc=c2; Gc=c1; rate=S.Matrix([x,0,z]);
Qh=-Ha*(Mc*a)*z*z+k*z*Ha*P*rate
Qa=-a.dot(rate.cross(Mc*rate)); Qc=Qh+Qa*a
pi=2*Dc*z*a-k*z*e2
dpi=-k*z*z*e1-k*dz*e2+2*(z*z*Gc+Dc*dz)*a
E=Qc.cross(e1)+pi.cross(rate)-dpi
eq(E,S.Matrix([0,Dc*x*z+k*dz-x*x*A21,-2*Dc*dz-Gc*z*z]))
print('PASS Case III(a) tangent and normal projections (S3)')
# General transverse standard form: Case III(b) components at w=n.
l1,l2=S.symbols('l1 l2'); ell=S.Matrix([l1,l2,0]); d=-Ha*(Mc*a+k*ell)/(1+ell.dot(ell)); L=z+ell.dot(P*w)
Qh=d*L**2+k*L*Ha*P*w; Qg=Qh-a.dot(w.cross(Mc*w))*a
n=e1; t=e2; Hn=S.hessian(n.dot(Qg),(x,y,z))
vec=Qg.subs({x:1,y:0,z:0})+Hn*n
Pn=2*d.dot(n)*ell.dot(t)+ell.dot(n)*d.dot(t)
eq(t.dot(vec),ell.dot(n)*Pn); eq(a.dot(vec),2*d.dot(n)*ell.dot(n)-t.dot(Mc*n))
print('PASS Case III(b) affine-adjoint projection identities (S3)')
# Case III(c), expand Mf_E from standard form with c=0, ell=l e1.
l=S.symbols('l',positive=True); ell=S.Matrix([l,0,0]); d=-k*l*e2/(1+l*l)
Mc=Mc.subs({c1:0,c2:0}); L=z+l*x
res=d*L**2+k*L*Ha*P*w+z*Ha*Mc*w
expected=S.Matrix([-k*l*x*y-z*(A21*x+(A22+k)*y),k*l/(1+l*l)*(x*x-z*z)+(A11+k*(1-l*l)/(1+l*l))*x*z+A12*y*z,0])
eq(res,expected)
print('PASS Case III(c) polynomial expansion (S3)')
