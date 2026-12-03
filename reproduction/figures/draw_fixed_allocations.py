#!/usr/bin/env python3
"""Three-panel vector schematic for fixed four-input rotor allocations.

All rotor positions and thrust directions are rational SI parameters. Geometry is
orthographically projected from 3D: disk normals, rays and true angle arcs use
exactly the same direction vectors. Ranks are checked symbolically with SymPy.
Run with Python 3, numpy, sympy and matplotlib; output is PDF/SVG/PNG/JSON.
"""
import argparse
from pathlib import Path
import json
import numpy as np
import sympy as sp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Polygon
from matplotlib.lines import Line2D
from matplotlib import rcParams

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent,
                    help="Directory for the figure files and geometry JSON")
OUT = parser.parse_args().output
OUT.mkdir(parents=True, exist_ok=True)
R = sp.Rational
Z = np.array([0.,0.,1.]); ZERO = np.zeros(3)
LENGTH = .12  # plotting scale in metres

def unit_direction(x, y):
    """Rational inverse stereographic map, z-axis is its origin."""
    x,y = R(x),R(y); h=1+x*x+y*y
    return sp.Matrix([2*x/h,2*y/h,(1-x*x-y*y)/h])

def configuration(positions, stereo):
    return (sp.Matrix([[R(v) for v in row] for row in positions]).T,
            sp.Matrix.hstack(*(unit_direction(*xy) for xy in stereo)))

cross = [('0.12','0','0'),('0','0.12','0'),('-0.12','0','0'),('0','-0.12','0')]
# The rotated mount cross separates the projected tilt arcs.
rotated_cross = [(str(x),str(y),'0') for x,y in [(R('0.12')*R(12,13),R('0.12')*R(5,13)),(-R('0.12')*R(5,13),R('0.12')*R(12,13)),(-R('0.12')*R(12,13),-R('0.12')*R(5,13)),(R('0.12')*R(5,13),-R('0.12')*R(12,13))]]
general = [('0.165','0.085','-0.075'),('0.04','0.085','0'),('-0.115','0.018','0.12'),('-0.045','-0.16','0')]
# Preserve the original geometry keys for comparison with the archived data.
configs = {
 'a': configuration(cross, [(0,0)]*4),
 'c': configuration(rotated_cross, [('1/10',0),(0,'1/5'),('-0.27','0.11'),('0.28','-0.32')]),
 'f': configuration(general, [('0.10','-0.04'),('0.07','0.23'),('-0.23','0.025'),('-0.12','-0.30')])
}
KAPPA = [(-1)**i*R('0.018') for i in range(4)]
KAPPA_BY_PANEL={name:([(-1)**i*R('0.035') for i in range(4)] if name=='c' else KAPPA) for name in configs}

def rational_strings(M): return [[str(M[i,j]) for j in range(M.cols)] for i in range(M.rows)]

def check(name, rs, A):
    assert all((A[:,i].dot(A[:,i])-1)==0 for i in range(4))
    kappa=KAPPA_BY_PANEL[name]
    B = sp.Matrix.hstack(*(rs[:,i].cross(A[:,i])+kappa[i]*A[:,i] for i in range(4)))
    rankA,rankB,rankAB = A.rank(),B.rank(),A.col_join(B).rank()
    assert rankB==3 and rankAB==4
    n = B.nullspace()[0]; n = n/sum(n)
    assert all(x>0 for x in n)
    av = A*n; a = sp.simplify(av/av.norm())
    H = (a.T*A).col_join(B)
    # exact ranks of C follow because A H^{-1}=[a,C], a^T C=0.
    inv = sp.simplify(A*H.inv()); C = inv[:,1:]
    assert all(sp.simplify(x)==0 for x in inv[:,0]-a)
    assert all(sp.simplify(x)==0 for x in a.T*C)
    assert C.rank()==rankA-1
    det = sp.Matrix.hstack(*(rs[:,j]-rs[:,0] for j in (1,2,3))).det()
    assert (det != 0) == (name == 'f')
    floats=lambda M: np.array(M,dtype=float)
    dirs=floats(A).T
    return dict(positions_m=rational_strings(rs.T),unit_directions=rational_strings(A.T),
        kappa_m=list(map(str,kappa)),rank_A=rankA,rank_B=rankB,rank_stacked_AB=rankAB,
        rank_C=rankA-1,affine_volume_determinant_m3=str(det),
        normalized_positive_torque_free_input=[float(v) for v in n],
        effective_axis=floats(a).ravel().tolist(),C_per_m=floats(C).tolist(),
        tilt_deg=np.rad2deg(np.arccos(np.clip(dirs[:,2],-1,1))).tolist())

checks={name:check(name,*pair) for name,pair in configs.items()}
# The inverse cosine is injective on the unit directions' vertical components.
assert len(set(configs['c'][1].row(2))) == 4

rcParams.update({'font.family':'serif','font.serif':['DejaVu Serif'], 'mathtext.fontset':'stix',
                 'font.size':9,'pdf.fonttype':42,'ps.fonttype':42,'svg.fonttype':'none',
                 'axes.unicode_minus':False,'savefig.facecolor':'white'})
BLUE='#205b82'; GOLD='#af5a20'; INK='#202b32'; GRAY='#818a91'; PALE='#e2e8eb'; GUIDE='#9ba5ac'; PLANE='#dceaf0'; PURPLE='#794377'

# Panel-specific orthographic cameras. The true tilt arcs remain in their
# 3D tilt planes. The middle panel uses a lower elevation to separate arcs.
CAMERAS={'a':(35,48),'c':(48,35),'f':(25,38)}
projection_checks={}
def camera(az,el):
    azr,elr=np.deg2rad([az,el])
    right=np.array([-np.sin(azr),np.cos(azr),0.])
    up=np.array([-np.sin(elr)*np.cos(azr),-np.sin(elr)*np.sin(azr),np.cos(elr)])
    P=np.vstack([right,up]); assert np.allclose(P@P.T,np.eye(2))
    return P,np.cross(right,up)
P,VIEW=camera(*CAMERAS['a'])

def proj(p): return np.asarray(p)@P.T

def line(ax,p,q,color=GRAY,lw=1.35,ls='-',z=3):
    xy=proj([p,q]); ax.plot(xy[:,0],xy[:,1],color=color,lw=lw,ls=ls,zorder=z,solid_capstyle='round')

def arrow(ax,p,q,color=BLUE,lw=1.25,ms=7,z=6):
    p2,q2=proj(p),proj(q)
    ax.add_patch(FancyArrowPatch(p2,q2,arrowstyle='-|>',mutation_scale=ms,
        shrinkA=0,shrinkB=0,lw=lw,color=color,zorder=z,capstyle='round',joinstyle='round'))

def text(ax,p,s,offset=(0,0),**kw):
    x,y=proj(p)+np.array(offset); return ax.text(x,y,s,**kw)

def disk_basis(d):
    # Select a numerically well-conditioned tangent vector.
    e=np.eye(3)[np.argmin(np.abs(d))]; u=np.cross(d,e); u/=np.linalg.norm(u)
    v=np.cross(d,u)
    assert abs(u@d)<1e-13 and abs(v@d)<1e-13
    return u,v

def rotor(ax,r,d,highlight=False):
    u,v=disk_basis(d); t=np.linspace(0,2*np.pi,145)
    ring=r+.198*(np.cos(t)[:,None]*u+np.sin(t)[:,None]*v)
    assert np.max(np.abs((ring-r)@d))<1e-13
    ax.add_patch(Polygon(proj(ring),closed=True,facecolor='#f7e9d8' if highlight else PALE,
                         edgecolor=GOLD if highlight else '#596970',linewidth=.85,zorder=4))
    ax.scatter(*proj(r),s=5.5,c=INK,zorder=5,linewidths=0)

def tilt_arc(ax,r,d,index=None,rad=.32,offset=(0,0),label=None):
    alpha=np.arccos(np.clip(d@Z,-1,1))
    assert alpha>0
    tangent=(d-np.cos(alpha)*Z)/np.sin(alpha)
    # A single common vertex r; the arc is on the true 3D tilt plane.
    line(ax,r,r+.75*Z,GUIDE,.8,(0,(3,2)),5)
    angles=np.linspace(0,alpha,72)
    pts=r+rad*(np.cos(angles)[:,None]*Z+np.sin(angles)[:,None]*tangent)
    assert np.allclose(pts[0],r+rad*Z) and np.allclose(pts[-1],r+rad*d)
    xy=proj(pts); ax.plot(xy[:,0],xy[:,1],color=INK,lw=.85,zorder=7)
    p=r+(rad+.17)*(np.cos(alpha/2)*Z+np.sin(alpha/2)*tangent)
    text(ax,p,label if label is not None else rf'$\alpha_{index}$',offset=offset,
         fontsize=9,color=INK,ha='center',va='center',zorder=9,
         bbox=dict(facecolor='white',edgecolor='none',pad=.05,alpha=.0))

def plane_patch(ax,vertices):
    ax.add_patch(Polygon(proj(vertices),closed=True,facecolor=PLANE,edgecolor='#9ab5c4',
                         lw=.7,linestyle=(0,(3,2)),alpha=.75,zorder=0))

def frame_axes(ax,origin=ZERO,scale=.44,show_z=True):
    for i in (0,1,2) if show_z else (0,1):
        end=origin+scale*np.eye(3)[i]
        arrow(ax,origin,end,INK,.85,5.8,6)
        offsets=[(-.035,-.10),(.075,.10),(-.075,.08)]
        text(ax,end,rf'$e_{i+1}$',offset=offsets[i],fontsize=8.5,color=INK,ha='center',va='center',zorder=8)

fig=plt.figure(figsize=(7.5,2.70),facecolor='white')
# Align the three panels and their equations in a single row.
cols=[.012,.344,.676]
pw=.312
titles={'a':'Parallel thrust','c':'Multidirectional tilts','f':'General allocation'}
for ix,(name,title) in enumerate(titles.items()):
    ax=fig.add_axes([cols[ix],.225,pw,.683])
    P,VIEW=camera(*CAMERAS[name])
    rs=np.array(configs[name][0],dtype=float).T/LENGTH
    ds=np.array(configs[name][1],dtype=float).T
    a=np.array(checks[name]['effective_axis'])
    pdirs=proj(ds); pa=np.rad2deg(np.arctan2(np.abs(pdirs[:,0]),pdirs[:,1]))
    projection_checks[name]={'azimuth_deg':CAMERAS[name][0],'elevation_deg':CAMERAS[name][1], 'matrix':P.tolist(),'visible_tilt_deg':pa.tolist(), 'disk_minor_major_ratio':np.abs(ds@VIEW).tolist()}
    if name=='c': assert min(np.diff(pa))>6.0
    # Keep the extended left limit around the right panel's reference plane.
    ax.set_aspect('equal')
    ax.set_xlim(*{'a':(-1.62,1.62),'c':(-1.63,1.63),'f':(-2.05,1.76)}[name])
    ax.set_ylim(*{'a':(-1.02,1.48),'c':(-1.0,1.58),'f':(-1.71,2.40)}[name])
    ax.axis('off')
    cx=cols[ix]+pw/2
    fig.text(cx,.982,f'({"abc"[ix]})  {title}',ha='center',va='top',fontsize=9.3,fontweight='bold',color=INK)

    def footer(s,second=False,fontsize=8.7):
        """Align panel annotations across the common two text rows."""
        y=.218-(.066 if second else 0)
        fig.text(cx,y,s,ha='center',va='top',fontsize=fontsize,color=INK)

    if name=='f':
        reference_plane=np.array([[-1.05,-1.42,0], [1.52,-1.42,0], [1.52,.87,0], [-1.05,.87,0]])
        projected_plane=proj(reference_plane)
        assert np.all(projected_plane.min(axis=0)>[ax.get_xlim()[0],ax.get_ylim()[0]])
        assert np.all(projected_plane.max(axis=0)<[ax.get_xlim()[1],ax.get_ylim()[1]])
        plane_patch(ax,reference_plane)
    # The branched beam locates the mounts above and below the reference plane.
    if name=='f':
        for i in (1,2,3): line(ax,ZERO,rs[i],GRAY,2.1,z=2)
        foot=rs[0].copy(); foot[2]=0
        line(ax,rs[1],foot,GRAY,2.1,z=2); line(ax,foot,rs[0],GRAY,2.1,z=2)
    else:
        for r in rs: line(ax,ZERO,r,GRAY,2.1,z=2)
    # Draw each disk from the 3D circle normal to d; draw ray from same r.
    for i in np.argsort(rs@VIEW):
        r,d=rs[i],ds[i]
        rotor(ax,r,d,highlight=(name=='f' and i==2))
        arrow(ax,r,r+.76*d,BLUE,1.4,8)
    ax.scatter(*proj(ZERO),s=17,color=INK,linewidths=0,zorder=9)
    if name in ('a','c'):
        arrow(ax,ZERO,.97*a,GOLD,1.55,8,z=8)
        if name=='a':
            text(ax,.97*a,r'$a=e_3$',offset=(-.055,.035),ha='right',va='bottom',color=GOLD,fontsize=9.2,zorder=9)
        else:
            text(ax,.97*a,r'$a$',offset=(.035,.04),ha='center',va='bottom',color=GOLD,fontsize=10,zorder=9)
        footer(rf'$\mathrm{{rank}}\, A={checks[name]["rank_A"]},\quad \mathrm{{rank}}\, C={checks[name]["rank_C"]}$',fontsize=9.0)
    if name=='c':
        # Offset labels from their mathematically exact arcs only, never move rays.
        offsets=[(.15,-.09),(.27,-.16),(.26,-.13),(.04,.16)]
        label_offsets=[(-.19,-.25),(.10,.035),(.10,.02),(-.09,.05)]
        for i in range(4):
            tilt_arc(ax,rs[i],ds[i],index=i+1,rad=.38,offset=offsets[i])
            text(ax,rs[i]+.76*ds[i],rf'$d^{{\mathrm{{r}}}}_{i+1}$',offset=label_offsets[i],color=BLUE,fontsize=8.9,ha='center',va='bottom',zorder=10)
        footer(r'$\alpha_i\ne\alpha_j$ for $i\ne j$',second=True,fontsize=8.3)
    if name=='f':
        i=2; r,d=rs[i],ds[i]
        # The selected rotor is physically linked to CM by the same r_i vector.
        arrow(ax,ZERO,r,GOLD,1.35,7,z=5)
        text(ax,r,r'$i$',offset=(.18,-.08),color=INK,fontsize=8.7,ha='left',va='center',zorder=10)
        text(ax,.55*r,r'$r_i$',offset=(-.09,.02),color=GOLD,fontsize=10,ha='right',va='center',zorder=10)
        text(ax,r+.76*d,r'$u_i d_i^{\mathrm{r}}$',offset=(.09,.025),color=BLUE,fontsize=9.4,ha='center',va='bottom',zorder=9)
        # Reaction torque as a circular arc in the plane normal to the selected
        # shaft. Sign is set by kappa_i, not by a decorative arbitrary loop.
        u,v=disk_basis(d); ts=np.linspace(.10,1.75*np.pi,90)
        centre=r+.30*d; pts=centre+.15*(np.cos(ts)[:,None]*u+np.sin(ts)[:,None]*v)
        if KAPPA[i]<0: pts=pts[::-1]
        xy=proj(pts); ax.plot(*xy.T,color=PURPLE,lw=1.1,zorder=8)
        arrow(ax,pts[-10],pts[-1],PURPLE,1.05,6,z=9)
        text(ax,centre,r'$\kappa_i u_i d_i^{\mathrm{r}}$',offset=(.28,.01),color=PURPLE,fontsize=9.0,ha='left',va='center',zorder=10)
        # Body axes only in the generic panel. The lever moment is given by
        # the exact B-column formula; no misleading decorative torque arc.
        frame_axes(ax,scale=.34)
        footer(r'$A=[d_1^{\mathrm{r}},\ldots,d_4^{\mathrm{r}}]$',fontsize=9.0)
        footer(r'$B=[r_i\times d_i^{\mathrm{r}}+\kappa_i d_i^{\mathrm{r}}]_{i=1}^4$',second=True,fontsize=9.0)

# Shared legend uses the actual line styles. In the right panel the highlighted thrust
# is the rotor force along the same direction as the other thrust arrows.
handles=[Line2D([0,1],[0,0],color=BLUE,lw=1.5,marker='>',markevery=[1],markersize=5,label=r'Thrust direction $d_i^{\mathrm{r}}$'),
         Line2D([0,1],[0,0],color=GOLD,lw=1.5,marker='>',markevery=[1],markersize=5,label=r'Effective axis $a$'),
         Line2D([0,1],[0,0],color=GRAY,lw=2.1,label='Rigid arm'),
         Line2D([0],[0],marker='o',color=INK,ls='none',markersize=3.4,label='Center of mass')]
# Leave a clear gap beneath the panel equations.
fig.legend(handles=handles,loc='lower center',bbox_to_anchor=(.5,-.025),ncol=4,frameon=False,
           handlelength=1.6,handletextpad=.55,columnspacing=1.5,fontsize=8.2)

# Record the exact projection and data shared by every graphical primitive.
checks['_projection']={'type':'orthographic','cameras':projection_checks,'plot_length_unit_m':LENGTH}
(OUT/'fixed_allocations_checks.json').write_text(json.dumps(checks,indent=2)+'\n')
for suffix in ('pdf','svg','png'):
    fig.savefig(OUT/f'fixed_allocations.{suffix}',dpi=400 if suffix=='png' else 300,
                facecolor='white',bbox_inches='tight',pad_inches=.035)
plt.close(fig)
print('Verified all three allocations. Generated PDF, SVG, PNG and exact-parameter JSON.')
