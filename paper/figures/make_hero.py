"""Draw the page-one hero: the four stages of the proof as panels.

Printed at 0.96 of the text width (about 7 in), so the 10.5 in canvas is
scaled by about 2/3 and 13 pt type prints at about 8.7 pt. The figure
carries no computed numbers.
"""

# Standard Library
import hashlib
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

here = Path(__file__).resolve().parent
ink, teal, gold, muted = '#162F46', '#07675E', '#B07A12', '#5A6E7E'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 13,
                     'mathtext.fontset': 'dejavusans'})

fig, axes = plt.subplots(1, 4, figsize=(10.5, 2.75), dpi=300)
fig.subplots_adjust(left=0.01, right=0.99, top=0.80, bottom=0.03,
                    wspace=0.12)
s = np.linspace(0, 2 * np.pi, 721)


def frame(ax, title):
    ax.set_aspect('equal')
    ax.set_xlim(-1.55, 1.55)
    ax.set_ylim(-1.3, 1.3)
    ax.axis('off')
    ax.set_title(title, fontsize=13.5, color=ink, fontweight='bold', pad=4)


# Panel 1: a rotation-invariant but non-Euclidean ball (sup-norm style).
ax = axes[0]
frame(ax, '1. $n(X)=0$, $n\'(X)=1$')
r = 1.0 / (np.abs(np.cos(3 * s)) ** 6 * 0.18 + 0.86)
ax.fill(r * np.cos(s), r * np.sin(s), color='#E4EEF2', zorder=1)
ax.plot(r * np.cos(s), r * np.sin(s), color=ink, lw=1.6)
t = np.linspace(0.35, 1.25, 40)
ax.plot(1.32 * np.cos(t), 1.32 * np.sin(t) - 0.05, color=teal, lw=1.6)
ax.annotate('', xy=(1.32 * np.cos(1.3), 1.32 * np.sin(1.3) - 0.05),
            xytext=(1.32 * np.cos(1.2), 1.32 * np.sin(1.2) - 0.05),
            arrowprops=dict(arrowstyle='->', color=teal, lw=1.6))
ax.text(1.05, 1.08, '$e^{tS}$', color=teal, fontsize=13)
ax.text(0, -0.08, '$v(T)=\\mathrm{dist}(T,Z)$', ha='center', fontsize=11.5,
        color=ink)

# Panel 2: the top-frequency plane W and the rotation of y.
ax = axes[1]
frame(ax, '2. top frequency $\\omega$')
ax.plot(np.cos(s), np.sin(s), color=muted, lw=1.2, ls='--')
ax.annotate('', xy=(1, 0), xytext=(0, 0),
            arrowprops=dict(arrowstyle='->', color=ink, lw=2))
ax.annotate('', xy=(0, 1), xytext=(0, 0),
            arrowprops=dict(arrowstyle='->', color=teal, lw=2))
ax.text(1.05, -0.28, '$y$', fontsize=14, color=ink)
ax.text(0.1, 0.55, '$Jy$', fontsize=14, color=teal)
ax.text(-1.5, -1.22, '$S\'(Sy)\\in Z\\,y+\\mathbb{R}y$', fontsize=12,
        color=ink)

# Panel 3: the two faces at y shrink to points.
ax = axes[2]
frame(ax, '3. faces are points')
ax.plot(np.cos(s), np.sin(s), color=ink, lw=1.6)
ax.plot([1, 1], [-0.75, 0.75], color=gold, lw=2.2)
ax.plot([0.75, 1.25], [0.55, -0.55], color='#B03A2E', lw=2.2)
ax.plot([0.75, 1.25], [-0.55, 0.55], color='#B03A2E', lw=2.2)
ax.plot([1], [0], 'o', color=teal, ms=8, zorder=5)
ax.text(-1.5, -1.22, '$F_h=\\{y\\}$, $F^*_y=\\{h\\}$', fontsize=12,
        color=ink)
ax.text(-0.1, 0.05, 'rank-two\n$T_a$', fontsize=11.5, color=muted,
        ha='center')

# Panel 4: every extreme point lies in one orbit; the ball is an ellipse.
ax = axes[3]
frame(ax, '4. the norm is $Q^{1/2}$')
ax.fill(1.25 * np.cos(s), 0.85 * np.sin(s), color='#E4F1EE', zorder=1)
ax.plot(1.25 * np.cos(s), 0.85 * np.sin(s), color=teal, lw=1.8)
ax.text(0, -0.08, '$\\|x\\|^2=Q(x,x)$', ha='center', fontsize=13,
        color=ink)
ax.text(-1.5, -1.22, 'ext $B=\\pm\\,\\mathrm{Iso}\\cdot y$', fontsize=12,
        color=ink)

out = here / 'hero.png'
fig.savefig(out, dpi=300, facecolor='white')
digest = hashlib.sha256(out.read_bytes()).hexdigest()
(here / 'hero.out').write_text(
    f'hero.png: {out.stat().st_size} bytes, sha256 {digest}\n')
