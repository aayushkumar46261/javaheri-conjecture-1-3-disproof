#!/usr/bin/env python3
"""Generate crisp standalone SVG figures for paper/figures/ using only stdlib + numpy."""
import math
from pathlib import Path

OUT = Path(__file__).parent


def F_2_9(t: float) -> float:
    x0, x1, x2 = 1.0, 1.0 + t, 1.0 + 2.0 * t
    S = x0 + x1 + x2
    A = x0**2 * x1**9 + x1**2 * x2**9 + x2**2 * x0**9
    P = x0**6 + x1**6 + x2**6
    return S * A - P**2


def make_f_along_line():
    W, H = 720, 420
    ml, mr, mt, mb = 78, 30, 42, 58
    pw, ph = W - ml - mr, H - mt - mb
    tmin, tmax = -0.15, 0.25
    ymin, ymax = -0.35, 0.22

    def sx(t):
        return ml + (t - tmin) / (tmax - tmin) * pw

    def sy(y):
        return mt + (ymax - y) / (ymax - ymin) * ph

    pts = []
    N = 400
    for k in range(N + 1):
        t = tmin + (tmax - tmin) * k / N
        y = F_2_9(t)
        if ymin <= y <= ymax:
            pts.append(f"{sx(t):.2f},{sy(y):.2f}")
        elif pts:
            pass
    # Build polyline clipped carefully to viewport
    d_parts = []
    pen_down = False
    for k in range(N + 1):
        t = tmin + (tmax - tmin) * k / N
        y = F_2_9(t)
        yc = max(ymin, min(ymax, y))
        inside = (ymin - 0.02 <= y <= ymax + 0.02)
        if inside:
            cmd = "L" if pen_down else "M"
            d_parts.append(f"{cmd}{sx(t):.2f},{sy(yc):.2f}")
            pen_down = True
        else:
            pen_down = False

    # Shaded positive region between roots r1 ~ 0.11029237 and r2 ~ 0.21582280
    r1, r2 = 0.11029237, 0.21582280
    shade_pts = [f"{sx(r1):.2f},{sy(0):.2f}"]
    for k in range(120):
        t = r1 + (r2 - r1) * k / 119.0
        shade_pts.append(f"{sx(t):.2f},{sy(max(0.0, F_2_9(t))):.2f}")
    shade_pts.append(f"{sx(r2):.2f},{sy(0):.2f}")

    # Grid & ticks
    xticks = [-0.15, -0.10, -0.05, 0.0, 0.05, 0.10, 0.15, 0.20, 0.25]
    yticks = [-0.3, -0.2, -0.1, 0.0, 0.1, 0.2]

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Georgia, serif">',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        f'<text x="{W/2:.1f}" y="24" text-anchor="middle" font-size="15" font-weight="bold" fill="#1a1a1a">F(1, 1+t, 1+2t) for (a, b) = (2, 9), c = 6</text>',
        f'<defs><clipPath id="plot"><rect x="{ml}" y="{mt}" width="{pw}" height="{ph}"/></clipPath></defs>',
    ]
    for tk in xticks:
        x = sx(tk)
        lines.append(f'<line x1="{x:.2f}" y1="{mt}" x2="{x:.2f}" y2="{mt+ph}" stroke="#e8e8e8" stroke-width="1"/>')
        lines.append(f'<text x="{x:.2f}" y="{mt+ph+20}" text-anchor="middle" font-size="11" fill="#333">{tk:.2f}</text>')
    for yk in yticks:
        y = sy(yk)
        col = "#444" if abs(yk) < 1e-9 else "#e8e8e8"
        sw = "1.2" if abs(yk) < 1e-9 else "1"
        lines.append(f'<line x1="{ml}" y1="{y:.2f}" x2="{ml+pw}" y2="{y:.2f}" stroke="{col}" stroke-width="{sw}"/>')
        lines.append(f'<text x="{ml-10}" y="{y+4:.2f}" text-anchor="end" font-size="11" fill="#333">{yk:.1f}</text>')
    lines.append(f'<line x1="{sx(0):.2f}" y1="{mt}" x2="{sx(0):.2f}" y2="{mt+ph}" stroke="#888" stroke-dasharray="4,4" stroke-width="1"/>')
    lines.append(f'<g clip-path="url(#plot)">')
    lines.append(f'<polygon points="{" ".join(shade_pts)}" fill="#d94848" fill-opacity="0.18"/>')
    lines.append(f'<path d="{" ".join(d_parts)}" fill="none" stroke="#1f5aa6" stroke-width="2.4"/>')
    lines.append('</g>')
    lines.append(f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="none" stroke="#222" stroke-width="1.1"/>')

    # Key points
    p0 = (0.0, 0.0)
    p1 = (0.1, F_2_9(0.1))
    p2 = (0.2, F_2_9(0.2))
    lines.append(f'<circle cx="{sx(p0[0]):.2f}" cy="{sy(p0[1]):.2f}" r="4.5" fill="#1f5aa6" stroke="#fff" stroke-width="1.2"/>')
    lines.append(f'<text x="{sx(0.0)+6:.2f}" y="{sy(0.0)-14:.2f}" font-size="11" fill="#1f5aa6">t=0: strict local max (F=0)</text>')
    lines.append(f'<circle cx="{sx(p1[0]):.2f}" cy="{sy(p1[1]):.2f}" r="4" fill="#2e7d32" stroke="#fff" stroke-width="1"/>')
    lines.append(f'<text x="{sx(0.1)-6:.2f}" y="{sy(p1[1])+18:.2f}" text-anchor="end" font-size="10.5" fill="#2e7d32">t=0.10: F ≈ −0.013</text>')
    lines.append(f'<circle cx="{sx(p2[0]):.2f}" cy="{sy(p2[1]):.2f}" r="5" fill="#c62828" stroke="#fff" stroke-width="1.2"/>')
    lines.append(f'<text x="{sx(0.2)-6:.2f}" y="{sy(p2[1])-12:.2f}" text-anchor="end" font-size="11" font-weight="bold" fill="#c62828">t=1/5 ⇒ (5,6,7): F ≈ +0.131 &gt; 0</text>')
    lines.append(f'<text x="{sx((r1+r2)/2):.2f}" y="{sy(0.03):.2f}" text-anchor="middle" font-size="10" fill="#a61e1e">F(t) &gt; 0</text>')
    lines.append(f'<text x="{ml+pw/2:.1f}" y="{H-14}" text-anchor="middle" font-size="12.5" fill="#222">Parameter t in x(t) = (1, 1 + t, 1 + 2t)</text>')
    lines.append(f'<text x="20" y="{mt+ph/2:.1f}" text-anchor="middle" font-size="12.5" fill="#222" transform="rotate(-90 20 {mt+ph/2:.1f})">F(x(t)) = S·A − P²</text>')
    lines.append('</svg>')
    (OUT / "f_along_line.svg").write_text("\n".join(lines), encoding="utf-8")


def boundary_b(a: float, k: float) -> tuple[float | None, float | None]:
    """Solve (a + b - 1)^2 = k * a * b for b given a >= 0."""
    # b^2 + (2a - 2 - ka) b + (a - 1)^2 = 0
    B = 2.0 * a - 2.0 - k * a
    C = (a - 1.0) ** 2
    disc = B * B - 4.0 * C
    if disc < 0:
        return None, None
    s = math.sqrt(disc)
    return (-B - s) / 2.0, (-B + s) / 2.0


def make_parameter_region():
    W, H = 720, 460
    ml, mr, mt, mb = 66, 30, 44, 58
    pw, ph = W - ml - mr, H - mt - mb
    amin, amax = 0.0, 4.0
    bmin, bmax = 0.0, 12.0

    def sx(a):
        return ml + (a - amin) / (amax - amin) * pw

    def sy(b):
        return mt + (bmax - b) / (bmax - bmin) * ph

    def upper_curve_pts(k, n_pts=300):
        pts = []
        for i in range(n_pts + 1):
            a = amin + (amax - amin) * i / n_pts
            _, b_hi = boundary_b(a, k)
            if b_hi is not None and bmin <= b_hi <= bmax:
                pts.append(f"{sx(a):.2f},{sy(b_hi):.2f}")
        return pts

    def region_poly(k):
        # Region between lower and upper roots of (a+b-1)^2 <= k*a*b clipped to [0,4]x[0,12]
        upper, lower = [], []
        for i in range(301):
            a = amin + (amax - amin) * i / 300
            bl, bh = boundary_b(a, k)
            if bl is not None and bh is not None:
                lower.append((a, max(bmin, min(bmax, bl))))
                upper.append((a, max(bmin, min(bmax, bh))))
        pts = [f"{sx(a):.2f},{sy(b):.2f}" for a, b in upper]
        pts += [f"{sx(a):.2f},{sy(b):.2f}" for a, b in reversed(lower)]
        return " ".join(pts)

    # Triangle region: b <= a+1, a <= b+1, a+b >= 1
    tri = [(0.0, 1.0), (1.0, 0.0), (4.0, 3.0), (4.0, 5.0)]
    tri_poly = " ".join(f"{sx(a):.2f},{sy(b):.2f}" for a, b in tri)

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Georgia, serif">',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        f'<text x="{W/2:.1f}" y="25" text-anchor="middle" font-size="15" font-weight="bold" fill="#1a1a1a">Parameter Plane (a, b): Threshold Curves vs. Counterexamples</text>',
        f'<defs><clipPath id="p2"><rect x="{ml}" y="{mt}" width="{pw}" height="{ph}"/></clipPath></defs>',
    ]
    for a in range(5):
        x = sx(a)
        lines.append(f'<line x1="{x:.2f}" y1="{mt}" x2="{x:.2f}" y2="{mt+ph}" stroke="#ececec" stroke-width="1"/>')
        lines.append(f'<text x="{x:.2f}" y="{mt+ph+19}" text-anchor="middle" font-size="11" fill="#333">{a}</text>')
    for b in range(0, 13, 2):
        y = sy(b)
        lines.append(f'<line x1="{ml}" y1="{y:.2f}" x2="{ml+pw}" y2="{y:.2f}" stroke="#ececec" stroke-width="1"/>')
        lines.append(f'<text x="{ml-10}" y="{y+4:.2f}" text-anchor="end" font-size="11" fill="#333">{b}</text>')

    lines.append('<g clip-path="url(#p2)">')
    lines.append(f'<polygon points="{region_poly(6.0)}" fill="#2b6cb0" fill-opacity="0.08"/>')
    lines.append(f'<polygon points="{region_poly(4.0)}" fill="#2b6cb0" fill-opacity="0.14"/>')
    lines.append(f'<polygon points="{tri_poly}" fill="#2e7d32" fill-opacity="0.22" stroke="#2e7d32" stroke-width="1.5"/>')

    # Boundary curves k=6 (N* >= 3) and k=4 (N* >= 4)
    p6 = upper_curve_pts(6.0)
    p4 = upper_curve_pts(4.0)
    if p6:
        lines.append(f'<polyline points="{" ".join(p6)}" fill="none" stroke="#1f5aa6" stroke-width="2" stroke-dasharray="6,4"/>')
    if p4:
        lines.append(f'<polyline points="{" ".join(p4)}" fill="none" stroke="#1f5aa6" stroke-width="2"/>')

    # Tested points from Javaheri Section 8
    tested = [(1, 1), (1.5, 1.5), (2, 2), (3, 3), (1, 2), (0.5, 1.5), (2, 2.5), (2.5, 3), (0.3, 1.2), (1.2, 0.6), (0.2, 1.5), (0.1, 1.3), (1, 2.6), (3, 6), (0.05, 0.8)]
    for a, b in tested:
        lines.append(f'<circle cx="{sx(a):.2f}" cy="{sy(b):.2f}" r="3.4" fill="#555" opacity="0.85"/>')

    # Counterexamples
    ces = [
        (2, 9, "(2, 9)  [N=2 < N*=3, strict]", -8, -10, "end"),
        (1, 6, "(1, 6)  [N=2 < N*=3]", 9, -6, "start"),
        (1, 4, "(1, 4)  [N≤3 < N*=4]", 9, -6, "start"),
        (0.25, 0.25, "(1/4, 1/4) & strict  [N≤3 < N*=4]", 10, -4, "start"),
    ]
    for a, b, lbl, dx, dy, anc in ces:
        lines.append(f'<circle cx="{sx(a):.2f}" cy="{sy(b):.2f}" r="6" fill="#c62828" stroke="#fff" stroke-width="1.3"/>')
        lines.append(f'<text x="{sx(a)+dx:.2f}" y="{sy(b)+dy:.2f}" text-anchor="{anc}" font-size="11" font-weight="bold" fill="#9b1c1c">{lbl}</text>')

    # Labels inside plot
    lines.append(f'<text x="{sx(3.15):.2f}" y="{sy(2.6):.2f}" font-size="11" fill="#1b5e20" text-anchor="middle">Triangle region</text>')
    lines.append(f'<text x="{sx(3.15):.2f}" y="{sy(2.0):.2f}" font-size="10" fill="#1b5e20" text-anchor="middle">(n=4 proved)</text>')
    lines.append(f'<text x="{sx(3.15):.2f}" y="{sy(9.8):.2f}" font-size="10.5" fill="#1f5aa6" text-anchor="middle">N*(a,b) ≥ 4 curve</text>')
    lines.append(f'<text x="{sx(2.45):.2f}" y="{sy(11.3):.2f}" font-size="10.5" fill="#1f5aa6" text-anchor="middle">N*(a,b) ≥ 3 curve</text>')
    lines.append('</g>')
    lines.append(f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="none" stroke="#222" stroke-width="1.1"/>')

    # Legend box
    lx, ly = ml + 14, mt + 14
    lines.append(f'<rect x="{lx}" y="{ly}" width="215" height="62" rx="4" fill="#ffffff" fill-opacity="0.93" stroke="#ccc"/>')
    lines.append(f'<circle cx="{lx+14}" cy="{ly+16}" r="5" fill="#c62828"/><text x="{lx+26}" y="{ly+20}" font-size="10.5" fill="#222">Lean-verified counterexamples</text>')
    lines.append(f'<circle cx="{lx+14}" cy="{ly+34}" r="3.4" fill="#555"/><text x="{lx+26}" y="{ly+38}" font-size="10.5" fill="#222">Points tested in Javaheri §8</text>')
    lines.append(f'<rect x="{lx+9}" y="{ly+46}" width="10" height="10" fill="#2e7d32" fill-opacity="0.28" stroke="#2e7d32"/><text x="{lx+26}" y="{ly+55}" font-size="10.5" fill="#222">Triangle region (1.4)</text>')

    lines.append(f'<text x="{ml+pw/2:.1f}" y="{H-14}" text-anchor="middle" font-size="12.5" fill="#222">Exponent a</text>')
    lines.append(f'<text x="20" y="{mt+ph/2:.1f}" text-anchor="middle" font-size="12.5" fill="#222" transform="rotate(-90 20 {mt+ph/2:.1f})">Exponent b</text>')
    lines.append('</svg>')
    (OUT / "parameter_region.svg").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    make_f_along_line()
    make_parameter_region()
    print("Generated f_along_line.svg and parameter_region.svg")
