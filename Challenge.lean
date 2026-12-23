module
public import Mathlib
@[expose] public section
/-!
# Goldberg Revisited, Part VI: Goldberg's space-filling decahedra (statements)

**What "fills space" means here** (as in Parts I to IV). `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of
isometries of Euclidean 3-space) says: `P` is a convex body (compact, convex, with non-empty interior); the index type
is countable; the copies `g i '' P` cover space; they have pairwise disjoint interiors; and they are locally finite.
`FillsSpace P` says that some such family exists.

**The pieces.** M. Goldberg, "On the space-filling decahedra", Structural Topology 7 (1982) 39-44, the table of the known
convex space-filling decahedra, 10-I to 10-XXVI. Each piece is the convex hull of its corners, or the part of a parent solid
cut off by planes through its centre, rebuilt from Goldberg's constructions and from the parents he defines in his other papers
(definitions in the namespace `GoldbergRevisited.Decahedra` below). Halves are stated for every plane of the family (the
family contains Goldberg's decahedron; which planes give it is checked exactly, outside Lean). `RowCounts` states the counts
every convex polyhedron obeys; two printed rows fail them for every number of edges, and the other rows pass. The definitions
block begins with the Part I and Part II definitions, unchanged, because the statements use `Space`, `FillsSpace` and helpers
from them.
-/

namespace GoldbergRevisited

open Set

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: (d) `P` is a convex body (compact, convex, non-empty
interior), the index type is countable, and the copies (a) cover space, (b) have pairwise disjoint interiors, and
(c) are locally finite: every bounded set meets only finitely many of them -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **`P` fills space**: some family of isometric copies of `P` (rotations, reflections, translations) is a
tiling in the sense of `IsTiling` -/
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g

/-- the translation of space by the integer vector `x` -/
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))

/-- the centre pyramid of the unit cube: the convex hull of the face `z = 0` of `[0,1]³` and the centre -/
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-II-0 (trapezoidal pyramid) with rhombus half-diagonals `p`, `q` and slope `s` -/
def goldberg5II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 3 * (s * p)], !₂[0, q, 2 * (s * p)]}

/-- Goldberg's 5-III (rhombic pyramid): the centre pyramid on one face of the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
def goldberg5III (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s], !₂[s, r, s],
    !₂[(r + 2 * s) / 2, (r + 2 * s) / 2, (r + 2 * s) / 2]}

/-- the TRD trapezoid pyramid, in Euclidean coordinates -/
def trdTrapezoidPyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, -(√3 / 3), -(√6 / 12)], !₂[0, -(√3 / 3), √6 / 12],
    !₂[1 / 2, -(√3 / 6), -(√6 / 6)], !₂[1 / 2, -(√3 / 6), √6 / 6]}

/-- Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron): apex the 3-fold vertex `0` of the rhombohedron
with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, over the face at the opposite vertex spanned from `(s, s, r)` -/
def goldberg5IV (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r + 2 * s, r + 2 * s, r + 2 * s], !₂[r + s, 2 * s, r + s], !₂[s, s, r],
    !₂[2 * s, r + s, r + s]}

/-- Goldberg's 5-V (truncated prism): half of the regular sphenoid Sommerville No. 1 -/
def goldberg5V : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1 / 2, -1 / 2, 1 / 2]}

/-- Goldberg's 5-VI-0 (pyramid): half of 5-V, cut by the plane `x = y` through its 2-fold axis -/
def goldberg5VI0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-VII (truncated prism): half of 5-V, cut by its mirror plane `y = 0` -/
def goldberg5VII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 0, 1 / 2], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 0, 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-I (triangular prism) with base `0, (b₁, 0, 0), (c₁, c₂, 0)` and lateral edge `(d₁, d₂, d₃)` -/
def goldberg5I (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, d₃], !₂[b₁ + d₁, d₂, d₃],
    !₂[c₁ + d₁, c₂ + d₂, d₃]}

/-- Goldberg's 5-II-1 (truncated prism): half of the rhombic prism with half-diagonals `p`, `q` between the planes
`z = s x` and `z = 2 h₀ - s x` -/
def goldberg5II1 (p q s h₀ : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 2 * h₀ + s * p], !₂[0, q, 2 * h₀],
    !₂[p, 0, 2 * h₀ - s * p]}

/-- Goldberg's 5-VI-1 (truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis -/
def goldberg5VI1 (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[k / 2, 1 / 2, 1 / 2], !₂[-(k / 2), -1 / 2, 1 / 2]}

/-- Goldberg's 5-VIII-1 (truncated prism, a quarter of a trapezoidal prism); `c = cot θ` -/
def goldberg5VIII1 (h c W : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[W / 2 - h * c / 2, 0, 0],
    !₂[W / 2 + h * c / 2, h, 0], !₂[W / 2 - h * c / 2, 0, h]}

/-- Goldberg's 5-VIII-0 (trapezoidal pyramid): 5-VIII-1 with `W = 3 h c` -/
def goldberg5VIII0 (h c : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[h * c, 0, 0], !₂[2 * (h * c), h, 0]}

/-- Goldberg's 5-IX (trapezoidal pyramid): half of the centre pyramid of a cube -/
def goldberg5IX (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 1 - a, -1], !₂[1, a - 1, -1], !₂[0, 0, 0], !₂[-1, -1, -1], !₂[1, -1, -1]}

/-- Goldberg's 5-X (trapezoidal pyramid): half of a special 5-IV -/
def goldberg5X (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1 - t, 1 + t, 1 - t], !₂[1 + t, 1 - t, t - 1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[1, 1, -1]}

/-- Goldberg's 5-XI (truncated pyramid): half of the family-1 tetrahedron -/
def goldberg5XI (a l : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)], !₂[0, 0, 3 * a / 2],
    !₂[1, 0, a], !₂[3 / 4, √3 / 4, 3 * a / 2], !₂[1 - l, 0, a + 2 * a * l]}

/-- Goldberg's 5-XII (truncated prism): the augmented family-1 tetrahedron -/
def goldberg5XII (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a + h], !₂[1, 0, a + h],
    !₂[1 / 2, √3 / 2, 2 * a + h]}

/-- Goldberg's 5-XIII-1 (truncated prism): half of 5-XII -/
def goldberg5XIII1 (a h k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2],
    !₂[1, 0, a + h - k], !₂[1 / 2, √3 / 2, 2 * a + k]}

/-- Goldberg's 5-XIII-0 (trapezoidal pyramid): 5-XIII-1 with `k = 0` -/
def goldberg5XIII0 (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2], !₂[1, 0, a + h]}

/-- Goldberg's 5-XIV-1 (truncated prism): three per 120-degree screw period of an equilateral prism -/
def goldberg5XIV1 (p q f : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q + f],
    !₂[1, 0, 2 * p + 2 * q + f], !₂[1 / 2, √3 / 2, p + q + f]}

/-- Goldberg's 5-XIV-0 (trapezoidal pyramid): 5-XIV-1 with `f = 0` -/
def goldberg5XIV0 (p q : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q], !₂[1, 0, 2 * p + 2 * q]}

/-- Goldberg's 6-I (quadrilateral prism): base `0, (b₁, 0, 0), (c₁, c₂, 0), (d₁, d₂, 0)`, lateral edge `(e₁, e₂, e₃)` -/
def goldberg6I (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, 0], !₂[e₁, e₂, e₃], !₂[b₁ + e₁, e₂, e₃],
    !₂[c₁ + e₁, c₂ + e₂, e₃], !₂[d₁ + e₁, d₂ + e₂, e₃]}

/-- Goldberg's 6-II-0 (truncated rhombic prism, 11 edges): rhombus half-diagonals `p`, `q`, slope `s` -/
def goldberg6II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, 3 * (s * p)],
    !₂[0, q, 2 * (s * p)], !₂[0, -q, 2 * (s * p)]}

/-- Goldberg's 6-II-1 (truncated rhombic prism, 12 edges): rhombus half-diagonals `p`, `q`, slope `s`, height `h` -/
def goldberg6II1 (p q s h : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, h + s * p],
    !₂[0, q, h], !₂[p, 0, h - s * p], !₂[0, -q, h]}

/-- Goldberg's 6-III-1 (truncated prism, 12 edges): half of the isosceles trapezoidal prism with half-widths `x₀`
(at `z = 0`) and `X` (at `z = H`) and depth `2 m`, cut by the plane `x = k y` -/
def goldberg6III1 (X x₀ H m k : ℝ) : Set Space :=
  convexHull ℝ {!₂[k * m, m, 0], !₂[-(k * m), -m, 0], !₂[-(k * m), -m, H], !₂[k * m, m, H], !₂[x₀, m, 0],
    !₂[x₀, -m, 0], !₂[X, -m, H], !₂[X, m, H]}

/-- Goldberg's 6-III-0 (truncated prism, 11 edges): 6-III-1 with `k = x₀ / m`, the cutting plane through the diagonal of
the narrow face `z = 0` -/
def goldberg6III0 (X x₀ H m : ℝ) : Set Space :=
  convexHull ℝ {!₂[x₀, m, 0], !₂[-x₀, -m, 0], !₂[-x₀, -m, H], !₂[x₀, m, H], !₂[x₀, -m, 0], !₂[X, -m, H],
    !₂[X, m, H]}

/-- Goldberg's 6-IV-1 (truncated square prism, 12 edges): one twist segment -/
def goldberg6IV1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, α - β + t],
    !₂[-1, 1, α + β + t], !₂[-1, -1, -α + β + t], !₂[1, -1, -α - β + t]}

/-- Goldberg's 6-IV-0 (truncated square prism, 11 edges): one twist segment with `t = 2 α` -/
def goldberg6IV0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, 3 * α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, α + β]}

/-- Goldberg's 6-V-1 (truncated square prism, 12 edges): two twist segments -/
def goldberg6V1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[1, 1, -α - β + 2 * t], !₂[-1, 1, α - β + 2 * t], !₂[-1, -1, α + β + 2 * t], !₂[1, -1, -α + β + 2 * t]}

/-- Goldberg's 6-V-0 (truncated square prism, 11 edges): two twist segments with `t = α + β` -/
def goldberg6V0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, 3 * α + 3 * β], !₂[1, -1, α + 3 * β]}

/-- Goldberg's 6-XVIII (truncated pentagonal prism, 12 edges, 1/2 of a prism): the prism with lateral vector
`(dx, 0, L)` over the house pentagon `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)`, halved through its 2-fold axis (the
line `x = dx / 2`, `z = L / 2`) by the plane through the wall edge `x = -w` of the bottom pentagon and the wall edge
`x = dx + w` of the top pentagon; the part containing the bottom pentagon -/
def goldberg6XVIII (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-w, 0, 0], !₂[w, b, 0], !₂[dx + w, b, L], !₂[-w, b, 0],
    !₂[0, b + c, 0], !₂[dx / 2, b + c, L / 2]}

/-- Goldberg's 6-VI (double triangular pyramid, 1/4 of a cube) -/
def goldberg6VI : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-VII (ungulated quadrilateral prism, 1/6 of the rhombohedron with edge vectors `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`) -/
def goldberg6VII (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r, s, s], !₂[r + s / 2, r / 2 + s, 3 * s / 2],
    !₂[r / 2 + s, r + s / 2, 3 * s / 2], !₂[r + s / 2, r / 4 + 5 * s / 4, r / 4 + 5 * s / 4],
    !₂[r / 4 + 5 * s / 4, r + s / 2, r / 4 + 5 * s / 4], !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-X (ungulated quadrilateral pyramid, 1/3 of a rhombohedron): the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` cut by three half-planes at 120 degrees about its 3-fold axis, the first through
the direction `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6X (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r + s, r + s, 2 * s],
    !₂[(a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2), 3 * s * (a + 1) / (a + 2)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[3 * s * (a + 1) / (a + 2), (a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2)]}

/-- Goldberg's 6-VIII (ungulated quadrilateral pyramid, 1/6 of a rhombohedron): the half of the rhombohedron with edge
vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at its 3-fold vertex `0` cut by three half-planes about the axis, the
first through `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6VIII (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r / 2 + s, r + s / 2, 3 * s / 2],
    !₂[(a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1), 3 * s / 2],
    !₂[3 * s / 2, r + s / 2, r / 2 + s],
    !₂[3 * s / 2, (a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1)],
    !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-IX (double triangular pyramid, 1/12 of a cube) -/
def goldberg6IX : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0]}

/-- Goldberg's 6-XI (double triangular pyramid, 1/4 of the space-filling octahedron): the double pyramid over the
square `[-1, 1]²` with apexes `(0, 0, ±1)` cut by the two perpendicular planes through its axis with directions
`(1, m)` and `(-m, 1)` -/
def goldberg6XI (m : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, m, 0], !₂[0, 0, 1], !₂[0, 0, -1], !₂[-m, 1, 0]}

/-- Goldberg's 6-XII (truncated quadrilateral pyramid, 1/24 of a truncated octahedron) -/
def goldberg6XII : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[1 / 2, 1 / 2, 2],
    !₂[-1 / 2, 1 / 2, 2], !₂[0, 3 / 2, 3 / 2]}

/-- Goldberg's 6-XIII (ungulated quadrilateral pyramid, 1/12 of the 16-faced space-filler) -/
def goldberg6XIII : Set Space :=
  convexHull ℝ {!₂[1 / 2, 3 / 2, -1 / 2], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1, 1, -1 / 2], !₂[-1 / 2, 1, 1],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[0, 0, 0]}

/-- Goldberg's 6-XIV (ungulated quadrilateral pyramid, 11 edges, 1/12 of the 16-faced space-filler): the seven-faced
part over one hexagon cut by half-planes from `d = (-1, 1 + a, -a)` not cutting the small triangles (`d` in the
edge basis of the parent rhombohedron `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`, before the swap of `y` and `z`; in the
coordinates below the first half-plane passes through the corner `(3/2, a + 1/2, -a - 1/2)`) -/
def goldberg6XIV (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[3 / 2, 1 / 2, -1 / 2], !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
    !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-XV (doubly truncated prism, 1/2 of 5-XII): 5-XII cut through its axis Y-Y by the plane meeting the
line of `CF` at height `ζ` (`A = (0, 0, 0)`, `B = (1, 0, a)`, `C = (1/2, √3/2, 2a)` the lower corners of `goldberg5XII a h`
and `D, E, F` the corners above them; Y-Y the 2-fold axis through the midpoint of `AD`; the part containing `A`, `C`, `F`); each corner `(u, v, z)` of the equilateral-prism frame is written as
`(u + v/2, √3/2 · v, z)` -/
def goldberg6XV (a h ζ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, (3 * a + h) / 2], !₂[1 / 2, √3 / 2, 2 * a], !₂[1 / 2, √3 / 2, 2 * a + h],
    !₂[(3 * a + h) / (2 * ζ - a - h) / 2, √3 / 2 * ((3 * a + h) / (2 * ζ - a - h)),
      (3 * a + h) / (2 * ζ - a - h) * (2 * ζ - 2 * a - h)],
    !₂[(3 * a + h) / (2 * ζ - a - h), 0, a * ((3 * a + h) / (2 * ζ - a - h))],
    !₂[(2 * a - ζ) / (4 * a + h - 2 * ζ) + (2 * a + h - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a + h - ζ) / (4 * a + h - 2 * ζ)), a * (6 * a + 2 * h - 3 * ζ) / (4 * a + h - 2 * ζ)],
    !₂[(2 * a + h - ζ) / (4 * a + h - 2 * ζ) + (2 * a - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a - ζ) / (4 * a + h - 2 * ζ)),
      (a * (3 * a + h - ζ) + (a + h) * (3 * a + h - 2 * ζ)) / (4 * a + h - 2 * ζ)]}

/-- Goldberg's 6-XVI (double triangular pyramid, the clam) -/
def goldberg6XVI : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 0, 1 / 2], !₂[0, 1 / 2, 0]}

/-- Goldberg's 6-XVII (ungulated quadrilateral pyramid, 1/2 of the clam): the clam cut through its axis by the plane
with normal `(1, t, -t)` -/
def goldberg6XVII (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, 0], !₂[0, 0, 0], !₂[t / (t + 2), 0, 1 / (t + 2)], !₂[0, 1 / 2, 0],
    !₂[-t / (t + 2), 1 / (t + 2), 0], !₂[0, 1, 1]}

/-- Goldberg's 6-XIX (ungulated triangular prism, 1/2 of a prism): the prism with lateral vector `(dx, 0, L)` over the
isosceles triangle `(±w, 0)`, `(0, c)`, cut through its axis by the plane meeting the ends at `x = -e` and `x = dx + e` -/
def goldberg6XIX (w c L dx e : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-e, 0, 0], !₂[dx + e, 0, L], !₂[0, c, 0], !₂[dx / 2, c, L / 2],
    !₂[dx + e, c * (w - e) / w, L], !₂[-e, c * (w - e) / w, 0]}

/-- Goldberg's 6-XX (double triangular pyramid, 1/2 of the diamond-seven) -/
def goldberg6XX : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 1], !₂[0, 1 / 2, 0]}

/-- 6-XX-0, **our reconstruction** (no construction in Goldberg's text): 6-XX scaled by `lam` along `y` (`lam = 1` is
6-XX) -/
def goldberg6XX0 (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, lam, 1], !₂[0, lam / 2, 0]}

/-- Goldberg's 6-XXI (1980; frustum of a rhombic pyramid): one third of the seven-cube cluster, scaled by `lam`
along `x = y = z` -/
def goldberg6XXI (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3, 2 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 4 / 3],
    !₂[2 * lam / 3 - 2 / 3, 2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3], !₂[lam, lam, lam],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3, 4 * lam / 3 - 1 / 3],
    !₂[5 * lam / 3 + 1 / 3, 5 * lam / 3 + 1 / 3, 5 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 - 1 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3]}

namespace Decahedra

open Set

/-- the natural number `k` as a real number (real numerals of two or more are written `nr k`) -/
def nr (k : ℕ) : ℝ := k

/-- Goldberg's ten-of-diamonds nr 10-II -/
def tenOfDiamonds : Set Space := convexHull ℝ {!₂[1, 0, 0], !₂[(-1), 0, 0], !₂[0, (1/nr 2), 0], !₂[0, (-1/nr 2), 0], !₂[0, 1, 1], !₂[0, (-1), 1], !₂[(1/nr 2), 0, 1], !₂[(-1/nr 2), 0, 1]}

/-- the octagon-ten nr 10-XXV: the half of the ten-of-diamonds midway between its two diamond faces -/
def todLow : Set Space := tenOfDiamonds ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 1 / nr 2}

/-- the pencil cube nr 12-I -/
def pencil : Set Space :=
  convexHull ℝ {!₂[-1, -1, -1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[-1, 1, 1], !₂[1, -1, -1], !₂[1, -1, 1], !₂[1, 1, -1],
    !₂[1, 1, 1], !₂[0, 0, -nr 2], !₂[0, 0, nr 2]}

/-- Goldberg's trapezoidal honeycomb cell nr 12-V (one member) -/
def trap12V : Set Space := convexHull ℝ {!₂[(-nr 3/nr 2), 1, (-nr 2)], !₂[(-nr 3/nr 2), 1, nr 2], !₂[(-1), 0, (-nr 29/nr 12)], !₂[(-1), 0, (nr 29/nr 12)], !₂[(-1/nr 2), (-1), (-nr 2)], !₂[(-1/nr 2), (-1), nr 2], !₂[0, (-1), (-nr 25/nr 12)], !₂[0, (-1), (nr 25/nr 12)], !₂[0, (1/nr 2), (-nr 17/nr 6)], !₂[0, (1/nr 2), (nr 17/nr 6)], !₂[0, 1, (-nr 11/nr 4)], !₂[0, 1, (nr 11/nr 4)], !₂[(1/nr 2), (-1), (-nr 2)], !₂[(1/nr 2), (-1), nr 2], !₂[1, 0, (-nr 29/nr 12)], !₂[1, 0, (nr 29/nr 12)], !₂[(nr 3/nr 2), 1, (-nr 2)], !₂[(nr 3/nr 2), 1, nr 2]}

/-- the rectangular honeycomb cell nr 12-II, every member -/
def cell12 (a b u w L : ℝ) : Set Space :=
  convexHull ℝ {!₂[a, b, L], !₂[a, -b, L], !₂[-a, b, L], !₂[-a, -b, L], !₂[a, b, -L], !₂[a, -b, -L], !₂[-a, b, -L], !₂[-a, -b, -L], !₂[a, 0, L + w], !₂[-a, 0, L + w], !₂[0, b, L + u], !₂[0, -b, L + u], !₂[0, 0, L + u + w], !₂[a, 0, -(L + w)], !₂[-a, 0, -(L + w)], !₂[0, b, -(L + u)], !₂[0, -b, -(L + u)], !₂[0, 0, -(L + u + w)]}

/-- the truncated octahedron -/
def truncOct : Set Space := convexHull ℝ {!₂[nr 2, 1, 0], !₂[nr 2, 0, 1], !₂[nr 2, 0, -1], !₂[nr 2, -1, 0], !₂[-nr 2, 1, 0], !₂[-nr 2, 0, 1], !₂[-nr 2, 0, -1], !₂[-nr 2, -1, 0], !₂[1, nr 2, 0], !₂[0, nr 2, 1], !₂[0, nr 2, -1], !₂[-1, nr 2, 0], !₂[1, -nr 2, 0], !₂[0, -nr 2, 1], !₂[0, -nr 2, -1], !₂[-1, -nr 2, 0], !₂[1, 0, nr 2], !₂[0, 1, nr 2], !₂[0, -1, nr 2], !₂[-1, 0, nr 2], !₂[1, 0, -nr 2], !₂[0, 1, -nr 2], !₂[0, -1, -nr 2], !₂[-1, 0, -nr 2]}

/-- Goldberg's double bee-cell nr 12-VI (the trapezo-rhombic dodecahedron) -/
def doubleBee : Set Space := convexHull ℝ {!₂[(-1), 0, 0], !₂[(-1/nr 2), (-1/nr 2), (-1/nr 2)], !₂[(-1/nr 2), (-1/nr 2), (1/nr 2)], !₂[(-1/nr 2), (1/nr 2), (-1/nr 2)], !₂[(-1/nr 3), (nr 2/nr 3), (nr 2/nr 3)], !₂[(-1/nr 6), (-1/nr 6), (nr 5/nr 6)], !₂[(-1/nr 6), (nr 5/nr 6), (-1/nr 6)], !₂[0, (-1), 0], !₂[0, 0, (-1)], !₂[(1/nr 2), (-1/nr 2), (-1/nr 2)], !₂[(1/nr 2), (1/nr 2), (1/nr 2)], !₂[(nr 2/nr 3), (-1/nr 3), (nr 2/nr 3)], !₂[(nr 2/nr 3), (nr 2/nr 3), (-1/nr 3)], !₂[(nr 5/nr 6), (-1/nr 6), (-1/nr 6)]}

/-- Goldberg's nr 12-VI-0, the reduced trapezo-rhombic dodecahedron -/
def reducedBee : Set Space := convexHull ℝ {!₂[(-nr 5/nr 6), (1/nr 6), (1/nr 6)], !₂[(-1/nr 2), (1/nr 2), (1/nr 2)], !₂[(-1/nr 3), (-1/nr 3), (-1/nr 3)], !₂[(-1/nr 3), (-1/nr 3), (nr 2/nr 3)], !₂[(-1/nr 3), (nr 2/nr 3), (-1/nr 3)], !₂[(1/nr 6), (-nr 5/nr 6), (1/nr 6)], !₂[(1/nr 6), (1/nr 6), (-nr 5/nr 6)], !₂[(1/nr 3), (1/nr 3), (1/nr 3)], !₂[(1/nr 2), (-1/nr 2), (1/nr 2)], !₂[(1/nr 2), (1/nr 2), (-1/nr 2)], !₂[(nr 2/nr 3), (-1/nr 3), (-1/nr 3)]}

def p6XVIIIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[1, 1, 0] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[0, 1, 1] : Space) z} ∩
    {z | 0 ≤ inner ℝ (!₂[1, 0, 1] : Space) z}

def p6XIXcone (t : ℝ) : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[-1 - nr 2 * t, nr 2 + t, t - 1] : Space) z} ∩ {z | inner ℝ (!₂[t - 1, -1 - nr 2 * t, nr 2 + t] : Space) z ≤ 0}

/-- the member of nr 10-XXV whose faces are counted (Section nr 4) -/
def fd10XXV : Set Space := tenOfDiamonds ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 1 / nr 2}

/-- the member of nr 10-XIII whose faces are counted (Section nr 4) -/
def fd10XIII : Set Space := pencil ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- the member of nr 10-XX whose faces are counted (Section nr 4) -/
def fd10XX : Set Space := trap12V ∩ {z | inner ℝ (!₂[nr 8, 0, 1] : Space) z ≤ 0}

/-- the member of nr 10-XXI whose faces are counted (Section nr 4) -/
def fd10XXI : Set Space := cell12 1 (nr 2 : ℝ) (1 / nr 2) (1 / nr 2) 1 ∩ {z | inner ℝ (!₂[nr 3, 1, 0] : Space) z ≤ 0}

/-- the member of nr 10-XXII whose faces are counted (Section nr 4) -/
def fd10XXII : Set Space := truncOct ∩ {z | inner ℝ (!₂[nr 2, nr 2, -1] : Space) z ≤ 0}

/-- the member of nr 10-XXVI whose faces are counted (Section nr 4) -/
def fd10XXVI : Set Space := truncOct ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 0}

/-- the member of nr 10-XVIII whose faces are counted (Section nr 4) -/
def fd10XVIII : Set Space := truncOct ∩ p6XVIIIcone

/-- the member of nr 10-XIX whose faces are counted (Section nr 4) -/
def fd10XIX : Set Space := truncOct ∩ p6XIXcone (1 / nr 3)

/-- the member of nr 10-XV whose faces are counted (Section nr 4) -/
def fd10XV : Set Space := doubleBee ∩ {z | inner ℝ (!₂[nr 2, 1, nr 3] : Space) z ≤ 0}

/-- the member of nr 10-XVI whose faces are counted (Section nr 4) -/
def fd10XVI : Set Space := doubleBee ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}

/-- the member of nr 10-XVII whose faces are counted (Section nr 4) -/
def fd10XVII : Set Space := doubleBee ∩ {z | inner ℝ (!₂[1, 0, nr 2] : Space) z ≤ 0}

/-- the member of nr 10-XII whose faces are counted (Section nr 4) -/
def fd10XII : Set Space := reducedBee ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}

/-- the member of nr 10-XIV whose faces are counted (Section nr 4) -/
def fd10XIV : Set Space := reducedBee ∩ {z | inner ℝ (!₂[1, 0, nr 2] : Space) z ≤ 0}

def sidesSum (l : List (ℕ × ℕ)) : ℕ := (l.map fun p => p.1 * p.2).sum

def countSum (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.snd).sum

def RowCounts (fs vs : List (ℕ × ℕ)) (F E : ℕ) : Prop :=
  countSum fs = F ∧ sidesSum fs = 2 * E ∧ sidesSum vs = 2 * E ∧ countSum vs + F = E + 2

/-- **face data** (as Part IV): `P` is the convex hull of `nv` distinct corners; `nf` face planes with every corner on the side `≤`, the
incidences, `ne` edges (pairs of planes sharing two corners), Euler, and Goldberg's face-vertex formula read from `fs` and `vs` -/
def FaceData (P : Set Space) (nv nf ne : ℕ) (fs vs : List (ℕ × ℕ)) : Prop :=
  ∃ (V : Fin nv → Space) (N : Fin nf → Space × ℝ) (I : Fin nv → Fin nf → Bool),
    P = convexHull ℝ (Set.range V) ∧ Function.Injective V ∧
    (∀ i j, inner ℝ (N j).1 (V i) ≤ (N j).2) ∧
    (∀ i j, inner ℝ (N j).1 (V i) = (N j).2 ↔ I i j = true) ∧
    (∀ j, (N j).1 ≠ 0) ∧
    (∀ j, ∃ a b c, I a j = true ∧ I b j = true ∧ I c j = true ∧ LinearIndependent ℝ ![V b - V a, V c - V a]) ∧
    (∀ i, 3 ≤ (Finset.univ.filter fun j => I i j = true).card) ∧
    (∀ j k, j ≠ k → ∃ i, I i j ≠ I i k) ∧
    (Finset.univ.filter fun p : Fin nf × Fin nf =>
      p.1 < p.2 ∧ 2 ≤ (Finset.univ.filter fun i => I i p.1 = true ∧ I i p.2 = true).card).card = ne ∧
    nv + nf = ne + 2 ∧
    (∀ q ∈ fs, (Finset.univ.filter fun j => (Finset.univ.filter fun i => I i j = true).card = q.1).card = q.2) ∧
    (∀ q ∈ vs, (Finset.univ.filter fun i => (Finset.univ.filter fun j => I i j = true).card = q.1).card = q.2) ∧
    (fs.map Prod.snd).sum = nf ∧ (vs.map Prod.snd).sum = nv

end Decahedra

-- END DEFINITIONS

namespace Decahedra

open Set

/-- **10-II, the ten-of-diamonds** -/
theorem goldberg10II_fillsSpace :
    FillsSpace tenOfDiamonds := by
  sorry

/-- **10-II: corners, faces, edges and formula 28-404 of the ten-of-diamonds** -/
theorem goldberg10II_faces :
    FaceData tenOfDiamonds 8 10 16 [(4, 2), (3, 8)] [(5, 4), (4, 0), (3, 4)] := by
  sorry

/-- **10-XXV, the octagon-ten** -/
theorem goldberg10XXV_fillsSpace :
    FillsSpace todLow := by
  sorry

/-- **10-XIII: every central half of the pencil cube (10-XIII for planes through its axis)** -/
theorem goldberg10XIII_fillsSpace {n : Space} (hn : n ≠ 0) :
    FillsSpace (pencil ∩ {z | inner ℝ n z ≤ 0}) := by
  sorry

/-- **10-XX: halves of 12-V by planes through its horizontal 2-fold axis** -/
theorem goldberg10XX_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) :
    FillsSpace (trap12V ∩ {z | inner ℝ (!₂[a, 0, b] : Space) z ≤ 0}) := by
  sorry

/-- **10-XXI: halves of 12-II by planes through its axis, every member** -/
theorem goldberg10XXI_fillsSpace {a b u w L n₀ n₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L)
    (hn : ¬ (n₀ = 0 ∧ n₁ = 0)) :
    FillsSpace (cell12 a b u w L ∩ {z | inner ℝ (!₂[n₀, n₁, 0] : Space) z ≤ 0}) := by
  sorry

/-- **10-XXII and 10-XXVI: every central half of the truncated octahedron** -/
theorem goldberg10XXII_fillsSpace {n : Space} (hn : n ≠ 0) :
    FillsSpace (truncOct ∩ {z | inner ℝ n z ≤ 0}) := by
  sorry

/-- **10-XVIII: a quarter of the truncated octahedron** -/
theorem goldberg10XVIII_fillsSpace :
    FillsSpace (truncOct ∩ p6XVIIIcone) := by
  sorry

/-- **10-XIX: a third of the truncated octahedron between half-planes at 120 degrees, every direction** -/
theorem goldberg10XIX_fillsSpace (t : ℝ) :
    FillsSpace (truncOct ∩ p6XIXcone t) := by
  sorry

/-- **10-XV, 10-XVI, 10-XVII: halves of the double bee-cell through a 2-fold axis** -/
theorem goldberg10XV_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) :
    FillsSpace (doubleBee ∩ {z | inner ℝ (!₂[a, b, a + a - b] : Space) z ≤ 0}) := by
  sorry

/-- **10-XVI: the half of the double bee-cell by its mirror** -/
theorem goldberg10XVI_fillsSpace :
    FillsSpace (doubleBee ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}) := by
  sorry

/-- **12-VI-0, the reduced trapezo-rhombic dodecahedron** -/
theorem goldberg12VI0_fillsSpace :
    FillsSpace reducedBee := by
  sorry

/-- **10-XII: the half of 12-VI-0 by its mirror** -/
theorem goldberg10XII_fillsSpace :
    FillsSpace (reducedBee ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}) := by
  sorry

/-- **10-XIV: halves of 12-VI-0 through a 2-fold axis** -/
theorem goldberg10XIV_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) :
    FillsSpace (reducedBee ∩ {z | inner ℝ (!₂[a, b, a + a - b] : Space) z ≤ 0}) := by
  sorry

/-- **correction: the printed row of 10-X fails the counts of every polyhedron** -/
theorem goldberg10X_printed :
    ¬ ∃ E, RowCounts [(5, 5), (4, 4), (3, 1)] [(4, 3), (3, 10)] 10 E := by
  sorry

/-- **control: the printed vertex formula of 10-X agrees with its 21 edges** -/
theorem goldberg10X_control :
    sidesSum [(4, 3), (3, 10)] = 2 * 21 ∧ countSum [(4, 3), (3, 10)] + 10 = 21 + 2 := by
  sorry

/-- **correction: the printed row of 10-XXIV fails the counts** -/
theorem goldberg10XXIV_printed :
    ¬ ∃ E, RowCounts [(7, 1), (6, 1), (5, 2), (4, 5), (3, 1)] [(3, 15)] 10 E := by
  sorry

/-- **control: with one vertex of degree four the row of 10-XXIV passes** -/
theorem goldberg10XXIV_control :
    RowCounts [(7, 1), (6, 1), (5, 2), (4, 5), (3, 1)] [(4, 1), (3, 14)] 10 23 := by
  sorry

/-- **correction: the 18-faced parent as printed, 6000(12)0-32, fails the counts** -/
theorem goldbergLH_printed :
    ¬ ∃ E, RowCounts [(8, 6), (7, 0), (6, 0), (5, 0), (4, 12), (3, 0)] [(4, 3), (3, 2)] 18 E := by
  sorry

/-- **control: read as (32) it passes** -/
theorem goldbergLH_control :
    RowCounts [(8, 6), (7, 0), (6, 0), (5, 0), (4, 12), (3, 0)] [(3, 32)] 18 48 := by
  sorry

/-- **control: every other printed row of the table passes the counts** -/
theorem goldberg10_rows_pass :
    RowCounts [(4, 2), (3, 8)] [(5, 1), (4, 6), (3, 1)] 10 16 ∧
    RowCounts [(4, 2), (3, 8)] [(5, 4), (4, 0), (3, 4)] 10 16 ∧
    RowCounts [(4, 4), (3, 6)] [(4, 7), (3, 2)] 10 17 ∧
    RowCounts [(4, 6), (3, 4)] [(5, 1), (4, 4), (3, 5)] 10 18 ∧
    RowCounts [(4, 6), (3, 4)] [(5, 2), (4, 2), (3, 6)] 10 18 ∧
    RowCounts [(5, 2), (4, 4), (3, 4)] [(4, 5), (3, 6)] 10 19 ∧
    RowCounts [(5, 2), (4, 4), (3, 4)] [(5, 1), (4, 3), (3, 7)] 10 19 ∧
    RowCounts [(5, 2), (4, 4), (3, 4)] [(5, 1), (4, 3), (3, 7)] 10 19 ∧
    RowCounts [(4, 10), (3, 0)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(5, 6), (4, 4), (3, 0)] [(4, 1), (3, 14)] 10 23 ∧
    RowCounts [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] 10 18 ∧
    RowCounts [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] 10 18 ∧
    RowCounts [(6, 1), (5, 0), (4, 5), (3, 4)] [(4, 5), (3, 6)] 10 19 ∧
    RowCounts [(6, 1), (5, 0), (4, 7), (3, 2)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(6, 1), (5, 0), (4, 9), (3, 0)] [(4, 3), (3, 10)] 10 21 ∧
    RowCounts [(6, 1), (5, 1), (4, 5), (3, 3)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] 10 24 ∧
    RowCounts [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] 10 24 ∧
    RowCounts [(6, 2), (5, 2), (4, 6), (3, 0)] [(4, 1), (3, 14)] 10 23 ∧
    RowCounts [(6, 3), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 12)] 10 22 ∧
    RowCounts [(6, 3), (5, 2), (4, 5), (3, 0)] [(3, 16)] 10 24 ∧
    RowCounts [(7, 1), (6, 0), (5, 1), (4, 4), (3, 4)] [(4, 4), (3, 8)] 10 20 ∧
    RowCounts [(8, 1), (7, 0), (6, 0), (5, 0), (4, 5), (3, 4)] [(5, 2), (4, 0), (3, 10)] 10 20 ∧
    RowCounts [(8, 1), (7, 0), (6, 4), (5, 0), (4, 1), (3, 4)] [(3, 16)] 10 24 := by
  sorry

/-- **10-XXV: corners, faces, edges and formula 100054-20(10) of the member counted** -/
theorem goldberg10XXV_faces :
    FaceData fd10XXV 12 10 20 [(8, 1), (7, 0), (6, 0), (5, 0), (4, 5), (3, 4)] [(5, 2), (4, 0), (3, 10)] := by
  sorry

/-- **10-XIII: corners, faces, edges and formula 1036-64 of the member counted** -/
theorem goldberg10XIII_faces :
    FaceData fd10XIII 10 10 18 [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] := by
  sorry

/-- **10-XX: corners, faces, edges and formula 2260-1(14) of the member counted** -/
theorem goldberg10XX_faces :
    FaceData fd10XX 15 10 23 [(6, 2), (5, 2), (4, 6), (3, 0)] [(4, 1), (3, 14)] := by
  sorry

/-- **10-XXI: corners, faces, edges and formula 3052-2(12) of the member counted** -/
theorem goldberg10XXI_faces :
    FaceData fd10XXI 14 10 22 [(6, 3), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 12)] := by
  sorry

/-- **10-XXII: corners, faces, edges and formula 3250-(16) of the member counted** -/
theorem goldberg10XXII_faces :
    FaceData fd10XXII 16 10 24 [(6, 3), (5, 2), (4, 5), (3, 0)] [(3, 16)] := by
  sorry

/-- **10-XXVI: corners, faces, edges and formula 104014-(16) of the member counted** -/
theorem goldberg10XXVI_faces :
    FaceData fd10XXVI 16 10 24 [(8, 1), (7, 0), (6, 4), (5, 0), (4, 1), (3, 4)] [(3, 16)] := by
  sorry

/-- **10-XVIII: corners, faces, edges and formula 1630-(16) of the member counted** -/
theorem goldberg10XVIII_faces :
    FaceData fd10XVIII 16 10 24 [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] := by
  sorry

/-- **10-XIX: corners, faces, edges and formula 1630-(16) of the member counted** -/
theorem goldberg10XIX_faces :
    FaceData fd10XIX 16 10 24 [(6, 1), (5, 6), (4, 3), (3, 0)] [(3, 16)] := by
  sorry

/-- **10-XV: corners, faces, edges and formula 1072-48 of the member counted** -/
theorem goldberg10XV_faces :
    FaceData fd10XV 12 10 20 [(6, 1), (5, 0), (4, 7), (3, 2)] [(4, 4), (3, 8)] := by
  sorry

/-- **10-XVI: corners, faces, edges and formula 1090-3(10) of the member counted** -/
theorem goldberg10XVI_faces :
    FaceData fd10XVI 13 10 21 [(6, 1), (5, 0), (4, 9), (3, 0)] [(4, 3), (3, 10)] := by
  sorry

/-- **10-XVII: corners, faces, edges and formula 1153-48 of the member counted** -/
theorem goldberg10XVII_faces :
    FaceData fd10XVII 12 10 20 [(6, 1), (5, 1), (4, 5), (3, 3)] [(4, 4), (3, 8)] := by
  sorry

/-- **10-XII: corners, faces, edges and formula 1036-64 of the member counted** -/
theorem goldberg10XII_faces :
    FaceData fd10XII 10 10 18 [(6, 1), (5, 0), (4, 3), (3, 6)] [(4, 6), (3, 4)] := by
  sorry

/-- **10-XIV: corners, faces, edges and formula 1054-56 of the member counted** -/
theorem goldberg10XIV_faces :
    FaceData fd10XIV 11 10 19 [(6, 1), (5, 0), (4, 5), (3, 4)] [(4, 5), (3, 6)] := by
  sorry

/-- **12-VI-0: corners, faces, edges and formula 66-92 of the member counted** -/
theorem goldberg12VI0_faces :
    FaceData reducedBee 11 12 21 [(4, 6), (3, 6)] [(4, 9), (3, 2)] := by
  sorry

end Decahedra

end GoldbergRevisited
