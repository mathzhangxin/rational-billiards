/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Main
import RationalBilliards.Sec01_Theorems.ForgettingRegularMarks
import RationalBilliards.Sec01_Theorems.SurfacesFromPolygons
import RationalBilliards.Sec15_LShape.McMullenClassificationOdd

/-!
# Section 15: the L-shaped tables, the numbered statements

Paper v14, tex 5616–6242.  One theorem for each numbered statement of Section 15, with the number of
the paper in its name and no hypothesis besides those of the paper.  Lemma 15.14 is
`Paper.lemma_15_14` in `Statements/Sec15_Lemma1514.lean`; here is the version for surfaces given by
convex polygons, with explicit classes and covers (`lemma_15_14_polygons`).  The proofs are in
the files
`Sec15_LShape/*.lean`, `Sec15_LShape/GeneratingFunction.lean`, `Sec15_LShape/*.lean`,
`Sec15_LShape/CylinderCountZeroMarked.lean`,
`Sec15_LShape/*.lean`, `Sec15_LShape/BirthOfCylinders.lean`, `Sec15_LShape/VeechFormula.lean`,
`Sec15_LShape/Rates.lean`, `Sec15_LShape/*.lean`.

How the objects are read.  `Table.LShape a b` is the table `Q(a, b)` of area one, `.N R` is
`N_Q(R)`.  `Sat19.lX` is the surface `X ∈ H(2)` of Section 15.1 as a `MarkedSurface` (area one,
marked at its zero): the unfolding of the table with the five regular marked points forgotten
(`surface_X`); `(lDims …).surf` is the same surface as a system of three rectangles; the two
have the same counting function (`Sat19.lX_N`).  `Sq.data` are the square-tiled surfaces in `H(2)`:
`Sq.data.surfs n` is the finite set of those with `n` squares, up to isomorphism; `.S`, `.P` are the
sums `S(Y)`, `P(Y)`; `Sq.orb n O` is an orbit `𝒪` of `SL₂(ℤ)`, `.B n O` is `B(𝒪)`.

| paper | theorem |
|---|---|
| Theorem 15.1 | `theorem_15_1` |
| the surface `X` (tex 5656–5658) | `surface_X` |
| Lemma 15.2, (15.2) | `lemma_15_2` |
| Definition 15.3 | `definition_15_3` |
| Lemma 15.4 | `lemma_15_4` |
| Lemma 15.5, (15.3), for every representative and every diagonal map | `lemma_15_5` |
| Lemma 15.6, (15.4) | `lemma_15_6` |
| (15.5) | `display_15_5` |
| Lemma 15.7, (15.6), (15.7) | `lemma_15_7_i`, `lemma_15_7_ii`, `K_eq` |
| (15.8) | `display_15_8` |
| Lemma 15.8 | `lemma_15_8` |
| Proposition 15.9 | `proposition_15_9` |
| Lemma 15.10 | `lemma_15_10` |
| Theorem 15.11 | `theorem_15_11` |
| Lemma 15.12 | `lemma_15_12` |
| Lemma 15.13 | `lemma_15_13` |
| Lemma 15.14, (15.10) | `lemma_15_14` (`Statements/Sec15_Lemma1514.lean`) |
| the same for polygons | `lemma_15_14_polygons`, `lemma_15_14_surface` |

No `sorry`.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped Real ENNReal

namespace RationalBilliards
namespace Paper

open Sat19 Sat21 PolySystem LShapeArith

/-! ### Theorem 15.1 and Lemma 15.2 -/

/-- **Theorem 15.1** (Theorem 1.8; tex 5633–5645): "There are Liouville numbers `a, b` with
`a - 3/8 ∈ (0, 2⁻⁴⁴)` and `b - 5/16 ∈ (0, 2⁻⁴⁴)` such that any limit of `N_Q(R)/R²` equals
`5/(4π)` and, for infinitely many positive integers `m`, `N_Q(2^m)/4^m > 5/(4π) + 1/m`.  For this
single polygon no constants `C` and `δ > 0` give `N_Q(R) = C R² + O(R^{2-δ})`."
 -/
theorem theorem_15_1 : ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
    a - 3 / 8 ∈ Ioo (0 : ℝ) (2 ^ (-44 : ℤ)) ∧ b - 5 / 16 ∈ Ioo (0 : ℝ) (2 ^ (-44 : ℤ)) ∧
    (∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
    (∀ C : ℝ, Tendsto (fun R : ℝ => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
      C = 5 / (4 * π)) ∧
    {m : ℕ | 0 < m ∧ 5 / (4 * π) + 1 / (m : ℝ) <
      ((Table.LShape a b).N (2 ^ m) : ℝ) / 4 ^ m}.Infinite ∧
    ¬ ∃ C δ : ℝ, 0 < δ ∧ (fun R : ℝ => ((Table.LShape a b).N R : ℝ) - C * R ^ 2) =O[atTop]
      fun R : ℝ => R ^ (2 - δ) := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h0, h7, h8, h9⟩ := Main.theorem_1_8
  refine ⟨a, b, h1, h2, ⟨h3, ?_⟩, ⟨h5, ?_⟩, h0, h7, ?_, h9⟩
  · norm_num at h4 ⊢; linarith
  · norm_num at h6 ⊢; linarith
  · refine Nat.frequently_atTop_iff_infinite.1 ?_
    refine (h8.and_eventually (eventually_gt_atTop 0)).mono fun m hm => ⟨hm.2, ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    exact hm.1

/-- (D) `D_{ij}(L)` off the axes: the generalized diagonals of `Q(a, b)` from the convex vertex `i`
to the convex vertex `j`, of length at most `L`, neither horizontal nor vertical; each is given by
its initial direction -/
def diagsOff (a b : ℝ) (p : Fin 5 × Fin 5) (L : ℝ) : Set ℂ :=
  {w | (w.re ≠ 0 ∧ w.im ≠ 0) ∧ ∃ ℓ ≤ L, (Table.LShape a b).IsDiagonal
    (Table.LShapeCorner a b p.1) (Table.LShapeCorner a b p.2) w ℓ}

section L

variable {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)

/-- (D) the cylinders of `X` of circumference at most `L` that are neither horizontal nor
vertical -/
def cylsOff (L : ℝ) : Set (lDims ha ha1 hb hb1).surf.Family :=
  {C | C ∈ (lDims ha ha1 hb hb1).surf.familiesUpTo L ∧ (lDims ha ha1 hb hb1).surf.GnF C}

/-- (D) the periodic families of `Q(a, b)` of length at most `R` that are neither horizontal nor
vertical -/
def famsOff (a b R : ℝ) : Set (Table.LShape a b).billiard.Family :=
  {F | F ∈ (Table.LShape a b).billiard.familiesUpTo R ∧ (Table.LShape a b).billiard.GnF F}

include ha ha1 hb hb1 in
lemma famsOff_eq (R : ℝ) : famsOff a b R =
    lBg (z := (a, b)) ⟨⟨ha, ha1⟩, hb, hb1⟩ R := by
  have hz : (a, b) ∈ lParams := ⟨⟨ha, ha1⟩, hb, hb1⟩
  unfold famsOff lBg
  simp only [bGeneric_iff hz]

lemma cylsOff_card (R : ℝ) : (cylsOff ha ha1 hb hb1 (R / 2)).ncard =
    2 * (famsOff a b R).ncard := by
  have e := lDims_tab ha ha1 hb hb1
  have h := Dims.ncard_generic (D := lDims ha ha1 hb hb1)
    (by rw [e]; exact Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
    (by rw [e]; exact Table.LShape_leftOriented a b ha ha1 hb hb1)
    (finite_familiesUpTo' (lDims ha ha1 hb hb1).isTranslationSurface) R
  rw [e] at h
  exact h

include ha ha1 hb hb1 in
lemma famsOff_card (R : ℝ) :
    (famsOff a b R).ncard = (genDiag (a, b) (Iic (R / 2))).ncard := by
  rw [famsOff_eq ha ha1 hb hb1]
  exact (lDiagInputs (a, b) _).card_lBg_eq R

include ha ha1 hb hb1 in
lemma genDiag_card (L : ℝ) :
    (genDiag (a, b) (Iic L)).ncard = ∑ p ∈ lPairs, (diagsOff a b p L).ncard := by
  have hz : (a, b) ∈ lParams := ⟨⟨ha, ha1⟩, hb, hb1⟩
  have e : genDiag (a, b) (Iic L) = {x | x.1 ∈ lPairs ∧ x.2 ∈ diagsOff a b x.1 L} := by
    ext x
    refine and_congr_right fun _ => and_congr ⟨gn_of_isGeneric hz, fun h =>
      isGeneric_of_gn hz h.1 h.2⟩ Iff.rfl
  have hf := (lDiagInputs (a, b) hz).finite_genDiag_Iic L
  rw [e] at hf ⊢
  refine (sum_ncard_eq_ncard lPairs (fun p => diagsOff a b p L) fun p hp => ?_).symm
  exact (hf.image Prod.snd).subset fun w hw => ⟨(p, w), ⟨hp, hw⟩, rfl⟩

include ha ha1 hb hb1 in
/-- there are finitely many diagonals off the axes of bounded length -/
lemma diagsOff_finite {p : Fin 5 × Fin 5} (hp : p ∈ lPairs) (L : ℝ) :
    (diagsOff a b p L).Finite := by
  have hz : (a, b) ∈ lParams := ⟨⟨ha, ha1⟩, hb, hb1⟩
  exact (((lDiagInputs (a, b) hz).finite_genDiag_Iic L).image Prod.snd).subset fun w hw =>
    ⟨(p, w), ⟨hp, isGeneric_of_gn hz hw.1.1 hw.1.2, hw.2⟩, rfl⟩

include ha ha1 hb hb1 in
/-- there are finitely many diagonals of bounded length -/
lemma diags_finite {p : Fin 5 × Fin 5} (hp : p ∈ lPairs) (L : ℝ) :
    {w : ℂ | ∃ ℓ ≤ L, (Table.LShape a b).IsDiagonal (Table.LShapeCorner a b p.1)
      (Table.LShapeCorner a b p.2) w ℓ}.Finite := by
  refine ((diagsOff_finite ha ha1 hb hb1 hp L).union
    (toFinite ({1, -1, Complex.I, -Complex.I} : Set ℂ))).subset fun w hw => ?_
  by_cases h : w.re ≠ 0 ∧ w.im ≠ 0
  · exact Or.inl ⟨h, hw⟩
  · obtain ⟨ℓ, -, h1, -⟩ := hw
    have h2 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.sq_norm w
      rw [h1, Complex.normSq_apply] at this; nlinarith
    refine Or.inr ?_
    rw [not_and_or, not_not, not_not] at h
    simp only [mem_insert_iff, mem_singleton_iff, Complex.ext_iff, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero]
    rcases h with h | h
    · rw [h] at h2
      have : w.im = 1 ∨ w.im = -1 := sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
      tauto
    · rw [h] at h2
      have : w.re = 1 ∨ w.re = -1 := sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
      tauto

/-- **"Unfold the area-one billiard in four copies, forget the five regular vertex marks and divide
lengths by two.  The resulting area-one surface `X` lies in `H(2)`, and its only marked point is its
zero"** (tex 5656–5658, before Lemma 15.2), and the marked points of `X_Q` "are a double zero and
five regular points" (tex 365–366).

`X_Q = surfQ …` is the unfolding, lengths divided by `√4 = 2`, with its marked points; `X = lX …` is
the L with opposite sides glued by translations.  `ForgetsRegular X_Q X F` says that `F` is an
isomorphism of the two surfaces that takes the form of the one to the form of the other, also at the
forgotten points, and the double zero of `X_Q` to the marked point of `X`, and that the other marked
points of `X_Q` are regular.  The clause on `H(2)`: `X` has one marked point, of order two; the
genus is then two (`IsAdmissibleAbelianStratum 2`). -/
theorem surface_X :
    let XQ := surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
      (Table.LShape_isRational a b ha ha1 hb hb1)
    let X := lX ha ha1 hb hb1
    (∃ F : XQ.T₀ ≃ₜ X.T₀, ForgetsRegular XQ X F) ∧
    (XQ.m = 6 ∧ ∃ i₀, XQ.κ i₀ = 2 ∧ ∀ i, i ≠ i₀ → XQ.κ i = 0) ∧
    X.m = 1 ∧ (∀ i, X.κ i = 2) ∧ Dynamics.IsAdmissibleAbelianStratum 2 X.κ := by
  intro XQ X
  exact ⟨⟨_, forgetsRegular_lshape ha ha1 hb hb1 _ _⟩, Sat18Cnt.xq_lshape ha hb ha1 hb1
    (groupOrder_lshape ha hb ha1 hb1) _ _, rfl, fun i => by
      change Fin 1 at i; rw [Subsingleton.elim i 0]; rfl, PolySystem.Dims.admissible⟩

/-- **Lemma 15.2 and (15.2)** (tex 5664–5670).  "Off the horizontal and vertical directions,
`N_Q(R) = ½ N_X(R/2) = ∑_{i<j} D_{ij}(R/2)`.  The excluded directions have bounded counts."

The first two clauses are the two equalities, exact for every `R`, for the families, cylinders and
diagonals off the axes; the third and fourth say that there are finitely many horizontal and
vertical families and cylinders in all; the last two are the consequence for the full counts, with
a bounded error, `X` being the `MarkedSurface` `lX` (`D_{ij}` is `Table.diagCount`).  `X` is the
surface of the paper by `surface_X`.  The first clause, that all the sets are finite, is added,
since the number of an infinite set is `0` in Lean. -/
theorem lemma_15_2 :
    ((∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
      (∀ L, ((lDims ha ha1 hb hb1).surf.familiesUpTo L).Finite) ∧
      (∀ L, (lX ha ha1 hb hb1).N L < ⊤) ∧
      ∀ p ∈ lPairs, ∀ L, {w : ℂ | ∃ ℓ ≤ L, (Table.LShape a b).IsDiagonal
        (Table.LShapeCorner a b p.1) (Table.LShapeCorner a b p.2) w ℓ}.Finite) ∧
    (∀ R, ((famsOff a b R).ncard : ℝ) = 1 / 2 * (cylsOff ha ha1 hb hb1 (R / 2)).ncard) ∧
    (∀ R, (famsOff a b R).ncard = ∑ p ∈ lPairs, (diagsOff a b p (R / 2)).ncard) ∧
    {F | ¬ (Table.LShape a b).billiard.GnF F}.Finite ∧
    {C | ¬ (lDims ha ha1 hb hb1).surf.GnF C}.Finite ∧
    ∃ K : ℝ, ∀ R,
      |((Table.LShape a b).N R : ℝ) - 1 / 2 * (((lX ha ha1 hb hb1).N (R / 2)).toNat : ℝ)| ≤ K ∧
      |((Table.LShape a b).N R : ℝ) - ∑ p ∈ lPairs, ((Table.LShape a b).diagCount
        (Table.LShapeCorner a b p.1) (Table.LShapeCorner a b p.2) (R / 2) : ℝ)| ≤ K := by
  obtain ⟨K₁, h1⟩ := lShapeHalfCount a b ha ha1 hb hb1
  obtain ⟨K₂, h2⟩ := lshape_diagonals₀ ha ha1 hb hb1
  refine ⟨⟨Main.lshape_finite ha ha1 hb hb1,
    finite_familiesUpTo' (lDims ha ha1 hb hb1).isTranslationSurface,
    fun L => by rw [lX_N]; exact ENat.natCast_lt_top _,
    fun p hp L => diags_finite ha ha1 hb hb1 hp L⟩,
    fun R => ?_, fun R => ?_, lQ_finite_axial (z := (a, b)) ⟨⟨ha, ha1⟩, hb, hb1⟩,
    Dims.finite_axial _, max K₁ K₂, fun R => ⟨?_, (h2 R).trans (le_max_right _ _)⟩⟩
  · rw [cylsOff_card]; push_cast; ring
  · rw [famsOff_card ha ha1 hb hb1, genDiag_card ha ha1 hb hb1]
  · rw [lX_N, ENat.toNat_natCast]; exact (h1 R).trans (le_max_left _ _)

end L

/-! ### Square-tiled surfaces -/

/-- **Definition 15.3** (tex 5705–5710), for the area-one surface `D Y₀/√n`, `D = diag(s, 1/s)`,
`Y₀` a surface of `n` squares in `H(2)`: "the number of nonaxial cylinders of length strictly below
`L`, plus …, in every direction with a single cylinder, take its three saddle loops and count each
unordered pair of combined length below `L` with weight `1/2`, again excluding the axes".

The directions are the primitive `v ∈ ℤ²` up to sign (`Sq.Prm`), `|D v| = Sq.lenD s v`, and
`Sq.surfV Y₀ v` is `Y₀` with `v` sent to the horizontal by a matrix of `SL₂(ℤ)`.  It is determined
up to horizontal shears, that is, up to its cusp `c`; `(Sq.lens c.rep).wd` are the circumferences
of its horizontal cylinders and `(Sq.lens c.rep).ps` the combined lengths of the three pairs of
loops (none if there are two cylinders), in tile units. So a cylinder of width `w` in the direction
`v` has the length `|D v| w/√n`. -/
theorem definition_15_3 {n : ℕ} {O : Sq.data.Orb} (Y₀ : {Y // Y ∈ Sq.orb n O}) (s L : ℝ) :
    Sq.augY Y₀ s L = ∑ c : Sq.Cusp n O,
      (∑ i, ({v : ℤ × ℤ | Sq.Prm v ∧ Sq.cuspOf Y₀ (Sq.surfV Y₀.1 v) = c ∧ (v.1 ≠ 0 ∧ v.2 ≠ 0) ∧
          Sq.lenD s v * (Sq.lens c.rep).wd i < √n * L}.ncard : ℝ) +
        1 / 2 * ∑ j, ({v : ℤ × ℤ | Sq.Prm v ∧ Sq.cuspOf Y₀ (Sq.surfV Y₀.1 v) = c ∧
          (v.1 ≠ 0 ∧ v.2 ≠ 0) ∧ Sq.lenD s v * (Sq.lens c.rep).ps j < √n * L}.ncard : ℝ)) := by
  unfold Sq.augY Sq.Nop
  simp only [lt_div_iff₀ ((Sq.lens _).wd_pos _), lt_div_iff₀ ((Sq.lens _).ps_pos _)]

/-- finitely many lengths below `L` stay below some `L' < L` -/
lemma exists_cutoff (z : ℝ × ℝ) (hz : z ∈ lParams) (L : ℝ) :
    ∃ L' < L, genDiag z (Iio L) ⊆ genDiag z (Iic L') := by
  have hf : (genDiag z (Iio L)).Finite :=
    ((lDiagInputs z hz).finite_genDiag_Iic L).subset (genDiag_mono Iio_subset_Iic_self)
  have h : ∀ x ∈ genDiag z (Iio L), ∀ᶠ L' in 𝓝[<] L, x ∈ genDiag z (Iic L') := by
    rintro x ⟨h1, h2, ℓ, h3, h4⟩
    filter_upwards [Ioo_mem_nhdsLT (show ℓ < L from h3)] with L' hL'
    exact ⟨h1, h2, ℓ, hL'.1.le, h4⟩
  obtain ⟨L', h1, h2⟩ := (((eventually_all_finite hf).2 h).and self_mem_nhdsWithin).exists
  exact ⟨L', h2, h1⟩

/-- **Lemma 15.4, birth of cylinders** (tex 5714–5718): "For each fixed `L`, L-shaped tables
arbitrarily close to the square-tiled model realize at least its augmented count in actual nonaxial
cylinders of length strictly below `L`."

The model is the integer L-shaped surface with bottom width `w`, top width `p`, bottom height `h`
and added height `k`, after division by `√n`, `n = hw + kp`, and the diagonal map that makes its
bounding box a square; it is the surface of the table `Q(p/w, h/(h+k))`, and `w, p` and `h, k` are
coprime, which is no restriction on the table.  The cylinders are those of the surface `X` of
`Q(a, b)`, of length at most some `L' < L`. -/
theorem lemma_15_4 {w p h k : ℕ} (v : Sq.Valid w p h k) (hwp : Nat.Coprime w p)
    (hhk : Nat.Coprime h k) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1),
      |a - p / w| < ε ∧ |b - h / (h + k)| < ε ∧ ∃ L' < L,
        Sq.augY (Sq.base v) (Sq.side w h k) L ≤ ((cylsOff ha ha1 hb hb1 L').ncard : ℝ) := by
  have H : Sq.RData ((p : ℝ) / w, (h : ℝ) / (h + k)) (w, p, h, k) := ⟨v, hwp, hhk, rfl⟩
  obtain ⟨⟨a, b⟩, hz, h1, h2⟩ := Sq.lemma154 _ _ _ ⟨_, H, rfl, rfl⟩ L ε hε
  rw [Sq.aug_eq H] at h2
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h1
  obtain ⟨L', h3, h4⟩ := exists_cutoff (a, b) hz L
  refine ⟨a, b, hz.1.1, hz.1.2, hz.2.1, hz.2.2, h1.1, h1.2, L', h3, h2.trans ?_⟩
  have h5 := (lDiagInputs (a, b) hz).card_genCyl (J := Iio L) bddAbove_Iio
  have h6 := cylsOff_card hz.1.1 hz.1.2 hz.2.1 hz.2.2 (2 * L')
  rw [famsOff_card hz.1.1 hz.1.2 hz.2.1 hz.2.2, show 2 * L' / 2 = L' by ring] at h6
  rw [h5, h6]
  exact_mod_cast Nat.mul_le_mul_left 2
    (ncard_le_ncard h4 ((lDiagInputs (a, b) hz).finite_genDiag_Iic L'))

/-- a surface in `H(2)` has at least one square -/
lemma size_pos (Y : Sq.Surf) : 0 < Sq.size Y := by
  induction Y using Quotient.inductionOn with
  | h y =>
    obtain ⟨n, r, u, h⟩ := y
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h2 := h.2
      rw [Set.eq_empty_of_isEmpty {j | Sq.Sing r u j}, ncard_empty] at h2
      exact absurd h2 (by norm_num)
    · exact hn

/-- **Lemma 15.5 and (15.3)** (tex 5771–5778): "For any area-one representative of `𝒪`, also after a
fixed determinant-one diagonal map, the augmented count is `(3/π) B(𝒪) L² + o(L²)`,
`B(𝒪) = (n/|𝒪|) ∑_{Y ∈ 𝒪} (S(Y) + P(Y)/2)`."  `Y₀` is any surface of the orbit, `diag(s, 1/s)`,
`s > 0`, any positive diagonal map. -/
theorem lemma_15_5 {n : ℕ} {O : Sq.data.Orb} (Y₀ : {Y // Y ∈ Sq.orb n O}) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L => Sq.augY Y₀ s L / L ^ 2) atTop
      (𝓝 (3 / π *
        (n / (Sq.orb n O).card * ∑ Y ∈ Sq.orb n O, (Sq.data.S Y + Sq.data.P Y / 2)))) := by
  have hn : 0 < n := by
    have h := Sq.mem_surfs.1 (mem_filterProp.1 Y₀.2).1
    rw [← h]; exact size_pos _
  have C : CuspInputs Sq.data (fun n' _ O' => n' = n ∧ O' = O) (fun _ L => Sq.augY Y₀ s L) := by
    rintro n' z O' ⟨rfl, rfl⟩
    exact (Sq.cuspCount Y₀ hs hn (Sq.veechAt Y₀ hs) z _ fun _ => rfl).toCuspGeom hn Y₀
  exact lemma155_of_cusps C n (0, 0) O ⟨rfl, rfl⟩

/-- **Lemma 15.6 and (15.4)** (tex 5800–5808), for `n ≥ 1`: `D_n` is the number of `n`-square
surfaces in `H(2)` up to translation equivalence, `S_n`, `P_n` are the sums of `S(Y)`, `P(Y)` over
them; `sig j n = ∑_{d ∣ n} d^j`, `τ = sig 0`, `T_n = ∑_{l+r=n} σ₋₁(l) σ₋₁(r)` -/
theorem lemma_15_6 {n : ℕ} (hn : 0 < n) :
    ((Sq.data.surfs n).card : ℝ) = 3 / 8 * (sig 3 n - (2 * n - 1) * sig 1 n) ∧
    ∑ Y ∈ Sq.data.surfs n, Sq.data.S Y =
      n / 2 * Tn n - 5 / 6 * sig 1 n + 1 / 2 * sig 0 n + 1 / 3 * sig (-1) n ∧
    ∑ Y ∈ Sq.data.surfs n, Sq.data.P Y =
      ∑ w ∈ n.divisors, (w : ℝ) * ∑ j ∈ Finset.Ico 2 w, ((j : ℝ) - 1) / (j : ℝ) ^ 2 :=
  Sq.lemma156 n hn

/-- `ζ'(2)` and `ζ(2)` of the project are the values of Mathlib's `riemannZeta` -/
theorem zeta_eq : (zeta2 : ℂ) = riemannZeta 2 ∧ (zetaDeriv2 : ℂ) = deriv riemannZeta 2 := by
  constructor
  · rw [zeta2_eq, riemannZeta_two]; push_cast; ring
  · have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
    have h1 : LSeries.abscissaOfAbsConv 1 < ((2 : ℂ).re : EReal) := by
      rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast h2
    have h3 : riemannZeta =ᶠ[𝓝 2] LSeries 1 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} from h2)] with s hs
      exact (LSeries_one_eq_riemannZeta hs).symm
    rw [h3.deriv_eq, LSeries_deriv h1, LSeries, zetaDeriv2, Complex.ofReal_neg, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.logMul]
      simp [Complex.ofReal_log]

/-- the inner sum of `P_n` (tex 5829–5831): `log w + γ - ζ(2) + O(1/w)` -/
lemma inner_sum {w : ℕ} (hw : 0 < w) :
    |∑ j ∈ Finset.Ico 2 w, ((j : ℝ) - 1) / (j : ℝ) ^ 2 -
      (Real.log w + Real.eulerMascheroniConstant - zeta2)| ≤ 3 / w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have e1 : ∑ j ∈ Finset.Ico 2 (k + 1), ((j : ℝ) - 1) / (j : ℝ) ^ 2 =
      (harmonic k : ℝ) - ∑ j ∈ Finset.range (k + 1), 1 / (j : ℝ) ^ 2 := by
    clear hw
    induction k with
    | zero => simp
    | succ k ih =>
      rw [harmonic_succ, Finset.sum_range_succ]
      push_cast
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega), ih]
        push_cast
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (k + 1)
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega), harmonic_succ] at h2
  push_cast at h1 h2
  have hs : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) zeta2 := by
    rw [zeta2_eq]; exact hasSum_zeta_two
  have h3 : ∑ j ∈ Finset.range (k + 1), 1 / (j : ℝ) ^ 2 ≤ zeta2 :=
    sum_le_hasSum _ (fun _ _ => by positivity) hs
  have h4 : zeta2 ≤ ∑ j ∈ Finset.range (k + 1), 1 / (j : ℝ) ^ 2 + 2 / ((k : ℝ) + 1) := by
    refine le_of_tendsto hs.tendsto_sum_nat ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    rw [← Finset.sum_range_add_sum_Ico _ hn]
    have := sum_Ioo_inv_sq_le (α := ℝ) k n
    have e : Finset.Ioo k n = Finset.Ico (k + 1) n := rfl
    rw [e] at this
    simp only [one_div]
    linarith
  have h5 : (0 : ℝ) < k + 1 := by positivity
  have e3 : (3 : ℝ) / (k + 1) = ((k : ℝ) + 1)⁻¹ + 2 / (k + 1) := by field_simp; norm_num
  rw [e1, abs_le]
  push_cast
  rw [e3]
  have h6 : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
  have h7 : 0 < 2 / ((k : ℝ) + 1) := by positivity
  constructor <;> linarith

/-- **(15.5)** (tex 5830–5838): `F_n/n = (n/2) T_n - (5/4) σ₃(n)/n + (5/3) σ₁(n) +
½ ∑_{w ∣ n} w (log w + γ - ζ(2)) + O(τ(n))` -/
theorem display_15_5 : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    |Fn n / n - (n / 2 * Tn n - 5 / 4 * (sig 3 n / n) + 5 / 3 * sig 1 n +
      1 / 2 * ∑ w ∈ n.divisors, (w : ℝ) *
        (Real.log w + Real.eulerMascheroniConstant - zeta2))| ≤ C * n.divisors.card := by
  refine ⟨3, fun n hn => ?_⟩
  have h0 : sig 0 n = n.divisors.card := by simp [sig]
  have h1 : 0 ≤ sig (-1) n ∧ sig (-1) n ≤ n.divisors.card := by
    constructor
    · exact Finset.sum_nonneg fun d _ => by positivity
    · rw [← h0]
      refine Finset.sum_le_sum fun d hd => ?_
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [zpow_neg_one, zpow_zero]; exact inv_le_one_of_one_le₀ this
  have h2 : |Pn n - ∑ w ∈ n.divisors, (w : ℝ) *
      (Real.log w + Real.eulerMascheroniConstant - zeta2)| ≤ 3 * n.divisors.card := by
    rw [Pn, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
    have hw0 := Nat.pos_of_mem_divisors hw
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw0
    rw [← mul_sub, abs_mul, abs_of_pos hw']
    calc _ ≤ (w : ℝ) * (3 / w) := mul_le_mul_of_nonneg_left (inner_sum hw0) hw'.le
      _ = 3 := by field_simp
  have h3 := Lambert.Fn_div n
  have h4 := Lambert.mul_Tn n
  rw [h3, h0]
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Lemma 15.7, (15.6)** (tex 5845–5850), for reduced `h/k` and `z = exp(2πi h/k - t)`:
`f(t) = ∑ σ₋₁(n) zⁿ = A_k/t + ½ log(kt/2π) + πi s(h, k) + O_k(t)` for `0 < t ≤ 1/k`,
`A_k = ζ(2)/k²`.  The error is better than the `O_k(t^{1/2})` of the paper. -/
theorem lemma_15_7_i {h k : ℕ} (hk : 0 < k) (hhk : h.Coprime k) : ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    k * t ≤ 1 → ‖∑' n : ℕ, (sig (-1) n : ℂ) * Complex.exp (2 * π * Complex.I * (h / k) - t) ^ n -
      ((zeta2 / k ^ 2 / t + 1 / 2 * Real.log (k * t / (2 * π)) : ℝ) +
        π * Complex.I * dedekind h k)‖ ≤ C * t := by
  obtain ⟨C, hC⟩ := Lambert.sigma_neg_one_asymp
    (Complex.isPrimitiveRoot_exp_of_coprime h k hk.ne' hhk) hk
  refine ⟨C, fun t ht h1 => ?_⟩
  have h2 := hC t ht h1
  rw [Lambert.sum_R0_dedekind hk hhk] at h2
  convert h2 using 6
  · rw [Lambert.vv, ← Complex.exp_add, sub_eq_add_neg]
  · rw [zeta2_eq]; field_simp
  · ring

/-- **Lemma 15.7, (15.7)** (tex 5852–5856): `lim_{t ↓ 0} t² ∑ (F_n/n) zⁿ = A_k (K + πi s(h, k))`;
`K = 5/3 - log(2π)/2 + ζ'(2)/(2ζ(2)) - ζ(2)/2` is `Kconst`, see `K_eq` -/
theorem lemma_15_7_ii {h k : ℕ} (hk : 0 < k) (hhk : h.Coprime k) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 2 * ∑' n : ℕ, ((Fn n / n : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * (h / k) - t) ^ n) (𝓝[>] 0)
      (𝓝 ((zeta2 / k ^ 2 : ℝ) * (Kconst + π * Complex.I * dedekind h k))) := by
  have h1 := Lambert.excess_root_limit hk hhk
  have e : zeta2 / k ^ 2 = π ^ 2 / (6 * k ^ 2) := by rw [zeta2_eq]; field_simp
  rw [e]
  refine h1.congr fun t => ?_
  simp only [Lambert.vv, ← Complex.exp_add, sub_eq_add_neg]

/-- the constant `K` of (15.7) (tex 5855), with the values of Mathlib's `riemannZeta` -/
theorem K_eq : (Kconst : ℂ) = 5 / 3 - Real.log (2 * π) / 2 +
    deriv riemannZeta 2 / (2 * riemannZeta 2) - riemannZeta 2 / 2 := by
  rw [← zeta_eq.1, ← zeta_eq.2, Kconst]; push_cast; ring

/-- **(15.8)** (tex 5888–5898): the filter `n ≡ 1 (mod 120)`; `sumB = ∑_{k ∣ 120} B_k` with
`B_k = (π/k²) ∑*_{h mod k} s(h, k) sin(2πh/k)` (`Bconst`) -/
theorem display_15_8 : Tendsto (fun t : ℝ => 120 * t ^ 2 / zeta2 *
      ∑' n : ℕ, if n % 120 = 1 then Fn n / n * Real.exp (-(n * t)) else 0) (𝓝[>] 0)
      (𝓝 (16 / 25 * Kconst + ∑ k ∈ Nat.divisors 120, Bconst k)) := by
  have h := statement159
  unfold Statement159 progressionSum sumB at h
  exact h

/-- **Lemma 15.8** (tex 5901–5903): "The right side of (15.8) exceeds `0.038`." -/
theorem lemma_15_8 : 0.038 < 16 / 25 * Kconst + ∑ k ∈ Nat.divisors 120, Bconst k := by
  have h := LShapeArith.lemma_15_8
  rwa [sumB] at h

/-- **Proposition 15.9** (tex 5953–5956): "For arbitrarily large odd degrees `n`, some primitive
orbit `𝒪` of `n`-square surfaces in `H(2)` has `B(𝒪) > 10/3`." -/
theorem proposition_15_9 (N : ℕ) : ∃ n, N < n ∧ Odd n ∧ ∃ O, Sq.data.IsPrimOrbit n O ∧
    10 / 3 < n / (Sq.orb n O).card * ∑ Y ∈ Sq.orb n O, (Sq.data.S Y + Sq.data.P Y / 2) :=
  Sq.prop159 N

/-- **Lemma 15.10** (tex 5971–5975): "For either type and all sufficiently large odd `n`, an
area-one representative, after diagonal scaling, comes from an L-shaped table in any prescribed open
parameter box."  The representative is the integer L-shaped surface of the sizes `(w, p, h, k)`; the
number `N₀` depends on the box.  The second clause is the sentence before the lemma (tex 5967–5969):
"For odd `n ≥ 5` there are two primitive orbits, distinguished by one or three integral Weierstrass
points including the zero"; `Sq.wp O` is the number of these points. -/
theorem lemma_15_10 :
    (∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → U ⊆ Ioo 0 1 ×ˢ Ioo 0 1 → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      Odd n → ∀ O, Sq.data.IsPrimOrbit n O → ∃ w p h k : ℕ, Sq.Valid w p h k ∧
        Nat.Coprime w p ∧ Nat.Coprime h k ∧ n = h * w + k * p ∧
        ((p : ℝ) / w, (h : ℝ) / (h + k)) ∈ U ∧ O = Sq.data.orbit (Sq.model w p h k)) ∧
    ∀ n, 5 ≤ n → Odd n → ∃ O₁ O₃ : Sq.data.Orb, Sq.wp O₁ = 1 ∧ Sq.wp O₃ = 3 ∧
      ∀ O, Sq.data.IsPrimOrbit n O ↔ O = O₁ ∨ O = O₃ := by
  refine ⟨fun U h1 h2 h3 => ?_, fun n h5 ho => Sq.exists_two_orbits h5 ho⟩
  obtain ⟨N0, hN⟩ := lemma1510 Sq.lModels Sq.mcMullenDistinct U h1 h2 h3
  refine ⟨max N0 5, fun n hn ho O hO => ?_⟩
  obtain ⟨z, hz, hm⟩ := hN n ((le_max_left _ _).trans hn) ho O hO
    (Sq.mcMullenWP n ((le_max_right _ _).trans hn) ho O hO)
  obtain ⟨⟨w, p, h, k⟩, H, e1, e2⟩ := Sq.isModelR_of_prim hm hO
  refine ⟨w, p, h, k, H.v, H.c1, H.c2, e1, ?_, e2⟩
  have := H.hz
  dsimp only at this
  rwa [← this]

/-! ### Rates -/

/-- **Theorem 15.11** (Theorem 1.9; tex 6052–6063): for `ρ : [1, ∞) → (0, 1]` with limit zero there
is a table `Q = Q(a, b)` such that `limsup |N_Q(R)/R² - c|/ρ(R) = ∞` for every `c ∈ ℝ`, and for each
`g ≥ 2` the same holds with `N_Q` replaced by the cylinder count of an area-one translation surface
`Z` of genus `g` with `g - 1` double zeros and no other marked points.  "`limsup = ∞`" is written
out: every `M` is exceeded for arbitrarily large `R`.  The counts are finite.

The last sentence of the theorem, "All these surfaces can be obtained from the unfolding of the
single table `Q` by forgetting the regular marked points, taking an unbranched cover and rescaling":

* "forgetting the regular marked points": `X` is a marked surface with one marked point, a double
  zero, and `F` is an isomorphism from the unfolding `X_Q` of `Q` (`surfQ`) to `X` that respects the
  forms; the marked points of `X_Q` that `X` does not have are regular (`ForgetsRegular`);
* "taking an unbranched cover and rescaling": `f : Z → X` is a covering map of degree `g - 1` that
  pulls the form of `X` back to `√(g - 1)` times the form of `Z`, and the marked points of `Z` are
  the points over the zero of `X` (`IsUnbranchedCover`).

The surface `X` does not depend on `g`. -/
theorem theorem_15_11 (ρ : ℝ → ℝ) (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1),
      (∀ R, ((Table.LShape a b).billiard.familiesUpTo R).Finite) ∧
      (∀ c M : ℝ, ∃ᶠ R in atTop, M < |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R) ∧
      ∃ (X : MarkedSurface) (F : (surfQ (Table.LShape_isPolygonalDomain a b ha ha1 hb hb1)
          (Table.LShape_isRational a b ha ha1 hb hb1)).T₀ ≃ₜ X.T₀),
        ForgetsRegular _ X F ∧ X.m = 1 ∧ (∀ i, X.κ i = 2) ∧
        ∀ g : ℕ, 2 ≤ g → ∃ (Z : MarkedSurface) (f : Z.T₀ → X.T₀),
          IsUnbranchedCover Z X (g - 1) f ∧
          Dynamics.IsAdmissibleAbelianStratum g Z.κ ∧ Z.m = g - 1 ∧ (∀ i, Z.κ i = 2) ∧
          (∀ L, Z.N L < ⊤) ∧
          ∀ c M : ℝ, ∃ᶠ L in atTop, M < |((Z.N L).toNat : ℝ) / L ^ 2 - c| / ρ L := by
  have key : ∀ f : ℝ → ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop f → ∀ M, ∃ᶠ R in atTop, M < f R := by
    intro f hf M h
    refine hf ⟨M, ?_⟩
    rw [eventually_map]
    exact h.mono fun R hR => not_lt.1 hR
  obtain ⟨a, b, h1, h2, h3, h4, h0, h5, ⟨F, hF⟩, h6⟩ := Main.theorem_15_11 ρ hρ hρ0
  obtain ⟨-, -, h7, h8, -⟩ := surface_X h1 h2 h3 h4
  refine ⟨a, b, h1, h2, h3, h4, h0, fun c => key _ (h5 c), lX h1 h2 h3 h4, F, hF, h7, h8,
    fun g hg => ?_⟩
  obtain ⟨Z, f, e0, e1, e2, e3, e4, e5⟩ := h6 g hg
  exact ⟨Z, f, e0, e1, e2, e3, e4, fun c => key _ (e5 c)⟩

/-- **Lemma 15.12, a regular majorant** (tex 6073–6088): for `ρ : [1, ∞) → (0, 1]` with limit zero
let `r(R) = sup_{t ≥ 1} ρ(t) min(1, t/R)` (`majorant ρ`).  (i) `r` is nonincreasing
and `0 < r ≤ 1` on `(0, ∞)`, and `r ≥ ρ` on `[1, ∞)`; (ii) `r(R) → 0`;
(iii) `r(R/a) ≤ a r(R)` for `a ≥ 1`,
`R > 0`; (iv) `r(R) ≥ ρ(1)/R` for `R ≥ 1`; in particular `r(λR) ≍ r(R)` for each `λ > 0` and
`R⁻¹ = O(r(R))` -/
theorem lemma_15_12 {ρ : ℝ → ℝ} (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    (∀ R, 0 < R → majorant ρ R = ⨆ t : Ici (1 : ℝ), ρ t * min 1 (t / R)) ∧
    (AntitoneOn (majorant ρ) (Ioi 0) ∧ (∀ R, 0 < R → 0 < majorant ρ R ∧ majorant ρ R ≤ 1) ∧
      ∀ R, 1 ≤ R → ρ R ≤ majorant ρ R) ∧
    Tendsto (majorant ρ) atTop (𝓝 0) ∧
    (∀ a R, 1 ≤ a → 0 < R → majorant ρ (R / a) ≤ a * majorant ρ R) ∧
    (∀ R, 1 ≤ R → ρ 1 / R ≤ majorant ρ R) ∧
    (∀ l, 0 < l → (fun R => majorant ρ (l * R)) =Θ[atTop] majorant ρ) ∧
    (fun R : ℝ => R⁻¹) =O[atTop] majorant ρ := by
  have hanti : ∀ {R R'}, 0 < R → R ≤ R' → majorant ρ R' ≤ majorant ρ R := majorant_anti hρ
  have hdiv : ∀ l, 0 < l → (fun R => majorant ρ (R / l)) =O[atTop] majorant ρ :=
    fun l hl => isBigO_majorant_comp_div hρ hl
  refine ⟨fun _ _ => rfl, ⟨fun R hR R' _ h => hanti hR h, fun R hR => ⟨?_, majorant_le_one hρ R hR⟩,
    fun R => le_majorant_self hρ R⟩, majorant_tendsto_zero hρ hρ0,
    fun a R ha hR => majorant_div_le hρ R a hR ha, fun R => majorant_ge_inv hρ R,
    fun l hl => ⟨?_, ?_⟩, ?_⟩
  · rcases le_total 1 R with h | h
    · exact majorant_pos hρ R h
    · exact (majorant_pos hρ 1 le_rfl).trans_le (hanti hR h)
  · refine (hdiv l⁻¹ (inv_pos.2 hl)).congr_left fun R => ?_
    rw [div_inv_eq_mul, mul_comm]
  · have := (hdiv l hl).comp_tendsto (tendsto_id.const_mul_atTop hl)
    refine this.congr_left fun R => ?_
    simp only [Function.comp_apply, id_eq]
    rw [mul_div_cancel_left₀ _ hl.ne']
  · refine IsBigO.of_bound (ρ 1)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h1 := majorant_ge_inv hρ R hR
    have h2 := (hρ 1 le_rfl).1
    have hR0 : 0 < R := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0),
      abs_of_pos (majorant_pos hρ R hR)]
    calc R⁻¹ = (ρ 1)⁻¹ * (ρ 1 / R) := by field_simp
      _ ≤ (ρ 1)⁻¹ * majorant ρ R := by gcongr

section Scaling

open Dynamics Moduli Sec13 Sat13 Sat18Cnt

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold (modelWithCornersSelf ℝ ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S] {m : ℕ}
  {q : Fin m → S} {κ : Fin m → ℕ}

/-- (D) `Φ_Z(R) = N_Z(R)/R²` (tex 6069–6071) for a translation surface `Z` of any area; `N_Z` counts
the cylinders by their actual circumference -/
noncomputable def Phi (α : TranslationStructure S q κ) (R : ℝ) : ℝ :=
  ((cylCount α R).toNat : ℝ) / R ^ 2

/-- **Lemma 15.13, scaling** (tex 6103–6108): `λZ` is the surface with the form `λη`; it exists,
`Φ_{λZ}(R) = λ⁻² Φ_Z(R/λ)`, and, for `r` as in Lemma 15.12, "`Φ_{λZ}` converges at rate `r` if and
only if `Φ_Z` does" -/
theorem lemma_15_13 (α : TranslationStructure S q κ) {l : ℝ} (hl : 0 < l) :
    (∃ β : TranslationStructure S q κ, ∀ (x : S) (v : TangentSpace (modelWithCornersSelf ℝ ℂ) x),
      β.complexCovector x v = l * α.complexCovector x v) ∧
    ∀ β : TranslationStructure S q κ, (∀ (x : S) (v : TangentSpace (modelWithCornersSelf ℝ ℂ) x),
      β.complexCovector x v = l * α.complexCovector x v) →
      (∀ R, Phi β R = (l ^ 2)⁻¹ * Phi α (R / l)) ∧
      ∀ ρ : ℝ → ℝ, (∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1) → Tendsto ρ atTop (𝓝 0) →
        (ConvergesAtRate (Phi β) (majorant ρ) ↔ ConvergesAtRate (Phi α) (majorant ρ)) := by
  refine ⟨(exists_scaled α hl).imp fun β h => h.1, fun β hβ => ?_⟩
  have h1 : ∀ R, Phi β R = (l ^ 2)⁻¹ * Phi α (R / l) := fun R => by
    have h2 := Sat19.cylCount_scaled hl (geoEquiv_scaled hl hβ) (R / l)
    rw [mul_div_cancel₀ _ hl.ne'] at h2
    rw [Phi, Phi, h2]
    field_simp
  refine ⟨h1, fun ρ hρ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine convergesAtRate_scaling hρ (inv_pos.2 hl) (fun R => ?_) h
    rw [h1, div_inv_eq_mul, mul_div_cancel_right₀ _ hl.ne', inv_inv]
    field_simp
  · refine convergesAtRate_scaling hρ hl (fun R => ?_) h
    rw [h1, inv_pow]

end Scaling

/-- **Lemma 15.14, cyclic covers, and (15.10)** (tex 6116–6128), for a translation surface `Z = S`
of genus `h ≥ 2` glued from finitely many convex polygons along their sides, and a prime `p`.  `χ`
runs through the nonzero classes in `H¹(Z; 𝔽_p)`, `S.cyclicCover χ` is the connected cyclic cover
`Z_χ` of degree `p`, `S.rate` is `Φ_Z` and `β = (p^{2h-1}-1)/(p^{2h}-1)`:

`𝔼_χ Φ_{Z_χ}(R) = p β Φ_Z(R) + ((1-β)/p²) Φ_Z(R/p)` for `R > 0`, and for `r` as in Lemma 15.12, "if
`Φ_{Z_χ}` converges at rate `r` for every `χ`, then `Φ_Z` converges at rate `r`".  The first clause,
that the counts are finite, is added.

How it is read, and what differs from the paper:

* classes: `PolySystem.NonzeroClass` is the set of the closed cochains (functions on the sides) that
  are not coboundaries, not the set of their classes.  The class of a cochain has as many
  representatives as there are coboundaries, the same number for every class, and cochains of one
  class have isomorphic covers, so the average over the cochains is the average over the classes
  (this last step is an argument on paper);
* the surface: the paper has a translation surface marked at its zeros only.  Here it is a system of
  polygons, and every corner is an obstacle.  So this is the statement of the paper when all the
  corners are zeros, and more when some are regular points.  The statement for every translation
  surface, with the classes `π₁(Z) → 𝔽_p`, is `Paper.lemma_15_14`
  (`Statements/Sec15_Lemma1514.lean`); its proof does not use a triangulation of `Z` by saddle
  connections, which is not in Lean. -/
theorem lemma_15_14_polygons {ι : Type*} [Finite ι] [Nonempty ι] {S : PolySystem ι} {p : ℕ}
    [Fact p.Prime] (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked)
    (hC : ∀ i, Convex ℝ (S.piece i)) {h : ℕ} (hh : 2 ≤ h) (hg : S.HasGenus h)
    [Fintype (NonzeroClass p hS hP hL)] :
    ((∀ R, (S.familiesUpTo R).Finite) ∧ ∀ (χ : NonzeroClass p hS hP hL) (R : ℝ),
      ((S.cyclicCover (ofSide χ.1)).familiesUpTo R).Finite) ∧
    (∀ (β : ℝ), β = ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1) → ∀ R : ℝ, 0 < R →
      (∑ χ : NonzeroClass p hS hP hL, (S.cyclicCover (ofSide χ.1)).rate R) /
        Fintype.card (NonzeroClass p hS hP hL) =
      p * β * S.rate R + (1 - β) / p ^ 2 * S.rate (R / p)) ∧
    ∀ ρ : ℝ → ℝ, (∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1) → Tendsto ρ atTop (𝓝 0) →
      (∀ χ : NonzeroClass p hS hP hL,
        ConvergesAtRate (S.cyclicCover (ofSide χ.1)).rate (majorant ρ)) →
      ConvergesAtRate S.rate (majorant ρ) := by
  refine ⟨⟨finite_familiesUpTo' hS, fun χ => finite_familiesUpTo'
    (isTranslationSurface_cyclicCover S (ofSide χ.1) hS (isCochain_ofSide hS hP hL χ.2.1))⟩, ?_,
    fun ρ hρ _ H => PolySystem.lemma_15_14_rate hS hP hL hC hh hg hρ H⟩
  rintro β rfl R hR
  exact PolySystem.lemma_15_14 hS hP hL hC (by omega) hg hR

/-- **Lemma 15.14 for marked translation surfaces** (tex 6116–6128): the same statement for the
objects of the paper, `MarkedSurface` and unbranched covers.  `Z = ofPolygons H …` is the
translation surface of area one glued from the convex polygons `S`, marked at the corners;
`Z_χ → Z`, for a nonzero class `χ`, is an unbranched cover of degree `p`, marked at the points over
the marked points of `Z`; `Z_χ` is connected (part of `MarkedSurface`).

Lengths: a `MarkedSurface` has area one, so `Zχ χ` is `Z_χ` with lengths divided by `√p`, and
`N_{Z_χ}(R)`, for the pulled-back structure, is `(Zχ χ).N (R/√p)`.  `Φ_Z(R) = N_Z(R)/R²`.

Difference from the paper: `Z` is given by polygons.  When all the angles are more than `2π`
(`∀ i, 1 ≤ Z.κ i`) it is marked at its zeros only, as in the paper.  For every translation surface:
`Paper.lemma_15_14` (`Statements/Sec15_Lemma1514.lean`). -/
theorem lemma_15_14_surface {ι : Type} [Finite ι] [Nonempty ι] {S : PolySystem ι} {p : ℕ}
    [Fact p.Prime] (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked)
    (hU : S.SimpleCorners) (h0 : ∀ i, S.marked i = ∅) (hC : ∀ i, Convex ℝ (S.piece i))
    (hA : S.area = 1) {h : ℕ} (hh : 2 ≤ h) (hg : S.HasGenus h)
    [Fintype (NonzeroClass p hS hP hL)] :
    ∃ (H : Sat18.GeoSys S) (hA' : 0 < S.area) (hc : H.corners.Nonempty)
      (Zχ : NonzeroClass p hS hP hL → MarkedSurface)
      (f : ∀ χ, (Zχ χ).T₀ → (ofPolygons H hA' hc).T₀),
      let Z := ofPolygons H hA' hc
      let Φ : ℝ → ℝ := fun R => ((Z.N R).toNat : ℝ) / R ^ 2
      let Φχ : NonzeroClass p hS hP hL → ℝ → ℝ := fun χ R =>
        (((Zχ χ).N (R / √p)).toNat : ℝ) / R ^ 2
      (∀ χ, IsUnbranchedCover (Zχ χ) Z p (f χ)) ∧
      ((∀ L, Z.N L < ⊤) ∧ ∀ χ L, (Zχ χ).N L < ⊤) ∧
      (∀ (β : ℝ), β = ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1) → ∀ R : ℝ, 0 < R →
        (∑ χ, Φχ χ R) / Fintype.card (NonzeroClass p hS hP hL) =
          p * β * Φ R + (1 - β) / p ^ 2 * Φ (R / p)) ∧
      ∀ ρ : ℝ → ℝ, (∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1) → Tendsto ρ atTop (𝓝 0) →
        (∀ χ, ConvergesAtRate (Φχ χ) (majorant ρ)) → ConvergesAtRate Φ (majorant ρ) := by
  have H : Sat18.GeoSys S := ⟨inferInstance, inferInstance, hS, hU,
    fun i => ⟨hP.piece_nonempty hS i, (hC i).isPreconnected⟩, hL⟩
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hA' : 0 < S.area := by rw [hA]; exact one_pos
  have hc : H.corners.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨e, he⟩ := (hP i).1
    exact ⟨_, ⟨⟨(i, e.1), H.side_mem_closure he (left_mem_segment ℝ _ _)⟩, ⟨e, he, rfl⟩, rfl⟩⟩
  have hK := fun χ : NonzeroClass p hS hP hL => geoSys_cyclicCover hS hP hL H χ
  have hcov := fun χ : NonzeroClass p hS hP hL => polyCover_covF hS hP hL χ.2.1 H (hK χ)
  have hAχ : ∀ χ : NonzeroClass p hS hP hL, (S.cyclicCover (ofSide χ.1)).area = p * S.area :=
    fun χ => area_cover _
  have hAχ' : ∀ χ : NonzeroClass p hS hP hL, 0 < (S.cyclicCover (ofSide χ.1)).area := fun χ => by
    rw [hAχ, hA, mul_one]; exact_mod_cast Nat.pos_of_ne_zero hp
  let Zχ : NonzeroClass p hS hP hL → MarkedSurface := fun χ =>
    ofPolygons (hK χ) (hAχ' χ) (corners_nonempty_of_cover hp (hcov χ) hc)
  have n1 : ∀ L, (ofPolygons H hA' hc).N L = S.count L := fun L => by
    have := ofPolygons_N (H := H) (hA := hA') (hc := hc) h0 L
    rwa [hA, Real.sqrt_one, inv_one, one_mul] at this
  have n2 : ∀ χ L, (Zχ χ).N (L / √p) = (S.cyclicCover (ofSide χ.1)).count L := fun χ L => by
    have := ofPolygons_N (H := hK χ) (hA := hAχ' χ)
      (hc := corners_nonempty_of_cover hp (hcov χ) hc) (fun i => h0 i.1) L
    rwa [hAχ, hA, mul_one, inv_mul_eq_div] at this
  have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hp)).ne'
  obtain ⟨-, m1, m2⟩ := lemma_15_14_polygons hS hP hL hC hh hg (p := p)
  have e1 : (fun R : ℝ => (((ofPolygons H hA' hc).N R).toNat : ℝ) / R ^ 2) = S.rate := by
    funext R; rw [n1]; rfl
  have e2 : ∀ χ, (fun R : ℝ => (((Zχ χ).N (R / √p)).toNat : ℝ) / R ^ 2) =
      (S.cyclicCover (ofSide χ.1)).rate := fun χ => by
    funext R; rw [n2]; rfl
  refine ⟨H, hA', hc, Zχ, fun χ => covF S (ofSide χ.1), fun χ => ofPolygons_cover hp (hcov χ)
    (hAχ χ), ⟨fun L => by rw [n1]; exact ENat.natCast_lt_top _, fun χ L => ?_⟩, ?_, ?_⟩
  · have := n2 χ (L * √p)
    rw [mul_div_cancel_right₀ _ hsp] at this
    rw [this]; exact ENat.natCast_lt_top _
  · simp only [congrFun e1, fun χ => congrFun (e2 χ)]
    exact m1
  · simp only [e1, e2]
    exact m2

end Paper
end RationalBilliards
