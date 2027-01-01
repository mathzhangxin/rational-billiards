/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.EnlargedCoordinates
import RationalBilliards.Sec07_Leaves.GeometricData

/-!
# The boxes of Lemma 7.16

On compact sets the flat and the Hodge norms are comparable (`Cover.harmQ_comparable_on_compact`,
tex 812), and the Hodge norm along a backward orbit is at least `e^{-2j}` times a constant
(`Cover.exists_floor`, [Fo02]); the margins of a box at time `-j` (tex 2645–2647) and the length of
a direction on a component (`devLen`) in the marked boxes.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli

namespace Cover

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

private lemma dot_self_nonneg' {n : ℕ} (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

private lemma dot_self_pos' {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a :=
  lt_of_le_of_ne (dot_self_nonneg' a) fun h => ha (dotProduct_self_eq_zero.1 h.symm)

/-- the Hodge quadratic form is positive definite on the absolute part -/
lemma quad_hodgeG_pos (p : G.Mt) {v : Fin G.V.dV → ℝ} (hv : G.V.absP v ≠ 0) :
    0 < G.V.quad (G.hodgeG p) v := by
  set F := G.hframe p
  set a := G.V.absP v
  have hu : IsUnit F.det := G.isUnit_det_hframe p
  set c := F⁻¹ *ᵥ a with hc
  have hFc : F *ᵥ c = a := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hc0 : c ≠ 0 := by
    intro h
    apply hv
    rw [← hFc, h, Matrix.mulVec_zero]
  have hq : G.V.quad (G.hodgeG p) v = c ⬝ᵥ c := by
    have h1 : ∀ x, (F *ᵥ c) ⬝ᵥ x = c ⬝ᵥ (F.transpose *ᵥ x) := by
      intro x
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    show a ⬝ᵥ (G.hodgeG p *ᵥ a) = c ⬝ᵥ c
    rw [← hFc, h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      G.hframe_orth p, Matrix.one_mulVec]
  rw [hq]
  exact dot_self_pos' hc0

lemma quad_hodgeG_nonneg (p : G.Mt) (v : Fin G.V.dV → ℝ) : 0 ≤ G.V.quad (G.hodgeG p) v := by
  by_cases hv : G.V.absP v = 0
  · simp [VModel.quad, hv]
  · exact (G.quad_hodgeG_pos p hv).le

lemma quad_le_harmQ (p : G.Mt) (v : Fin G.V.dV → ℝ) :
    G.V.quad (G.hodgeG p) v ≤ G.harmQ p v := by
  unfold harmQ
  have := dot_self_nonneg' ((G.V.adapt v).2 - G.hs p *ᵥ G.V.absP v)
  linarith

lemma adapt_fst (v : Fin G.V.dV → ℝ) : (G.V.adapt v).1 = G.V.absP v := rfl

/-- `harmQ` is positive definite -/
lemma harmQ_pos (p : G.Mt) {v : Fin G.V.dV → ℝ} (hv : v ≠ 0) : 0 < G.harmQ p v := by
  by_cases ha : G.V.absP v = 0
  · have h2 : (G.V.adapt v).2 ≠ 0 := by
      intro h2
      apply hv
      apply G.V.adapt.injective
      rw [map_zero]
      exact Prod.ext (by rw [adapt_fst]; exact ha) h2
    have hq : G.V.quad (G.hodgeG p) v = 0 := by simp [VModel.quad, ha]
    unfold harmQ
    rw [hq, ha, Matrix.mulVec_zero, sub_zero, zero_add]
    exact dot_self_pos' h2
  · exact (G.quad_hodgeG_pos p ha).trans_le (G.quad_le_harmQ p v)

/-- when the absolute part vanishes, `harmQ` does not depend on the point -/
lemma harmQ_of_absP_eq_zero (p q : G.Mt) {v : Fin G.V.dV → ℝ} (ha : G.V.absP v = 0) :
    G.harmQ p v = G.harmQ q v := by
  simp [harmQ, VModel.quad, ha]

/-- `harmQ` is jointly continuous -/
lemma continuous_harmQ : Continuous fun q : G.Mt × (Fin G.V.dV → ℝ) => G.harmQ q.1 q.2 := by
  have hA : Continuous fun v : Fin G.V.dV → ℝ => G.V.absP v :=
    LinearMap.continuous_of_finiteDimensional _
  have hK : Continuous fun v : Fin G.V.dV → ℝ => (G.V.adapt v).2 :=
    continuous_snd.comp (LinearMap.continuous_of_finiteDimensional G.V.adapt.toLinearMap)
  have hA' : Continuous fun q : G.Mt × (Fin G.V.dV → ℝ) => G.V.absP q.2 := hA.comp continuous_snd
  have hres : Continuous fun q : G.Mt × (Fin G.V.dV → ℝ) =>
      (G.V.adapt q.2).2 - G.hs q.1 *ᵥ G.V.absP q.2 :=
    (hK.comp continuous_snd).sub ((G.hs_cont.comp continuous_fst).matrix_mulVec hA')
  have hq : Continuous fun q : G.Mt × (Fin G.V.dV → ℝ) =>
      G.V.absP q.2 ⬝ᵥ (G.hodgeG q.1 *ᵥ G.V.absP q.2) :=
    hA'.dotProduct ((G.hodgeG_cont.comp continuous_fst).matrix_mulVec hA')
  have he : (fun q : G.Mt × (Fin G.V.dV → ℝ) => G.harmQ q.1 q.2) = fun q =>
      G.V.absP q.2 ⬝ᵥ (G.hodgeG q.1 *ᵥ G.V.absP q.2) +
        ((G.V.adapt q.2).2 - G.hs q.1 *ᵥ G.V.absP q.2) ⬝ᵥ
          ((G.V.adapt q.2).2 - G.hs q.1 *ᵥ G.V.absP q.2) := rfl
  rw [he]
  exact hq.add (hres.dotProduct hres)

/-- **Flat/Hodge comparison on compact sets** ("On compact sets all comparisons between flat and
Hodge norms are uniform", tex 812): derived from the continuity of the Hodge norm and of the
harmonic splitting and the positive definiteness of the Hodge form (`hodgeG_cont`, `hs_cont`,
`hframe_orth`); no input. -/
theorem harmQ_comparable_on_compact (L : Set G.Mt) (hL : IsCompact L) :
    ∃ C > 0, ∀ q ∈ L, ∀ v : Fin G.V.dV → ℝ,
      ‖v‖ ^ 2 ≤ C * G.harmQ q v ∧ G.harmQ q v ≤ C * ‖v‖ ^ 2 := by
  set S : Set (Fin G.V.dV → ℝ) := Metric.sphere 0 1
  have hLS : IsCompact (L ×ˢ S) := hL.prod (isCompact_sphere 0 1)
  have hf := G.continuous_harmQ
  by_cases hne : (L ×ˢ S).Nonempty
  · obtain ⟨z0, hz0, hmin⟩ := hLS.exists_isMinOn hne hf.continuousOn
    obtain ⟨z1, hz1, hmax⟩ := hLS.exists_isMaxOn hne hf.continuousOn
    set mn := G.harmQ z0.1 z0.2
    set mx := G.harmQ z1.1 z1.2
    have hv0 : z0.2 ≠ 0 := by
      intro h
      have h1 := mem_sphere_zero_iff_norm.1 hz0.2
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have hmn : 0 < mn := G.harmQ_pos _ hv0
    have hmx0 : 0 ≤ mx := G.harmQ_nonneg _ _
    refine ⟨mn⁻¹ + mx + 1, by positivity, fun q hq v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      have h0 : G.harmQ q 0 = 0 := by
        have := G.harmQ_smul q 0 0
        simpa using this
      simp [h0]
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    set u := ‖v‖⁻¹ • v
    have hu : (q, u) ∈ L ×ˢ S := ⟨hq, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)⟩
    have hvu : v = ‖v‖ • u := by rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have hH : G.harmQ q v = ‖v‖ ^ 2 * G.harmQ q u := by
      conv_lhs => rw [hvu]
      exact G.harmQ_smul q _ u
    have h1 : mn ≤ G.harmQ q u := isMinOn_iff.1 hmin (q, u) hu
    have h2 : G.harmQ q u ≤ mx := isMaxOn_iff.1 hmax (q, u) hu
    have hn2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    constructor
    · rw [hH]
      have : 1 ≤ (mn⁻¹ + mx + 1) * G.harmQ q u := by
        have h3 : 1 ≤ mn⁻¹ * G.harmQ q u := by
          rw [← div_eq_inv_mul, le_div_iff₀ hmn, one_mul]; exact h1
        nlinarith [G.harmQ_nonneg q u]
      nlinarith
    · rw [hH]
      have h4 : G.harmQ q u ≤ mn⁻¹ + mx + 1 := by have := inv_nonneg.2 hmn.le; linarith
      rw [mul_comm (mn⁻¹ + mx + 1)]
      exact mul_le_mul_of_nonneg_left h4 hn2
  · refine ⟨1, one_pos, fun q hq v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      have h0 : G.harmQ q 0 = 0 := by
        have := G.harmQ_smul q 0 0
        simpa using this
      simp [h0]
    · exfalso
      apply hne
      have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      exact ⟨(q, ‖v‖⁻¹ • v), hq, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv)⟩

/-- `absP y ≠ 0` for the second row (area one) -/
lemma absP_dev_snd_ne_zero (p : G.Mt) : G.V.absP (G.dev p).2 ≠ 0 := by
  intro h
  have := G.dev_area p
  rw [VModel.Ωf_apply, h, Matrix.mulVec_zero, dotProduct_zero] at this
  exact zero_ne_one this

/-- **A uniform exponential floor for `harmQ` along the backward orbit** (Forni's bound, `forni`):
for a nonzero vector `w`, `e^{-2j} m ≤ harmQ(a_{-j} p) w` for all `j`, with `m > 0`. -/
theorem exists_floor (p : G.Mt) {w : Fin G.V.dV → ℝ} (hw : w ≠ 0) :
    ∃ m > 0, ∀ j : ℕ, Real.exp (-(2 * (j : ℝ))) * m ≤ G.harmQ (SL2.aSL (-(j : ℝ)) • p) w := by
  by_cases ha : G.V.absP w = 0
  · refine ⟨G.harmQ p w, G.harmQ_pos p hw, fun j => ?_⟩
    rw [G.harmQ_of_absP_eq_zero (SL2.aSL (-(j : ℝ)) • p) p ha]
    have : Real.exp (-(2 * (j : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := Nat.cast_nonneg (α := ℝ) j; linarith)
    nlinarith [G.harmQ_nonneg p w]
  · refine ⟨G.V.quad (G.hodgeG p) w, G.quad_hodgeG_pos p ha, fun j => ?_⟩
    have hf := G.forni (j : ℝ) (SL2.aSL (-(j : ℝ)) • p) w
    rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul,
      abs_of_nonneg (Nat.cast_nonneg j)] at hf
    have he : Real.exp (-(2 * (j : ℝ))) * Real.exp (2 * (j : ℝ)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-(2 * (j : ℝ))) * G.V.quad (G.hodgeG p) w
        ≤ Real.exp (-(2 * (j : ℝ))) * (Real.exp (2 * (j : ℝ)) *
            G.V.quad (G.hodgeG (SL2.aSL (-(j : ℝ)) • p)) w) :=
          mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
      _ = G.V.quad (G.hodgeG (SL2.aSL (-(j : ℝ)) • p)) w := by rw [← mul_assoc, he, one_mul]
      _ ≤ _ := G.quad_le_harmQ _ w

end Cover

/-! ### Flat facts on complete components -/

namespace Cover

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- on a complete component the chosen second row is the second row of every point -/
lemma secY_comp {p : G.Mt} (hp : G.comp p ∈ G.completeC) : G.secY (G.comp p) = (G.dev p).2 := by
  obtain ⟨w, hw⟩ := G.surj_Φ _ hp p rfl
  have h := congrArg Prod.snd ((G.sec_spec hp).2.2.2 w)
  rw [hw] at h
  exact h.symm

/-- the developed section vectors of a complete component are orthogonal to the second row -/
lemma Ωf_secι_dev {p : G.Mt} (hp : G.comp p ∈ G.completeC) (v : Fin (G.V.dV - 1) → ℝ) :
    G.V.Ωf (G.secι (G.comp p) v) (G.dev p).2 = 0 := by
  rw [← G.secY_comp hp]
  exact (G.sec_spec hp).2.2.1 v

/-- developed first-row displacement along a complete component -/
lemma dev_fst_Φ_sub {b : G.Cmp} (hb : b ∈ G.completeC) (w v : Fin (G.V.dV - 1) → ℝ) :
    (G.dev (G.Φ b (w + v))).1 - (G.dev (G.Φ b w)).1 = G.secι b v := by
  rw [(G.sec_spec hb).2.2.2, (G.sec_spec hb).2.2.2, map_add, ← add_assoc, add_sub_cancel_left]

end Cover

/-! ### The boxes of `GeomData` at time `-j` -/

section GeomBoxes

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}

private lemma aSL_cancel (j : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL j • SL2.aSL (-j) • q = q := by
  rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

private lemma aSL_cancel' (j : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL (-j) • SL2.aSL j • q = q := by
  rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

/-- **The developed length of a direction field on components** (D): `‖ι_b v(b)‖` on complete
components, read through the developed rows (`dev (Φ_b v) - dev (Φ_b 0)`, so that it is
measurable by `GeomData.jointΦ`), and `0` off the complete components.  For a direction depending
on the larger coset, `c = (b, a)` and the direction is `v c`. -/
noncomputable def devLen (v : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : ℝ :=
  (I.G.completeC ×ˢ (univ : Set (Fin I.G.V.dV → ℝ))).indicator
    (fun c => ‖(I.G.dev (I.G.Φ c.1 (v c))).1 - (I.G.dev (I.G.Φ c.1 0)).1‖) c

lemma devLen_nonneg (v : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) (c) :
    0 ≤ devLen v c :=
  indicator_nonneg (fun _ _ => norm_nonneg _) c

lemma devLen_eq (v : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    {c : I.G.Cmp × (Fin I.G.V.dV → ℝ)} (hc : c.1 ∈ I.G.completeC) :
    devLen v c = ‖I.G.secι c.1 (v c)‖ := by
  have h := I.G.dev_fst_Φ_sub hc 0 (v c)
  rw [zero_add] at h
  rw [devLen, indicator_of_mem (show c ∈ I.G.completeC ×ˢ univ from ⟨hc, trivial⟩), h]

lemma measurable_devLen (GD : GeomData I)
    {v : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ} (hv : Measurable v) :
    Measurable (devLen v) := by
  have hd : Measurable fun q : I.G.Mt => (I.G.dev q).1 :=
    (continuous_fst.comp I.G.dev_cont).measurable
  have h1 : Measurable fun c : I.G.Cmp × (Fin I.G.V.dV → ℝ) => I.G.Φ c.1 (v c) :=
    GD.jointΦ.comp (measurable_fst.prodMk hv)
  have h2 : Measurable fun c : I.G.Cmp × (Fin I.G.V.dV → ℝ) => I.G.Φ c.1 0 :=
    GD.jointΦ.comp (measurable_fst.prodMk measurable_const)
  exact (((hd.comp h1).sub (hd.comp h2)).norm).indicator
    (I.G.measurableSet_completeC.prod MeasurableSet.univ)

/-- **The first-row margin at time `-j`** (from `GeomData.hmargin` by flat transport,
`Cover.dev_aSL`): at a point `Φ_b w = a_j s_i x` of the marked lift of an inner box pulled back
to time `0`, a translation `v` inside the component whose developed size at time `-j`,
`e^{-j} ‖ι_b v‖`, is at most `δ_i` stays, pushed to time `-j`, in the marked lift of the outer
box ("This stays in the outer chart", tex 2645–2647; "The first row receives the common factor
`e^{j}`"). -/
theorem GeomData.margin_time (GD : GeomData I) (j : ℕ) (i : ℕ) {x : unitAreaLocus A}
    (hx : x ∈ GD.inner i) {b : I.G.Cmp} (hb : b ∈ I.G.completeC) {w : Fin (I.G.V.dV - 1) → ℝ}
    (hw : I.G.Φ b w = SL2.aSL (j : ℝ) • GD.s i x) {v : Fin (I.G.V.dV - 1) → ℝ}
    (hv : Real.exp (-(j : ℝ)) * ‖I.G.secι b v‖ ≤ GD.δ i) :
    SL2.aSL (-(j : ℝ)) • I.G.Φ b (w + v) ∈ GD.s i '' GD.outer i := by
  set b' := I.G.τa (-(j : ℝ)) b
  have hb' : b' ∈ I.G.completeC := I.G.complete_τa _ b hb
  have hsx : GD.s i x = SL2.aSL (-(j : ℝ)) • I.G.Φ b w := by rw [hw, aSL_cancel']
  have hcs : I.G.comp (GD.s i x) = b' := by rw [hsx, I.G.comp_a, I.G.comp_Φ b hb]
  have hct : I.G.comp (SL2.aSL (-(j : ℝ)) • I.G.Φ b (w + v)) = b' := by
    rw [I.G.comp_a, I.G.comp_Φ b hb]
  obtain ⟨w', hw'⟩ := I.G.surj_Φ b' hb' (GD.s i x) hcs
  obtain ⟨u, hu⟩ := I.G.surj_Φ b' hb' _ hct
  have h := GD.hmargin i x hx b' hb' w' hw' (u - w')
  rw [add_sub_cancel, hu] at h
  refine h ?_
  rw [hsx, I.G.dev_aSL, I.G.dev_aSL, ← smul_sub, I.G.dev_fst_Φ_sub hb, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hv

/-- the time-`j` chart length used for the boxes: `e^{-j} (|ι v| + e^{-j})` (positive; the
floor `e^{-2j}` only matters where the direction vanishes or the component is not complete) -/
noncomputable def lenJ (j : ℕ) (N : ℝ) : ℝ := Real.exp (-(j : ℝ)) * (N + Real.exp (-(j : ℝ)))

lemma lenJ_pos (j : ℕ) {N : ℝ} (hN : 0 ≤ N) : 0 < lenJ j N :=
  mul_pos (Real.exp_pos _) (by have := Real.exp_pos (-(j : ℝ)); linarith)

/-- **The comparison `hcmp` at good centres, from deck compatibility of the box lengths**
(tex 2649–2652, 812).  Let `Lp q ≥ 0` be the developed length, read at a point `q`, of the
direction translated in the box.  If at the centre `p` (over the good locus, so that the lifts of
`pr p` form one deck orbit, `Cover.fiber`) the lengths at all deck translates are bounded by the
length of the deck transport of one fixed class `w ⊥ y` ("pull back a shortest unit
representative `v ∈ Y_2^⊥`.  The earlier class of `dT^{-1}v` …", tex 2650–2651), then the
chart length `e^{-j} (Lp + e^{-j})` at the marked lift of box `i` at time `-j` is bounded by the
harmonic norm of a class `w' ⊥ y` at time `-j`, with the first-row factor `e^{-j}` and a constant
depending only on `(i, K)`.  Uses: `hsbd` (marked lifts bounded over compacts),
`harmQ_comparable_on_compact`, `harmQ_deck`, `exists_floor` (Forni). -/
theorem GeomData.hcmp_core (GD : GeomData I) (Lp : I.G.Mt → ℝ) (hLp : ∀ q, 0 ≤ Lp q) (i : ℕ)
    (K : Set (unitAreaLocus A)) (hK : IsCompact K) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ p : I.G.Mt, I.G.pr p ∈ I.G.good →
      (∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧
        ∃ C : ℝ, ∀ γ : I.G.Γ, Lp (γ • p) ≤ C * ‖I.G.ρ γ w‖) →
      ∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧ ∀ j : ℕ,
        SL2.aSL (-(j : ℝ)) • I.G.pr p ∈ K → SL2.aSL (-(j : ℝ)) • I.G.pr p ∈ GD.outer i →
          lenJ j (Lp (SL2.aSL (j : ℝ) • GD.s i (SL2.aSL (-(j : ℝ)) • I.G.pr p))) ^ 2 ≤
            Kc * (Real.exp (-(2 * (j : ℝ))) * I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) w) := by
  obtain ⟨L, hLc, hL⟩ := GD.hsbd i K hK
  obtain ⟨CL, hCL, hcmpL⟩ := I.G.harmQ_comparable_on_compact L hLc
  refine ⟨2 * CL + 2, by positivity, fun p hp ⟨w, hw, C, hC⟩ => ?_⟩
  set C' := max C 0
  set ws := if w = 0 then (I.G.dev p).2 else w with hws
  have hws0 : ws ≠ 0 := by
    by_cases h : w = 0
    · simp only [hws, h, ↓reduceIte]
      intro h'
      exact I.G.absP_dev_snd_ne_zero p (by rw [h', map_zero])
    · simp only [hws, h, ↓reduceIte]; exact h
  have hwsy : I.G.V.Ωf ws (I.G.dev p).2 = 0 := by
    by_cases h : w = 0
    · simp only [hws, h, ↓reduceIte]; exact I.G.V.Ωf_self _
    · simp only [hws, h, ↓reduceIte]; exact hw
  have hC' : ∀ γ : I.G.Γ, Lp (γ • p) ≤ C' * ‖I.G.ρ γ ws‖ := by
    intro γ
    by_cases h : w = 0
    · have := hC γ
      rw [h, map_zero, norm_zero, mul_zero] at this
      exact this.trans (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    · simp only [hws, h, ↓reduceIte]
      exact (hC γ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨mf, hmf, hfl⟩ := I.G.exists_floor p hws0
  set lam : ℝ := 1 + C' ^ 2 + 1 / mf with hlam
  have hlam1 : 1 ≤ lam := by have := sq_nonneg C'; have := one_div_pos.2 hmf; linarith
  have hlamC : C' ^ 2 ≤ lam ^ 2 := by
    have : C' ^ 2 ≤ lam := by have := one_div_pos.2 hmf; linarith
    nlinarith
  have hlamm : 1 ≤ lam ^ 2 * mf := by
    have h1 : 1 ≤ lam * mf := by
      have : 1 / mf ≤ lam := by have := sq_nonneg C'; linarith
      rw [div_le_iff₀ hmf] at this; linarith
    nlinarith
  refine ⟨lam • ws, by rw [map_smul, LinearMap.smul_apply, hwsy, smul_zero], fun j hjK hjO => ?_⟩
  set y := SL2.aSL (-(j : ℝ)) • I.G.pr p
  set q := SL2.aSL (j : ℝ) • GD.s i y
  have hpq : I.G.pr p = I.G.pr q := by
    rw [I.G.pr_smul, GD.hspr i y hjO, aSL_cancel]
  obtain ⟨γ, hγ⟩ := I.G.fiber p q hpq hp.1
  have hγa : γ • (SL2.aSL (-(j : ℝ)) • p) = GD.s i y := by
    rw [I.G.deck_comm, hγ, aSL_cancel']
  have hsL : GD.s i y ∈ L := hL y ⟨hjK, hjO⟩
  set H := I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) ws
  have hH : ‖I.G.ρ γ ws‖ ^ 2 ≤ CL * H := by
    have h := (hcmpL _ hsL (I.G.ρ γ ws)).1
    rwa [← hγa, I.G.harmQ_deck] at h
  have hLq : Lp q ^ 2 ≤ C' ^ 2 * (CL * H) := by
    have h1 := hC' γ
    rw [hγ] at h1
    have h2 : Lp q ^ 2 ≤ (C' * ‖I.G.ρ γ ws‖) ^ 2 := pow_le_pow_left₀ (hLp q) h1 2
    rw [mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hH (sq_nonneg _))
  have hH0 : 0 ≤ H := I.G.harmQ_nonneg _ _
  have hfj : Real.exp (-(2 * (j : ℝ))) * mf ≤ H := hfl j
  have hE2 : Real.exp (-(j : ℝ)) ^ 2 = Real.exp (-(2 * (j : ℝ))) := by
    rw [sq, ← Real.exp_add]; ring_nf
  set E := Real.exp (-(2 * (j : ℝ)))
  have hE0 : 0 < E := Real.exp_pos _
  have hsc : I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) (lam • ws) = lam ^ 2 * H :=
    I.G.harmQ_smul _ _ _
  rw [hsc, lenJ, mul_pow, hE2]
  have hLq0 := hLp q
  -- `(Lp + e^{-j})^2 ≤ 2 Lp^2 + 2 e^{-2j}`
  have hsq : (Lp q + Real.exp (-(j : ℝ))) ^ 2 ≤ 2 * Lp q ^ 2 + 2 * E := by
    rw [← hE2]; nlinarith [sq_nonneg (Lp q - Real.exp (-(j : ℝ)))]
  have hA : Lp q ^ 2 ≤ CL * (lam ^ 2 * H) := by
    calc Lp q ^ 2 ≤ C' ^ 2 * (CL * H) := hLq
      _ ≤ lam ^ 2 * (CL * H) := mul_le_mul_of_nonneg_right hlamC (by positivity)
      _ = CL * (lam ^ 2 * H) := by ring
  have hB : E ≤ lam ^ 2 * H := by
    calc E = E * 1 := (mul_one E).symm
      _ ≤ E * (lam ^ 2 * mf) := mul_le_mul_of_nonneg_left hlamm hE0.le
      _ = lam ^ 2 * (E * mf) := by ring
      _ ≤ lam ^ 2 * H := mul_le_mul_of_nonneg_left hfj (by positivity)
  calc E * (Lp q + Real.exp (-(j : ℝ))) ^ 2 ≤ E * (2 * Lp q ^ 2 + 2 * E) :=
        mul_le_mul_of_nonneg_left hsq hE0.le
    _ ≤ E * (2 * (CL * (lam ^ 2 * H)) + 2 * (lam ^ 2 * H)) := by
        refine mul_le_mul_of_nonneg_left ?_ hE0.le
        linarith
    _ = (2 * CL + 2) * (E * (lam ^ 2 * H)) := by ring

end GeomBoxes

/-! ### The comparison at good complete centres -/

section Construct

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}

/-- the developed length `‖ι_b e(b)‖` of a direction field on components (`devLen`) -/
noncomputable def devLenD (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (b : I.G.Cmp) : ℝ :=
  devLen (fun c => e c.1) (b, 0)

lemma devLenD_nonneg (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (b : I.G.Cmp) : 0 ≤ devLenD e b :=
  devLen_nonneg _ _

/-- **The comparison away from good complete centres can always be met with the floor length**:
for every point `p` there is a class `w ⊥ y` with `e^{-4j} ≤ e^{-2j} harmQ(a_{-j} p) w` for all
`j` (Forni's bound applied to a multiple of the second row; `exists_floor`). -/
theorem floor_cmp (p : I.G.Mt) : ∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧
    ∀ j : ℕ, Real.exp (-(2 * (j : ℝ))) ^ 2 ≤
      Real.exp (-(2 * (j : ℝ))) * I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) w := by
  have hy0 : (I.G.dev p).2 ≠ 0 := fun h => I.G.absP_dev_snd_ne_zero p (by rw [h, map_zero])
  obtain ⟨mf, hmf, hfl⟩ := I.G.exists_floor p hy0
  set lam : ℝ := 1 + 1 / mf
  have hlam1 : 1 ≤ lam := by have := one_div_pos.2 hmf; linarith
  have hlamm : 1 ≤ lam ^ 2 * mf := by
    have h1 : 1 ≤ lam * mf := by
      have : 1 / mf ≤ lam := by linarith
      rw [div_le_iff₀ hmf] at this; linarith
    nlinarith
  refine ⟨lam • (I.G.dev p).2, by rw [map_smul, LinearMap.smul_apply, I.G.V.Ωf_self,
    smul_zero], fun j => ?_⟩
  rw [I.G.harmQ_smul, sq]
  have hE := Real.exp_pos (-(2 * (j : ℝ)))
  refine mul_le_mul_of_nonneg_left ?_ hE.le
  calc Real.exp (-(2 * (j : ℝ))) ≤ Real.exp (-(2 * (j : ℝ))) * (lam ^ 2 * mf) :=
        le_mul_of_one_le_right hE.le hlamm
    _ = lam ^ 2 * (Real.exp (-(2 * (j : ℝ))) * mf) := by ring
    _ ≤ lam ^ 2 * I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) (I.G.dev p).2 :=
        mul_le_mul_of_nonneg_left (hfl j) (by positivity)

namespace StratumInputs

variable {dw dq : ℕ} {D : I.CoordData dw dq} {η : Measure (unitAreaLocus A)}
  {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}

/-- the good complete centres -/
def goodC (I : StratumInputs 𝔐 μ) : Set I.G.Mt :=
  {p | I.G.pr p ∈ I.G.good ∧ I.G.comp p ∈ I.G.completeC}

lemma measurableSet_goodC : MeasurableSet I.goodC :=
  (I.G.pr_cont.measurable (I.G.measurableSet_Ωs.inter
    (Measure.isClosed_support (μ := μ)).measurableSet)).inter
    (I.G.measurable_comp I.G.measurableSet_completeC)

end StratumInputs

end Construct

end Thm18
end RationalBilliards
