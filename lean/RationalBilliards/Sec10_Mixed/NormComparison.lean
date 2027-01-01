/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.BackwardEstimate
import RationalBilliards.Sec08_Matching.LT07_BothCases

/-!
# The `J` norms and the Euclidean norms on a compact set of lifts

"The same estimate holds, with changed constants …, on compact endpoint restrictions in the original
norms" (tex 1810–1812).  `CmpOn G hd L C`: for the lifts `q` in `L` the coordinates `Ψ(q)` of
the relative cocycle and the developed rows are bounded by `C`, also on volumes of frames.
`exists_cmpOn`: such a constant exists for every compact set.  With it, `WedgeGood` and `BackGood`
follow from the events of Lemma 5.5 and from the two end lifts being in `L` (`wedgeGood_of_lifts`,
`backGood_of_lifts`).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover RelFlat MixedCase
  StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly StageMixRelV9

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- a continuous family of positive quadratic forms is comparable to the Euclidean one on a compact
set -/
theorem exists_quad_bounds_of {Y : Type*} [TopologicalSpace Y] {n : ℕ} {L : Set Y}
    (hL : IsCompact L) (H : Y → Matrix (Fin n) (Fin n) ℝ) (hH : Continuous H)
    (hHp : ∀ q v, v ≠ 0 → 0 < v ⬝ᵥ (H q *ᵥ v)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ L, ∀ v : Fin n → ℝ,
      v ⬝ᵥ (H q *ᵥ v) ≤ C * (v ⬝ᵥ v) ∧ v ⬝ᵥ v ≤ C * (v ⬝ᵥ (H q *ᵥ v)) := by
  set S : Set (Fin n → ℝ) := {v | v ⬝ᵥ v = 1} with hSdef
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    refine (Thm18.Sat9Len.norm_le_eucl v).trans ?_
    have hv' : v ⬝ᵥ v = 1 := hv
    rw [eucl, hv', Real.sqrt_one]
  set f : Y × (Fin n → ℝ) → ℝ := fun z => z.2 ⬝ᵥ (H z.1 *ᵥ z.2) with hf
  have hfc : Continuous f := continuous_snd.dotProduct
    ((hH.comp continuous_fst).matrix_mulVec continuous_snd)
  have hpos : ∀ z ∈ L ×ˢ S, 0 < f z := fun z hz => hHp z.1 _ fun h0 => by
    have h1 : z.2 ⬝ᵥ z.2 = 1 := hz.2
    rw [h0, dotProduct_zero] at h1
    exact zero_ne_one h1
  obtain ⟨C₁, h1⟩ := (hL.prod hSc).exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨C₂, h2⟩ := (hL.prod hSc).exists_bound_of_continuousOn
    (hfc.continuousOn.inv₀ fun z hz => (hpos z hz).ne')
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun q hq v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hvp : 0 < v ⬝ᵥ v := dot_self_pos hv
  set s := Real.sqrt (v ⬝ᵥ v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hvp
  have hss : s ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvp.le
  have hu : s⁻¹ • v ∈ S := by
    change (s⁻¹ • v) ⬝ᵥ (s⁻¹ • v) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hss]
    field_simp
  have hz : (q, s⁻¹ • v) ∈ L ×ˢ S := ⟨hq, hu⟩
  have e : f (q, s⁻¹ • v) = (s ^ 2)⁻¹ * (v ⬝ᵥ (H q *ᵥ v)) := by
    change (s⁻¹ • v) ⬝ᵥ (H q *ᵥ (s⁻¹ • v)) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  have hp := hpos _ hz
  have h3 := h1 _ hz
  have h4 := h2 _ hz
  rw [Real.norm_eq_abs, abs_of_pos hp, e] at h3
  rw [Real.norm_eq_abs, Pi.inv_apply, abs_of_pos (inv_pos.2 hp), e] at h4
  have hq0 : 0 < v ⬝ᵥ (H q *ᵥ v) := hHp q _ hv
  have hs2 : 0 < s ^ 2 := by positivity
  constructor
  · rw [← hss]
    rw [inv_mul_le_iff₀ hs2] at h3
    calc _ ≤ s ^ 2 * C₁ := h3
      _ ≤ s ^ 2 * max 1 (max C₁ C₂) := mul_le_mul_of_nonneg_left
          ((le_max_left _ _).trans (le_max_right _ _)) hs2.le
      _ = _ := mul_comm _ _
  · rw [← hss]
    rw [mul_inv, inv_inv, ← div_eq_mul_inv, div_le_iff₀ hq0] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hq0.le)

/-- the `J` quadratic forms on a compact set of lifts are comparable to the Euclidean one -/
theorem exists_quad_bounds {L : Set G.Mt} (hL : IsCompact L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ L, ∀ v : Fin G.V.dV → ℝ,
      v ⬝ᵥ (HJ G q *ᵥ v) ≤ C * (v ⬝ᵥ v) ∧ v ⬝ᵥ v ≤ C * (v ⬝ᵥ (HJ G q *ᵥ v)) := by
  exact exists_quad_bounds_of hL (fun q => HJ G q) (continuous_HJ G) fun q _ hv => HJ_pos G q hv

/-- **The bounds on a compact set of lifts** -/
structure CmpOn (L : Set G.Mt) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  up : ∀ q ∈ L, ∀ w, ‖toEn G hd (Psi G q *ᵥ w)‖ ≤ C * eucl w
  dn : ∀ q ∈ L, ∀ w, eucl w ≤ C * ‖toEn G hd (Psi G q *ᵥ w)‖
  gup : ∀ q ∈ L, ∀ (k : ℕ) (Y : Matrix _ (Fin k) ℝ),
    gramDet (Psi G q * Y) ≤ (C ^ k) ^ 2 * gramDet Y
  gdn : ∀ q ∈ L, ∀ (k : ℕ) (Y : Matrix _ (Fin k) ℝ),
    gramDet Y ≤ (C ^ k) ^ 2 * gramDet (Psi G q * Y)
  row : ∀ q ∈ L, ‖toEn G hd (G.dev q).1‖ ≤ C ∧ ‖toEn G hd (G.dev q).2‖ ≤ C

lemma norm_toEn (v : Fin G.V.dV → ℝ) : ‖toEn G hd v‖ = eucl v := by
  rw [toEn_apply, ← eucl_eq_norm, eucl_rowCast7]

/-- **The bounds exist for every compact set of lifts** (tex 1810–1812) -/
theorem exists_cmpOn {L : Set G.Mt} (hL : IsCompact L) : ∃ C, CmpOn G hd L C := by
  obtain ⟨C, hC, h⟩ := exists_quad_bounds G hL
  have hrc : ∀ i : G.Mt → Fin G.V.dV → ℝ, Continuous i → ∃ B, ∀ q ∈ L, ‖toEn G hd (i q)‖ ≤ B :=
    fun i hi => by
      have hc : Continuous fun q => toEn G hd (i q) :=
        ((toEn G hd).toLinearMap.continuous_of_finiteDimensional).comp hi
      exact hL.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B₁, hB₁⟩ := hrc (fun q => (G.dev q).1) (continuous_fst.comp G.dev_cont)
  obtain ⟨B₂, hB₂⟩ := hrc (fun q => (G.dev q).2) (continuous_snd.comp G.dev_cont)
  set M := max C (max B₁ B₂) with hM
  have hCM : C ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := hC.trans hCM
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hCM2 : C ≤ M ^ 2 := by nlinarith
  -- the square of the length in the `J` coordinates
  have hiso : ∀ q w, (Psi G q *ᵥ w) ⬝ᵥ (HJ G q *ᵥ (Psi G q *ᵥ w)) = w ⬝ᵥ w := fun q w => by
    rw [quad_HJ, Psi_mulVec, jq_psiL]
  have hup : ∀ q ∈ L, ∀ w, (Psi G q *ᵥ w) ⬝ᵥ (Psi G q *ᵥ w) ≤ M ^ 2 * (w ⬝ᵥ w) :=
      fun q hq w => by
    have h1 := (h q hq (Psi G q *ᵥ w)).2
    rw [hiso] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCM2 (FlatGr.dot_self_nonneg' _))
  -- the left inverse `Ψᵀ H_J`
  set Li : G.Mt → Matrix _ _ ℝ := fun q => (Psi G q)ᵀ * HJ G q with hLi
  have hinv : ∀ q, Li q * Psi G q = 1 := fun q => Psi_isom G q
  have hLb : ∀ q ∈ L, ∀ v, (Li q *ᵥ v) ⬝ᵥ (Li q *ᵥ v) ≤ M ^ 2 * (v ⬝ᵥ v) := fun q hq v => by
    set w := Li q *ᵥ v with hw
    have h1 : 0 ≤ (v - Psi G q *ᵥ w) ⬝ᵥ (HJ G q *ᵥ (v - Psi G q *ᵥ w)) := by
      by_cases h0 : v - Psi G q *ᵥ w = 0
      · rw [h0, zero_dotProduct]
      · exact (HJ_pos G q h0).le
    have h2 : (Psi G q *ᵥ w) ⬝ᵥ (HJ G q *ᵥ v) = w ⬝ᵥ w := by
      have h20 : ∀ x, (Psi G q *ᵥ x) ⬝ᵥ (HJ G q *ᵥ v) = x ⬝ᵥ (Li q *ᵥ v) := fun x => by
        change _ = x ⬝ᵥ (((Psi G q)ᵀ * HJ G q) *ᵥ v)
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
      exact h20 w
    have h3 : v ⬝ᵥ (HJ G q *ᵥ (Psi G q *ᵥ w)) = w ⬝ᵥ w := by
      rw [← h2, Matrix.dotProduct_mulVec v, ← Matrix.mulVec_transpose, HJ_symm, dotProduct_comm]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, h3, hiso] at h1
    have h4 := (h q hq v).1
    have h5 : C * (v ⬝ᵥ v) ≤ M ^ 2 * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right hCM2 (FlatGr.dot_self_nonneg' _)
    linarith
  have hdn : ∀ q ∈ L, ∀ w, w ⬝ᵥ w ≤ M ^ 2 * ((Psi G q *ᵥ w) ⬝ᵥ (Psi G q *ᵥ w)) :=
      fun q hq w => by
    have h1 := hLb q hq (Psi G q *ᵥ w)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h1
  have hsq : ∀ {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ), x ⬝ᵥ x ≤ M ^ 2 * (y ⬝ᵥ y) →
      eucl x ≤ M * eucl y := fun x y hxy => by
    refine le_of_sq_le_sq ?_ (mul_nonneg hM0 (eucl_nonneg _))
    rw [mul_pow, eucl_sq, eucl_sq]; exact hxy
  refine ⟨M, hM1, fun q hq w => ?_, fun q hq w => ?_, fun q hq k Y => ?_, fun q hq k Y => ?_,
    fun q hq => ⟨(hB₁ q hq).trans ?_, (hB₂ q hq).trans ?_⟩⟩
  · rw [norm_toEn]; exact hsq _ _ (hup q hq w)
  · rw [norm_toEn]; exact hsq _ _ (hdn q hq w)
  · refine (gramDet_mul_le_of_opNorm (Psi G q) Y hM0 (hup q hq)).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm 2 k]
  · have h1 := gramDet_mul_le_of_opNorm (Li q) (Psi G q * Y) hM0 (hLb q hq)
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm 2 k]
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

variable {G hd}

/-- the wedge bound from the event of Lemma 5.5 and the two end lifts in the compact set -/
theorem wedgeGood_of_lifts {L : Set G.Mt} {Cl : ℝ} (H : CmpOn G hd L Cl) {j : ℕ}
    {ω : unitAreaLocus A} {k : ℕ} {C R : ℝ} (hω : ω ∈ G.good) (h0 : G.sec ω ∈ L)
    (hj : G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ L)
    (hE : extNormSq k (G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • ω)) ≤ Real.exp R ^ 2)
    (hC : Cl ^ k * Cl ^ k ≤ C) : WedgeGood G j ω k C R :=
  have hp : 0 ≤ Cl ^ k := pow_nonneg (zero_le_one.trans H.one_le) k
  ⟨hω, hE, Cl ^ k, Cl ^ k, hp, hp, hC, H.gup _ h0 k, H.gdn _ hj k⟩

/-- the backward estimate from the event of Lemma 5.5 and the two end lifts in the compact set -/
theorem backGood_of_lifts {L : Set G.Mt} {Cl : ℝ} (H : CmpOn G hd L Cl) {j : ℕ}
    {ω : unitAreaLocus A} {d β R : ℝ} (hω : ω ∈ G.good) (hdj : d = Real.exp (-(j : ℝ)))
    (h0 : G.sec ω ∈ L) (hj : G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ L)
    (hE : extNormSq 1 (G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω) ≤ Real.exp R ^ 2)
    (hβ : d * (Cl * (Real.exp R * (Cl * (1 + ‖omCLM (omK G hd)‖ * Cl * Cl))) +
      ‖omCLM (omK G hd)‖ * Cl * (d * Cl)) ≤ β) : BackGood G hd j ω d β := by
  have hp : 0 ≤ Cl := zero_le_one.trans H.one_le
  have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
  have hr : rows G 0 ω = G.dev (G.sec ω) := by rw [rows, e0]
  exact ⟨hω, hdj, R, Cl, Cl, Cl, hp, hp, hp, hE, H.up _ hj, H.dn _ h0,
    by rw [hr]; exact (H.row _ h0).1, by rw [hr]; exact (H.row _ h0).2, (H.row _ hj).2, hβ⟩

end Sat10Mix
end RationalBilliards
