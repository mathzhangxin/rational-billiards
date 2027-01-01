/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CommonDepth
import RationalBilliards.MarkedCover.CoverStructure

/-!
# The change of the depth between two retained visits

Paper, tex 3903–3909 ("For each matrix allowed by the row estimate there are `O(1 + h)` next
scale indices") and tex 3929 ("For each matrix and next patch there are `O(1 + l)` scale indices, by
the quotient norm bounds").

* `ratLog_le`: the logarithm of the norm of the transport of the quotient line is bounded by that of
  the full matrices (tex 2759–2761).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 Sat8Depth Thm18.StratumInputs Thm18.Cover

section Line

variable {Z 𝒜 : Type} [MeasurableSpace Z] [MeasurableSpace 𝒜] {n : ℕ}

lemma abs_dot_le (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ n * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

lemma norm_le_one_of_dot {u : Fin n → ℝ} (h : u ⬝ᵥ u = 1) : ‖u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h1 : u i * u i ≤ u ⬝ᵥ u :=
    Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [h] at h1
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.2 h1

/-- **the norm of the transport on the quotient line** (tex 2759–2761, 2994–2996): bounded, with
its inverse, by the norms of the full matrix `T` and of its inverse `Q` -/
theorem ratLog_le (L : FlatLineIn Z 𝒜 n) {j J : ℕ} (hjJ : j ≤ J) {ω : Z} (h : ω ∈ L.H j)
    (h' : ω ∈ L.H J) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * L.Tm J j ω = 1)
    (hQG : ∀ u ∈ L.Gp (L.lbl j ω), Q *ᵥ u ∈ L.Gp (L.lbl J ω)) {B : ℝ}
    (hT : ∀ a, ‖L.Tm J j ω *ᵥ a‖ ≤ B * ‖a‖) (hQb : ∀ a, ‖Q *ᵥ a‖ ≤ B * ‖a‖) :
    |L.ratLog (L.lbl j ω) (L.lbl J ω) (L.Tm J j ω)| ≤ Real.log (n * B) := by
  set T := L.Tm J j ω
  set e := L.ln (L.lbl j ω) with he
  set f := L.ln (L.lbl J ω) with hf
  have he1 : ‖e‖ ≤ 1 := norm_le_one_of_dot (L.hln1 j ω h)
  have hf1 : ‖f‖ ≤ 1 := norm_le_one_of_dot (L.hln1 J ω h')
  have hf0 : f ≠ 0 := fun h0 => by
    have := L.hln1 J ω h'
    rw [← hf, h0, zero_dotProduct] at this
    exact zero_ne_one this
  have hB : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (hT f)
    exact nonneg_of_mul_nonneg_left h1 (norm_pos_iff.2 hf0)
  have hup : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      (∀ a, ‖M *ᵥ a‖ ≤ B * ‖a‖) → |a ⬝ᵥ M *ᵥ b| ≤ n * B := fun M a b ha hb hM => by
    refine (abs_dot_le _ _).trans ?_
    have h1 : ‖M *ᵥ b‖ ≤ B := (hM b).trans (mul_le_of_le_one_right hB hb)
    calc (n : ℝ) * ‖a‖ * ‖M *ᵥ b‖ ≤ n * 1 * B := by gcongr
      _ = _ := by ring
  -- the image of `f` lies in `F_j`
  obtain ⟨u, hu, w, hw, hv⟩ := Submodule.mem_sup.1 (L.hlnF J ω h' (L.hvF J ω h'))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c ≠ 0 := by
    rintro rfl
    apply L.hvG J ω h'
    rw [← hv, zero_smul, add_zero]; exact hu
  have hTv : T *ᵥ L.v J ω ∈ L.Gp (L.lbl j ω) ⊔ Submodule.span ℝ {e} := by
    rw [← L.hTv J j hjJ ω h h']
    exact L.hlnF j ω h (L.hvF j ω h)
  have hTf : T *ᵥ f ∈ L.Gp (L.lbl j ω) ⊔ Submodule.span ℝ {e} := by
    have h1 : T *ᵥ f = c⁻¹ • (T *ᵥ L.v J ω - T *ᵥ u) := by
      rw [← hv, mulVec_add, add_sub_cancel_left, mulVec_smul, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hTv
      (Submodule.mem_sup_left (L.hTG J j hjJ ω h h' u hu)))
  obtain ⟨u', hu', w', hw', hv'⟩ := Submodule.mem_sup.1 hTf
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hw'
  have hx : e ⬝ᵥ T *ᵥ f = x := by
    rw [← hv', dotProduct_add, L.hlnG j ω h u' hu', dotProduct_smul, L.hln1 j ω h]; simp
  have h1 : 1 = x * (f ⬝ᵥ Q *ᵥ e) := by
    have h2 : f = Q *ᵥ u' + x • (Q *ᵥ e) := by
      rw [← mulVec_smul, ← mulVec_add, hv', mulVec_mulVec, hQ, one_mulVec]
    calc 1 = f ⬝ᵥ f := (L.hln1 J ω h').symm
      _ = f ⬝ᵥ (Q *ᵥ u' + x • (Q *ᵥ e)) := by rw [← h2]
      _ = _ := by
          rw [dotProduct_add, L.hlnG J ω h' _ (hQG u' hu'), dotProduct_smul, zero_add,
            smul_eq_mul]
  have hx1 : |x| ≤ n * B := by rw [← hx]; exact hup T e f he1 hf1 hT
  have hy1 : |f ⬝ᵥ (Q *ᵥ e)| ≤ n * B := hup Q f e hf1 he1 hQb
  have hx0 : 0 < |x| := abs_pos.2 fun h0 => by rw [h0, zero_mul] at h1; exact one_ne_zero h1
  have hy0 : 0 < |f ⬝ᵥ (Q *ᵥ e)| := abs_pos.2 fun h0 => by
    rw [h0, mul_zero] at h1; exact one_ne_zero h1
  have h3 : Real.log |x| + Real.log |f ⬝ᵥ (Q *ᵥ e)| = 0 := by
    rw [← Real.log_mul hx0.ne' hy0.ne', ← abs_mul, ← h1]; simp
  have h4 := Real.log_le_log hx0 hx1
  have h5 := Real.log_le_log hy0 hy1
  have h6 : L.ratLog (L.lbl j ω) (L.lbl J ω) T = Real.log |x| := by rw [← hx]; rfl
  rw [h6, abs_le]
  constructor <;> linarith

end Line

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the deck matrices on the absolute part are bounded by those on `V` -/
lemma exists_ρabs_bound (G : Cover (g := g) (κ := κ) μ) : ∃ P : ℝ, 1 ≤ P ∧ ∀ (γ : G.Γ) (B : ℝ),
    0 ≤ B → (∀ v, ‖G.ρ γ v‖ ≤ B * ‖v‖) → ∀ a, ‖G.ρabs γ *ᵥ a‖ ≤ P * B * ‖a‖ := by
  let L₁ : (Fin G.V.dV → ℝ) →L[ℝ] (Fin G.V.N → ℝ) := LinearMap.toContinuousLinearMap G.V.absP
  let L₂ : (Fin G.V.N → ℝ) →L[ℝ] (Fin G.V.dV → ℝ) := LinearMap.toContinuousLinearMap G.V.incl
  refine ⟨max 1 (‖L₁‖ * ‖L₂‖), le_max_left _ _, fun γ B hB h a => ?_⟩
  have e : G.ρabs γ *ᵥ a = L₁ (G.ρ γ (L₂ a)) := by
    show _ = G.V.absP (G.ρ γ (G.V.incl a))
    rw [G.absP_ρ, G.V.absP_incl]
  rw [e]
  calc _ ≤ ‖L₁‖ * (B * (‖L₂‖ * ‖a‖)) := (L₁.le_opNorm _).trans (by
          gcongr
          exact (h _).trans (by gcongr; exact L₂.le_opNorm _))
    _ = (‖L₁‖ * ‖L₂‖) * B * ‖a‖ := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Sat11Com
end RationalBilliards
