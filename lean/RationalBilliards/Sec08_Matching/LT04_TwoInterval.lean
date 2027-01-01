/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.StageDataFromProjections
import RationalBilliards.Sec08_Matching.LT02_NeighbouringRows
import RationalBilliards.Sec06_TwoInterval.TwoIntervalFinal

/-!
# The length test of Lemmas 8.8 and 10.2, IV: Proposition 6.1 on the stratum, good centres

Paper, Proposition 6.1 (tex 2108–2116) and its use at tex 3501–3505: "Impose the simultaneous
two-interval estimate at the source with loss exponent `D_1`, the prefix bound for `q_j`, and the
degree `k-1` and `k-2` exterior upper bounds at `R`. For `j ≥ R` their additional joint mass loss
is `O(e^{-cu})` at original scale."

* `prop61_stratum`: Proposition 6.1 for the Kontsevich–Zorich cocycle on `B` over the stratum.
* `ext_upper_stratum`: the exterior upper bounds at the source, uniform in the visit `j ≥ R`.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace Sat9Orth

variable {d k : ℕ}

/-- the measurable orthonormal frame of the range of `F` (`CanonFr.onFr`), as a matrix -/
noncomputable def oFr (F : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j => CanonFr.onFr F j i

lemma oFr_orth (hk : k ≤ d) (F : Matrix (Fin d) (Fin k) ℝ) : (oFr F).transpose * oFr F = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← CanonFr.onFr_orth hk F i j]
  rfl

lemma measurable_oFr : Measurable (oFr : Matrix (Fin d) (Fin k) ℝ → _) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp CanonFr.measurable_onFr)

lemma gramDet_oFr (hk : k ≤ d) (F : Matrix (Fin d) (Fin k) ℝ) : gramDet (oFr F) = 1 := by
  rw [gramDet, oFr_orth hk, Matrix.det_one]

lemma oFr_eq_mul (hk : k ≤ d) {F : Matrix (Fin d) (Fin k) ℝ} (hF : 0 < gramDet F) :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ oFr F = F * c := by
  have h1 := (gramDet_pos_iff F).1 hF
  have h2 : Function.Injective (oFr F).mulVec :=
    (gramDet_pos_iff _).1 (by rw [gramDet_oFr hk]; exact one_pos)
  refine FlatGr.exists_eq_mul_of_mem (LinearMap.range F.mulVecLin) ?_ h1 h2 (fun v => ⟨v, rfl⟩)
    fun v => ?_
  · rw [LinearMap.finrank_range_of_inj (by exact h1), Module.finrank_fin_fun]
  · rw [← CanonFr.span_onFr hF]
    have e : oFr F *ᵥ v = ∑ j, v j • CanonFr.onFr F j := by
      funext i
      simp [Matrix.mulVec, dotProduct, oFr, Finset.sum_apply, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma isUnit_inv_det {c : Matrix (Fin k) (Fin k) ℝ} (hc : IsUnit c.det) : IsUnit c⁻¹.det :=
  Matrix.isUnit_nonsing_inv_det _ hc

end Sat9Orth

open Sat9Orth

section Orth

variable {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] {d k : ℕ}

lemma PlaneBundle.A_unit (B : PlaneBundle Ω Z ι d k) (g : SL(2, ℝ)) (x : Ω) :
    IsUnit (B.A g x).det := by
  refine Matrix.isUnit_det_of_left_inverse (B := B.A g⁻¹ (g • x)) ?_
  rw [← B.A_mul, inv_mul_cancel, B.A_one]

/-- **the same bundle of planes with orthonormal frames** (measurable Gram–Schmidt) -/
noncomputable def PlaneBundle.orth (B : PlaneBundle Ω Z ι d k) (hk : k ≤ d) :
    PlaneBundle Ω Z ι d k :=
  { B with
    frame := fun z => oFr (B.frame z)
    frame_meas := measurable_oFr.comp B.frame_meas
    frame_pos := fun z => by rw [gramDet_oFr hk]; exact one_pos
    frame_smul := fun g z => by
      obtain ⟨c₁, h₁, e₁⟩ := oFr_eq_mul hk (B.frame_pos (g • z))
      obtain ⟨c₂, h₂, e₂⟩ := oFr_eq_mul hk (B.frame_pos z)
      obtain ⟨c, hc, e⟩ := B.frame_smul g z
      refine ⟨c₂⁻¹ * c * c₁, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul]
        exact ((isUnit_inv_det h₂).mul hc).mul h₁
      · rw [e₁, e₂, e]
        calc B.A g (B.π z) * B.frame z * c * c₁
            = B.A g (B.π z) * B.frame z * (c₂ * c₂⁻¹) * c * c₁ := by
              rw [Matrix.mul_nonsing_inv _ h₂, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
    c_eq := fun g z => by
      obtain ⟨c₂, h₂, e₂⟩ := oFr_eq_mul hk (B.frame_pos z)
      rw [e₂, logJac_mul_right (B.A_unit g _) _ h₂]
      exact B.c_eq g z
    frame_ext := fun z z' hπ hc => by
      obtain ⟨c₁, h₁, e₁⟩ := oFr_eq_mul hk (B.frame_pos z)
      obtain ⟨c₂, h₂, e₂⟩ := oFr_eq_mul hk (B.frame_pos z')
      obtain ⟨c, hc, e⟩ := hc
      refine B.frame_ext z z' hπ ⟨c₁ * c * c₂⁻¹, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul]
        exact (h₁.mul hc).mul (isUnit_inv_det h₂)
      · rw [e₁, e₂] at e
        calc B.frame z' = B.frame z' * c₂ * c₂⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h₂, Matrix.mul_one]
          _ = _ := by rw [e]; simp only [Matrix.mul_assoc]
    frame_ofFrame := fun x Q hQ => by
      obtain ⟨c₁, h₁, e₁⟩ := oFr_eq_mul hk (B.frame_pos (B.ofFrame x Q))
      obtain ⟨c, hc, e⟩ := B.frame_ofFrame x Q hQ
      exact ⟨c * c₁, by rw [Matrix.det_mul]; exact hc.mul h₁, by
        rw [e₁, e, Matrix.mul_assoc]⟩
    frame_sec := fun S x => by
      obtain ⟨c₁, h₁, e₁⟩ := oFr_eq_mul hk (B.frame_pos (B.sec S x))
      obtain ⟨c, hc, e⟩ := B.frame_sec S x
      exact ⟨c * c₁, by rw [Matrix.det_mul]; exact hc.mul h₁, by
        rw [e₁, e, Matrix.mul_assoc]⟩ }

end Orth

namespace Thm18.Sat9Len

open MixedCase Dynamics Moduli FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g)
  (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
  (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
  (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
  (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
  (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
  (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
  (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
  (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
  (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
  (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
  (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)

include hg hκ hμ herg hsupp hdec hdich huniq hF a₀ O hCb

/-- **Proposition 6.1 on the stratum** (tex 2106–2116), `k = r + 1`: the operators are the
Kontsevich–Zorich matrices `cocB (a_R u_s)` on `B` in Hodge-orthonormal frames, applied to a
Hodge-orthonormal frame of the plane -/
theorem prop61_stratum [𝔐.CoverFacts] {r : ℕ} (hr1 : r + 1 ≤ SI.G.V.N - 2) {Dl : ℝ}
    (hD1 : SI.Λ 1 - (SI.Λ (r + 1) - SI.Λ r) < Dl) (hD2 : Dl < 2) (L : ℕ) (hL : 2 ≤ L) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (u j : ℕ) (ρ : Measure (FlatBundle FI 0)), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) →
      (∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
        ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) → L * u ≤ j →
      ∀ ν : Measure (bSub FI (r + 1)), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      ν.map (fun z => piB FI (r + 1) z.1) = ρ.map (fun x => SL2.aSL (-(j : ℝ)) • x) →
      ∃ Bd : Set (bSub FI (r + 1)), MeasurableSet Bd ∧ ν.real Bd ≤ C * Real.exp (-c * u) ∧
        ∀ z, z ∉ Bd → LenTest (fun s => cocB FI (SL2.aSL ((L * u : ℕ) : ℝ) * SL2.uSL s)
            (piB FI (r + 1) z.1) * oFr (frS FI (r + 1) z.1))
          (Real.exp (2 * (SI.Λ r * (L * u : ℕ) - Dl * u))) (C * Real.exp (-c * u)) := by
  have hall := hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O
  set Bk := (stratumPlaneBundle FI (r + 1) (fun a : 𝔐.excludedLoci x₀ => a.1) F hF a₀ hr1).orth hr1
    with hBk
  set Bl := stratumPlaneBundle FI r (fun a : 𝔐.excludedLoci x₀ => a.1) F hF a₀ (by omega) with hBl
  obtain ⟨C, c, hc, H⟩ := two_interval Bk Bl rfl hr1 rfl rfl (fun z => oFr_orth hr1 _)
    (SI.Λ (r + 1)) (SI.Λ r) (SI.Λ 1) (hall (r + 1) hr1) (hall r (by omega)) Cb hCb
    (fun ε hε => growth_norm_stratum FI 1 (fun a : 𝔐.excludedLoci x₀ => a.1) F hF a₀ (by omega)
      (SI.Λ 1) (hall 1 (by omega)) hε Cb hCb) hD1 hD2 L hL
  exact ⟨C, c, hc, fun u j ρ hρ hρu hH hj ν hν hνu hνπ => H u j ρ hρ hρu hH hj ν hν hνu hνπ⟩

/-- **the forward exterior upper bound of degree `b` at the source** ("the degree `k-1` and `k-2`
exterior upper bounds at `R`", tex 3503): at `Z = a_{-j} Y`, `‖Λ^b A(a_R, Z)‖ ≤ e^{(Λ_b+ε)R}`
outside mass `C e^{-cR}`, uniformly in `j ≥ R` (Lemma 4.2 at `a_{-(j-R)} Y`, and the symplectic
inverse) -/
theorem ext_upper_stratum [𝔐.CoverFacts] {b : ℕ} (hb : b ≤ SI.G.V.N - 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (R j : ℕ) (ρ : Measure (FlatBundle FI 0)), IsProbabilityMeasure ρ →
      (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) →
      (∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
        ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) → R ≤ j →
      ρ {ω | Real.exp ((SI.Λ b + ε) * R) ^ 2 <
        extNormSq b (cocB FI (SL2.aSL (R : ℝ)) (SL2.aSL (-(j : ℝ)) • ω))} ≤
        ENNReal.ofReal (C * Real.exp (-c * R)) := by
  have hall := hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O
  obtain ⟨C, c, hc, H⟩ := growth_norm_stratum FI b (fun a : 𝔐.excludedLoci x₀ => a.1) F hF a₀ hb
    (SI.Λ b) (hall b hb) hε Cb hCb
  refine ⟨C, c, hc, fun R j ρ hρ hρu hH hR => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + R := ⟨j - R, by omega⟩
  have hm : Measurable fun x : FlatBundle FI 0 => SL2.aSL (-(i : ℝ)) • x :=
    (continuous_const_smul _).measurable
  set ρ' := ρ.map (fun x : FlatBundle FI 0 => SL2.aSL (-(i : ℝ)) • x) with hρ'
  have hprob : IsProbabilityMeasure ρ' :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hρ
  have h1 := H R ρ' hprob (map_bwd_uInv ρ hρu i) (map_bwd_heights ρ F Cb hH i)
  have h2 : ρ' {ω | ε * R < |Real.log (extNormSq b (cocB FI (SL2.aSL (-(R : ℝ))) ω)) / 2 -
      R * SI.Λ b|} ≤ ENNReal.ofReal (C * Real.exp (-c * R)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ' _)]
    exact ENNReal.ofReal_le_ofReal h1
  refine le_trans (measure_mono ?_) ((Measure.le_map_apply hm.aemeasurable _).trans h2)
  intro ω hω
  change ε * R < |Real.log (extNormSq b (cocB FI (SL2.aSL (-(R : ℝ)))
    (SL2.aSL (-(i : ℝ)) • ω))) / 2 - R * SI.Λ b|
  have hω' : Real.exp ((SI.Λ b + ε) * R) ^ 2 <
      extNormSq b (cocB FI (SL2.aSL (R : ℝ)) (SL2.aSL (-((i + R : ℕ) : ℝ)) • ω)) := hω
  have e1 : (SL2.aSL (-(R : ℝ)))⁻¹ = SL2.aSL (R : ℝ) := by
    rw [inv_eq_iff_mul_eq_one, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero]
  have e2 := extNormSq_cocycle_inv (l := b) (cocB_mul FI) (cocB_one FI) SI.G.V.Jb_orth
    (cocB_symp FI) (SL2.aSL (-(R : ℝ))) (SL2.aSL (-(i : ℝ)) • ω)
  rw [e1, ← mul_smul, ← SL2.aSL_neg_nat_add] at e2
  rw [e2] at hω'
  have h3 : 2 * ((SI.Λ b + ε) * R) < Real.log (extNormSq b (cocB FI (SL2.aSL (-(R : ℝ)))
      (SL2.aSL (-(i : ℝ)) • ω))) := by
    rw [Real.lt_log_iff_exp_lt ((by positivity : (0 : ℝ) < _).trans hω')]
    calc Real.exp (2 * ((SI.Λ b + ε) * R)) = Real.exp ((SI.Λ b + ε) * R) ^ 2 := by
          rw [← Real.exp_natCast_mul]; norm_num
      _ < _ := hω'
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

end Thm18.Sat9Len
end RationalBilliards
