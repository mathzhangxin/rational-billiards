/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.Mixing
import RationalBilliards.Sec01_Theorems.HorocycleErgodicity
import RationalBilliards.Sec14_Billiards.TorusSpaceMeasure

/-!
# Mixing on `SL(2, ℝ)/Δ` for a subgroup `Δ` of finite index of `SL(2, ℤ)`

Used for Veech's lattice orbit formula (paper v14, tex 5782–5787).

* `mixing_of_ergodic`: on a locally compact second countable space with a continuous action of
  `SL(2, ℝ)` and an invariant ergodic probability measure the flow `a_t` is mixing: the Mautner
  phenomenon (`ergodicSMul_horocycleSubgroup`) and `tendsto_integral_mul_of_ergodic`;
* **`exists_mixing`**: `Δ ⊆ SL(2, ℤ)` such that finitely many translates of `Δ` cover `SL(2, ℤ)`:
  the space `SL(2, ℝ)/Δ` has an invariant probability measure, positive on open sets, for which
  `a_t` is mixing.  The covolume is finite because that of `SL(2, ℤ)` is (`Haar.μ_red_lt_top`).
-/

open Set Filter Topology MeasureTheory Function Dynamics Matrix
open scoped ENNReal MatrixGroups Real Pointwise

namespace RationalBilliards
namespace Sat20

/-- **mixing of `a_t`** for an ergodic invariant probability measure -/
theorem mixing_of_ergodic {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]
    [ContinuousSMul SL(2, ℝ) Y] (μ : Measure Y) [IsProbabilityMeasure μ] [ErgodicSMul SL(2, ℝ) Y μ]
    {φ ψ : Y → ℝ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    Tendsto (fun t : ℝ => ∫ x, φ (SL2.aSL t • x) * ψ x ∂μ) atTop
      (𝓝 ((∫ x, φ x ∂μ) * ∫ x, ψ x ∂μ)) := by
  have : TopologicalSpace.MetrizableSpace Y :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable Y
  have : μ.InnerRegularCompactLTTop := inferInstance
  have hm : ∀ g : SL(2, ℝ), Measurable fun x : Y => g • x := fun g => measurable_const_smul g
  have hi : ∀ g : SL(2, ℝ), μ.map (fun x => g • x) = μ := fun g =>
    (measurePreserving_smul g μ).map_eq
  have heq : ∀ (h : SL(2, ℝ)) (φ : Lp ℝ 2 μ),
      koopman μ hm hi h φ = koopmanRep SL(2, ℝ) μ ℝ ℝ h φ :=
    fun h φ => by rw [koopmanRep_apply]; rfl
  refine tendsto_integral_mul_of_ergodic μ hm hi (fun φ => ?_) (fun φ hφ => ?_) φ ψ hφ hψ
  · simp_rw [heq]
    exact (continuous_koopmanRep_apply μ φ).comp SL2.continuous_uSL
  · have : ErgodicSMul horocycleSubgroup Y μ := ergodicSMul_horocycleSubgroup
    have hall : ∀ h ∈ horocycleSubgroup, koopman μ hm hi h φ = φ := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        exact hφ s
      | one => simp
      | mul x y _ _ hx hy =>
        have e : koopman μ hm hi (x * y) φ = koopman μ hm hi x (koopman μ hm hi y φ) := by
          rw [map_mul]; rfl
        rw [e, hy, hx]
      | inv x _ hx =>
        calc koopman μ hm hi x⁻¹ φ = koopman μ hm hi x⁻¹ (koopman μ hm hi x φ) := by rw [hx]
          _ = koopman μ hm hi (x⁻¹ * x) φ := by rw [map_mul]; rfl
          _ = φ := by rw [inv_mul_cancel, map_one]; rfl
    obtain ⟨c, hc⟩ := ae_eq_const_of_mem_invariants_koopmanRep (G := horocycleSubgroup) μ
      (𝕜 := ℝ) (φ := φ) (by
        rw [ContRepresentation.mem_invariants]
        intro h
        rw [koopmanRep_apply]
        exact hall h.1 h.2)
    exact ⟨c, hc⟩

variable (Δ : Subgroup SL(2, ℝ)) (hΔ : Δ ≤ specialLinearIntSubgroup 2)

include hΔ in
lemma discrete_of_le : DiscreteTopology Δ := by
  have h : DiscreteTopology (specialLinearIntSubgroup 2) :=
    discreteTopology_specialLinearIntSubgroup 2
  exact DiscreteTopology.of_continuous_injective
    (continuous_inclusion hΔ) (Subgroup.inclusion_injective hΔ)

include hΔ in
/-- **the space `SL(2, ℝ)/Δ`**: an invariant probability measure, positive on open sets, for which
the diagonal flow is mixing -/
theorem exists_mixing {κ : Type*} [Finite κ] (r : κ → SL(2, ℝ))
    (hr : ∀ γ ∈ specialLinearIntSubgroup 2, ∃ i, γ * r i ∈ Δ) :
    ∃ ν : Measure (SL(2, ℝ) ⧸ Δ), IsProbabilityMeasure ν ∧
      T2Space (SL(2, ℝ) ⧸ Δ) ∧ BorelSpace (SL(2, ℝ) ⧸ Δ) ∧
      (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧
      (∀ U : Set (SL(2, ℝ) ⧸ Δ), IsOpen U → U.Nonempty → ν U ≠ 0) ∧
      ∀ φ ψ : SL(2, ℝ) ⧸ Δ → ℝ, MemLp φ 2 ν → MemLp ψ 2 ν →
        Tendsto (fun t : ℝ => ∫ x, φ (SL2.aSL t • x) * ψ x ∂ν) atTop
          (𝓝 ((∫ x, φ x ∂ν) * ∫ x, ψ x ∂ν)) := by
  have _ : DiscreteTopology Δ := discrete_of_le Δ hΔ
  have _ : Countable Δ := Δ.countable_of_discreteTopology
  have hcl : IsClosed (Δ : Set SL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  have _ : T2Space (SL(2, ℝ) ⧸ Δ) := inferInstance
  have _ : BorelSpace (SL(2, ℝ) ⧸ Δ) := inferInstance
  obtain ⟨FL, hFLm, hFL, -, -, -⟩ := Δ.exists_borel_fundamentalDomain_of_discreteTopology
  set F : Set SL(2, ℝ) := Inv.inv ⁻¹' FL with hF
  have hFm : MeasurableSet F := continuous_inv.measurable hFLm
  set μ := Sat18Cnt.Haar.μ
  have hFD : IsFundamentalDomain Δ.op F μ := by
    refine IsFundamentalDomain.mk' hFm.nullMeasurableSet fun g => ?_
    obtain ⟨γ, hγ, hu⟩ := hFL g⁻¹
    refine ⟨⟨MulOpposite.op (γ⁻¹ : Δ), (γ⁻¹).2⟩, ?_, fun δ hδ => ?_⟩
    · change (g * (γ⁻¹ : Δ))⁻¹ ∈ FL
      rw [_root_.mul_inv_rev, Subgroup.coe_inv, inv_inv]; exact hγ
    · have h1 : (g * δ.1.unop)⁻¹ ∈ FL := hδ
      rw [_root_.mul_inv_rev] at h1
      have h2 := hu ⟨(δ.1.unop)⁻¹, Δ.inv_mem δ.2⟩ h1
      apply Subtype.ext
      apply MulOpposite.unop_injective
      rw [← h2]; simp
  have hlt : μ F ≠ ∞ := by
    set T : Set SL(2, ℝ) := ⋃ i, (· * (r i)⁻¹) ⁻¹' Sat18Cnt.Haar.Red with hT
    have hTlt : μ T ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_iUnion_le _)
      have := Fintype.ofFinite κ
      rw [tsum_fintype]
      refine ENNReal.sum_ne_top.2 fun i _ => ?_
      rw [measure_preimage_mul_right]
      exact Sat18Cnt.Haar.μ_red_lt_top.ne
    refine ne_top_of_le_ne_top hTlt ?_
    rw [hFD.measure_eq_tsum T]
    refine (measure_mono ?_).trans (measure_iUnion_le _)
    intro x hx
    obtain ⟨γ, hγ, h⟩ := Sat18Cnt.Haar.exists_red x
    obtain ⟨i, hi⟩ := hr γ hγ
    refine mem_iUnion.2 ⟨⟨MulOpposite.op (γ * r i), hi⟩⁻¹, ?_, hx⟩
    rw [mem_smul_set_iff_inv_smul_mem, inv_inv]
    refine mem_iUnion.2 ⟨i, ?_⟩
    change x * (γ * r i) * (r i)⁻¹ ∈ Sat18Cnt.Haar.Red
    rw [← mul_assoc, mul_inv_cancel_right]; exact h
  have h0 : μ F ≠ 0 := hFD.measure_ne_zero fun h => Sat18Cnt.Haar.μ_ne_zero (by
    change μ univ = 0; rw [h]; rfl)
  set ν := QuotientGroup.quotientProbMeasure Δ μ F
  have _ : IsProbabilityMeasure ν := QuotientGroup.isProbabilityMeasure_quotientProbMeasure h0 hlt
  have hinv : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Δ) ν :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure hFD
  have _ : SFinite μ := by unfold μ Sat18Cnt.Haar.μ; infer_instance
  have herg : ErgodicSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Δ) ν :=
    QuotientGroup.ergodicSMul_quotientProbMeasure hFD
  refine ⟨ν, inferInstance, inferInstance, inferInstance, fun g => measurePreserving_smul g ν,
    fun U hU hne => ?_, fun φ ψ hφ hψ => mixing_of_ergodic ν hφ hψ⟩
  intro h1
  have h2 : ν univ = 0 := by
    refine measure_null_of_locally_null _ fun y _ => ?_
    obtain ⟨x, hx⟩ := hne
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) y x
    refine ⟨(g • ·) ⁻¹' U, mem_nhdsWithin_of_mem_nhds
      ((hU.preimage (continuous_const_smul g)).mem_nhds ?_), ?_⟩
    · change g • y ∈ U
      rw [hg]; exact hx
    · rw [(measurePreserving_smul g ν).measure_preimage hU.measurableSet.nullMeasurableSet, h1]
  rw [measure_univ] at h2
  exact one_ne_zero h2

end Sat20
end RationalBilliards
