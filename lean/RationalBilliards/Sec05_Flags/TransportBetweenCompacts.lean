/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.SystoleCompactBound
import RationalBilliards.Sec12_Closing.Equicontinuity

/-!
# The transport between compact sets

The norm of the transport by `a_t` between two points of a compact set is `O(e^{|t|})`, in both
directions, in the harmonic norm and in the coordinate norm (`exists_growth_neg`,
`exists_transport`). Paper: tex 1654–1658, 2756–2761.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 Sat9Box GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the rotation by `π/2` conjugates `a_{-t}` to `a_t` -/
lemma rot_aSL_neg (t : ℝ) :
    SL2.rSL (Real.pi / 2) * SL2.aSL (-t) = SL2.aSL t * SL2.rSL (Real.pi / 2) := by
  apply Subtype.ext
  show (SL2.rSL (Real.pi / 2)).val * (SL2.aSL (-t)).val =
    (SL2.aSL t).val * (SL2.rSL (Real.pi / 2)).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2.rSL, SL2.aSL, SL2.r, SL2.a, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The compact endpoint bound in the direction `a_{-t}`** (Lemma 5.2 with Forni's bound) -/
theorem exists_growth_neg (hlb : SysLB 𝔐 μ) (G : Cover (g := g) (κ := κ) μ)
    (hsh : ShearBound 𝔐 G) {Kz L : Set G.Mt} (hKz : IsCompact Kz) (hL : IsCompact L) :
    ∃ C > 0, ∀ z ∈ Kz, ∀ t : ℝ, 0 ≤ t → ∀ γ : G.Γ, γ • SL2.aSL (-t) • z ∈ L →
      ∀ v, G.harmQ (SL2.aSL (-t) • z) v ≤ C * Real.exp (2 * t) * ‖v‖ ^ 2 := by
  set k := SL2.rSL (Real.pi / 2) with hk
  have hc : ∀ {M : Set G.Mt}, IsCompact M → IsCompact ((fun z => k • z) '' M) := fun hM =>
    hM.image (G.act_cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨C, hC, h⟩ := exists_growth hlb G hsh (hc hKz) (hc hL)
  obtain ⟨C₁, hC₁, hcmp⟩ := G.harmQ_comparable_on_compact (L ∪ (fun z => k • z) '' L)
    (hL.union (hc hL))
  refine ⟨C₁ ^ 2 * C, by positivity, fun z hz t ht γ hγ v => ?_⟩
  have e : k • SL2.aSL (-t) • z = SL2.aSL t • k • z := by
    rw [smul_smul, smul_smul, rot_aSL_neg]
  have hγ' : γ • SL2.aSL t • k • z ∈ (fun z => k • z) '' L :=
    ⟨_, hγ, by show k • γ • _ = _; rw [← G.deck_comm, e]⟩
  have h1 := h _ ⟨z, hz, rfl⟩ t ht γ hγ' v
  have h2 := (hcmp _ (Or.inl hγ) (G.ρ γ v)).2
  have h3 := (hcmp _ (Or.inr hγ') (G.ρ γ v)).1
  rw [G.harmQ_deck] at h2 h3
  calc _ ≤ C₁ * ‖G.ρ γ v‖ ^ 2 := h2
    _ ≤ C₁ * (C₁ * (C * Real.exp (2 * t) * ‖v‖ ^ 2)) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = _ := by ring

/-- **transport between two points of a compact set, in the coordinate norm** (tex 1654–1658,
812): if `z` and `γ a_{±t} z` lie in the compact set `L`, then `ρ(γ)` and its inverse have norm
`O(e^t)`. -/
theorem exists_transport (hlb : SysLB 𝔐 μ) (G : Cover (g := g) (κ := κ) μ)
    (hsh : ShearBound 𝔐 G) {L : Set G.Mt} (hL : IsCompact L) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ z ∈ L, ∀ γ : G.Γ,
      (γ • SL2.aSL t • z ∈ L ∨ γ • SL2.aSL (-t) • z ∈ L) → ∀ v : Fin G.V.dV → ℝ,
        ‖G.ρ γ v‖ ^ 2 ≤ C * Real.exp (2 * t) * ‖v‖ ^ 2 ∧
        ‖v‖ ^ 2 ≤ C * Real.exp (2 * t) * ‖G.ρ γ v‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_growth hlb G hsh hL hL
  obtain ⟨C', hC', h'⟩ := exists_growth_neg hlb G hsh hL hL
  obtain ⟨C₁, hC₁, hcmp⟩ := G.harmQ_comparable_on_compact L hL
  have key : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ L, ∀ γ : G.Γ,
      (γ • SL2.aSL t • z ∈ L ∨ γ • SL2.aSL (-t) • z ∈ L) → ∀ v : Fin G.V.dV → ℝ,
        ‖G.ρ γ v‖ ^ 2 ≤ C₁ * (C + C') * Real.exp (2 * t) * ‖v‖ ^ 2 := by
    intro t ht z hz γ hγ v
    have hE := Real.exp_pos (2 * t)
    rcases hγ with hγ | hγ
    · have h1 := (hcmp _ hγ (G.ρ γ v)).1
      rw [G.harmQ_deck] at h1
      calc _ ≤ C₁ * (C * Real.exp (2 * t) * ‖v‖ ^ 2) :=
            h1.trans (by gcongr; exact h z hz t ht γ hγ v)
        _ ≤ C₁ * ((C + C') * Real.exp (2 * t) * ‖v‖ ^ 2) := by gcongr; linarith
        _ = _ := by ring
    · have h1 := (hcmp _ hγ (G.ρ γ v)).1
      rw [G.harmQ_deck] at h1
      calc _ ≤ C₁ * (C' * Real.exp (2 * t) * ‖v‖ ^ 2) :=
            h1.trans (by gcongr; exact h' z hz t ht γ hγ v)
        _ ≤ C₁ * ((C + C') * Real.exp (2 * t) * ‖v‖ ^ 2) := by gcongr; linarith
        _ = _ := by ring
  refine ⟨C₁ * (C + C'), by positivity, fun t ht z hz γ hγ v => ⟨key t ht z hz γ hγ v, ?_⟩⟩
  have h3 : ∀ s : ℝ, γ⁻¹ • SL2.aSL (-s) • γ • SL2.aSL s • z = z := fun s => by
    rw [← G.deck_comm, smul_smul γ⁻¹, inv_mul_cancel, one_smul, smul_smul, SL2.aSL_mul,
      neg_add_cancel, SL2.aSL_zero, one_smul]
  have h4 : G.ρ γ⁻¹ (G.ρ γ v) = v := by
    show (G.ρ γ⁻¹ * G.ρ γ) v = v
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  rcases hγ with hγ | hγ
  · have := key t ht _ hγ γ⁻¹ (Or.inr (by rw [h3 t]; exact hz)) (G.ρ γ v)
    rwa [h4] at this
  · have := key t ht _ hγ γ⁻¹ (Or.inl (by have := h3 (-t); rw [neg_neg] at this; rw [this];
                                          exact hz)) (G.ρ γ v)
    rwa [h4] at this

/-- the lower bound of the systole for the stage objects (`Sat10Top.rsys_lb`) -/
theorem sysLB (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) : SysLB 𝔐 μ :=
  fun K hK hKs => Sat10Top.rsys_lb hg hκ 𝔐 hμ herg K hK hKs

end Sat11Com
end RationalBilliards
