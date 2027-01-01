/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT07_BothCases

/-!
# The length test of Lemmas 8.8 and 10.2, X: the test on a cell

`cellTest_fits`: the length test on the cells of one alternative gives the volume form of the test
for the forecast of Lemma 8.8 (tex 3524–3562).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Thm18.Sat9Len

open Sat9Orth MixedCase MixedForecast Dynamics Moduli FlatGr Cor59Alg Thm18.Cover
  Thm18.Cover.FlatBundle Sat8HH

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {𝔐 : SurfaceModel g κ A} {SI : StratumInputs 𝔐 μ} {FI : FlatInputs SI.G}

/-- **Fit to `Disc38Repair.TestsInRE.hH`** (the clause on `Sat8HH.VolTest`). `Al` the occupied
cells of the alternative, `Bl` the map `c ↦ 𝖡(F c)` in the coordinates of the frame `E`. -/
theorem cellTest_fits {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} {K : Set 𝒴} {Ψ : 𝒴 → SI.G.Mt}
    {KE : Set (Fin SI.G.V.N → Fin (l + 2) → ℝ)} {Cc D₁ ε : ℝ} {L : ℕ} {cθ : ℝ} {hcθ : 0 < cθ}
    {u : ℕ} {hθ : cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4} {ζ ρm : ℝ}
    (H : CellTest SI FI K Ψ KE Cc D₁ ε L cθ hcθ u hθ ζ ρm)
    (σ δv hg sR : ℝ) (mg N₀ : ℕ) (hσ : 0 < σ) (hδv : 0 ≤ δv) (hhg : 0 < hg) (hmg : 1 ≤ mg * hg)
    {sp δr : ℝ} (hsp : 0 < sp) (hsp1 : sp ≤ 1) (hδr : δr / sp ≤ δv)
    {Fg : FlatBundle FI 0 → bSub FI (l + 1)} {Fk : FlatBundle FI 0 → bSub FI (l + 1 + 1)}
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} {j Ok dP N : ℕ}
    (E : Fin SI.G.V.N → Fin (l + 2) → ℝ) (hE : E ∈ KE) (y : (Fin (dP + 1) → ℝ) → 𝒴)
    (Bl : (Fin Ok → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 2))) (c₀ : Fin Ok → ℝ)
    (cw : Fin (dP + 1) → Fin Ok → ℝ) (Al : Finset (Fin (dP + 1) → Fin (N + 1))) :
    let P := lenPar (l + 2) (Nat.succ_pos _) cθ D₁ u hcθ hθ σ δv hg sR mg N₀ hσ hδv hhg hmg
    let Rem := remSet Al (Bl c₀) (fun i => Bl (cw i)) P.κg
    (∀ t ∈ Rem, y t ∈ K) → (∀ t ∈ Rem, ‖Bl (affineCube c₀ cw t)‖ ≤ Cc) →
    (∀ x ∈ Rem, ∀ s ∈ Icc (-hg) hg, x + s • Pi.single 0 1 ∈ Rem →
      Ψ (y (x + s • Pi.single 0 1)) = SL2.uSL (sp * (s / hg)) • Ψ (y x)) →
    (∀ t ∈ Rem, ∃ ω, GoodRow SI FI Fg Fk w j ((L * u : ℕ) : ℝ) (D₁ * u) ε δr ω ∧
      ∃ x' ∈ K, dist (y t) x' < ρm ∧ IsRowLift SI FI Fk j ω (Ψ x') (Matrix.of E) ∧
      ∃ c' : Fin Ok → ℝ, ‖Bl c'‖ ≤ Cc ∧ dist (Bl (affineCube c₀ cw t)).ofLp (Bl c').ofLp < ρm ∧
        ∀ q', IsRepCoord SI FI Fg w j ω (Ψ x') (Matrix.of E) q' → |(Bl c').ofLp ⬝ᵥ q'| ≤ ζ) →
    ∀ x ∈ Rem, VolTest P (Bl c₀) (fun i => Bl (cw i)) Rem x := by
  intro P Rem hy hc hch hw
  have hn : ∀ v : EuclideanSpace ℝ (Fin (l + 2)), eucl v.ofLp = ‖v‖ := fun v => by
    rw [eucl_eq_norm]
  have hB : ∀ t, affineCube (Bl c₀) (fun i => Bl (cw i)) t = Bl (affineCube c₀ cw t) := fun t =>
    affineCube_map Bl c₀ cw t
  refine H σ δv hg sR mg N₀ hσ hδv hhg hmg hsp hsp1 hδr
    (Fg := Fg) (Fk := Fk) (w := w) (j := j) E hE y (Bl c₀)
    (fun i => Bl (cw i)) Rem hy (fun t ht => ?_) hch (fun t ht => ?_)
  · rw [hB, hn]; exact hc t ht
  · obtain ⟨ω, h1, x', hx', h2, h3, c', h4, h5, h6⟩ := hw t ht
    exact ⟨ω, h1, x', hx', h2, h3, (Bl c').ofLp, by rw [hn]; exact h4, by rw [hB]; exact h5, h6⟩

end Thm18.Sat9Len
end RationalBilliards
