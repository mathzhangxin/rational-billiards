/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.InitialCells

/-!
# The first matrix by continuation for compact sources

`exists_initCont_cpt`: over a compact set of sources the first return matrix is determined by a
finite Borel index of the source (tex 2926–2933, 3943–3945).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix StageChartsV2 Sat11Com StageGoodBlocks StageIncV3
  ExperimentCore DiscreteAssembly Sat9Box StageDiscV7 GeomAtlas Sat13Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- **The first matrix by continuation** for sources over any compact set of the base -/
theorem exists_initCont_cpt (GD : GeomData I) (hlb : SysLB 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : RetReg P Kr) {Cs : Set (unitAreaLocus A)}
    (hCs : IsCompact Cs) : ∃ n tp cr R, InitCont P Kr Cs n tp cr R := by
  classical
  obtain ⟨C₀, -, hL₂, hL₂f, hbase⟩ := hKr.base
  obtain ⟨L₁, hL₁, hsec⟩ := GD.sec_bdd Cs hCs
  obtain ⟨C, hC, hT⟩ := exists_transport hlb I.G I.shear (hL₁.union hL₂)
  have hT' : TransBd I.G (L₁ ∪ I.G.sec '' C₀) C :=
    ⟨hC, fun t ht z hz γ hγ v => hT t ht z hz γ (Or.inl hγ) v⟩
  obtain ⟨ρ, hρ, hp⟩ := exists_patches I.G hL₁
  obtain ⟨r, hr, a, ha, -, hdk⟩ := deck_eq_of_close hL₁ hL₂ hL₂f hρ
    (Ct := C + 1) (by linarith)
  obtain ⟨n, W, -, hcov, hsh⟩ := hp r hr
  obtain ⟨R, hR⟩ := hL₁.exists_bound_of_continuousOn (f := fun q => eucl (I.G.dev q).2)
    (continuous_eucl.comp (continuous_snd.comp I.G.dev_cont)).continuousOn
  have hsec' : ∀ ω ∈ Cs, ω ∈ I.G.good → I.G.sec ω ∈ L₁ := fun ω h hg => hsec ω h hg.2
  have hex : ∀ ω, I.G.sec ω ∈ L₁ → ∃ i : ℕ, ∃ h : i < n, I.G.sec ω ∈ W ⟨i, h⟩ := fun ω hω => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hω)
    exact ⟨i, i.2, hi⟩
  have e0 : ∀ w : unitAreaLocus A, SL2.aSL (-((0 : ℕ) : ℝ)) • w = w := fun w => by
    simp [SL2.aSL_zero]
  refine ⟨n, fun ω => if h : I.G.sec ω ∈ L₁ then (hex ω h).choose else 0, a / (C + 1), R,
    by positivity, fun ω hω hg => ⟨?_, ?_⟩, ?_⟩
  · simp only [hsec' ω hω hg, ↓reduceDIte]
    exact (hex ω (hsec' ω hω hg)).choose_spec.choose
  · exact (le_abs_self _).trans (hR _ (hsec' ω hω hg))
  · intro l ω hω ω' hω' hg hg' h1 h2 h3 h4 htp hrow
    have hs := hsec' ω hω hg
    have hs' := hsec' ω' hω' hg'
    simp only [hs, hs', ↓reduceDIte] at htp
    have hW := (hex ω hs).choose_spec.choose_spec
    have hW' := (hex ω' hs').choose_spec.choose_spec
    simp only [htp] at hW
    have key : ∀ w, w ∈ I.G.good → I.G.sec w ∈ L₁ → I.G.sec (SL2.aSL (-(l : ℝ)) • w) ∈
        I.G.sec '' C₀ → γret I.G l w • SL2.aSL (-(l : ℝ)) • I.G.sec w ∈ I.G.sec '' C₀ ∧
        (∀ v, Real.exp (-(l : ℝ)) * ‖I.G.ρ (γret I.G l w) v‖ ≤ (C + 1) * ‖v‖) ∧
        ∀ v, ‖v‖ ≤ (C + 1) * (Real.exp l * ‖I.G.ρ (γret I.G l w) v‖) := by
      intro w hg h5 h6
      have e5 := gint_smul (G := I.G) (j := 0) (l := l) hg
      rw [Nat.zero_add, γint_zero, e0] at e5
      have b := fun v => gint_bound (G := I.G) hT' (j := 0) (l := l) hg
        (by rw [e0]; exact Or.inl h5) (by rw [Nat.zero_add]; exact Or.inr h6) v
      simp only [Nat.zero_add, γint_zero] at b
      exact ⟨by rw [e5]; exact h6, fun v => (b v).1, fun v => (b v).2⟩
    obtain ⟨k1, k2, k3⟩ := key ω hg hs ⟨_, hbase l ω h1 h2, rfl⟩
    obtain ⟨k1', k2', k3'⟩ := key ω' hg' hs' ⟨_, hbase l ω' h3 h4, rfl⟩
    have hC1 : 0 < C + 1 := by linarith
    have hy : ‖(I.G.dev (I.G.sec ω)).2 - (I.G.dev (I.G.sec ω')).2‖ ≤
        a / (C + 1) * Real.exp (-(2 * l)) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hrow i
    refine hdk l _ _ _ _ hs hs' (hsh _ _ hW _ hW') k1 k1' k2 k2' k3 k3' (I.G.dev (I.G.sec ω)).2
      (by rw [sub_self, map_zero, norm_zero, mul_zero]; exact ha.le) ?_
    have e9 := k2' ((I.G.dev (I.G.sec ω)).2 - (I.G.dev (I.G.sec ω')).2)
    have e10 : Real.exp (l : ℝ) = Real.exp (2 * l : ℝ) * Real.exp (-(l : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e10, mul_assoc]
    calc _ ≤ Real.exp (2 * l) * ((C + 1) * (a / (C + 1) * Real.exp (-(2 * l)))) :=
          mul_le_mul_of_nonneg_left (e9.trans (mul_le_mul_of_nonneg_left hy hC1.le))
            (Real.exp_pos _).le
      _ = a * (Real.exp (2 * l) * Real.exp (-(2 * l))) := by field_simp
      _ = a := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end Sat15Mix
end RationalBilliards
