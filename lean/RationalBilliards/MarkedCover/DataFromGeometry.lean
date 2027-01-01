/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.RelativeTranslationsVolume
import RationalBilliards.Sec03_Simplicity.SimplicityWithCover

/-!
# The data of the marked cover from their geometric part

`StratumCore`: the marked cover with its Hodge norm and its properness modulo the deck group. From
it, the multiplicative ergodic theorem and the spectrum on `𝒱_a` all dynamical data of
`StratumInputs` are derived; the exponents of `𝒱_a` have multiplicity one (`k_eq_one`, Theorem
1.11).
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat7

open Dynamics Moduli Ruelle79 Thm18 AssemblyLambda

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- the exponents of `𝒱_a` have multiplicity one, from the inputs of Theorem 1.11 -/
theorem k_eq_one (I : KZ.Inputs (g := g) (m := m) (κ := κ) A μ) : ∀ i, I.spec.k i = 1 := by
  obtain ⟨hp0, htop1, htopk⟩ := I.top
  have key : ∀ i, 0 < I.spec.χ i → I.spec.k i = 1 := by
    intro i hi
    rcases lt_or_ge (I.spec.χ i) 1 with h1 | h1
    · obtain ⟨N, m', ⟨P⟩⟩ := I.block i hi h1
      exact le_antisymm P.multiplicity_one (I.spec.k_pos i)
    · have h2 : I.spec.χ i ≤ I.spec.χ ⟨0, hp0⟩ :=
        I.spec.χ_anti.antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
      have h3 : i = ⟨0, hp0⟩ := I.spec.χ_anti.injective (le_antisymm h2 (htop1 ▸ h1))
      rw [h3]
      exact htopk
  intro i
  rcases lt_trichotomy (I.spec.χ i) 0 with h | h | h
  · rw [← (I.symm i).2]
    exact key _ (by rw [(I.symm i).1]; linarith)
  · exact absurd h (I.nonzero i)
  · exact key i h

/-- The part of `Thm18.StratumInputs` that is an input: the marked cover and the field
`shear` (same statement, tex lines and classification (G)). -/
structure StratumCore (𝔐 : SurfaceModel g κ A) (μ : Measure (unitAreaLocus A)) where
  /-- the marked cover and its geometric structure -/
  G : Cover (g := g) (κ := κ) μ
  /-- (G) Lemma 5.2, estimate (5.2) (tex 1654–1658) -/
  shear : ∃ Cs : ℝ, ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
    ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
        (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
      (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
        (a ⬝ᵥ (G.hodgeG p *ᵥ a))

/-- **The stratum inputs of Theorem 1.10 from their geometric part**: `kzI`, `Λ`, `rates`, `hull`
are constructed. -/
noncomputable def StratumCore.toStratumInputs {𝔐 : SurfaceModel g κ A} (C : StratumCore 𝔐 μ)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hG : ProperMod C.G) (hRS : L57R.RowSplit C.G) (hst : StrictHodge C.G)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) : StratumInputs 𝔐 μ :=
  let J : KZ.Inputs (g := g) (m := m) (κ := κ) A μ :=
    (kzInputsR hg hκ hMET hμ herg C.G hG hRS hst Sp).toInputs hMET hg hκ hμ herg
  StratumInputsR.toStratumInputs hMET hμ
    { G := C.G
      kzI := J
      Λ := fun l => topSum Sp.χ Sp.k (l + 1) - 1
      Λ_eq := fun _ => rfl
      bspec := bSpectrum_of_chartSpectrum hMET hμ C.G Sp (k_eq_one J)
        (J.top.imp fun _ h => h.1) (fun i => (J.symm i).1) _
        (fun l => by
          show topSum Sp.χ Sp.k (l + 1) - 1 = _
          rw [show Sp.k = fun _ => 1 from funext (k_eq_one J), topSum_one])
        (hodgeFramesProper C.G hG hRS Sp) finSumFinEquiv (fun _ => rfl)
      hull := EFW18.hull_balanced hg hκ μ hμ herg C.G
      shear := C.shear
      complete_of := Thm18.Sat8.complete_of C.G hG
      R_cont := Thm18.Sat8.R_cont C.G
      lift_R := fun _ hw => Sat10Top.lift_R C.G hμ hw }

end Sat7
end RationalBilliards
