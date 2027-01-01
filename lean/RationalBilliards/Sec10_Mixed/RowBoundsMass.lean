/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.TerminalTruncations
import RationalBilliards.Sec10_Mixed.GrowthAtRows

/-!
# The bounds of the rows of the mixed case cost little mass

`exists_liftBd_mass`: off mass `ε` at every visit the lifts, slopes and rows of the mixed stage are
bounded (tex 4111–4117, 4140–4150).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover Thm18.Cover.FlatBundle RelFlat
  MixedCase StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly
  StageMixRelV9 Sat8Depth Sat10Mix Sat13Mix LabelMeas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **The compact restrictions of the rows hold off mass `ε` at every visit** (tex 913-914,
4140-4142), from the hypotheses of the top theorem -/
theorem exists_liftBd_mass [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (GD : GeomData I)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (hℓn : ℓ < (I.G.V.N - 2) / 2)
    (hFl : ∀ k hk, Measurable (Fl k hk)) {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) (hL : StratumDisc2.LabelData ν lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.r - s) → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSr : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hF : ∀ᵐ ω ∂ν, FlagT I FI Fl hl ω)
    (hc : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (L : Set I.G.Mt) (Ct : TermNum), IsCompact L ∧ ∀ j : ℕ, ν {ω | lab ω ∈ S ∧
      ¬ LiftBd I FI Fl hl hd lab Pc.D (DmL Pc.D lq hlq Bq) L Ct j ω} ≤ ε := by
  obtain ⟨L, hLc, hLm⟩ := exists_lifts_compact hg hκ x₀ I GD ν hgood hheight
    (ENNReal.half_pos hε.ne')
  obtain ⟨Cf, Cv, hCf, -, hm⟩ := exists_termCut_mass I FI Fl Kc Γm Γp hl hℓ hℓn hFl hd ν hlab hL Pc
    hPc lq hlq Bq hSm hSr hF hc (ENNReal.half_pos hε.ne')
  refine ⟨L, ⟨Cf, Cv, hCf⟩, hLc, fun j => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (hLm j) hm).trans (ENNReal.add_halves ε).le))
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨-, h1, h2⟩ := not_not.1 hcon.1
  exact hω.2 ⟨h1, h2, by_contra fun h => hcon.2 ⟨hω.1, h⟩⟩

end Sat15Mix
end RationalBilliards
