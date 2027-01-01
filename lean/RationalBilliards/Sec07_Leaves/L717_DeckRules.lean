/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.DeckActionOnFrames
import RationalBilliards.Sec07_Leaves.StageDataBorel

/-!
# Lemma 7.17: the deck rules of the stage data from the deck rule of the frames

"By Lemma 7.10 the spaces `W`, `W⁺` and the splitting of `W⁺/W` are common to the regular centers
over the normalized component" (tex 2675–2678): `hW_he_of_frameDeck` gives this for the frames of a
stage from the action of the deck matrices on them.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat6L717

open Dynamics Moduli GeomCoords StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- the free directions at the origin of the coset and at the centre span the same space -/
lemma range_Mw_Zs {D₀ : I.CoordData dw dq} (hA : ∀ q, D₀.A (Z0 I q) = D₀.A q) {p : I.G.Mt}
    (hp : NFrame D₀ p) :
    LinearMap.range (Mw D₀ (Zs D₀ p)).mulVecLin = LinearMap.range (Mw D₀ p).mulVecLin := by
  have hAZ : D₀.A (Zs D₀ p) = D₀.A p := by rw [D₀.const_A _ _ hp.comp_Zs, hA]
  have hy : (I.G.dev (Zs D₀ p)).2 = Real.exp (-nrm I p) • (I.G.dev p).2 := by
    rw [hp.dev_Zs]
    show (I.G.dev (Z0 I p)).2 = _
    rw [dev_Z0]
  rw [range_Mw, range_Mw, hAZ, hy]
  apply le_antisymm
  · refine Submodule.span_le.2 (insert_subset ?_ fun v hv =>
      Submodule.subset_span (mem_insert_of_mem _ hv))
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _))
  · refine Submodule.span_le.2 (insert_subset ?_ fun v hv =>
      Submodule.subset_span (mem_insert_of_mem _ hv))
    have h := Submodule.smul_mem _ (Real.exp (nrm I p)) (Submodule.subset_span (R := ℝ)
      (mem_insert (Real.exp (-nrm I p) • (I.G.dev p).2) (Set.range (D₀.A p).transpose)))
    rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h

/-- **The fields `hW`, `he` of the Lemma 7.17 bundles from `FrameDeck`** (tex 2675-2678). -/
theorem hW_he_of_frameDeck {D₀ : I.CoordData dw dq} (hA : ∀ q, D₀.A (Z0 I q) = D₀.A q)
    (he' : ∀ q, D₀.e (Z0 I q) = D₀.e q) {η : Measure (unitAreaLocus A)}
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame D₀ p)
    (hD : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧
      ShortDirBoxes.FrameDeck D₀ p γ lam) :
    (∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D₀ (Zs D₀ p) *ᵥ u) = Mw D₀ (Zs D₀ (γ • p)) *ᵥ u') ∧
    ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ (D₀.e (Zs D₀ p)) =
        a • D₀.e (Zs D₀ (γ • p)) + Mw D₀ (Zs D₀ (γ • p)) *ᵥ ue := by
  have hez : ∀ q, NFrame D₀ q → D₀.e (Zs D₀ q) = D₀.e q := fun q hq => by
    rw [D₀.const_e _ _ hq.comp_Zs, he']
  refine ⟨fun γ => ?_, fun γ => ?_⟩
  · filter_upwards [hF, I.ae_deck_of_ae η γ hF, hD γ] with p h1 h2 ⟨lam, _, h3, _⟩ u
    have h4 : Mw D₀ (Zs D₀ p) *ᵥ u ∈ LinearMap.range (Mw D₀ p).mulVecLin :=
      range_Mw_Zs hA h1 ▸ ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := h4
    obtain ⟨u', hu'⟩ := range_Mw_Zs hA h2 ▸ h3 w
    exact ⟨u', by rw [← hw]; exact hu'.symm⟩
  · filter_upwards [hF, I.ae_deck_of_ae η γ hF, hD γ] with p h1 h2 ⟨lam, h0, _, h3⟩
    obtain ⟨u', hu'⟩ := range_Mw_Zs hA h2 ▸ h3
    refine ⟨lam, h0, u', ?_⟩
    rw [hez p h1, hez _ h2]
    have h4 : Mw D₀ (Zs D₀ (γ • p)) *ᵥ u' = I.G.ρ γ (D₀.e p) - lam • D₀.e (γ • p) := hu'
    rw [h4, add_sub_cancel]

section Stages

open FlatGr CanonStage CanonData CanonStageData CanonPlanes CaseQFree CD2

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {η : Measure (unitAreaLocus A)}

/-- the deck rules for data of a positive stage read at the normalized component -/
theorem hW_he_posQ {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    (hs : Module.finrank ℝ (I.relStab η) = s) {D₀ : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D₀)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p))
    (hA : ∀ q, D₀.A (Z0 I q) = D₀.A q) (he' : ∀ q, D₀.e (Z0 I q) = D₀.e q)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame D₀ p) :
    (∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D₀ (Zs D₀ p) *ᵥ u) = Mw D₀ (Zs D₀ (γ • p)) *ᵥ u') ∧
    ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (s + ℓ + 1) → ℝ,
      I.G.ρ γ (D₀.e (Zs D₀ p)) =
        a • D₀.e (Zs D₀ (γ • p)) + Mw D₀ (Zs D₀ (γ • p)) *ᵥ ue :=
  hW_he_of_frameDeck hA he' hF fun γ =>
    Top34.ae_frameDeck_pos (D := withQ D₀ (I.ιQr η s)) FI Fl Kc Γm Γp hℓ hs
      ⟨rfl, coordProps_withQ _ hD.2⟩ hbase γ

/-- the deck rules for data of a negative stage read at the normalized component -/
theorem hW_he_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {D₀ : I.CoordData (I.dwn k) 0} (hD : I.NegData FI Kc Γm Γp Fl k η D₀)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p))
    (hA : ∀ q, D₀.A (Z0 I q) = D₀.A q) (he' : ∀ q, D₀.e (Z0 I q) = D₀.e q)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame D₀ p) :
    (∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D₀ (Zs D₀ p) *ᵥ u) = Mw D₀ (Zs D₀ (γ • p)) *ᵥ u') ∧
    ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (I.dwn k + 1) → ℝ,
      I.G.ρ γ (D₀.e (Zs D₀ p)) =
        a • D₀.e (Zs D₀ (γ • p)) + Mw D₀ (Zs D₀ (γ • p)) *ᵥ ue :=
  hW_he_of_frameDeck hA he' hF fun γ => Top34.ae_frameDeck_neg FI Fl Kc Γm Γp hk1 hkn hD hbase γ

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ)
  [IsFiniteMeasure ρ] (GD : GeomData I) (hFl : ∀ k hk, Measurable (Fl k hk))

/-- the canonical positive data are read at the normalized component -/
lemma DposC_Z0 (s ℓ : ℕ) (η : Measure (unitAreaLocus A)) (q : I.G.Mt) :
    ((DposC I7 ρ GD FI Fl hFl s ℓ).D η).A (Z0 I q) = ((DposC I7 ρ GD FI Fl hFl s ℓ).D η).A q ∧
      ((DposC I7 ρ GD FI Fl hFl s ℓ).D η).e (Z0 I q) =
        ((DposC I7 ρ GD FI Fl hFl s ℓ).D η).e q := by
  constructor <;> simp only [DposC, pcoordOf, coordOfProj, ofCn, cn_Z0]

/-- the canonical negative data are read at the normalized component -/
lemma DnegC_Z0 (k : ℕ) (η : Measure (unitAreaLocus A)) (q : I.G.Mt) :
    ((Top38D.DnegC I7 GD FI Fl hFl k).D η).A (Z0 I q) =
        ((Top38D.DnegC I7 GD FI Fl hFl k).D η).A q ∧
      ((Top38D.DnegC I7 GD FI Fl hFl k).D η).e (Z0 I q) =
        ((Top38D.DnegC I7 GD FI Fl hFl k).D η).e q := by
  constructor <;> simp only [Top38D.DnegC, pcoordOf, coordOfProj, ofCn, cn_Z0]

end Stages

end Sat6L717
end Thm18
end RationalBilliards
