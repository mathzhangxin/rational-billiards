/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SectionVolume
import RationalBilliards.Sec07_Leaves.DirectionOrthogonal
import RationalBilliards.Sec07_Leaves.DiscreteStageCoordinates

/-!
# The coordinate data of the mixed stage

`Sat14.DlMix`: the frames and the unit vector `z₀`, "with an orientation fixed measurably by `η`"
(tex 4111–4112), as measurable functions of the label; `DlMix_spec`: they are the paper's data at
almost every label of every visit.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat14

open Dynamics Moduli Thm18 Thm18.StratumInputs CaseParam Sat8Rel Thm18.BoxFlow Sat10Mix
open CanonStage CanonData GeomCoords FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes
open MeasFrames Sat12Mix Sat13Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

/-- (D) **the coordinate data of the mixed stage**: `Sat13Disc.DlPos` for the mixture of the earlier
laws of `ν`, so that they are the paper's data at the labels of all visits -/
noncomputable abbrev DlMix (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (s ℓ : ℕ) :
    CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s) :=
  Sat13Disc.DlPos I7 GD FI Fl hFl (mixEarlier ν) lab s ℓ

/-- **They are the paper's data at almost every label of every visit** (tex 2466–2482, 4103,
4113–4114), for the named family -/
theorem DlMix_spec {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (Kc : ℕ → Set (unitAreaLocus A))
    (Γm Γp : ℕ → ℝ) {s ℓ : ℕ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ
        (DlMix I7 GD FI Fl hFl ν lab s ℓ).D ∧
      (∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s →
        OrthQ I η ((DlMix I7 GD FI Fl hFl ν lab s ℓ).D η)) ∧
      (∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s →
        OrthE I η ((DlMix I7 GD FI Fl hFl ν lab s ℓ).D η)) ∧
      ∀ η p, eucl (((DlMix I7 GD FI Fl hFl ν lab s ℓ).D η).e p) ≤ 2 := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hP : ∀ᵐ z ∂(mixEarlier ν), IsProbabilityMeasure (lab z) :=
    ae_mixEarlier_iff.2 fun j => (hlabE j).2.mono fun _ h => h.1
  have hgl : ∀ᵐ η ∂((mixEarlier ν).map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC := by
    refine (ae_map_mixEarlier_iff (hlabE 0).1).2 fun j => ?_
    exact Top38D.ae_map_goodLabels (hlabE j).1 (bind_earlier hU hlabE j)
      ((hlabE j).2.mono fun _ h => by have := h.1; infer_instance)
      ((hRν j).and (ae_complete_earlier ν hνC j))
  exact ⟨Top38D.posStageData_DposC I7 _ GD FI Fl hFl Kc Γm Γp hRd hgap (hlabE 0).1 rfl hP hgl hℓ,
    orthQ_DposC I7 _ GD FI Fl hFl (hlabE 0).1 rfl hP s ℓ,
    orthE_DposC I7 _ GD FI Fl hFl Kc Γm Γp hRd hgap (hlabE 0).1 rfl hP hgl hℓ,
    eucl_e_DposC_le I7 _ GD FI Fl hFl s ℓ⟩

end Sat14
end RationalBilliards
