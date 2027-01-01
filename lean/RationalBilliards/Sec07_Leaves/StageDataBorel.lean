/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.CanonicalPlanesOfStages
import RationalBilliards.Sec07_Leaves.StageDataMeasurable

/-!
# The canonical stage data are Borel in the label

The canonical coordinate data of the positive stages (`posStageData_DposC`) and of the negative
stages (`negStageData_DnegC`) are Borel functions of the label and constant on the normalized
components, as Section 8 needs.
-/

open MeasureTheory Set Filter
open scoped Matrix MatrixGroups ENNReal

namespace RationalBilliards
namespace Thm18
namespace Top38D

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes MeasFrames

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

section Positive

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ)
  [IsFiniteMeasure ρ]

/-- **The Borel frames read at almost every label, for the law of the labels**
(`CanonPlanes.ae_SfrC` with `ν.map lab` in place of `ν`): for almost every label `η` (codes
distributed by `ρ = (code ∘ lab)_* ν`), `η` is a probability measure and the Borel frames frame
`S(η)` and a complement of it in `K`. -/
theorem ae_map_SfrC {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z)) :
    ∀ᵐ η ∂(ν.map lab), IsProbabilityMeasure η ∧
      ∀ s, Module.finrank ℝ (I.relStab η) = s →
      (LinearMap.range (SfrC I7 ρ s η).mulVecLin = I.relStab η ∧
        Function.Injective (SfrC I7 ρ s η).mulVec) ∧
      (Function.Injective (ιQC I7 ρ s η).mulVec ∧
        (∀ c, ιQC I7 ρ s η *ᵥ c ∈ I.G.V.K) ∧
        LinearMap.range (ιQC I7 ρ s η).mulVecLin ⊓ I.relStab η = ⊥) := by
  have hc : Measurable (codeL I) := measurable_codeL (I := I)
  have e : ν.map (fun z => codeL I (lab z)) = (ν.map lab).map (codeL I) :=
    (Measure.map_map hc hlab).symm
  obtain rfl : ρ = (ν.map lab).map (codeL I) := hρ.trans e
  have h1 := ae_frM (S := fun x => I.relStab (decT I x)) (measurableSet_relStab_decT I7)
    ((ν.map lab).map (codeL I))
  have h2 := ae_cfrM (S := fun x => I.relStab (decT I x)) (measurableSet_relStab_decT I7)
    ((ν.map lab).map (codeL I)) I.G.V.K
  have hPm : ∀ᵐ η ∂(ν.map lab), η univ = 1 := by
    have hm : MeasurableSet {η : Measure (unitAreaLocus A) | η univ = 1} :=
      (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
    exact (ae_map_iff hlab.aemeasurable hm).2 (hP.mono fun z hz => hz.measure_univ)
  filter_upwards [ae_of_ae_map hc.aemeasurable h1, ae_of_ae_map hc.aemeasurable h2, hPm]
    with η hz1 hz2 hη1
  have hPη : IsProbabilityMeasure η := ⟨hη1⟩
  refine ⟨hPη, fun s hs => ?_⟩
  have he : decT I (codeL I η) = η := decT_codeL (I := I) η
  have hs' : Module.finrank ℝ (I.relStab (decT I (codeL I η))) = s := by rw [he]; exact hs
  obtain ⟨h1, h2⟩ := hz1 s hs'
  obtain ⟨h3, h4, h5⟩ := hz2 _ (I.relStab_le_K _) (by rw [I.finrank_K, hs'])
  rw [he] at h1 h5
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

variable (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

/-- **`CanonPlanes.DposC` is stage data of the positive stage `ℓ`** (`PosStageData`: frame-free
coordinate data of the paper at almost every label, for the law of the labels).  The proof is that
of `CanonPlanes.posDataQ_DposC` at one label.  Hypotheses: `hRd` (G: `DiagCharts`); `hgap` (Theorem
3.1); `hlab`, `hP`, `hρ` (D: labels, probability measures a.s., `ρ` the law of the label codes);
`hgoodL` (the reading predicate and Lemma 7.2 for almost every label, `ae_map_goodLabels`); `hℓ`
(D). -/
theorem posStageData_DposC (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hgoodL : ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    PosStageData FI Fl Kc Γm Γp ν lab s ℓ (DposC I7 ρ GD FI Fl hFl s ℓ).D := by
  have hR := FlagFlow.hR_of_hRd I hRd
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  unfold PosStageData
  filter_upwards [ae_map_SfrC I7 ρ hlab hρ hP, hgoodL] with η hη hg hs
  obtain ⟨hPη, hz⟩ := hη
  obtain ⟨-, hRc⟩ := hg
  have hRz : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := hRc.mono fun _ h => h.1
  have hcz : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC :=
    hRc.mono fun _ h => h.2
  obtain ⟨⟨hSr, hSi⟩, hQ⟩ := hz s hs
  have : IsFiniteMeasure (id η) := by change IsFiniteMeasure η; infer_instance
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp η hRz hcz
  have hGae : ∀ᵐ q ∂(I.G.lift η), q ∈ G := ae_iff.2 hG0
  have hr : ∀ k p, LinearMap.range (WposFC I7 ρ FI Fl s k (η, p)).mulVecLin =
      LinearMap.range (I.WposF FI Fl η s k p).mulVecLin := fun k p => by
    rw [WposFC, range_WposG, hSr, I.range_WposF FI Fl hs]
  have hfC : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G,
      0 < gramDet (WposFC I7 ρ FI Fl s k (η, q)) := fun k hk q hq =>
    I.gramDet_WposG_pos FI Fl hSr hSi hk (hG q hq).1.1.1
  have hfP : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl η s k q) :=
    fun k hk q hq => gramDet_pos_of_range_eq (hfC k hk q hq) (hr k q)
  have he : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, projOf (WposFC I7 ρ FI Fl s k (η, q)) =
      projOf (I.WposF FI Fl η s k q) := fun k hk q hq =>
    projI_eq_of_range_eq (hfC k hk q hq).ne' (hfP k hk q hq).ne' (hr k q)
  refine ⟨qFrame_of_spec hQ, coordProps_pcoordOf (L := id) I7 GD measurable_id
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s (ℓ + 1)))
    (measurable_ιQC I7 ρ s) η hGm hG0 ?_ ?_ ?_ ?_ ?_
    (ae_gEpos_mem FI Fl Kc Γm Γp I7 hR hgap η hRz hs hℓ)⟩
  · intro q hq q' hq' hcn
    rw [he ℓ (by omega) q hq, he ℓ (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP ℓ (by omega) q hq).ne' (hfP ℓ (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs ℓ q, I.range_WposF FI Fl hs ℓ q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ) hℓ.le (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq q' hq' hcn
    rw [he (ℓ + 1) (by omega) q hq, he (ℓ + 1) (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP (ℓ + 1) (by omega) q hq).ne'
      (hfP (ℓ + 1) (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs (ℓ + 1) q, I.range_WposF FI Fl hs (ℓ + 1) q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ + 1) hℓ (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq
    exact isOrthProj_projI (hfC ℓ (by omega) q hq).ne'
  · intro q hq
    exact isOrthProj_projI (hfC (ℓ + 1) (by omega) q hq).ne'
  · filter_upwards [hGae] with p hp
    refine ⟨(hG p hp).2.2, he ℓ (by omega) p hp, he (ℓ + 1) (by omega) p hp,
      hfP ℓ (by omega) p hp, hfP (ℓ + 1) (by omega) p hp, ?_, ?_⟩
    · rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))
    · rw [I.range_WposF FI Fl hs, I.range_WposF FI Fl hs]
      exact sup_le_sup_left (I.range_relPl_le FI Fl (hG p hp).1.1.2.1 hℓ) _

end Positive

section Negative

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

/-- **`DnegC`: the canonical negative coordinate data indexed by the labels themselves**
(`CaseParam.PCoord I (Measure _)`: frames constant on components and jointly Borel in
`(η, p)`): at the label `η`, the canonical data (`coordOfProj` of the component projections
`cnProj` over the counting lift of `η`) of the label-free point fields of projections onto
`W_k^- = (ℝy + Ê_k)^{⊥_Ω}` and `W_{k-1}^-` (tex 2492–2499); `Q = 0`.  It is
`CanonPlanes.negFamilyZ` with the labels as parameters. -/
noncomputable def DnegC (k : ℕ) :
    CaseParam.PCoord I (Measure (unitAreaLocus A)) (I.dwn k) 0 :=
  pcoordOf I I7 GD measurable_id (I.dwn k) 0 (fun _ => ptWneg FI Fl (I.dwn k + 1) k)
    (fun _ => ptWneg FI Fl (I.dwn k + 2) (k - 1))
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd)
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd) (fun _ => 0) measurable_const

/-- **`DnegC` is stage data of the negative stage `k`** (`NegStageData`: the paper's coordinate
data at almost every label, for the law of the labels).  The proof is that of
`CanonPlanes.negData_negFamilyZ` at one label.  Hypotheses: `hRd` (G: `DiagCharts`); `hgap`
(Theorem 3.1); `hgoodL` (the reading predicate and Lemma 7.2 for almost every label,
`ae_map_goodLabels`); `1 ≤ k ≤ n` (D). -/
theorem negStageData_DnegC (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hgoodL : ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    NegStageData FI Fl Kc Γm Γp ν lab k (DnegC I7 GD FI Fl hFl k).D := by
  have hR := FlagFlow.hR_of_hRd I hRd
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hdV := I.dV_eq
  have hm1 : I.dwn (j + 1) + 1 + (j + 1 + 1) = I.G.V.dV := by unfold dwn; omega
  have hm2 : I.dwn (j + 1) + 2 + (j + 1) = I.G.V.dV := by unfold dwn; omega
  have hWs : ∀ p, I.G.pr p ∈ I.G.good →
      LinearMap.range (I.WnegF FI Fl (I.dwn (j + 1) + 1) (j + 1) p).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl (j + 1) p).mulVecLin) ∧
        0 < gramDet (I.WnegF FI Fl (I.dwn (j + 1) + 1) (j + 1) p) := fun p hp =>
    I.WnegF_spec FI Fl (by omega) hm1 hp
  have hWps : ∀ p, I.G.pr p ∈ I.G.good →
      LinearMap.range (I.WnegF FI Fl (I.dwn (j + 1) + 2) j p).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl j p).mulVecLin) ∧
        0 < gramDet (I.WnegF FI Fl (I.dwn (j + 1) + 2) j p) := fun p hp =>
    I.WnegF_spec FI Fl (by omega) hm2 hp
  unfold NegStageData
  filter_upwards [hgoodL] with η hg
  obtain ⟨hfin, hRc⟩ := hg
  have hz : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := hRc.mono fun _ h => h.1
  have hc : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC :=
    hRc.mono fun _ h => h.2
  have : IsFiniteMeasure (id η) := hfin
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp η hz hc
  have hGae : ∀ᵐ q ∂(I.G.lift η), q ∈ G := ae_iff.2 hG0
  have hpr : ∀ q ∈ G, I.G.pr q ∈ I.G.good := fun q hq => (hG q hq).1.1.1
  refine coordProps_pcoordOf (L := id) I7 GD measurable_id
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd)
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd) measurable_const η hGm hG0
    ?_ ?_ ?_ ?_ ?_ (ae_gEneg_mem FI Fl Kc Γm Γp I7 hR hgap η hz hk1 hkn)
  · intro q hq q' hq' hcn
    refine projI_eq_of_range_eq (hWs q (hpr q hq)).2.ne' (hWs q' (hpr q' hq')).2.ne' ?_
    rw [(hWs q (hpr q hq)).1, (hWs q' (hpr q' hq')).1,
      range_relPl_eq_of_cn hRd hgap (i := j + 1) hkn (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq q' hq' hcn
    rw [Nat.add_sub_cancel]
    refine projI_eq_of_range_eq (hWps q (hpr q hq)).2.ne' (hWps q' (hpr q' hq')).2.ne' ?_
    rw [(hWps q (hpr q hq)).1, (hWps q' (hpr q' hq')).1,
      range_relPl_eq_of_cn hRd hgap (i := j) (by omega) (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq
    exact isOrthProj_projI (hWs q (hpr q hq)).2.ne'
  · intro q hq
    rw [Nat.add_sub_cancel]
    exact isOrthProj_projI (hWps q (hpr q hq)).2.ne'
  · filter_upwards [hGae] with p hp
    rw [Nat.add_sub_cancel]
    refine ⟨(hG p hp).2.2, rfl, rfl, (hWs p (hpr p hp)).2, (hWps p (hpr p hp)).2, ?_, ?_⟩
    · rw [(hWs p (hpr p hp)).1]
      exact I.dev_snd_mem_omegaPerp FI Fl (j + 1) (hpr p hp)
    · rw [(hWs p (hpr p hp)).1, (hWps p (hpr p hp)).1]
      exact I.omegaPerp_anti (I.range_relPl_le FI Fl (hG p hp).1.1.2.1 (by omega))

end Negative

end Top38D
end Thm18
end RationalBilliards
