/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.PointsInCharts

/-!
# A cover of an orbit closure with globally defined period rows

Paper v14, tex 753–777, 2184–2204: the marked cover `M̃` of the orbit closure, "a connected marked
covering with globally defined period rows".  The construction of the paper's `M`
(`OrbitClosure/Branches.lean`, `OrbitClosure/Space.lean`) uses of it the topology, the projection to
the level cover, the action of `SL(2, ℝ)`, the deck group and the period rows, and nothing from
Hodge theory.  Here:

* (D) `DevCover μ`: these data;
* `DevCover.ofMarked`: the marked cover constructed in `MarkedCover/Construction.lean` is one, no
  cited theorem is used;
* `DevCover.ofCover`: the marked cover with its Hodge data (`Thm18.Cover`) is one;
* `exists_devCover`: every affine measure whose support is the closure of an orbit has one that is
  proper over the support modulo its deck group.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat22M

open Moduli Thm18

/-- (D) a vector space `ℝ^dV` with a bilinear form: the row tangent space `V` with the pull-back of
the intersection form (tex 768–777) -/
structure RowSpace where
  dV : ℕ
  Ωf : (Fin dV → ℝ) →ₗ[ℝ] (Fin dV → ℝ) →ₗ[ℝ] ℝ

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- (D) **a cover `M̃` of `M = supp μ` with globally defined period rows** (tex 753–777, 2184–2204),
without Hodge data.  Each field is one of `Sat13.MarkedCover` or follows from its fields. -/
structure DevCover [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A)) where
  /-- (D) the row tangent space with the form `Ω` (tex 768–777) -/
  V : RowSpace
  /-- (D) the space `M̃` -/
  Mt : Type
  [topMt : TopologicalSpace Mt]
  [t2Mt : T2Space Mt]
  [scMt : SecondCountableTopology Mt]
  [actMt : MulAction SL(2, ℝ) Mt]
  act_cont : Continuous fun q : SL(2, ℝ) × Mt => q.1 • q.2
  /-- (D) the projection to the level cover, onto the support of `μ` -/
  pr : Mt → unitAreaLocus A
  pr_cont : Continuous pr
  pr_mem : ∀ p, pr p ∈ μ.support
  pr_surj : ∀ x ∈ μ.support, ∃ p, pr p = x
  pr_smul : ∀ (h : SL(2, ℝ)) (p : Mt), pr (h • p) = h • pr p
  /-- (D) the deck group (tex 2187) -/
  Γ : Type
  [grpΓ : Group Γ]
  [actΓ : MulAction Γ Mt]
  deck_cont : ∀ γ : Γ, Continuous fun p : Mt => γ • p
  pr_deck : ∀ (γ : Γ) (p : Mt), pr (γ • p) = pr p
  /-- (D) the developed rows (tex 2202–2203) -/
  dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)
  /-- "Unit area means `Ω(x, y) = 1`" (tex 777) -/
  dev_area : ∀ p, V.Ωf (dev p).1 (dev p).2 = 1
  /-- "`M` is locally the set of pairs of rows in `V`" (tex 768–769) -/
  dev_local : IsLocalHomeomorph fun p : Mt =>
    (⟨dev p, dev_area p⟩ : {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1})
  /-- "Local charts below are restrictions of conical period charts" (tex 2187–2188) -/
  chart : ∀ p : Mt, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ((pr p : X)) ∈ e.source →
    ∃ ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      ∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)

attribute [instance] DevCover.topMt DevCover.t2Mt DevCover.scMt DevCover.actMt DevCover.grpΓ
  DevCover.actΓ

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

namespace DevCover

variable (G : DevCover (g := g) (κ := κ) μ)

/-- (D) `M̃ → M` is proper modulo deck transformations (tex 1006–1007) -/
def ProperMod : Prop :=
  ∀ K : Set (unitAreaLocus A), IsCompact K →
    ∃ L : Set G.Mt, IsCompact L ∧ ∀ p : G.Mt, G.pr p ∈ K → ∃ γ : G.Γ, γ • p ∈ L

lemma dev_cont : Continuous G.dev := continuous_subtypeVal.comp G.dev_local.continuous

lemma continuous_smul_const (h : SL(2, ℝ)) : Continuous fun p : G.Mt => h • p :=
  G.act_cont.comp (continuous_const.prodMk continuous_id)

instance : ContinuousConstSMul G.Γ G.Mt := ⟨G.deck_cont⟩

instance : ContinuousConstSMul SL(2, ℝ) G.Mt := ⟨G.continuous_smul_const⟩

/-- the cover is locally compact -/
theorem locallyCompactSpace_Mt : LocallyCompactSpace G.Mt := by
  let P : Set ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) := {q | G.V.Ωf q.1 q.2 = 1}
  have hc : Continuous fun q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) => G.V.Ωf q.1 q.2 := by
    have h1 : Continuous fun v : Fin G.V.dV → ℝ => (G.V.Ωf v).toContinuousLinearMap :=
      ((LinearMap.toContinuousLinearMap :
        ((Fin G.V.dV → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ G.V.Ωf).continuous_of_finiteDimensional
    exact (h1.comp continuous_fst).clm_apply continuous_snd
  have hcl : IsClosed P := isClosed_eq hc continuous_const
  have : LocallyCompactSpace P := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let C : ChartedSpace P G.Mt :=
    { atlas := univ
      chartAt := fun p => (G.dev_local p).choose
      mem_chart_source := fun p => (G.dev_local p).choose_spec.1
      chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyCompactSpace P G.Mt

/-- the projection is locally injective -/
theorem pr_injPatch (p : G.Mt) : ∃ U : Set G.Mt, IsOpen U ∧ p ∈ U ∧ InjOn G.pr U := by
  obtain ⟨ι, hι, hev⟩ := G.chart p (chartAt _ (G.pr p : X)) (chart_mem_atlas _ _)
    (mem_chart_source _ _)
  obtain ⟨V, hVs, hVo, hpV⟩ := mem_nhds_iff.1 hev
  obtain ⟨e, hpe, he⟩ := G.dev_local p
  refine ⟨V ∩ e.source, hVo.inter e.open_source, ⟨hpV, hpe⟩, fun q hq q' hq' h => ?_⟩
  have h1 := hVs hq.1
  have h2 := hVs hq'.1
  simp only [mem_ofPred_eq] at h1 h2
  rw [h, h2, Prod.mk.injEq] at h1
  refine e.injOn hq.2 hq'.2 ?_
  rw [← he]
  exact Subtype.ext (Prod.ext (hι h1.1).symm (hι h1.2).symm)

/-- the developing map is locally injective -/
theorem isLocallyInjective_dev : IsLocallyInjective G.dev := by
  refine isLocallyInjective_iff_nhds.2 fun p => ?_
  obtain ⟨E, hE, hdE⟩ := G.dev_local p
  refine ⟨E.source, E.open_source.mem_nhds hE, fun q hq q' hq' h => E.injOn hq hq' ?_⟩
  rw [← hdE]
  exact Subtype.ext h

/-- (D) the constructed marked cover -/
noncomputable def ofMarked (C : Sat13.MarkedCover (g := g) (κ := κ) μ) :
    DevCover (g := g) (κ := κ) μ where
  V := ⟨C.V₀.dV, C.V₀.Ωf⟩
  Mt := C.Mt
  act_cont := C.act_cont
  pr := C.pr
  pr_cont := C.pr_cont
  pr_mem := C.pr_mem
  pr_surj := C.pr_surj
  pr_smul := C.pr_smul
  Γ := C.Γ
  deck_cont := C.deck_cont
  pr_deck := C.pr_deck
  dev := C.dev
  dev_area := Sat19Br.area C
  dev_local := Sat19Br.locHom C
  chart p e he hp := (C.chart p e he hp).imp fun _ h => ⟨h.1, h.2.1⟩

/-- (D) the marked cover with Hodge data, without these data -/
noncomputable def ofCover (G : Cover (g := g) (κ := κ) μ) : DevCover (g := g) (κ := κ) μ where
  V := ⟨G.V.dV, G.V.Ωf⟩
  Mt := G.Mt
  act_cont := G.act_cont
  pr := G.pr
  pr_cont := G.pr_cont
  pr_mem := G.pr_mem
  pr_surj := G.pr_surj
  pr_smul := G.pr_smul
  Γ := G.Γ
  deck_cont := G.deck_cont
  pr_deck := G.pr_deck
  dev := G.dev
  dev_area := G.dev_area
  dev_local := G.dev_local
  chart p e he hp := (G.chart p e he hp).imp fun _ h => ⟨h.1, h.2.1⟩

end DevCover

/-- **every affine measure whose support is the closure of one orbit has a cover with period rows
that is proper over the support modulo its deck group** (tex 753–777, 985–1012, 2184–2204) -/
theorem exists_devCover (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (x₀ : unitAreaLocus A)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) :
    ∃ G : DevCover (g := g) (κ := κ) μ, G.ProperMod := by
  obtain ⟨C⟩ := Sat19Com.exists_covDat (Sat19Com.mkData 𝔐) hμ x₀ hsupp
  exact ⟨DevCover.ofMarked C.mc, fun K hK => Sat19Com.markedCover_proper (E := Sat19Com.KD g m) C.H
    C.hW C.L (Sat19Com.isLocallyConstant_kD _) (Sat19Com.kD_smul _) C.p₀ C.hsupp K hK⟩

end Sat22M
end RationalBilliards
