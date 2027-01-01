/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.SurfacesWithoutNames
import RationalBilliards.MarkedCover.DeckGroups

/-!
# The facts about the level cover that transport the results of [EMM15]

`SurfaceModel.CoverFacts` is the hypothesis under which the results of [EMM15] on the stratum are
read on the level cover (`Axioms/External.lean`).  Here it is proved for every finite normal level
cover (`SurfaceModel.CoverFacts.ofGeom`; tex 752–756, 985–990).

The stratum of the paper, whose zeros have no names, is a quotient of the stratum with labelled
zeros by a finite group of relabellings (`Sat21.relabel`, `Sat21.deckQuotient_forget`).  Both
quotient maps are open, so `SL(2, ℝ)` acts continuously on the two strata
(`Sat21.continuousSMul_stratum`, `Sat21.continuousSMul_uStr`).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Dynamics
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Moduli Sat20U CoverLifts

section Quotient

variable {Y U : Type*} [TopologicalSpace Y] [TopologicalSpace U] [MulAction SL(2, ℝ) Y]
  [MulAction SL(2, ℝ) U] {q : Y → U}

/-- a continuous action passes to an open quotient -/
theorem continuousSMul_of_isOpenQuotientMap [ContinuousSMul SL(2, ℝ) Y] (hq : IsOpenQuotientMap q)
    (hqe : ∀ (h : SL(2, ℝ)) (y : Y), q (h • y) = h • q y) : ContinuousSMul SL(2, ℝ) U := by
  refine ⟨((IsOpenQuotientMap.id (X := SL(2, ℝ))).prodMap hq).isQuotientMap.continuous_iff.2 ?_⟩
  exact (hq.continuous.comp continuous_smul).congr fun p => hqe p.1 p.2

omit [MulAction SL(2, ℝ) U] in
/-- a finite deck quotient is an open map -/
theorem isOpenQuotientMap_deck {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ Y]
    (D : DeckQuotient q Γ) : IsOpenQuotientMap q :=
  ⟨D.isQuotientMap.surjective, D.isQuotientMap.continuous, fun _ hs => D.isOpen_image hs⟩

omit [MulAction SL(2, ℝ) Y] [MulAction SL(2, ℝ) U] in
/-- a proper open quotient of a Polish locally compact space is Polish -/
theorem polishSpace_of_quotient [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (hq : IsOpenQuotientMap q) (hp : IsProperMap q) : PolishSpace U := by
  have := t2Space_of_isProperMap hp hq.surjective
  have := hq.secondCountableTopology
  have : WeaklyLocallyCompactSpace U := ⟨fun u => by
    obtain ⟨y, rfl⟩ := hq.surjective u
    obtain ⟨K, hK, hy⟩ := exists_compact_mem_nhds y
    exact ⟨q '' K, hK.image hq.continuous, hq.isOpenMap.image_mem_nhds hy⟩⟩
  exact Labels.polishSpace_of_locallyCompact _

end Quotient

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- (D) the relabellings of the zeros that occur in the stratum: the permutations `σ` such that a
surface has a partner under `σ` (then every surface has one, `partner_all`) -/
def relabel (G : 𝔐.CoverGeom) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {σ | ∀ x : unitAreaLocus A, ∃ z : unitAreaLocus A, Partner 𝔐 σ (x : X) (z : X)}
  one_mem' := fun x => ⟨x, pIso_one.2 (SurfaceModel.Equiv.refl 𝔐 (x : X))⟩
  mul_mem' := fun {σ τ} hσ hτ x => by
    obtain ⟨y, hy⟩ := hτ x
    obtain ⟨z, hz⟩ := hσ y
    exact ⟨z, PIso.trans hy hz⟩
  inv_mem' := fun {σ} hσ x => by
    obtain ⟨z, hz⟩ := hσ x
    exact partner_all G hz.symm x

/-- the surface `x` with the zeros relabelled by `σ` -/
noncomputable def relab (G : 𝔐.CoverGeom) (σ : relabel G) (x : unitAreaLocus A) :
    unitAreaLocus A := (σ.2 x).choose

lemma relab_spec (G : 𝔐.CoverGeom) (σ : relabel G) (x : unitAreaLocus A) :
    Partner 𝔐 σ.1 (x : X) (relab G σ x : X) := (σ.2 x).choose_spec

/-- (D) the group of relabellings acts on the stratum with labelled zeros -/
noncomputable instance relabelAction (G : 𝔐.CoverGeom) : MulAction (relabel G) 𝔐.Stratum where
  smul σ := Quotient.map (relab G σ) fun x y hxy =>
    (relab_spec G σ x).unique (PIso.congr_left (relab_spec G σ y) hxy.symm)
  one_smul q := Quotient.inductionOn q fun x => 𝔐.proj_eq_proj_iff.2
    ((relab_spec G 1 x).unique (pIso_one.2 (SurfaceModel.Equiv.refl 𝔐 (x : X))))
  mul_smul σ τ q := Quotient.inductionOn q fun x => 𝔐.proj_eq_proj_iff.2
    ((relab_spec G (σ * τ) x).unique (PIso.trans (relab_spec G τ x) (relab_spec G σ _)))

lemma relabel_smul_proj (G : 𝔐.CoverGeom) {σ : relabel G} {x z : unitAreaLocus A}
    (h : Partner 𝔐 σ.1 (x : X) (z : X)) : σ • 𝔐.proj x = 𝔐.proj z :=
  𝔐.proj_eq_proj_iff.2 ((relab_spec G σ x).unique h)

/-- a relabelling is continuous -/
lemma continuous_relabel (G : 𝔐.CoverGeom) (σ : relabel G) :
    Continuous fun z : 𝔐.Stratum => σ • z := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  rw [𝔐.isQuotientMap_proj.continuous_iff]
  refine continuous_iff_isClosed.2 fun F hF => ?_
  refine IsSeqClosed.isClosed fun x x₀ hx hl => ?_
  obtain ⟨w, φ, -, hw, h0⟩ := partner_tendsto G hl fun n => relab_spec G σ (x n)
  change σ • 𝔐.proj x₀ ∈ F
  rw [relabel_smul_proj G h0]
  exact hF.mem_of_tendsto ((𝔐.continuous_proj.tendsto w).comp hw)
    (Eventually.of_forall fun n => hx (φ n))

/-- **the stratum of the paper is the quotient of the stratum with labelled zeros by a finite group
of relabellings** -/
theorem deckQuotient_forget (G : 𝔐.CoverGeom) : DeckQuotient (forget 𝔐) (relabel G) where
  isQuotientMap := .of_comp 𝔐.continuous_proj (continuous_forget 𝔐) (isQuotientMap_uproj 𝔐)
  continuous_smul := continuous_relabel G
  smul_comm σ h z := by
    obtain ⟨x, rfl⟩ := 𝔐.isQuotientMap_proj.surjective z
    rw [← 𝔐.proj_smul, relabel_smul_proj G
      (x := h • x) (z := h • relab G σ x) ((relab_spec G σ x).smul h),
      relabel_smul_proj G (relab_spec G σ x), ← 𝔐.proj_smul]
  fib z w := by
    obtain ⟨x, rfl⟩ := 𝔐.isQuotientMap_proj.surjective z
    obtain ⟨y, rfl⟩ := 𝔐.isQuotientMap_proj.surjective w
    rw [forget_proj, forget_proj, uproj_eq_iff]
    constructor
    · rintro ⟨σ, h⟩
      exact ⟨⟨σ, fun u => partner_all G h u⟩, relabel_smul_proj G h⟩
    · rintro ⟨σ, h⟩
      rw [relabel_smul_proj G (relab_spec G σ x)] at h
      exact ⟨σ.1, (relab_spec G σ x).congr_right (𝔐.proj_eq_proj_iff.1 h)⟩

/-- the level cover is open over the stratum with labelled zeros -/
theorem isOpenQuotientMap_proj (G : 𝔐.CoverGeom) : IsOpenQuotientMap 𝔐.proj :=
  isOpenQuotientMap_deck G.deckQuotient

/-- **the level cover is open over the stratum** -/
theorem isOpenQuotientMap_uproj (G : 𝔐.CoverGeom) : IsOpenQuotientMap (uproj 𝔐) :=
  (isOpenQuotientMap_deck (deckQuotient_forget G)).comp (isOpenQuotientMap_proj G)

/-- `SL(2, ℝ)` acts continuously on the stratum with labelled zeros -/
theorem continuousSMul_stratum (G : 𝔐.CoverGeom) : ContinuousSMul SL(2, ℝ) 𝔐.Stratum :=
  continuousSMul_of_isOpenQuotientMap (isOpenQuotientMap_proj G) 𝔐.proj_smul

/-- `SL(2, ℝ)` acts continuously on the stratum -/
theorem continuousSMul_uStr (G : 𝔐.CoverGeom) : ContinuousSMul SL(2, ℝ) (UStr 𝔐) :=
  continuousSMul_of_isOpenQuotientMap (isOpenQuotientMap_uproj G) (uproj_smul 𝔐)

include hS in
lemma locallyCompactSpace_unitAreaLocus : LocallyCompactSpace (unitAreaLocus A) :=
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- the stratum with labelled zeros is a Polish space -/
theorem polishSpace_stratum (G : 𝔐.CoverGeom) : PolishSpace 𝔐.Stratum :=
  have := locallyCompactSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  polishSpace_of_quotient (isOpenQuotientMap_proj G) G.deckQuotient.isProperMap

/-- the horocycle flow lies in `P` -/
lemma uSL_mem_upperTriangular (s : ℝ) : SL2.uSL s ∈ SL2.upperTriangular :=
  ErgodicDecompositionP.horocycleSubgroup_le_upperTriangular (uSL_mem_horocycleSubgroup s)

/-- **Lifting `SL(2, ℝ)`-invariance from the stratum to the stratum with labelled zeros**: the image
of a `P`-invariant probability measure of the cover is `SL(2, ℝ)`-invariant upstairs if it is so
downstairs -/
theorem smulInvariant_of_forget (G : 𝔐.CoverGeom) {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η]
    (hP : SMulInvariantMeasure SL2.upperTriangular (unitAreaLocus A) η)
    (hSL : SMulInvariantMeasure SL(2, ℝ) (UStr 𝔐) (η.map (uproj 𝔐))) :
    SMulInvariantMeasure SL(2, ℝ) 𝔐.Stratum (η.map 𝔐.proj) := by
  classical
  have := polishSpace_stratum G
  have := continuousSMul_stratum G
  have : Fintype (relabel G) := Fintype.ofFinite _
  have hp := 𝔐.measurable_proj
  have : IsProbabilityMeasure (η.map 𝔐.proj) := inferInstance
  have hm : (η.map 𝔐.proj).map (forget 𝔐) = η.map (uproj 𝔐) := by
    rw [Measure.map_map (continuous_forget 𝔐).measurable hp]
    rfl
  refine smulInvariant_of_horo (deckQuotient_forget G) (forget_smul 𝔐)
    (fun h => (continuous_const_smul h).measurable) (fun s => ?_) fun h => ?_
  · have hs : Measurable fun x : unitAreaLocus A => SL2.uSL s • x := measurable_const_smul _
    rw [Measure.map_map (𝔐.measurable_const_smul_stratum _) hp]
    have e : (fun z : 𝔐.Stratum => SL2.uSL s • z) ∘ 𝔐.proj = 𝔐.proj ∘ fun x => SL2.uSL s • x := rfl
    rw [e, ← Measure.map_map hp hs]
    exact congrArg (Measure.map 𝔐.proj) (measurePreserving_smul
      (⟨SL2.uSL s, uSL_mem_upperTriangular s⟩ : SL2.upperTriangular) η).map_eq
  · rw [hm]
    exact (measurePreserving_smul h (η.map (uproj 𝔐))).map_eq

end Sat21

namespace SurfaceModel

open Dynamics Moduli CoverLifts

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- **`CoverFacts` from the geometry of the level cover.**  The five facts are proved from
`CoverGeom`: properness from the finite deck group and the continuity of the relabellings
(`Sat21.isProperMap_uproj`); the three lifting
statements by the dynamics and measure theory of `smulInvariant_of_horo`,
`exists_eq_map_deck_of_ergodic`, `exists_support_map_deck_eq_orbitClosure`; uniqueness from
`affine_ac` and ergodicity (the hypothesis "same image" of `lift_unique` is not needed).  The
`SL(2, ℝ)`-invariance is lifted in two steps, first to the stratum with labelled zeros, for the
finite group of relabellings, and then to the cover, for the deck group. -/
theorem CoverFacts.ofGeom (G : 𝔐.CoverGeom) : 𝔐.CoverFacts := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have D := G.deckQuotient
  have hpe : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A), 𝔐.proj (h • x) = h • 𝔐.proj x :=
    𝔐.proj_smul
  have : MeasurableConstSMul SL(2, ℝ) 𝔐.Stratum := ⟨𝔐.measurable_const_smul_stratum⟩
  refine ⟨fun K hK => (Sat21.isProperMap_uproj G).isCompact_preimage hK, ?_, ?_, ?_, ?_⟩
  · intro η _ hP hSL
    have : SMulInvariantMeasure SL(2, ℝ) 𝔐.Stratum (η.map 𝔐.proj) :=
      Sat21.smulInvariant_of_forget G hP hSL
    refine smulInvariant_of_horo D hpe 𝔐.measurable_const_smul_stratum (fun s => ?_)
      (fun h => (measurePreserving_smul h (η.map 𝔐.proj)).map_eq)
    exact (measurePreserving_smul (⟨SL2.uSL s, Sat21.uSL_mem_upperTriangular s⟩ :
      SL2.upperTriangular) η).map_eq
  · intro η μ₀ _ _ hμ₀ _ hmap
    have := hμ₀.2.1
    obtain ⟨γ, rfl⟩ := exists_eq_map_deck_of_ergodic D hmap
    exact G.deck_affine γ μ₀ hμ₀
  · intro η₁ η₂ h₁ h₂ e₁ e₂ _ hsupp
    have := h₁.2.1
    have := h₂.2.1
    exact eq_of_absolutelyContinuous_of_ergodicSMul (G := SL(2, ℝ))
      (fun c => (measurePreserving_smul c η₁).map_eq) (G.affine_ac η₁ η₂ h₁ h₂ e₁ e₂ hsupp)
  · intro μ₀ hμ₀ herg x hx
    have := hμ₀.2.1
    obtain ⟨γ, hγ⟩ := exists_support_map_deck_eq_orbitClosure D hpe x hx
    refine ⟨μ₀.map fun y => γ • y, G.deck_affine γ μ₀ hμ₀, ?_, ?_, hγ⟩
    · exact ergodicSMul_map (D.measurable_smul γ) (fun c y => G.smul_comm γ c y)
        (fun c => measurable_const_smul c)
    · rw [Measure.map_map 𝔐.measurable_proj (D.measurable_smul γ)]
      congr 1
      funext y
      exact D.p_smul γ y

/-- **Degeneracy test for `CoverFacts`**: for a one-sheeted model (`Equiv` is equality, so that
`proj` is a homeomorphism) all five facts hold; in particular the hypothesis is consistent and
not vacuous in that case. -/
theorem coverFacts_of_injective
    (h : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) → x = y) : 𝔐.CoverFacts :=
  let _ : MulAction Unit (unitAreaLocus A) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  .ofGeom
    { Γ := Unit
      continuous_deck := fun _ => continuous_id
      smul_comm := fun _ _ _ => rfl
      equiv_iff := fun x y => ⟨fun e => ⟨(), h x y e⟩, fun ⟨_, e⟩ =>
        (show x = y from e) ▸ .refl 𝔐 (x : X)⟩
      deck_affine := fun _ μ hμ => by
        change IsAffineInvariantMeasure (abelianPeriodDim g m) A (μ.map id)
        rwa [Measure.map_id]
      affine_ac := fun _ _ h₁ h₂ _ _ hs =>
        have := hS.periodManifold
        Sat15.affine_ac (d := abelianPeriodDim g m) h₁ h₂ hs }

end SurfaceModel
end RationalBilliards
