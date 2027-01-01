/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.DenseOrbits

/-!
# The Masur–Veech measure, and almost every surface

Tex 308–312: "For almost every surface of a connected component of a stratum, `μ_X` is the
Masur–Veech measure of the component".

* `IsMasurVeech ν`: `ν` is an affine probability measure of full support on the surfaces of area
  one of a level cover;
* `exists_cone_eq`: the cone measure of `ν` is a constant times the measure that is Lebesgue
  measure in all period charts, so `ν` is the normalized Masur–Veech measure;
* **`existsUnique_masurVeech`**: it exists, is unique and is ergodic (surfaces of genus at least two
  marked at their zeros);
* **`almost_every_dense`**: for almost every point the orbit is dense;
* **`almost_every_muX`**: for almost every surface `X` of the component, `μ_X` is the Masur–Veech
  measure of the component.

The cited theorems are [EMM15, Theorem 2.1, Proposition 2.13 and 2.16], through the axioms of
`Axioms/External.lean`.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Generic

open Moduli Sat19 Sat20 Sec13

section C

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : RationalBilliards.IsAbelianStratum g κ A]

/-- (D) **the Masur–Veech probability measure** on the surfaces of area one of a level cover `X` of
a component of a stratum: an affine invariant probability measure whose support is the whole space.
By `exists_cone_eq` its cone measure is Lebesgue measure in the period charts up to a constant, and
by `existsUnique_masurVeech` there is exactly one. -/
def IsMasurVeech (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
    [RationalBilliards.IsAbelianStratum g κ A] (ν : Measure (unitAreaLocus A)) : Prop :=
  IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧ ν.support = univ

/-- a Haar measure on the complexification of the whole space is a multiple of Lebesgue measure -/
lemma haar_top {d : ℕ} {V : Submodule ℝ (Fin d → ℝ)} (hV : V = ⊤)
    (μV : Measure (complexifiedSubspace V)) (h : μV.IsAddHaarMeasure) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ Measure.map Subtype.val μV =
      c • (volume : Measure (PeriodSpace d)) := by
  subst hV
  obtain ⟨m, hm, hmv⟩ := exists_haar_top d
  have h2 := Measure.isAddLeftInvariant_eq_smul μV m
  refine ⟨Measure.addHaarScalarFactor μV m, ?_, ENNReal.coe_ne_top, ?_⟩
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μV m).ne'
  · conv_lhs => rw [h2]
    rw [← ENNReal.smul_def, Measure.map_smul, hmv]
    exact measurable_subtypeVal.aemeasurable

include hS in
lemma cone_univ : radialConeMap A '' (univ ×ˢ (univ : Set (unitAreaLocus A))) = univ := by
  have := hS.periodManifold.isQuadraticConeScaling
  rw [univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
  exact (radialConeHomeomorph A).surjective.range_eq

include hS in
lemma connected_cone : ConnectedSpace X := by
  have := hS.periodManifold.isQuadraticConeScaling
  have := hS.connected_unitArea
  have h1 : ConnectedSpace {r : ℝ // 0 < r} :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioi : IsConnected (Ioi (0 : ℝ)))
  exact (radialConeHomeomorph A).surjective.connectedSpace (radialConeHomeomorph A).continuous

/-- **the cone measure of the Masur–Veech measure is Lebesgue measure in the period charts**, up to
one constant -/
theorem exists_cone_eq {ν : Measure (unitAreaLocus A)} (hν : IsMasurVeech g κ ν) :
    ∃ (vol : Measure X) (c : ℝ≥0∞), IsLeb (abelianPeriodDim g m) vol ∧ c ≠ 0 ∧ c ≠ ∞ ∧
      homogeneousConeMeasure A (abelianPeriodDim g m) ν = c • vol := by
  have hP := hS.periodManifold
  obtain ⟨vol, hvol⟩ := exists_leb hP
  refine ⟨vol, ?_⟩
  obtain ⟨⟨-, -, -, -, n, -, -, hloc⟩, hsupp⟩ := hν
  rw [hsupp, cone_univ (g := g) (κ := κ)] at hloc
  have hconn := connected_cone (g := g) (κ := κ) (A := A)
  have hvoll := hvol.locallyFinite
  -- the local statement
  have key : ∀ x : X, n = abelianPeriodDim g m ∧ ∃ (U : Set X) (c : ℝ≥0∞), IsOpen U ∧ x ∈ U ∧
      c ≠ 0 ∧ c ≠ ∞ ∧ (homogeneousConeMeasure A n ν).restrict U = c • vol.restrict U := by
    intro x
    obtain ⟨e, he, hxe, k, V, U, c, μV, hk, hV, hU, hxU, hUe, hc, heq, hmap⟩ := hloc x (mem_univ x)
    rw [inter_univ] at heq
    obtain ⟨j, hj⟩ := top_of_open (V := V) (e.isOpen_image_of_subset_source hU hUe) ⟨_, x, hxU, rfl⟩
      (heq.subset.trans inter_subset_right)
    have hn : n = abelianPeriodDim g m := by
      rw [← hV j, hj, finrank_top, Module.finrank_fin_fun]
    have hVt : ∀ j, V j = ⊤ := fun j => Submodule.eq_top_of_finrank_eq (by
      rw [hV, hn, Module.finrank_fin_fun])
    refine ⟨hn, U, ?_⟩
    choose b hb0 hbt hb using fun j => haar_top (hVt j) (μV j) (hc j).2.2
    have hUm := hU.measurableSet
    have hmv : Measure.map e ((homogeneousConeMeasure A n ν).restrict U) =
        (∑ j, c j * b j) • Measure.map e (vol.restrict U) := by
      rw [hmap]
      have h1 : Measure.map e (vol.restrict U) = volume.restrict (e '' U) := by
        refine Measure.ext fun S hSm => ?_
        have hae : AEMeasurable e (vol.restrict U) :=
          (e.continuousOn.mono hUe).aemeasurable hUm
        rw [Measure.map_apply_of_aemeasurable hae hSm, Measure.restrict_apply' hUm,
          Measure.restrict_apply hSm]
        have h2 : MeasurableSet (e ⁻¹' S ∩ U) := by
          have h3 := hUm.subtype_image
            ((continuousOn_iff_continuous_domRestrict.1 (e.continuousOn.mono hUe)).measurable hSm)
          convert h3 using 1
          ext y
          constructor
          · rintro ⟨h3, h4⟩; exact ⟨⟨y, h4⟩, h3, rfl⟩
          · rintro ⟨⟨y, h4⟩, h3, rfl⟩; exact ⟨h3, h4⟩
        rw [hvol e he _ h2 (inter_subset_right.trans hUe), image_preimage_inter]
      rw [h1, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb j, Measure.restrict_smul, smul_smul]
    refine ⟨∑ j, c j * b j, hU, hxU, ?_, ?_, ?_⟩
    · refine fun h0 => ?_
      exact mul_ne_zero (hc j).1 (hb0 j) (Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_univ j))
    · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (hc j).2.1 (hbt j)
    · refine Measure.ext fun S hSm => ?_
      have h1 : MeasurableSet (e '' (S ∩ U)) := by
        have h3 : e '' (S ∩ U) = e.target ∩ e.symm ⁻¹' (S ∩ U) :=
          e.image_eq_target_inter_inv_preimage (inter_subset_right.trans hUe)
        rw [h3]
        have h4 := e.open_target.measurableSet.subtype_image
          ((continuousOn_iff_continuous_domRestrict.1 e.continuousOn_symm).measurable
            (hSm.inter hUm))
        convert h4 using 1
        ext y
        constructor
        · rintro ⟨h3, h4⟩; exact ⟨⟨y, h3⟩, h4, rfl⟩
        · rintro ⟨⟨y, h4⟩, h3, rfl⟩; exact ⟨h4, h3⟩
      have h2 := congrArg (fun m : Measure _ => m (e '' (S ∩ U))) hmv
      have hpre : ∀ μ : Measure X, Measure.map e (μ.restrict U) (e '' (S ∩ U)) =
          μ.restrict U S := fun μ => by
        rw [Measure.map_apply_of_aemeasurable ((e.continuousOn.mono hUe).aemeasurable hUm) h1,
          Measure.restrict_apply' hUm, Measure.restrict_apply' hUm]
        congr 1
        ext y
        constructor
        · rintro ⟨⟨z, hz, hzy⟩, hy⟩
          rw [← e.injOn (hUe hz.2) (hUe hy) hzy]; exact hz
        · exact fun hy => ⟨mem_image_of_mem _ hy, hy.2⟩
      simp only [smul_apply, hpre] at h2
      rw [smul_apply]; exact h2
  have hne : Nonempty X := inferInstance
  have hn := (key hne.some).1
  subst hn
  choose U c hU hxU hc0 hct hcU using fun x => (key x).2
  -- the constants agree near each point
  have hloc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun x => by
    filter_upwards [(hU x).mem_nhds (hxU x)] with y hy
    have hW : IsOpen (U x ∩ U y) := (hU x).inter (hU y)
    obtain ⟨F, hF, hFt⟩ := vol.finiteAt_nhds y
    obtain ⟨W, hWs, hWo, hyW⟩ := _root_.mem_nhds_iff.1
      (inter_mem hF (hW.mem_nhds ⟨hy, hxU y⟩))
    have h1 := congrArg (fun m : Measure X => m W) (hcU x)
    have h2 := congrArg (fun m : Measure X => m W) (hcU y)
    have hWx : W ∩ U x = W := inter_eq_left.2 fun z hz => (hWs hz).2.1
    have hWy : W ∩ U y = W := inter_eq_left.2 fun z hz => (hWs hz).2.2
    simp only [smul_apply, Measure.restrict_apply hWo.measurableSet, hWx, hWy,
      smul_eq_mul] at h1 h2
    have h0 : vol W ≠ 0 := (hvol.pos hWo ⟨y, hyW⟩).ne'
    have ht : vol W ≠ ∞ := (lt_of_le_of_lt (measure_mono fun z hz => (hWs hz).1) hFt).ne
    exact (ENNReal.mul_left_inj h0 ht).1 (h2.symm.trans h1)
  have hconst := hloc.apply_eq_of_preconnectedSpace
  refine ⟨c hne.some, hvol, hc0 _, hct _, ?_⟩
  have h1 := ext_local (μ := homogeneousConeMeasure A (abelianPeriodDim g m) ν)
    (ν := c hne.some • vol) (O := univ) fun x _ =>
      ⟨U x, hU x, hxU x, by rw [hcU x, Measure.restrict_smul, hconst x hne.some]⟩
  simpa using h1

variable (𝔐 : SurfaceModel g κ A)

/-- the affine measure of a dense orbit is the only affine probability measure of full support -/
theorem eq_of_dense {x : unitAreaLocus A} {μ ν : Measure (unitAreaLocus A)}
    (hx : closure (MulAction.orbit SL(2, ℝ) x) = univ) (hμ : IsOrbitMeasure g κ x μ)
    (hν : IsMasurVeech g κ ν) : ν = μ := by
  have := hS.periodManifold
  have := hμ.affine.2.1
  have := hν.1.2.1
  have hinv : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hν.1.2.2.1
  have := hμ.ergodic
  exact eq_of_absolutelyContinuous_of_ergodicSMul (G := SL(2, ℝ))
    (fun c => (measurePreserving_smul c ν).map_eq)
    (Sat15.affine_ac (d := abelianPeriodDim g m) hν.1 hμ.affine
      (by rw [hν.2, hμ.support, hx]))

/-- **the Masur–Veech probability measure exists, is unique and is ergodic**; `X` a level cover of a
component of a stratum of surfaces of genus at least two marked at their zeros -/
theorem existsUnique_masurVeech (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐) :
    (∃! ν : Measure (unitAreaLocus A), IsMasurVeech g κ ν) ∧
    ∀ ν : Measure (unitAreaLocus A), IsMasurVeech g κ ν →
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν := by
  have hcov : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom G.toCoverGeom
  obtain ⟨x, hx⟩ := exists_dense 𝔐 hg hκ G
  obtain ⟨μ, h1, h2, h3⟩ := EMM15.orbit_closure_affine hg hκ 𝔐 x
  have hμ : IsOrbitMeasure g κ x μ := ⟨h1, h2, h3⟩
  refine ⟨⟨μ, ⟨h1, h3.trans hx⟩, fun ν hν => eq_of_dense hx hμ hν⟩, fun ν hν => ?_⟩
  rw [eq_of_dense hx hμ hν]; exact h2

/-- the Masur–Veech measure is the affine measure of every dense orbit -/
theorem isOrbitMeasure_of_dense (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐)
    {ν : Measure (unitAreaLocus A)} (hν : IsMasurVeech g κ ν) {x : unitAreaLocus A}
    (hx : closure (MulAction.orbit SL(2, ℝ) x) = univ) : IsOrbitMeasure g κ x ν :=
  ⟨hν.1, (existsUnique_masurVeech 𝔐 hg hκ G).2 ν hν, hν.2.trans hx.symm⟩

/-- a closed invariant set that is not the whole space is a null set of the Masur–Veech measure -/
lemma null_of_invariant (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐)
    {ν : Measure (unitAreaLocus A)} (hν : IsMasurVeech g κ ν) {M : Set (unitAreaLocus A)}
    (hcl : IsClosed M) (hinv : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → h • x ∈ M)
    (hne : M ≠ univ) : ν M = 0 := by
  have herg := (existsUnique_masurVeech 𝔐 hg hκ G).2 ν hν
  have hprob := hν.1.2.1
  have h3 : ∀ h : SL(2, ℝ), (h • ·) ⁻¹' M = M := fun h => by
    ext x
    refine ⟨fun hx => ?_, hinv h x⟩
    have := hinv h⁻¹ _ (show h • x ∈ M from hx)
    rwa [inv_smul_smul] at this
  have h4 := herg.aeconst_of_forall_preimage_smul_ae_eq hcl.measurableSet fun h => by rw [h3 h]
  rcases eventuallyEmptyOrUniv_iff.1 h4 with h5 | h5
  · refine absurd (univ_subset_iff.1 (hν.2 ▸ Measure.support_subset_of_isClosed hcl ?_)) hne
    exact h5
  · exact measure_eq_zero_iff_ae_notMem.2 h5

/-- the points whose orbit is not dense lie over a null set of the stratum -/
theorem exists_null (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐)
    {ν : Measure (unitAreaLocus A)} (hν : IsMasurVeech g κ ν) :
    ∃ N : Set 𝔐.Stratum, ν.map 𝔐.proj N = 0 ∧
      ∀ x, closure (MulAction.orbit SL(2, ℝ) x) ≠ univ → 𝔐.proj x ∈ N := by
  obtain ⟨𝒞, hc, h1, h2⟩ := exists_family 𝔐 hg hκ G
  refine ⟨⋃ M ∈ 𝒞, 𝔐.proj '' M, (measure_biUnion_null_iff hc).2 fun M hM => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨-, hcl, hinv, -⟩, hne⟩ := h1 M hM
    have hpre : 𝔐.proj ⁻¹' (𝔐.proj '' M) = 𝔐.saturate M := by
      rw [← 𝔐.image_saturate]; exact 𝔐.preimage_image_saturate M
    have hcl' : IsClosed (𝔐.proj '' M) := by
      rw [← 𝔐.isQuotientMap_proj.isClosed_preimage, hpre]
      exact isClosed_saturate 𝔐 G hcl
    rw [Measure.map_apply 𝔐.measurable_proj hcl'.measurableSet, hpre, saturate_eq 𝔐 G]
    refine measure_iUnion_null fun γ => null_of_invariant 𝔐 hg hκ G hν
      (hcl.preimage (G.continuous_deck γ)) (fun h x hx => ?_) fun h => hne ?_
    · rw [mem_preimage, G.smul_comm]
      exact hinv h _ hx (h • (γ • x)).2
    · refine eq_univ_of_forall fun z => ?_
      have := h.ge (mem_univ (γ⁻¹ • z))
      rwa [mem_preimage, smul_inv_smul] at this
  · obtain ⟨M, hM, h3⟩ := h2 x hx
    exact mem_iUnion₂.2 ⟨M, hM, mem_image_of_mem _ h3⟩

/-- **almost every point has a dense orbit** -/
theorem almost_every_dense (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐)
    {ν : Measure (unitAreaLocus A)} (hν : IsMasurVeech g κ ν) :
    ∀ᵐ x ∂ν, closure (MulAction.orbit SL(2, ℝ) x) = univ := by
  obtain ⟨N, h0, h1⟩ := exists_null 𝔐 hg hκ G hν
  have h2 := ae_of_ae_map 𝔐.measurable_proj.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [h2] with x hx
  by_contra h
  exact hx (h1 x h)

end C

/-- (D) the level cover of `P` with another point -/
abbrev _root_.RationalBilliards.Sat19.StratumPt.at {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)
    (y : unitAreaLocus P.A) : StratumPt g κ :=
  { X := P.X
    A := P.A
    𝔐 := P.𝔐
    x := y
    cover₁ := P.cover₁ }

/-- **Almost every surface** (tex 308–312): "For almost every surface of a connected component of a
stratum, `μ_X` is the Masur–Veech measure of the component".

`P : StratumPt g κ` is a level cover of a component of the stratum `H₁(κ)` with labelled zeros,
`P.𝔐.Stratum` the component; `P.at y` is the point `y` of the level cover, a surface `X` with the
class `P.𝔐.proj y`.

* There is exactly one Masur–Veech probability measure `ν` on the level cover (`IsMasurVeech`); it
  is ergodic, and its cone measure is Lebesgue measure in the period charts, up to a constant.
* For almost every surface `X` of the component, for the image of `ν`, the orbit is dense and `μ_X`
  is the image of `ν`.

Here the marked points are zeros and the genus is at least two (`IsOrdinary`); for all strata, with
regular marked points and tori, see `Paper.almost_every_surface`
(`Statements/Sec01_AlmostEverySurface.lean`). -/
theorem almost_every_muX {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) (ho : IsOrdinary g κ) :
    (∃! ν : Measure (unitAreaLocus P.A), IsMasurVeech g κ ν) ∧
    ∀ ν : Measure (unitAreaLocus P.A), IsMasurVeech g κ ν →
      ErgodicSMul SL(2, ℝ) (unitAreaLocus P.A) ν ∧
      (∃ (vol : Measure P.X) (c : ℝ≥0∞), IsLeb (abelianPeriodDim g m) vol ∧ c ≠ 0 ∧ c ≠ ∞ ∧
        homogeneousConeMeasure P.A (abelianPeriodDim g m) ν = c • vol) ∧
      ∀ᵐ z ∂(ν.map P.𝔐.proj), closure (MulAction.orbit SL(2, ℝ) z) = univ ∧
        ∀ y : unitAreaLocus P.A, P.𝔐.proj y = z →
          ∀ ν' : Measure P.𝔐.Stratum, IsMuX (P.at y) ν' ↔ ν' = ν.map P.𝔐.proj := by
  obtain ⟨h1, h2⟩ := existsUnique_masurVeech P.𝔐 ho.1 ho.2 P.cover
  refine ⟨h1, fun ν hν => ⟨h2 ν hν, exists_cone_eq hν, ?_⟩⟩
  obtain ⟨N, h0, h3⟩ := exists_null P.𝔐 ho.1 ho.2 P.cover hν
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
  have key : ∀ y : unitAreaLocus P.A, P.𝔐.proj y = z →
      closure (MulAction.orbit SL(2, ℝ) y) = univ := fun y hy => by
    by_contra h
    exact hz (hy ▸ h3 y h)
  constructor
  · obtain ⟨y, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective z
    refine univ_subset_iff.1 fun w _ => ?_
    obtain ⟨x, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective w
    refine map_mem_closure P.𝔐.continuous_proj ((key y rfl).ge (mem_univ x)) ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨h, (P.𝔐.proj_smul h y).symm⟩
  · intro y hy ν'
    have h4 : IsMuX (P.at y) (ν.map P.𝔐.proj) :=
      Or.inl ⟨ho, ν, isOrbitMeasure_of_dense P.𝔐 ho.1 ho.2 P.cover hν (key y hy), rfl⟩
    exact ⟨fun h => h.unique h4, fun h => h ▸ h4⟩

end Generic
end RationalBilliards
