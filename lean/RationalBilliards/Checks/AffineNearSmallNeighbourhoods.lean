/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.FullSupport

/-!
# Check: what "affine near a point" says about the measure

Paper v14, tex 5222–5225: "every point of the support has a neighborhood on which the cone over
`μ_X` is, in period coordinates, a finite sum of multiples of Lebesgue measures on linear
subspaces."  In Lean this is `Sec13.AffineNearAt`, `Sec13.AffineNearOf`, `Sec13.AffineNear`
(`Sec13_MarkedPoints/QuotientMap.lean`): the measure is near `z` the image of a measure on the level
cover that is carried by a neighbourhood `U` of a point `y` over `z`, and `U` can be taken in every
neighbourhood of `y`.  No theorem of the project depends on this file.  It has two checks.

* **`Sec13.AffineNearAt.exists_eq_map_restrict`**: nothing far from `y` contributes.  There is one
  measure `ν` on the level cover, with the linear structure of the definition on one open set
  `U ∋ y`, such that for *every* neighbourhood `N` of `y` the measure `μ` is near `z = pr y` the
  image of the restriction of `ν` to `N`.  (`pr` is proper with finite fibres.)
* **`Chk.not_affineNear_add_restrict`**: a jump at `z` is excluded.  Let `ρ` be affine near `z` with
  full support, for instance the Masur–Veech measure, and let `B` be a set such that `B` and its
  complement have positive measure in every neighbourhood of `z`, for instance a ball in a chart
  with `z` on its boundary.  Then `ρ + ρ|_B`, the measure with the density `1 + 1_B`, is not affine
  near `z`.

Between them: `eq_smul_near`, a measure on the level cover whose cone is in a period chart a sum of
Lebesgue measures on the whole space is near `y` a constant multiple of the Masur–Veech measure.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards

open Moduli Sat19 Sec13 Sat22M Generic

section

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : RationalBilliards.IsAbelianStratum g κ A]
  {Y : Type*} [TopologicalSpace Y] [T1Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {pr : unitAreaLocus A → Y} {μ : Measure Y} {d : ℕ} {y : unitAreaLocus A}

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MulAction SL(2, ℝ) X] hS [T1Space Y] in
/-- **near `pr y` the measure comes from an arbitrarily small neighbourhood of `y`** (tex
5222–5225): there are a finite measure `ν` on the level cover and an open `U ∋ y` on which the cone
over `ν` is in a period chart a finite sum of multiples of Lebesgue measures on subspaces `V_j ⊗ ℂ`
of dimension `d`, such that for every open `N ∋ y` the measure `μ` is on a neighbourhood of `pr y`
the image of the restriction of `ν` to `N` -/
theorem Sec13.AffineNearAt.exists_eq_map_restrict [LocallyCompactSpace X] (hpr : IsProperMap pr)
    (hfin : (pr ⁻¹' {pr y}).Finite) (h : AffineNearAt g m d pr μ y) :
    ∃ (ν : Measure (unitAreaLocus A)) (U : Set X), IsFiniteMeasure ν ∧ IsOpen U ∧ (y : X) ∈ U ∧
      (∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, U ⊆ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          (∀ j, Module.finrank ℝ (V j) = d ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          ((homogeneousConeMeasure A d ν).restrict U).map e =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) ∧
      ∀ N : Set (unitAreaLocus A), IsOpen N → y ∈ N → ∃ O : Set Y, IsOpen O ∧ pr y ∈ O ∧
        μ.restrict O = ((ν.restrict N).map pr).restrict O := by
  -- a closed neighbourhood of `y` without the other points of the fibre
  have hF : (Subtype.val '' (pr ⁻¹' {pr y} \ {y}) : Set X).Finite :=
    (hfin.subset sdiff_subset).image _
  have hW : (Subtype.val '' (pr ⁻¹' {pr y} \ {y}) : Set X)ᶜ ∈ 𝓝 (y : X) :=
    hF.isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨w, ⟨-, hw⟩, hwy⟩
      exact hw (Subtype.ext hwy))
  obtain ⟨W, hWy, hWc, hWs⟩ := exists_mem_nhds_isClosed_subset hW
  obtain ⟨O, ν, U, hνf, hO, hyO, hU, hyU, hUW, hrestr, hUc, hlin⟩ := h W hWy
  refine ⟨ν, U, hνf, hU, hyU, hlin, fun N hN hyN => ?_⟩
  -- the points of `W` off `N` lie over a closed set without `pr y`
  set C : Set (unitAreaLocus A) := {w | (w : X) ∈ W} ∩ Nᶜ with hC
  have hCc : IsClosed C := (hWc.preimage continuous_subtypeVal).inter hN.isClosed_compl
  have hyC : pr y ∉ pr '' C := by
    rintro ⟨w, ⟨hw1, hw2⟩, hwy⟩
    by_cases hwe : w = y
    · exact hw2 (hwe ▸ hyN)
    · exact hWs hw1 ⟨w, ⟨hwy, hwe⟩, rfl⟩
  have hOo : IsOpen (O ∩ (pr '' C)ᶜ) := hO.inter (hpr.isClosedMap _ hCc).isOpen_compl
  refine ⟨O ∩ (pr '' C)ᶜ, hOo, ⟨hyO, hyC⟩, Measure.ext fun s hs => ?_⟩
  have hm := hs.inter hOo.measurableSet
  have hpm : Measurable pr := hpr.continuous.measurable
  have h1 : μ (s ∩ (O ∩ (pr '' C)ᶜ)) = ν (pr ⁻¹' (s ∩ (O ∩ (pr '' C)ᶜ))) := by
    have h2 := congrArg (fun m : Measure Y => m (s ∩ (O ∩ (pr '' C)ᶜ))) hrestr
    simp only [Measure.restrict_apply hm] at h2
    have h3 : s ∩ (O ∩ (pr '' C)ᶜ) ∩ O = s ∩ (O ∩ (pr '' C)ᶜ) :=
      inter_eq_left.2 fun x hx => hx.2.1
    rw [h3] at h2
    rw [h2, Measure.map_apply hpm hm]
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, h1, Measure.map_apply hpm hm,
    Measure.restrict_apply (hpm hm)]
  refine le_antisymm ?_ (measure_mono inter_subset_left)
  refine (measure_mono (t := pr ⁻¹' (s ∩ (O ∩ (pr '' C)ᶜ)) ∩ N ∪ {w | (w : X) ∉ U}) ?_).trans
    ((measure_union_le _ _).trans (by rw [hUc, add_zero]))
  intro w hw
  by_cases hwU : (w : X) ∈ U
  · refine Or.inl ⟨hw, ?_⟩
    by_contra hwN
    exact hw.2.2 ⟨w, ⟨hUW hwU, hwN⟩, rfl⟩
  · exact Or.inr hwU

namespace Chk

include hS in
/-- the cone measure of a box -/
lemma cone_box {ν : Measure (unitAreaLocus A)} [SFinite ν] {n : ℕ} {I : Set {r : ℝ // 0 < r}}
    {B : Set (unitAreaLocus A)} (hI : MeasurableSet I) (hB : MeasurableSet B) :
    MeasurableSet (radialConeMap A '' (I ×ˢ B)) ∧
      homogeneousConeMeasure A n ν (radialConeMap A '' (I ×ˢ B)) =
        radialWeightMeasure n I * ν B := by
  have hQ : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have hm : MeasurableSet (radialConeMap A '' (I ×ˢ B)) :=
    (radialConeHomeomorph A).toMeasurableEquiv.measurableSet_image.2 (hI.prod hB)
  have hcm : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
  have h1 : radialConeMap A ⁻¹' (radialConeMap A '' (I ×ˢ B)) = I ×ˢ B :=
    preimage_image_eq _ (radialConeHomeomorph A).injective
  exact ⟨hm, by rw [homogeneousConeMeasure, Measure.map_apply hcm.measurable hm, h1,
    Measure.prod_prod]⟩

/-- **a measure whose cone is near `y` a sum of Lebesgue measures on the whole period space is near
`y` a constant multiple of the Masur–Veech measure `ν₀`** -/
theorem eq_smul_near {ν₀ ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    (hν₀ : IsMasurVeech g κ ν₀) {U : Set X} (hU : IsOpen U) (hyU : (y : X) ∈ U)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hUe : U ⊆ e.source) {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)} {c : Fin k → ℝ≥0∞}
    {μV : (j : Fin k) → Measure (complexifiedSubspace (V j))}
    (hV : ∀ j, Module.finrank ℝ (V j) = abelianPeriodDim g m ∧ c j ≠ ⊤ ∧
      (μV j).IsAddHaarMeasure)
    (hmap : ((homogeneousConeMeasure A (abelianPeriodDim g m) ν).restrict U).map e =
      ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ N : Set (unitAreaLocus A), IsOpen N ∧ y ∈ N ∧
      ν.restrict N = C • ν₀.restrict N := by
  have hP := hS.periodManifold
  have hQ := hP.isQuadraticConeScaling
  have hd : 1 ≤ abelianPeriodDim g m := by
    have := hS.admissible.1; have := hS.admissible.2.1
    unfold abelianPeriodDim; omega
  have hνp := hν₀.1.isProbabilityMeasure
  obtain ⟨vol, a, hvol, ha0, ha1, hcone⟩ := exists_cone_eq hν₀
  have hVt : ∀ j, V j = ⊤ := fun j => Submodule.eq_top_of_finrank_eq (by
    rw [(hV j).1, Module.finrank_fin_fun])
  choose b hb0 hbt hb using fun j => haar_top (hVt j) (μV j) (hV j).2.2
  set C : ℝ≥0∞ := ∑ j, c j * b j with hC
  have hCt : C ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (hV j).2.1 (hbt j)
  have hmap' : ((homogeneousConeMeasure A (abelianPeriodDim g m) ν).restrict U).map e =
      C • volume.restrict (e '' U) := by
    rw [hmap, hC, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb j, Measure.restrict_smul, smul_smul]
  -- the two cones on subsets of `U`
  have key : ∀ F : Set X, MeasurableSet F → F ⊆ U →
      homogeneousConeMeasure A (abelianPeriodDim g m) ν F =
        C * a⁻¹ * homogeneousConeMeasure A (abelianPeriodDim g m) ν₀ F := by
    intro F hF hFU
    have hFe : MeasurableSet (e '' F) :=
      Sat15.measurableSet_chart_image e hF (hFU.trans hUe)
    have h1 : U ∩ e ⁻¹' (e '' F) = F := by
      ext x
      constructor
      · rintro ⟨hx, x', hx', hxx⟩
        exact e.injOn (hUe (hFU hx')) (hUe hx) hxx ▸ hx'
      · exact fun hx => ⟨hFU hx, x, hx, rfl⟩
    have h2 := map_chart_apply hU hUe (homogeneousConeMeasure A (abelianPeriodDim g m) ν) hFe
    rw [h1, hmap', smul_apply, smul_eq_mul, Measure.restrict_apply hFe,
      inter_eq_left.2 (image_mono hFU)] at h2
    rw [← h2, hcone, smul_apply, smul_eq_mul, hvol e he F hF (hFU.trans hUe), ← mul_assoc,
      mul_assoc C, ENNReal.inv_mul_cancel ha0 ha1, mul_one]
  -- a box in `U`
  have hbox := (tendsto_smul_one (g := g) (κ := κ) y).eventually (hU.mem_nhds hyU)
  rw [nhds_prod_eq] at hbox
  obtain ⟨I, hI, N, hN, hIN⟩ := Filter.mem_prod_iff.1 hbox
  obtain ⟨N₁, hN₁, hN₁o, hyN₁⟩ := mem_nhds_iff.1 hN
  let two : {r : ℝ // 0 < r} := ⟨2, two_pos⟩
  have hI2 : I ∩ Iic two ∈ 𝓝 (1 : {r : ℝ // 0 < r}) :=
    inter_mem hI (Iic_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨J, hJ, hJo, h1J⟩ := mem_nhds_iff.1 hI2
  have hJ0 : radialWeightMeasure (abelianPeriodDim g m) J ≠ 0 :=
    Sat18Com.radial_ne_zero hd (hJo.mem_nhds h1J)
  have hJt : radialWeightMeasure (abelianPeriodDim g m) J ≠ ⊤ := by
    refine ((measure_mono (hJ.trans inter_subset_right)).trans_lt ?_).ne
    rw [radialWeightMeasure_apply_Iic hd]
    exact ENNReal.ofReal_lt_top
  refine ⟨C * a⁻¹, ENNReal.mul_ne_top hCt (ENNReal.inv_ne_top.2 ha0), N₁, hN₁o, hyN₁,
    Measure.ext fun s hs => ?_⟩
  have hsm := hs.inter hN₁o.measurableSet
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs]
  obtain ⟨hm, h1⟩ := cone_box (g := g) (κ := κ) (ν := ν) (n := abelianPeriodDim g m)
    hJo.measurableSet hsm
  obtain ⟨-, h2⟩ := cone_box (g := g) (κ := κ) (ν := ν₀) (n := abelianPeriodDim g m)
    hJo.measurableSet hsm
  have h3 := key _ hm (by
    rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact hIN (mk_mem_prod (hJ hr).1 (hN₁ hx.2)))
  rw [h1, h2, mul_left_comm] at h3
  exact (ENNReal.mul_right_inj hJ0 hJt).1 h3

omit [T1Space Y] in
/-- **a measure that is affine near `pr y` with subspaces of full dimension is there a multiple of
the image of the Masur–Veech measure of an arbitrarily small neighbourhood of `y`** -/
theorem eq_smul_map_near (hpr : IsProperMap pr) (hfin : (pr ⁻¹' {pr y}).Finite)
    {ν₀ : Measure (unitAreaLocus A)} (hν₀ : IsMasurVeech g κ ν₀)
    (h : AffineNearAt g m (abelianPeriodDim g m) pr μ y) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ N₀ ∈ 𝓝 y, ∀ N ⊆ N₀, IsOpen N → y ∈ N →
      ∃ O : Set Y, IsOpen O ∧ pr y ∈ O ∧
        μ.restrict O = C • ((ν₀.restrict N).map pr).restrict O := by
  obtain ⟨ν, U, hνf, hU, hyU, ⟨e, he, hUe, k, V, c, μV, hV, hmap⟩, hN⟩ :=
    h.exists_eq_map_restrict hpr hfin
  obtain ⟨C, hC, N₀, hN₀, hyN₀, h1⟩ := eq_smul_near hν₀ hU hyU he hUe hV hmap
  refine ⟨C, hC, N₀, hN₀.mem_nhds hyN₀, fun N hNN hNo hyN => ?_⟩
  obtain ⟨O, hO, hyO, h2⟩ := hN N hNo hyN
  refine ⟨O, hO, hyO, ?_⟩
  have h3 : ν.restrict N = C • ν₀.restrict N := by
    have h4 := congrArg (fun m : Measure (unitAreaLocus A) => m.restrict N) h1
    simpa only [Measure.restrict_smul, Measure.restrict_restrict hNo.measurableSet,
      inter_eq_left.2 hNN] using h4
  rw [h2, h3, Measure.map_smul, Measure.restrict_smul]
  exact hpr.continuous.measurable.aemeasurable

omit [T1Space Y] in
include hS in
/-- **no jump, with subspaces of full dimension**: if `ρ` is affine near `z = pr y` and `B` and its
complement have positive measure in every neighbourhood of `z`, then `ρ + ρ|_B` is not affine
near `z` -/
theorem not_affineNearAt_add_restrict (hpr : IsProperMap pr) (hfin : (pr ⁻¹' {pr y}).Finite)
    {ρ : Measure Y} (h : AffineNearAt g m (abelianPeriodDim g m) pr ρ y) {B : Set Y}
    (hB : MeasurableSet B) (h1 : ∀ O ∈ 𝓝 (pr y), ρ (O ∩ B) ≠ 0)
    (h2 : ∀ O ∈ 𝓝 (pr y), ρ (O \ B) ≠ 0) :
    ¬ AffineNearAt g m (abelianPeriodDim g m) pr (ρ + ρ.restrict B) y := by
  intro h'
  obtain ⟨ν₀, hν₀⟩ := hS.exists_masurVeechMeasure
  have hν₀ : IsMasurVeech g κ ν₀ := hν₀
  have hνp := hν₀.1.isProbabilityMeasure
  obtain ⟨C, hC, N, hN, k1⟩ := eq_smul_map_near hpr hfin hν₀ h
  obtain ⟨C', hC', N', hN', k2⟩ := eq_smul_map_near hpr hfin hν₀ h'
  obtain ⟨N₁, hN₁, hN₁o, hyN₁⟩ := mem_nhds_iff.1 (inter_mem hN hN')
  obtain ⟨O, hO, hyO, k3⟩ := k1 N₁ (hN₁.trans inter_subset_left) hN₁o hyN₁
  obtain ⟨O', hO', hyO', k4⟩ := k2 N₁ (hN₁.trans inter_subset_right) hN₁o hyN₁
  set τ : Measure Y := (ν₀.restrict N₁).map pr with hτ
  have hτf : IsFiniteMeasure τ := Measure.isFiniteMeasure_map _ _
  have hQ := (hO.inter hO').mem_nhds ⟨hyO, hyO'⟩
  have hQm := (hO.inter hO').measurableSet
  -- the two formulas on subsets of `O ∩ O'`
  have e1 : ∀ E ⊆ O ∩ O', MeasurableSet E → ρ E = C * τ E := fun E hE hEm => by
    have := congrArg (fun m : Measure Y => m E) k3
    simpa only [smul_apply, smul_eq_mul, Measure.restrict_apply hEm,
      inter_eq_left.2 (hE.trans inter_subset_left)] using this
  have e2 : ∀ E ⊆ O ∩ O', MeasurableSet E → ρ E + ρ (E ∩ B) = C' * τ E := fun E hE hEm => by
    have := congrArg (fun m : Measure Y => m E) k4
    simpa only [smul_apply, smul_eq_mul, Measure.restrict_apply hEm, FunLike.coe_add,
      Pi.add_apply, inter_eq_left.2 (hE.trans inter_subset_right)] using this
  -- off `B` the constants agree
  have a1 := e1 _ sdiff_subset (hQm.diff hB)
  have a2 := e2 _ sdiff_subset (hQm.diff hB)
  rw [show (O ∩ O') \ B ∩ B = ∅ from sdiff_inter_self, measure_empty, add_zero, a1] at a2
  have a3 := h2 _ hQ
  rw [a1] at a3
  have a4 : C = C' := (ENNReal.mul_left_inj (right_ne_zero_of_mul a3) (measure_ne_top _ _)).1 a2
  -- on `B` they do not
  have b1 := e1 _ inter_subset_left (hQm.inter hB)
  have b2 := e2 _ inter_subset_left (hQm.inter hB)
  rw [show O ∩ O' ∩ B ∩ B = O ∩ O' ∩ B by rw [inter_assoc, inter_self], ← a4, ← b1] at b2
  have b3 := h1 _ hQ
  have b4 : ρ (O ∩ O' ∩ B) ≠ ⊤ := by rw [b1]; exact ENNReal.mul_ne_top hC (measure_ne_top _ _)
  exact b3 ((ENNReal.add_right_inj b4).1 (b2.trans (add_zero _).symm))

/-- the fibres of the quotient by a finite group are finite -/
lemma finite_fibre_of_deck {Z Q Γ : Type*} [TopologicalSpace Z] [TopologicalSpace Q]
    [MulAction SL(2, ℝ) Z] [Group Γ] [Finite Γ] [MulAction Γ Z] {p : Z → Q}
    (D : CoverLifts.DeckQuotient p Γ) (x : Z) : (p ⁻¹' {p x}).Finite :=
  (finite_range fun γ : Γ => γ • x).subset fun z hz => (D.fib x z).1 (Eq.symm hz)

/-- the quotient by a finite group of homeomorphisms is a proper map -/
lemma isProperMap_of_deck {Z Q Γ : Type*} [TopologicalSpace Z] [TopologicalSpace Q]
    [MulAction SL(2, ℝ) Z] [Group Γ] [Finite Γ] [MulAction Γ Z] {p : Z → Q}
    (D : CoverLifts.DeckQuotient p Γ) : IsProperMap p := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨D.isQuotientMap.continuous, fun F hF => ?_, fun u => ?_⟩
  · rw [← D.isQuotientMap.isClosed_preimage]
    have h1 : p ⁻¹' (p '' F) = ⋃ γ : Γ, (fun x : Z => γ • x) ⁻¹' F := by
      ext z
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨γ, rfl⟩ := (D.fib z x).1 h.symm
        exact mem_iUnion.2 ⟨γ, hx⟩
      · intro h
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
        exact ⟨γ • z, hγ, D.p_smul γ z⟩
    rw [h1]
    exact isClosed_iUnion_of_finite fun γ => hF.preimage (D.continuous_smul γ)
  · obtain ⟨x, rfl⟩ := D.isQuotientMap.surjective u
    exact (finite_fibre_of_deck D x).isCompact

include hS in
/-- **a measure with the density `1 + 1_B` that jumps at `z` is not affine near `z`** (tex
5222–5225): let `ρ` be a measure on the stratum with full support that is affine near `z`, and `B` a
Borel set such that `B` and its complement have positive measure in every neighbourhood of `z`; then
`ρ + ρ|_B` is not affine near `z`, with subspaces of any dimension -/
theorem not_affineNear_add_restrict {𝔐 : SurfaceModel g κ A} (G : Sat15.CoverGeom₀ 𝔐)
    {ρ : Measure 𝔐.Stratum} (hs : ρ.support = univ) {z : 𝔐.Stratum} (h : AffineNear ρ z)
    {B : Set 𝔐.Stratum} (hB : MeasurableSet B) (h1 : ∀ O ∈ 𝓝 z, ρ (O ∩ B) ≠ 0)
    (h2 : ∀ O ∈ 𝓝 z, ρ (O \ B) ≠ 0) : ¬ AffineNear (ρ + ρ.restrict B) z := by
  rintro ⟨-, d', hd', h'⟩
  obtain ⟨⟨y, rfl⟩, d, hd, h⟩ := h
  have hs' : (ρ + ρ.restrict B).support = univ := eq_univ_of_forall fun w => by
    refine (Measure.mem_support_iff_forall _).2 fun O hO => ?_
    have h3 := (Measure.mem_support_iff_forall _).1 (hs.ge (mem_univ w)) O hO
    exact h3.trans_le (by rw [FunLike.coe_add, Pi.add_apply]; exact le_self_add)
  have hy := h y rfl
  have hy' := h' y rfl
  obtain rfl := dim_full G hd isOpen_univ (mem_univ y) (fun x _ => hs.ge (mem_univ _)) hy
  obtain rfl := dim_full G hd' isOpen_univ (mem_univ y) (fun x _ => hs'.ge (mem_univ _)) hy'
  have hD := G.toCoverGeom.deckQuotient
  exact not_affineNearAt_add_restrict (κ := κ) (isProperMap_of_deck hD)
    (finite_fibre_of_deck hD _) hy hB h1 h2 hy'

end Chk

end

end RationalBilliards
