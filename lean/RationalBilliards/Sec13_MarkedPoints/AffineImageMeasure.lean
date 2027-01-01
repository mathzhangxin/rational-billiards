/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec13_MarkedPoints.AffineMeasure

/-!
# Affine measures on images of the unit-area locus

The clause "every point of the support has a neighbourhood on which the cone over `μ_X` is, in
period coordinates, a finite sum of multiples of Lebesgue measures on linear subspaces" (tex
5222–5225) is `Sec13.AffineNearAt`, `Sec13.AffineNearOf` (`Sec13_MarkedPoints/QuotientMap.lean`),
for a measure on a space `Y` with a map `pr : unitAreaLocus A → Y`.  For `pr = 𝔐.proj` it is
`Sec13.AffineNear`.  Here:

* (D) `LinearLift pr q`: the map `q` from an orbit closure to `Y` lifts near each point to
  `unitAreaLocus A`, and the lift is linear in period charts (Lemma 13.2 (i), tex 5166–5169);
* **`affineNearAt_map`**, **`affineNearOf_map`**: if `q` is proper with finite fibres and lifts
  linearly, the image under `q` of the affine measure is affine near every point (tex 5244–5251),
  with one dimension `d` for all points and at every point of the level cover.

The proofs are those of `Sec13_MarkedPoints/AffineMeasure.lean` (`local_piece`,
`locallyAffine_muX`), with `pr` for `𝔐.proj`.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped MatrixGroups ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Moduli

section General

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

variable [hS : IsAbelianStratum g κ A]
  {g' m' : ℕ} {κ' : Fin m' → ℕ}
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim g' m')) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum g' κ' A'] {x' : unitAreaLocus A'}

variable (g m g' m') in
/-- (D) **`q` lifts linearly** (Lemma 13.2 (i), tex 5166–5169): for `y'` in the orbit closure of
`x'` and `y` over `q y'` there is a map `ℓ`, continuous at `y'`, with `ℓ y' = y`, `pr ∘ ℓ = q` near
`y'`, that is in period charts at `y'` and `y` the restriction of `T ⊗ ℂ`, for a linear map `T`
injective on a subspace `J` with `J ⊗ ℂ` containing the periods of the orbit closure near `y'` -/
def LinearLift (pr : unitAreaLocus A → Y) (q : OrbCl x' → Y) : Prop :=
  ∀ (y' : OrbCl x') (y : unitAreaLocus A), pr y = q y' →
    ∀ e' ∈ atlas (PeriodSpace (abelianPeriodDim g' m')) X',
      ((y' : unitAreaLocus A') : X') ∈ e'.source →
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (y : X) ∈ e.source →
    ∃ (J : Submodule ℝ (Fin (abelianPeriodDim g' m') → ℝ))
      (T : (Fin (abelianPeriodDim g' m') → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
      (ℓ : OrbCl x' → unitAreaLocus A),
      InjOn T J ∧ ContinuousAt ℓ y' ∧ ℓ y' = y ∧
      ∀ᶠ z in 𝓝 y', pr (ℓ z) = q z ∧ e' ((z : unitAreaLocus A') : X') ∈ complexifiedSubspace J ∧
        e (ℓ z : X) = (T (e' ((z : unitAreaLocus A') : X')).1,
          T (e' ((z : unitAreaLocus A') : X')).2)

variable [BorelSpace Y] {pr : unitAreaLocus A → Y} {q : OrbCl x' → Y}

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hS in
/-- **one point `y'` of the fibre** (tex 5246–5251): near it `q` lifts to the cover, and the cone
over the image of `μ̃` is in the period chart `e` a finite sum of multiples of Lebesgue measures on
the images of the branches through `y'` -/
theorem piece_near (h1 : LinearLift g m g' m' pr q)
    {μ' : Measure (unitAreaLocus A')} [IsProbabilityMeasure μ']
    (hsupp : μ'.support = closure (MulAction.orbit SL(2, ℝ) x')) {n : ℕ}
    (hloc : ∀ w ∈ radialConeMap A' '' (univ ×ˢ μ'.support),
      ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g' m')) X', w ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin (abelianPeriodDim g' m') → ℝ)) (U : Set
            X')
          (c : Fin k → ℝ≥0∞) (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = n) ∧ IsOpen U ∧ w ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A' '' (univ ×ˢ μ'.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace _)) ∧
          Measure.map e ((homogeneousConeMeasure A' n μ').restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U))
    (y' : OrbCl x') (y : unitAreaLocus A) (hy : pr y = q y')
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hye : (y : X) ∈ e.source)
    {Bs : Set (OrbCl x')} (hBs : Bs ∈ 𝓝 y') :
    ∃ (B : Set (OrbCl x')) (L : OrbCl x' → unitAreaLocus A) (ι : Type) (_ : Fintype ι)
      (P : ι → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (c : ι → ℝ≥0∞)
      (ρ : (j : ι) → Measure (complexifiedSubspace (P j))),
      IsOpen B ∧ y' ∈ B ∧ B ⊆ Bs ∧ Measurable L ∧ ContinuousAt L y' ∧ L y' = y ∧
      (∀ z ∈ B, pr (L z) = q z) ∧
      (∀ j, Module.finrank ℝ (P j) = n ∧ c j ≠ ⊤ ∧ (ρ j).IsAddHaarMeasure) ∧
      ∃ I₀ ∈ 𝓝 (1 : {r : ℝ // 0 < r}), ∃ O ∈ 𝓝 (e y),
        ∀ (I₁ : Set {r : ℝ // 0 < r}) (U₁ : Set (unitAreaLocus A)), IsOpen I₁ → IsOpen U₁ →
          I₁ ⊆ I₀ → radialConeMap A '' (I₁ ×ˢ U₁) ⊆ e.source →
          e '' (radialConeMap A '' (I₁ ×ˢ U₁)) ⊆ O →
          Measure.map e ((homogeneousConeMeasure A n
            (((onOrbCl x' μ').restrict (B ∩ L ⁻¹' U₁)).map L)).restrict
              (radialConeMap A '' (I₁ ×ˢ U₁))) =
            ∑ j, c j • (Measure.map Subtype.val (ρ j)).restrict
              (e '' (radialConeMap A '' (I₁ ×ˢ U₁))) := by
  classical
  have hP := hS.periodManifold
  have hP' := hS'.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hQ' : IsQuadraticConeScaling A' := hP'.isQuadraticConeScaling
  have hsm : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  have hsm' : ContinuousSMul {r : ℝ // 0 < r} X' := hQ'.continuousSMul
  have hCl : ∀ z : OrbCl x', (z : unitAreaLocus A') ∈ μ'.support := fun z => by
    rw [hsupp]; exact z.2
  have hcone : ∀ (r : {r : ℝ // 0 < r}) (z : OrbCl x'),
      r • ((z : unitAreaLocus A') : X') ∈ radialConeMap A' '' (univ ×ˢ μ'.support) := fun r z =>
    ⟨(r, z), ⟨trivial, hCl z⟩, rfl⟩
  obtain ⟨e', he', hye', k, V, U', c, μV, -, hdim, hU', hyU', hUe', hc, hbr, hmap⟩ :=
    hloc ((y' : unitAreaLocus A') : X') (by simpa using hcone 1 y')
  obtain ⟨J, T, ℓ, hTJ, hℓc, hℓy, hℓ⟩ := h1 y' y hy e' he' hye' e he hye
  have hp : e y = cT T (e' ((y' : unitAreaLocus A') : X')) := by
    have h2 := hℓ.self_of_nhds.2.2
    rw [hℓy] at h2
    exact h2
  -- the branches that do not pass through the point
  set Z : Set (PeriodSpace (abelianPeriodDim g' m')) :=
    ⋃ i ∈ {i | e' ((y' : unitAreaLocus A') : X') ∉ complexifiedSubspace (V i)},
      (complexifiedSubspace (V i) : Set (PeriodSpace _)) with hZ
  have hZc : IsClosed Z := (Set.toFinite _).isClosed_biUnion fun i _ =>
    Submodule.isClosed_of_finiteDimensional _
  have hyZ : e' ((y' : unitAreaLocus A') : X') ∉ Z := by
    simp only [hZ, mem_iUnion, not_exists]
    exact fun i hi h => hi h
  set W' : Set X' := U' ∩ (e'.source ∩ e' ⁻¹' Zᶜ) with hW'
  have hW'o : IsOpen W' := hU'.inter (e'.isOpen_inter_preimage hZc.isOpen_compl)
  have hyW' : ((y' : unitAreaLocus A') : X') ∈ W' := ⟨hyU', hye', hyZ⟩
  -- the neighbourhoods
  have hv : Tendsto (fun s : {r : ℝ // 0 < r} × OrbCl x' =>
      (s.1, ((s.2 : unitAreaLocus A') : X'))) (𝓝 (1, y')) (𝓝 (1,
          ((y' : unitAreaLocus A') : X'))) := by
    have : Continuous fun s : {r : ℝ // 0 < r} × OrbCl x' =>
      (s.1, ((s.2 : unitAreaLocus A') : X')) := by fun_prop
    exact this.tendsto _
  have hvℓ : Tendsto (fun s : {r : ℝ // 0 < r} × OrbCl x' => (s.1, (ℓ s.2 : X))) (𝓝 (1, y'))
      (𝓝 (1, (y : X))) := by
    have h2 : Tendsto (fun s : {r : ℝ // 0 < r} × OrbCl x' => (ℓ s.2 : X)) (𝓝 (1, y'))
        (𝓝 (y : X)) := by
      have h3 : Tendsto ℓ (𝓝 y') (𝓝 y) := by have := hℓc.tendsto; rwa [hℓy] at this
      exact (continuous_subtypeVal.tendsto y).comp (h3.comp (continuous_snd.tendsto (1, y')))
    exact ((continuous_fst.tendsto ((1 : {r : ℝ // 0 < r}), y')).prodMk h2).mono_right
      (nhds_prod_eq (x := (1 : {r : ℝ // 0 < r})) (y := (y : X))).ge
  have hsmul : ∀ᶠ s : {r : ℝ // 0 < r} × X' in 𝓝 (1, ((y' : unitAreaLocus A') : X')),
      s.1 • s.2 ∈ W' := by
    have h2 : Tendsto (fun s : {r : ℝ // 0 < r} × X' => s.1 • s.2)
      (𝓝 (1, ((y' : unitAreaLocus A') : X'))) (𝓝 ((y' : unitAreaLocus A') : X')) := by
      have := (continuous_smul (M := {r : ℝ // 0 < r}) (X := X')).tendsto
        (1, ((y' : unitAreaLocus A') : X'))
      simpa using this
    exact h2 (hW'o.mem_nhds hyW')
  have hsmulℓ : ∀ᶠ s : {r : ℝ // 0 < r} × X in 𝓝 (1, (y : X)), s.1 • s.2 ∈ e.source := by
    have h2 : Tendsto (fun s : {r : ℝ // 0 < r} × X => s.1 • s.2) (𝓝 (1, (y : X)))
        (𝓝 (y : X)) := by
      have := (continuous_smul (M := {r : ℝ // 0 < r}) (X := X)).tendsto (1, (y : X))
      simpa using this
    exact h2 (e.open_source.mem_nhds hye)
  have hall := (((hv.eventually (hsmul.and (Sat7.scale_linear_near hP' he' hye'))).and
    (hvℓ.eventually (hsmulℓ.and (Sat7.scale_linear_near hP he hye)))).and
      ((continuous_snd.tendsto ((1 : {r : ℝ // 0 < r}), y')).eventually hℓ)).and
        ((continuous_snd.tendsto ((1 : {r : ℝ // 0 < r}), y')).eventually hBs)
  obtain ⟨I₀, hI₀, B₀, hB₀, hIB⟩ := mem_nhds_prod_iff.1 hall
  obtain ⟨I, hII₀, hIo, h1I⟩ := mem_nhds_iff.1 hI₀
  obtain ⟨B, hBB₀, hBo, hyB⟩ := mem_nhds_iff.1 hB₀
  have hr1 : ∀ r ∈ I, ∀ z ∈ B, r • ((z : unitAreaLocus A') : X') ∈ W' := fun r hr z hz =>
    (hIB (mk_mem_prod (hII₀ hr) (hBB₀ hz))).1.1.1.1
  have hr2 : ∀ r ∈ I, ∀ z ∈ B, r • (ℓ z : X) ∈ e.source := fun r hr z hz =>
    (hIB (mk_mem_prod (hII₀ hr) (hBB₀ hz))).1.1.2.1
  have hz1 : ∀ z ∈ B, pr (ℓ z) = q z := fun z hz =>
    (hIB (mk_mem_prod (hII₀ h1I) (hBB₀ hz))).1.2.1
  have hz2 : ∀ z ∈ B, e' ((z : unitAreaLocus A') : X') ∈ complexifiedSubspace J := fun z hz =>
    (hIB (mk_mem_prod (hII₀ h1I) (hBB₀ hz))).1.2.2.1
  have hz3 : ∀ z ∈ B, e (ℓ z : X) = cT T (e' ((z : unitAreaLocus A') : X')) := fun z hz =>
    (hIB (mk_mem_prod (hII₀ h1I) (hBB₀ hz))).1.2.2.2
  have hr3 : ∀ r ∈ I, ∀ z ∈ B, e' (r • ((z : unitAreaLocus A') : X')) =
      (r : ℝ) • e' ((z : unitAreaLocus A') : X') := fun r hr z hz =>
    (hIB (mk_mem_prod (hII₀ hr) (hBB₀ hz))).1.1.1.2
  have hr4 : ∀ r ∈ I, ∀ z ∈ B, e (r • (ℓ z : X)) =
      cT T (e' (r • ((z : unitAreaLocus A') : X'))) := fun r hr z hz => by
    have h2 : e (r • (ℓ z : X)) = (r : ℝ) • e (ℓ z : X) :=
      (hIB (mk_mem_prod (hII₀ hr) (hBB₀ hz))).1.1.2.2
    rw [h2, hz3 z hz, hr3 r hr z hz, map_smul]
  -- the lift, measurable
  set L : OrbCl x' → unitAreaLocus A := B.piecewise ℓ fun _ => y with hL
  have hLB : ∀ z ∈ B, L z = ℓ z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hℓB : ContinuousOn ℓ B := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    have h2 : ContinuousOn (fun z : OrbCl x' =>
        e.symm (cT T (e' ((z : unitAreaLocus A') : X')))) B := by
      have h3 : ContinuousOn (fun z : OrbCl x' => cT T (e' ((z : unitAreaLocus A') : X'))) B :=
        ((cT T).continuous_of_finiteDimensional).comp_continuousOn
          (e'.continuousOn.comp (by fun_prop) fun z hz => by
            have := (hr1 1 h1I z hz).2.1
            rwa [one_smul] at this)
      refine e.continuousOn_symm.comp h3 fun z hz => ?_
      rw [← hz3 z hz]
      refine e.map_source ?_
      have := hr2 1 h1I z hz
      rwa [one_smul] at this
    refine h2.congr fun z hz => ?_
    have := hr2 1 h1I z hz
    rw [one_smul] at this
    show (ℓ z : X) = e.symm (cT T (e' ((z : unitAreaLocus A') : X')))
    rw [← hz3 z hz, e.left_inv this]
  have hLm : Measurable L := hℓB.measurable_piecewise continuousOn_const hBo.measurableSet
  have hLc : ContinuousAt L y' :=
    hℓc.congr (by filter_upwards [hBo.mem_nhds hyB] with z hz using (hLB z hz).symm)
  -- the open box upstairs
  obtain ⟨W₀, hW₀o, hW₀⟩ := isOpen_induced_iff.1 hBo
  have hmW₀ : ∀ z : OrbCl x', (z : unitAreaLocus A') ∈ W₀ ↔ z ∈ B := fun z => by
    rw [← hW₀]; rfl
  set W : Set X' := radialConeMap A' '' (I ×ˢ W₀) ∩ W' with hW
  have hWo : IsOpen W := (isOpen_box hIo hW₀o).inter hW'o
  have hWe : W ⊆ e'.source := fun w hw => hw.2.2.1
  have hWU : W ⊆ U' := fun w hw => hw.2.1
  have hyW : ((y' : unitAreaLocus A') : X') ∈ W := by
    refine ⟨?_, hyW'⟩
    have := (mem_box (A := A') (I := I) (U := W₀) (r := 1) (y := y')).2 ⟨h1I, (hmW₀ y').2 hyB⟩
    rwa [one_smul] at this
  have hWn : e' '' W ∈ 𝓝 (e' ((y' : unitAreaLocus A') : X')) :=
    (e'.isOpen_image_of_subset_source hWo hWe).mem_nhds ⟨_, hyW, rfl⟩
  -- the branches through the point lie in `J`
  let ι : Type := {i : Fin k // e' ((y' : unitAreaLocus A') : X') ∈ complexifiedSubspace (V i)}
  have hVJ : ∀ i : ι, V i.1 ≤ J := fun i => by
    refine le_of_near (e'.isOpen_image_of_subset_source hWo hWe) ⟨_, hyW, rfl⟩ i.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hwV
    have h2 : e' w ∈ e' '' U' ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace _)) :=
      ⟨⟨w, hWU hw, rfl⟩, mem_iUnion.2 ⟨i.1, hwV⟩⟩
    rw [← hbr] at h2
    obtain ⟨w₁, ⟨h3, ⟨r, z⟩, ⟨-, hz⟩, rfl⟩, h4⟩ := h2
    obtain rfl := e'.injOn (hUe' h3) (hWe hw) h4
    have hz' : z ∈ closure (MulAction.orbit SL(2, ℝ) x') := hsupp ▸ hz
    obtain ⟨hr, hzW⟩ := mem_box.1 hw.1
    have hzB := (hmW₀ ⟨z, hz'⟩).1 hzW
    have h5 := hr3 r hr ⟨z, hz'⟩ hzB
    show e' (r • ((z : unitAreaLocus A') : X')) ∈ _
    rw [h5]
    exact Submodule.smul_mem _ _ (hz2 _ hzB)
  have hinj : ∀ i : ι, InjOn T (V i.1) := fun i => hTJ.mono (hVJ i)
  have hρ : ∀ i : ι, ∃ μ₁ : Measure (complexifiedSubspace ((V i.1).map T)), μ₁.IsAddHaarMeasure ∧
      Measure.map Subtype.val μ₁ =
        Measure.map (fun v : complexifiedSubspace (V i.1) => cT T (v : PeriodSpace _)) (μV i.1) :=
            fun i => by
    have := (hc i.1).2.2
    exact haar_map (hinj i) (μV i.1)
  choose ρ hρ1 hρ2 using hρ
  have hO : ∀ i : ι, ∃ O ∈ 𝓝 (cT T (e' ((y' : unitAreaLocus A') : X'))),
      ∀ v ∈ complexifiedSubspace (V i.1), cT T v ∈ O → v ∈ e' '' W := fun i =>
    near_inj (hinj i) i.2 hWn
  choose O hO1 hO2 using hO
  refine ⟨B, L, ι, inferInstance, fun i => (V i.1).map T, fun i => c i.1, ρ, hBo, hyB,
    fun z hz => (hIB (mk_mem_prod (hII₀ h1I) (hBB₀ hz))).2, hLm, hLc, by rw [hLB _ hyB, hℓy],
    fun z hz => by rw [hLB z hz, hz1 z hz], fun i => ⟨?_, (hc i.1).2.1, hρ1 i⟩, I, hIo.mem_nhds h1I,
    ⋂ i, O i, by rw [hp]; exact Filter.iInter_mem.2 hO1, ?_⟩
  · rw [← hdim i.1]
    let L₁ : V i.1 →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) := T.domRestrict (V i.1)
    have h2 : LinearMap.range L₁ = (V i.1).map T := by
      rw [LinearMap.range_domRestrict]
    show Module.finrank ℝ ((V i.1).map T) = _
    rw [← h2]
    exact LinearMap.finrank_range_of_inj fun a b hab => Subtype.ext (hinj i a.2 b.2 hab)
  -- the identity
  intro I₁ U₁ hI₁ hU₁ hII hUe hUO
  set U : Set X := radialConeMap A '' (I₁ ×ˢ U₁) with hU
  have hUo : IsOpen U := isOpen_box hI₁ hU₁
  have heU : IsOpen (e '' U) := e.isOpen_image_of_subset_source hUo hUe
  refine Measure.ext fun G hG => ?_
  set G' : Set (PeriodSpace (abelianPeriodDim g m)) := G ∩ e '' U with hG'
  have hG'm : MeasurableSet G' := hG.inter heU.measurableSet
  have hTm : Measurable (cT T) := (cT T).continuous_of_finiteDimensional.measurable
  set K : Set (PeriodSpace (abelianPeriodDim g' m')) := e' '' W ∩ cT T ⁻¹' G' with hK
  have hKm : MeasurableSet K :=
    (e'.isOpen_image_of_subset_source hWo hWe).measurableSet.inter (hTm hG'm)
  -- the right side
  have hR : (∑ i : ι, c i.1 • (Measure.map Subtype.val (ρ i)).restrict (e '' U)) G =
      homogeneousConeMeasure A' n μ' (U' ∩ e' ⁻¹' K) := by
    rw [← map_chart_apply hU' hUe' _ hKm, hmap, sum_apply, sum_apply]
    have h2 : ∀ j : Fin k, (c j • (Measure.map Subtype.val (μV j)).restrict (e' '' U')) K =
        c j * μV j (Subtype.val ⁻¹' K) := fun j => by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hKm,
        inter_eq_left.2 (inter_subset_left.trans (image_mono hWU)),
        Measure.map_apply measurable_subtypeVal hKm]
    rw [Finset.sum_congr rfl fun j _ => h2 j]
    have h3 : ∀ i : ι, (c i.1 • (Measure.map Subtype.val (ρ i)).restrict (e '' U)) G =
        c i.1 * μV i.1 (Subtype.val ⁻¹' K) := fun i => by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hG, hρ2 i,
        Measure.map_apply (f := fun v : complexifiedSubspace (V i.1) => cT T (v : PeriodSpace _))
          (Measurable.comp (f := (Subtype.val : complexifiedSubspace (V i.1) → PeriodSpace _)) hTm
            measurable_subtypeVal) hG'm]
      congr 2
      ext v
      exact ⟨fun h => ⟨hO2 i v v.2 (mem_iInter.1 (hUO h.2) i), h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl fun i _ => h3 i]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin k =>
      e' ((y' : unitAreaLocus A') : X') ∈ complexifiedSubspace (V i))
      (fun j => c j * μV j (Subtype.val ⁻¹' K))]
    have h4 : ∀ i : {i : Fin k // ¬ e' ((y' : unitAreaLocus A') : X') ∈
        complexifiedSubspace (V i)}, c i.1 * μV i.1 (Subtype.val ⁻¹' K) = 0 := fun i => by
      rw [show (Subtype.val ⁻¹' K : Set (complexifiedSubspace (V i.1))) = ∅ from
        eq_empty_of_forall_notMem fun v hv => ?_, measure_empty, mul_zero]
      obtain ⟨w, hw, hwv⟩ := hv.1
      refine hw.2.2.2 (mem_iUnion₂.2 ⟨i.1, i.2, ?_⟩)
      rw [hwv]; exact v.2
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_const_zero, add_zero]
  rw [hR, map_chart_apply hUo hUe _ hG]
  -- both cones, on the product of the radii and the orbit closure
  have hHm : MeasurableSet (U ∩ e ⁻¹' G) := measurableSet_inter_chart hUo hUe hG
  have hHm' : MeasurableSet (U' ∩ e' ⁻¹' K) := measurableSet_inter_chart hU' hUe' hKm
  have hrm : Measurable (radialConeMap A) := (radialConeHomeomorph A).continuous.measurable
  have hrm' : Measurable (radialConeMap A') := (radialConeHomeomorph A').continuous.measurable
  have h0 := compl_null hsupp
  have := isProbabilityMeasure_onOrbCl h0
  set μh := onOrbCl x' μ' with hμh
  set N : Set (OrbCl x') := B ∩ L ⁻¹' U₁ with hN
  have hNm : MeasurableSet N := hBo.measurableSet.inter (hLm hU₁.measurableSet)
  have hvm : Measurable (Subtype.val : OrbCl x' → unitAreaLocus A') := measurable_subtypeVal
  have e1 : (radialWeightMeasure n).prod ((μh.restrict N).map L) =
      Measure.map (Prod.map id L) (((radialWeightMeasure n).prod μh).restrict (univ ×ˢ N)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.map_prod_map _ _ measurable_id
        hLm,
      Measure.map_id]
  have e2 : (radialWeightMeasure n).prod μ' =
      Measure.map (Prod.map id Subtype.val) ((radialWeightMeasure n).prod μh) := by
    rw [← Measure.map_prod_map _ _ measurable_id hvm, Measure.map_id, hμh, onOrbCl_map h0]
  have hm1 : Measurable (Prod.map id L : {r : ℝ // 0 < r} × OrbCl x' → _) := measurable_id.prodMap
      hLm
  have hm2 : Measurable (Prod.map id Subtype.val : {r : ℝ // 0 < r} × OrbCl x' → _) :=
    measurable_id.prodMap hvm
  rw [homogeneousConeMeasure_def, homogeneousConeMeasure_def, Measure.map_apply hrm hHm,
    Measure.map_apply hrm' hHm', e1, e2, Measure.map_apply hm1 (hrm hHm),
    Measure.map_apply hm2 (hrm' hHm'), Measure.restrict_apply (hm1 (hrm hHm))]
  congr 1
  ext ⟨r, z⟩
  constructor
  · rintro ⟨⟨h2, h3⟩, -, hz, hzU⟩
    have h2 : r • (L z : X) ∈ U := h2
    have h3 : e (r • (L z : X)) ∈ G := h3
    have hr : r ∈ I := hII (mem_box.1 h2).1
    have hw : r • ((z : unitAreaLocus A') : X') ∈ W :=
      ⟨mem_box.2 ⟨hr, (hmW₀ z).2 hz⟩, hr1 r hr z hz⟩
    refine ⟨hWU hw, ⟨_, hw, rfl⟩, ?_⟩
    show cT T (e' (r • ((z : unitAreaLocus A') : X'))) ∈ G'
    rw [← hr4 r hr z hz, ← hLB z hz]
    exact ⟨h3, _, h2, rfl⟩
  · rintro ⟨h2, ⟨w, hw, hwz⟩, h3⟩
    obtain rfl : w = r • ((z : unitAreaLocus A') : X') := e'.injOn (hWe hw) (hUe' h2) hwz
    obtain ⟨hr, hzW⟩ := mem_box.1 hw.1
    have hz := (hmW₀ z).1 hzW
    have h3 : cT T (e' (r • ((z : unitAreaLocus A') : X'))) ∈ G' := h3
    rw [← hr4 r hr z hz, ← hLB z hz] at h3
    obtain ⟨h4, u, hu, h5⟩ := h3
    have h6 : u = r • (L z : X) := e.injOn (hUe hu) (by rw [hLB z hz]; exact hr2 r hr z hz) h5
    rw [h6] at hu
    exact ⟨⟨hu, h4⟩, trivial, hz, (mem_box.1 hu).2⟩

include hS in
/-- **the image of the affine measure of the orbit closure of `x'` under a proper map `q` with
finite fibres that lifts linearly to the level cover is affine near every point** (tex 5244–5251) -/
theorem affineNearAt_map (hqc : IsProperMap q) (hqf : ∀ z, (q ⁻¹' {z}).Finite)
    (h1 : LinearLift g m g' m' pr q) (hpr : Continuous pr)
    {μ' : Measure (unitAreaLocus A')} (hμ : IsOrbitMeasure g' κ' x' μ') :
    ∃ d, 1 ≤ d ∧ ∀ y, AffineNearAt g m d pr ((onOrbCl x' μ').map q) y := by
  classical
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hsm : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  have hsupp := hμ.support
  obtain ⟨-, hprob, -, -, n, hn1, -, hloc⟩ := hμ.affine
  have h0 := compl_null hsupp
  have := isProbabilityMeasure_onOrbCl h0
  refine ⟨n, hn1, fun y W hW => ?_⟩
  set z := pr y with hzd
  have hy : pr y = z := rfl
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (y : X) with he0
  have he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X := chart_mem_atlas _ _
  have hye : (y : X) ∈ e.source := mem_chart_source _ _
  -- the fibre
  have hfin := hqf z
  have : Fintype (q ⁻¹' {z}) := hfin.fintype
  obtain ⟨Ds, hDs, hdisj⟩ := hfin.t2_separation
  have hpc := fun i : q ⁻¹' {z} =>
    piece_near (κ := κ) h1 hsupp hloc i.1 y (hy.trans i.2.symm) he hye
    ((hDs i.1).2.mem_nhds (hDs i.1).1)
  choose B L ι hι P c ρ hBo hyB hBD hLm hLc hLy hLq hPj I₀ hI₀ O hO hid using hpc
  -- the box downstairs
  have hE : ∀ᶠ s : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (1, y),
      s.1 • (s.2 : X) ∈ e.source ∩ W ∧ e (s.1 • (s.2 : X)) ∈ ⋂ i, O i := by
    have h3 : Tendsto (fun s : {r : ℝ // 0 < r} × unitAreaLocus A => s.1 • (s.2 : X))
        (𝓝 (1, y)) (𝓝 (y : X)) := by
      have h4 : Continuous fun s : {r : ℝ // 0 < r} × unitAreaLocus A => s.1 • (s.2 : X) := by
        fun_prop
      simpa using h4.tendsto (1, y)
    exact (h3.eventually (inter_mem (e.open_source.mem_nhds hye) hW)).and
      (((e.continuousAt hye).tendsto.comp h3).eventually (Filter.iInter_mem.2 hO))
  obtain ⟨Ia, hIa, Ua, hUa, hIU⟩ := mem_nhds_prod_iff.1 hE
  obtain ⟨I₁, hI₁s, hI₁, h1I⟩ := mem_nhds_iff.1 (inter_mem hIa (Filter.iInter_mem.2 hI₀))
  obtain ⟨U₁, hU₁s, hU₁, hyU₁⟩ := mem_nhds_iff.1 hUa
  set U : Set X := radialConeMap A '' (I₁ ×ˢ U₁) with hU
  have hUo : IsOpen U := isOpen_box hI₁ hU₁
  have hUe : U ⊆ e.source := by
    rintro _ ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
    exact (hIU (mk_mem_prod (hI₁s hr).1 (hU₁s hw))).1.1
  have hUW : U ⊆ W := by
    rintro _ ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
    exact (hIU (mk_mem_prod (hI₁s hr).1 (hU₁s hw))).1.2
  have hUO : ∀ i, e '' U ⊆ O i := by
    rintro i _ ⟨_, ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩, rfl⟩
    exact mem_iInter.1 (hIU (mk_mem_prod (hI₁s hr).1 (hU₁s hw))).2 i
  have hyU : ∀ w ∈ U₁, (w : X) ∈ U := fun w hw => by
    have := (mem_box (A := A) (I := I₁) (U := U₁) (r := 1) (y := w)).2 ⟨h1I, hw⟩
    rwa [one_smul] at this
  have hid' := fun i => hid i I₁ U₁ hI₁ hU₁ (fun r hr => mem_iInter.1 (hI₁s hr).2 i) hUe (hUO i)
  -- the pieces upstairs
  set N : q ⁻¹' {z} → Set (OrbCl x') := fun i => B i ∩ L i ⁻¹' U₁ with hN
  have hNm : ∀ i, MeasurableSet (N i) := fun i =>
    (hBo i).measurableSet.inter (hLm i hU₁.measurableSet)
  have hNn : ∀ i, N i ∈ 𝓝 i.1 := fun i => inter_mem ((hBo i).mem_nhds (hyB i))
    (hLc i (by rw [hLy i]; exact hU₁.mem_nhds hyU₁))
  have hNd : Pairwise (Function.onFun Disjoint N) := fun i j hij =>
    (hdisj i.2 j.2 fun h => hij (Subtype.ext h)).mono (inter_subset_left.trans (hBD i))
      (inter_subset_left.trans (hBD j))
  obtain ⟨Oz, hOz, hzO, hOs⟩ := MarkedPoints.exists_open_preimage_subset (y := z)
    hqc.isClosedMap (isOpen_iUnion fun i => isOpen_interior (s := N i)) (fun w hw =>
      mem_iUnion.2 ⟨⟨w, hw⟩, mem_interior_iff_mem_nhds.2 (hNn ⟨w, hw⟩)⟩)
  set μh := onOrbCl x' μ' with hμh
  set νi : q ⁻¹' {z} → Measure (unitAreaLocus A) := fun i => (μh.restrict (N i)).map (L i) with hνi
  have hqm : Measurable q := hqc.continuous.measurable
  let Sg := Σ i, ι i
  let eq := Fintype.equivFin Sg
  have hνf : IsFiniteMeasure (Measure.sum νi) := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun i _ => by
      rw [hνi, Measure.map_apply (hLm i) MeasurableSet.univ]
      exact measure_lt_top _ _
  refine ⟨Oz, Measure.sum νi, U, hνf, hOz, hzO, hUo, hyU y hyU₁, hUW, ?_, ?_, e, he, hUe,
    Fintype.card Sg, fun j => P (eq.symm j).1 (eq.symm j).2, fun j => c (eq.symm j).1 (eq.symm j).2,
    fun j => ρ (eq.symm j).1 (eq.symm j).2, fun j => hPj _ _, ?_⟩
  · -- the measure on the neighbourhood
    refine Measure.ext fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hsO := hs.inter hOz.measurableSet
    show (μh.map q) _ = _
    rw [Measure.map_apply hqm hsO, Measure.map_apply hpr.measurable hsO,
      Measure.sum_apply _ (hpr.measurable hsO), tsum_fintype]
    have h3 : ∀ i, νi i (pr ⁻¹' (s ∩ Oz)) = μh (q ⁻¹' (s ∩ Oz) ∩ N i) := fun i => by
      rw [hνi, Measure.map_apply (hLm i) (hpr.measurable hsO),
        Measure.restrict_apply (hLm i (hpr.measurable hsO))]
      congr 1
      ext w
      constructor
      · rintro ⟨h4, h5⟩
        refine ⟨?_, h5⟩
        show q w ∈ s ∩ Oz
        rw [← hLq i w h5.1]; exact h4
      · rintro ⟨h4, h5⟩
        refine ⟨?_, h5⟩
        show pr (L i w) ∈ s ∩ Oz
        rw [hLq i w h5.1]; exact h4
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← tsum_fintype (L := .unconditional _),
        ← measure_iUnion
      (fun i j hij => (hNd hij).mono inter_subset_right inter_subset_right)
      (fun i => (hqm hsO).inter (hNm i)), ← inter_iUnion]
    congr 1
    have hsN : q ⁻¹' (s ∩ Oz) ⊆ ⋃ i, N i := fun w hw =>
      iUnion_mono (fun i => interior_subset) (hOs hw.2)
    exact (inter_eq_left.2 hsN).symm
  · -- it is carried by the box
    have h3 : MeasurableSet {w : unitAreaLocus A | (w : X) ∉ U} :=
      measurable_subtypeVal hUo.measurableSet.compl
    rw [Measure.sum_apply _ h3, tsum_eq_zero_iff]
    intro i
    rw [hνi, Measure.map_apply (hLm i) h3, Measure.restrict_apply (hLm i h3)]
    rw [show L i ⁻¹' {w : unitAreaLocus A | (w : X) ∉ U} ∩ N i = ∅ from
      eq_empty_of_forall_notMem fun w hw => hw.1 (hyU _ hw.2.2), measure_empty]
  · -- the cone
    have hrm : Measurable (radialConeMap A) := (radialConeHomeomorph A).continuous.measurable
    have h3 : homogeneousConeMeasure A n (Measure.sum νi) =
        Measure.sum fun i => homogeneousConeMeasure A n (νi i) := by
      simp only [homogeneousConeMeasure_def]
      rw [Measure.prod_sum_right, Measure.map_sum hrm.aemeasurable]
    have hem : AEMeasurable e ((homogeneousConeMeasure A n (Measure.sum νi)).restrict U) :=
      (e.continuousOn.mono hUe).aemeasurable hUo.measurableSet
    rw [h3, Measure.restrict_sum _ hUo.measurableSet] at hem ⊢
    rw [Measure.map_sum hem, Measure.sum_fintype, Finset.sum_congr rfl fun i _ => hid' i]
    rw [← Fintype.sum_sigma' fun i j => c i j • (Measure.map Subtype.val (ρ i j)).restrict (e '' U)]
    exact (Equiv.sum_comp eq.symm fun s : Sg =>
      c s.1 s.2 • (Measure.map Subtype.val (ρ s.1 s.2)).restrict (e '' U)).symm

include hS in
/-- the same near every point of a space on which `pr` is onto -/
theorem affineNearOf_map (hqc : IsProperMap q) (hqf : ∀ z, (q ⁻¹' {z}).Finite)
    (h1 : LinearLift g m g' m' pr q) (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    {μ' : Measure (unitAreaLocus A')} (hμ : IsOrbitMeasure g' κ' x' μ') (z : Y) :
    AffineNearOf g m pr ((onOrbCl x' μ').map q) z := by
  obtain ⟨d, hd, h⟩ := affineNearAt_map (κ := κ) hqc hqf h1 hpr hμ
  obtain ⟨y, rfl⟩ := hsurj z
  exact ⟨⟨y, rfl⟩, d, hd, fun y' _ => h y'⟩

end General

end Sec13
end RationalBilliards
