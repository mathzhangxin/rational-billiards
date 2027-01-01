/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.LebesgueOnLeaves
import RationalBilliards.Lyapunov.CocycleInCover

/-!
# What the definition of a component gives

`Cover` records the component index by one defining field, `Cover.comp_iff`: a component is a
connected component of a fibre of the second row (tex 2203–2204).

* `locPlaque`: components are locally the plaques of the second row;
* `deckPermutes`: deck transformations permute the components;
* `continuous_Φ`, `sec7Inputs`: the parametrizations of Lemma 7.2 are continuous, and the structure
  `Sec7Inputs` holds as soon as the index space is standard Borel;
* `R_cont`: joint continuity of the relative translations (tex 2266–2268);
* `properDisc`, `flatInputs`: the deck group acts properly discontinuously;
* **`complete_of`**: the geometric half of Lemma 7.2 (tex 2224–2247), from properness of `M̃ → M`
  modulo the deck group (`Sat7.ProperMod`): a center with (5.4) and late compact returns lies on a
  complete component.

Nothing here uses that the support of `μ` is everything or that branches do not cross.
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups Manifold

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat8

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## 1. Components -/

/-- **Components are locally the plaques of the second row** (tex 2203–2204 with 768–769). -/
theorem locPlaque (G : Cover (g := g) (κ := κ) μ) : Sat7.LocPlaque G :=
  Sat7.locPlaque_of_connected G fun p q h => (G.comp_iff p q).2 h

/-- **Deck transformations permute the components** (a deck transformation is a homeomorphism that
maps fibres of the second row to fibres). -/
theorem deckPermutes (G : Cover (g := g) (κ := κ) μ) : G.DeckPermutesComponents := by
  have hc := G.comp_iff
  intro γ p q h
  refine Eq.symm ((hc _ _).2 ?_)
  have h1 := (hc p q).1 h.symm
  have h2 : (fun r => γ • r) '' connectedComponentIn {r | (G.dev r).2 = (G.dev p).2} p ⊆
      connectedComponentIn {r | (G.dev r).2 = (G.dev (γ • p)).2} (γ • p) := by
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ (G.deck_cont γ).continuousOn)
      ⟨p, mem_connectedComponentIn rfl, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have h3 : (G.dev r).2 = (G.dev p).2 := connectedComponentIn_subset _ _ hr
    show (G.dev (γ • r)).2 = (G.dev (γ • p)).2
    rw [G.dev_deck, G.dev_deck, h3]
  exact h2 ⟨q, h1, rfl⟩

/-! ## 2. Continuity of `Φ` and of the relative translations -/

/-- **`Φ` is continuous on complete components** (Lemma 7.2: "an injective local homeomorphism", tex
2208–2209): the field `Sec7Inputs.continuous_Φ`. -/
theorem continuous_Φ (G : Cover (g := g) (κ := κ) μ) (b : G.Cmp)
    (hb : b ∈ G.completeC) : Continuous (G.Φ b) := by
  have hloc := locPlaque G
  obtain ⟨x, y, ι, hι, hxy, hιy, hdev⟩ := G.dev_Φ b hb
  refine continuous_iff_continuousAt.2 fun w => ?_
  intro O hO
  obtain ⟨P, hP, hPc⟩ := hloc (G.Φ b w)
  obtain ⟨E, hE, hdE⟩ := G.dev_local (G.Φ b w)
  have hEd : ∀ r, (E r).1 = G.dev r := fun r => by rw [← hdE]
  let σ : (Fin (G.V.dV - 1) → ℝ) →
      {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} :=
    fun v => ⟨(x + ι v, y), by simp only [LinearMap.map_add₂, hxy, hιy, add_zero]⟩
  have hσ : Continuous σ :=
    ((continuous_const.add ι.continuous_of_finiteDimensional).prodMk continuous_const).subtype_mk _
  have hσw : σ w = E (G.Φ b w) := Subtype.ext (by rw [hEd, hdev])
  have h1 : Tendsto (fun v => E.symm (σ v)) (𝓝 w) (𝓝 (G.Φ b w)) := by
    have h2 := (E.continuousAt_symm (E.map_source hE)).tendsto
    rw [E.left_inv hE] at h2
    refine h2.comp ?_
    rw [← hσw]; exact hσ.tendsto w
  have h3 : ∀ᶠ v in 𝓝 w, σ v ∈ E.target :=
    hσ.continuousAt.preimage_mem_nhds (by rw [hσw]; exact E.open_target.mem_nhds (E.map_source hE))
  show ∀ᶠ v in 𝓝 w, G.Φ b v ∈ O
  filter_upwards [h1 hO, h1 hP, h3] with v hvO hvP hvt
  have hdq : G.dev (E.symm (σ v)) = (x + ι v, y) := by rw [← hEd, E.right_inv hvt]
  have hc : G.comp (E.symm (σ v)) = b := by
    rw [hPc _ hvP _ (mem_of_mem_nhds hP) (by rw [hdq, hdev]), G.comp_Φ b hb]
  obtain ⟨u, hu⟩ := G.surj_Φ b hb _ hc
  have : u = v := by
    refine hι ?_
    have := hdev u
    rw [hu, hdq, Prod.mk.injEq] at this
    exact (add_left_cancel this.1).symm
  subst this
  rw [hu]; exact hvO

/-- **`Sec7Inputs` for every cover** whose component index space is standard Borel (the field
`stdCmp` of `GeomData`; tex 2361–2362). -/
theorem sec7Inputs (G : Cover (g := g) (κ := κ) μ) (hstd : StandardBorelSpace G.Cmp) :
    Sec7Inputs G where
  continuous_Φ := continuous_Φ G
  measurableEq := inferInstance
  standardBorel := by
    have := G.locallyCompactSpace_Mt
    have := Labels.polishSpace_of_locallyCompact G.Mt
    infer_instance

/-- **The relative translations are jointly continuous on the complete locus** (tex 2266–2268, "by
finite chart continuation"): the field `StratumInputs.R_cont`. -/
theorem R_cont (G : Cover (g := g) (κ := κ) μ) :
    ContinuousOn (fun q : (Fin G.V.dV → ℝ) × G.Mt => G.Rw q.1 q.2)
      ((G.V.K : Set (Fin G.V.dV → ℝ)) ×ˢ (G.comp ⁻¹' G.completeC)) := by
  have hloc := locPlaque G
  let H := {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1}
  let F : G.Mt → H := fun p => ⟨G.dev p, G.dev_area p⟩
  have hF : IsLocalHomeomorph F := G.dev_local
  -- continuity on the product of subtypes
  let D := {w // w ∈ G.V.K} × {p : G.Mt // G.comp p ∈ G.completeC}
  suffices h : Continuous fun q : D => G.Rw q.1.1 q.2.1 by
    rw [continuousOn_iff_continuous_domRestrict]
    exact h.comp (f := fun z : ((G.V.K : Set (Fin G.V.dV → ℝ)) ×ˢ (G.comp ⁻¹' G.completeC) :
      Set _) => ((⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩) : D)) (by fun_prop)
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨⟨w, hw⟩, ⟨p, hp⟩⟩
  obtain ⟨x, y, ι, hι, hxy, hιy, hdev⟩ := G.dev_Φ _ hp
  obtain ⟨w₀, hw₀⟩ := G.surj_Φ _ hp p rfl
  obtain ⟨u, hu⟩ : ∃ u, ι u = w := by
    have hwy : w ∈ LinearMap.ker (G.V.Ωf.flip y) := (G.V.mem_K_iff w).1 hw y
    rw [← G.range_ι_eq hι hxy hιy] at hwy
    exact hwy
  let c : ℝ → G.Mt := fun s => G.Φ (G.comp p) (w₀ + s • u)
  have hc : Continuous c := (continuous_Φ G _ hp).comp (by fun_prop)
  have hcdev : ∀ s, G.dev (c s) = ((G.dev p).1 + s • w, (G.dev p).2) := fun s => by
    have h1 : G.dev p = (x + ι w₀, y) := by rw [← hdev, hw₀]
    rw [hdev, h1, map_add, map_smul, hu, add_assoc]
  -- the path of centers
  let S : D × ℝ → H := fun z => ⟨((G.dev z.1.2.1).1 + z.2 • z.1.1.1, (G.dev z.1.2.1).2), by
    rw [LinearMap.map_add₂, LinearMap.map_smul₂, G.dev_area,
      (G.V.mem_K_iff _).1 z.1.1.2, smul_zero, add_zero]⟩
  have hS : Continuous S := by
    have h1 : Continuous fun z : D × ℝ => G.dev z.1.2.1 :=
      G.dev_cont.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))
    have h2 : Continuous fun z : D × ℝ => z.2 • z.1.1.1 :=
      continuous_snd.smul (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))
    exact (((continuous_fst.comp h1).add h2).prodMk (continuous_snd.comp h1)).subtype_mk _
  -- `F` is injective near the compact path
  have hinj : InjOn F (c '' Icc (0 : ℝ) 1) := by
    rintro _ ⟨s, -, rfl⟩ _ ⟨s', -, rfl⟩ h
    refine G.eq_of_dev_fst_eq ?_ ?_ (congrArg (fun z : H => z.1.1) h)
    · rw [G.comp_Φ _ hp]; exact hp
    · rw [G.comp_Φ _ hp, G.comp_Φ _ hp]
  obtain ⟨t, hto, hct, htinj⟩ := hinj.exists_isOpen_superset (isCompact_Icc.image hc)
    (fun r _ => hF.continuous.continuousAt) (fun r _ => by
      obtain ⟨E, hE, hEF⟩ := hF r
      exact ⟨E.source, E.open_source.mem_nhds hE, by rw [hEF]; exact E.injOn⟩)
  have : Nonempty G.Mt := ⟨p⟩
  let τ : H → G.Mt := Function.invFunOn F t
  have hτ : LeftInvOn τ F t := htinj.leftInvOn_invFunOn
  have hTo : IsOpen (F '' t) := hF.isOpenMap t hto
  have hτc : ContinuousOn τ (F '' t) :=
    (hF.isOpenMap.domRestrict hto).continuousOn_image_of_leftInvOn hτ
  have hτF : ∀ z ∈ F '' t, F (τ z) = z := by rintro _ ⟨r, hr, rfl⟩; rw [hτ hr]
  let z₀ : D := (⟨w, hw⟩, ⟨p, hp⟩)
  have hSc : ∀ s, S (z₀, s) = F (c s) := fun s => Subtype.ext (hcdev s).symm
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ Icc (0 : ℝ) 1, S (z, s) ∈ F '' t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    exact hS.continuousAt.preimage_mem_nhds (hTo.mem_nhds (by
      rw [hSc]; exact ⟨c s, hct ⟨s, hs, rfl⟩, rfl⟩))
  have hc0 : c 0 = p := by simp only [c, zero_smul, add_zero]; exact hw₀
  have hpt : p ∈ t := hct ⟨0, by simp, hc0⟩
  have h2 : ∀ᶠ z : D in 𝓝 z₀, z.2.1 ∈ t :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt.preimage_mem_nhds (hto.mem_nhds hpt)
  have key : ∀ᶠ z : D in 𝓝 z₀, τ (S (z, 1)) = G.Rw z.1.1 z.2.1 := by
    filter_upwards [h1, h2] with z hz1 hz2
    let d : Icc (0 : ℝ) 1 → G.Mt := fun s => τ (S (z, s))
    have hd : Continuous d :=
      hτc.comp_continuous (hS.comp (by fun_prop)) fun s => hz1 s s.2
    have hddev : ∀ s, G.dev (d s) = ((G.dev z.2.1).1 + (s : ℝ) • z.1.1, (G.dev z.2.1).2) :=
      fun s => congrArg Subtype.val (hτF _ (hz1 s s.2))
    have hlc : IsLocallyConstant fun s => G.comp (d s) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
      obtain ⟨O, hO, hOc⟩ := hloc (d s)
      filter_upwards [hd.continuousAt.preimage_mem_nhds hO] with s' hs'
      exact hOc _ hs' _ (mem_of_mem_nhds hO) (by rw [hddev, hddev])
    have h5 := hlc.apply_eq_of_preconnectedSpace ⟨1, by simp⟩ ⟨0, by simp⟩
    have hd0 : d ⟨0, by simp⟩ = z.2.1 := by
      have : S (z, 0) = F z.2.1 := Subtype.ext (by simp [S, F])
      show τ (S (z, 0)) = _
      rw [this, hτ hz2]
    simp only [hd0] at h5
    obtain ⟨h6, h7⟩ := G.Rw_spec z.2.2 z.1.2
    refine G.eq_of_dev_fst_eq (by rw [h6]; exact z.2.2) (h5.trans h6.symm) ?_
    have h8 := hddev ⟨1, by simp⟩
    rw [h7]
    exact (congrArg Prod.fst h8).trans (by simp)
  have hS1 : Continuous fun z : D => S (z, 1) := hS.comp (by fun_prop)
  have h3 : ContinuousAt (fun z : D => τ (S (z, 1))) z₀ :=
    ContinuousAt.comp (f := fun z : D => S (z, 1)) (g := τ)
      (hτc.continuousAt (hTo.mem_nhds (h1.self_of_nhds 1 (by simp)))) hS1.continuousAt
  exact h3.congr key

/-! ## 3. Proper discontinuity of the deck action -/

/-- the pairing is continuous -/
lemma cont_Ω (V : VModel) :
    Continuous fun z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => V.Ωf z.1 z.2 := by
  have habs : Continuous V.absP := LinearMap.continuous_of_finiteDimensional _
  simp only [VModel.Ωf_apply]
  exact (habs.comp continuous_fst).dotProduct
    (Continuous.matrix_mulVec continuous_const (habs.comp continuous_snd))

/-- the area-one locus of `V × V` -/
abbrev H (V : VModel) := {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}

/-- the area-one locus is locally connected -/
theorem locConn (V : VModel) : LocallyConnectedSpace (H V) := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro h U hU
  let D : Set ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) := {z | 0 < V.Ωf z.1 z.2}
  have hD : IsOpen D := isOpen_lt continuous_const (cont_Ω V)
  let r : D → H V := fun z => ⟨((V.Ωf z.1.1 z.1.2)⁻¹ • z.1.1, z.1.2), by
    simp only [LinearMap.map_smul₂, smul_eq_mul]
    exact inv_mul_cancel₀ (ne_of_gt z.2)⟩
  have hr : Continuous r := by
    have h1 : Continuous fun z : D => V.Ωf z.1.1 z.1.2 := (cont_Ω V).comp continuous_subtypeVal
    have h2 : Continuous fun z : D => z.1.1 := continuous_fst.comp continuous_subtypeVal
    have h3 : Continuous fun z : D => z.1.2 := continuous_snd.comp continuous_subtypeVal
    exact (((h1.inv₀ fun z => ne_of_gt z.2).smul h2).prodMk h3).subtype_mk _
  have hhD : h.1 ∈ D := by show (0 : ℝ) < V.Ωf h.1.1 h.1.2; rw [h.2]; exact one_pos
  have hrh : ∀ (q : H V) (hq : q.1 ∈ D), r ⟨q.1, hq⟩ = q := fun q hq =>
    Subtype.ext (Prod.ext
      (by show (V.Ωf q.1.1 q.1.2)⁻¹ • q.1.1 = _; rw [q.2, inv_one, one_smul]) rfl)
  have h1 : r ⁻¹' U ∈ 𝓝 (⟨h.1, hhD⟩ : D) := hr.continuousAt.preimage_mem_nhds (by
    rw [hrh h hhD]; exact hU)
  obtain ⟨W, hW, hWU⟩ := mem_nhds_subtype _ _ _ |>.1 h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (hD.mem_nhds hhD))
  let c : Metric.ball h.1 ε → H V := fun z => r ⟨z.1, (hball z.2).2⟩
  have hc : Continuous c := hr.comp (continuous_subtypeVal.subtype_mk _)
  have : PreconnectedSpace (Metric.ball h.1 ε) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  refine ⟨range c, ?_, isPreconnected_range hc, ?_⟩
  · have h2 : Subtype.val ⁻¹' Metric.ball h.1 ε ∈ 𝓝 h :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    refine mem_of_superset h2 fun q hq => ⟨⟨q.1, hq⟩, hrh q _⟩
  · rintro _ ⟨z, rfl⟩
    exact hWU (hball z.2).1

/-- the marked cover is locally connected -/
theorem locConn_Mt (G : Cover (g := g) (κ := κ) μ) : LocallyConnectedSpace G.Mt := by
  have := locConn G.V
  let C : ChartedSpace (H G.V) G.Mt :=
    { atlas := univ
      chartAt := fun p => (G.dev_local p).choose
      mem_chart_source := fun p => (G.dev_local p).choose_spec.1
      chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyConnectedSpace (H G.V) G.Mt

/-- if a deck element carries a point near `k` to a point near `l`, then it carries `k` to `l` -/
theorem key (G : Cover (g := g) (κ := κ) μ) (k l : G.Mt) (hkl : G.pr k = G.pr l) :
    ∃ O ∈ 𝓝 k, ∃ P ∈ 𝓝 l, ∀ γ : G.Γ, ∀ q ∈ O, γ • q ∈ P → γ • k = l := by
  have := locConn_Mt G
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr k : X)
  have heA : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X := chart_mem_atlas _ _
  obtain ⟨ι, hι, hev, -⟩ := G.chart k e heA (mem_chart_source _ _)
  obtain ⟨ι', hι', hev', -⟩ := G.chart l e heA (by rw [← hkl]; exact mem_chart_source _ _)
  obtain ⟨a, has, hao, hka⟩ := mem_nhds_iff.1 hev
  obtain ⟨b, hbs, hbo, hlb⟩ := mem_nhds_iff.1 hev'
  -- on the overlap the deck matrix is determined
  have hρ : ∀ γ : G.Γ, ∀ q ∈ a, γ • q ∈ b → ∀ v, ι' (G.ρ γ v) = ι v := by
    intro γ q hq hγq v
    have h1 : ∀ᶠ r in 𝓝 q, ι (G.dev r).1 = (ι' ∘ₗ (G.ρ γ).toLinearMap) (G.dev r).1 := by
      filter_upwards [hao.mem_nhds hq,
        (G.deck_cont γ).continuousAt.preimage_mem_nhds (hbo.mem_nhds hγq)] with r hr1 hr2
      have e1 := has hr1
      have e2 := hbs hr2
      simp only [mem_ofPred_eq] at e1 e2
      rw [G.pr_deck, e1, G.dev_deck] at e2
      exact congrArg Prod.fst e2
    exact (LinearMap.congr_fun (G.linearMap_eq_of_eventually q _ _ h1) v).symm
  by_cases hex : ∃ γ₀ : G.Γ, ∃ q ∈ a, γ₀ • q ∈ b
  swap
  · push Not at hex
    exact ⟨a, hao.mem_nhds hka, b, hbo.mem_nhds hlb, fun γ q hq hq' => absurd hq' (hex γ q hq)⟩
  obtain ⟨γ₀, q₀, hq₀, hq₀'⟩ := hex
  have hρ₀ := hρ γ₀ q₀ hq₀ hq₀'
  have hρeq : ∀ γ : G.Γ, ∀ q ∈ a, γ • q ∈ b → ∀ v, G.ρ γ v = G.ρ γ₀ v := fun γ q h1 h2 v =>
    hι' ((hρ γ q h1 h2 v).trans (hρ₀ v).symm)
  obtain ⟨E, hlE, hE⟩ := G.dev_local l
  have hEd : ∀ r, (E r).1 = G.dev r := fun r => by rw [← hE]
  -- `T` moves the developed rows near `k` to those near `l`
  let T : G.Mt → H G.V := fun r => ⟨(G.ρ γ₀ (G.dev r).1, G.ρ γ₀ (G.dev r).2), by
    rw [G.ρ_symp, G.dev_area]⟩
  have hT : Continuous T := by
    have hc : Continuous (G.ρ γ₀) :=
      LinearMap.continuous_of_finiteDimensional (G.ρ γ₀).toLinearMap
    exact ((hc.comp (continuous_fst.comp G.dev_cont)).prodMk
      (hc.comp (continuous_snd.comp G.dev_cont))).subtype_mk _
  have hTk : T k = E l := by
    refine Subtype.ext ?_
    rw [hEd]
    have e1 := has hka
    have e2 := hbs hlb
    simp only [mem_ofPred_eq] at e1 e2
    rw [← hkl, e1, Prod.mk.injEq] at e2
    refine Prod.ext (hι' ?_) (hι' ?_)
    · rw [hρ₀]; exact e2.1
    · rw [hρ₀]; exact e2.2
  set W : Set G.Mt := a ∩ T ⁻¹' E.target with hW
  have hWo : IsOpen W := hao.inter (hT.isOpen_preimage _ E.open_target)
  have hkW : k ∈ W := ⟨hka, by show T k ∈ E.target; rw [hTk]; exact E.map_source hlE⟩
  set N := connectedComponentIn W k
  have hNo : IsOpen N := hWo.connectedComponentIn
  have hNW : N ⊆ W := connectedComponentIn_subset _ _
  have hNc : IsPreconnected N := isPreconnected_connectedComponentIn
  have hkN : k ∈ N := mem_connectedComponentIn hkW
  refine ⟨N, hNo.mem_nhds hkN, b ∩ E.source,
    (hbo.inter E.open_source).mem_nhds ⟨hlb, hlE⟩, ?_⟩
  intro γ q hq hγq
  have hγ := hρeq γ q (hNW hq).1 hγq.1
  have hdev : ∀ r, G.dev (γ • r) = (T r).1 := fun r => by
    rw [G.dev_deck, hγ, hγ]
  let σ : G.Mt → G.Mt := fun r => E.symm (T r)
  have hσ : ContinuousOn σ N := E.continuousOn_symm.comp hT.continuousOn fun r hr => (hNW hr).2
  have hstep : ∀ r ∈ N, γ • r ∈ E.source → γ • r = σ r := by
    intro r hr hrs
    refine E.injOn hrs (E.map_target (hNW hr).2) ?_
    show E (γ • r) = E (E.symm (T r))
    rw [E.right_inv (hNW hr).2]
    exact Subtype.ext (by rw [hEd, hdev])
  have : PreconnectedSpace N := Subtype.preconnectedSpace hNc
  let Z : Set N := {r | γ • r.1 = σ r.1}
  have hσ' : Continuous fun r : N => σ r.1 := continuousOn_iff_continuous_domRestrict.1 hσ
  have hγc : Continuous fun r : N => γ • r.1 := (G.deck_cont γ).comp continuous_subtypeVal
  have hZc : IsClosed Z := isClosed_eq hγc hσ'
  have hZo : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    have h1 : γ • r.1 ∈ E.source := by
      rw [show γ • r.1 = σ r.1 from hr]; exact E.map_target (hNW r.2).2
    filter_upwards [hγc.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds h1)] with s hs
    exact hstep s.1 s.2 hs
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨⟨q, hq⟩, hstep q hq hγq.2⟩
  have h2 : (⟨k, hkN⟩ : N) ∈ Z := by rw [hZ]; trivial
  have h3 : γ • k = E.symm (T k) := h2
  rw [h3, hTk, E.left_inv hlE]

/-- **`FlatInputs.properDisc` is a theorem about every `Cover`.** -/
theorem properDisc (G : Cover (g := g) (κ := κ) μ) : ProperlyDiscontinuousSMul G.Γ G.Mt := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have hloc : ∀ z : G.Mt × G.Mt, ∃ O ∈ 𝓝 z, {γ : G.Γ | ∃ w ∈ O, γ • w.1 = w.2}.Finite := by
    rintro ⟨k, l⟩
    by_cases h : G.pr k = G.pr l
    · obtain ⟨O, hO, P, hP, hOP⟩ := key G k l h
      refine ⟨O ×ˢ P, prod_mem_nhds hO hP, Set.Subsingleton.finite ?_⟩
      rintro γ ⟨w, hw, hγ⟩ γ' ⟨w', hw', hγ'⟩
      have h1 := hOP γ w.1 hw.1 (hγ ▸ hw.2)
      have h2 := hOP γ' w'.1 hw'.1 (hγ' ▸ hw'.2)
      have h3 := G.deck_free (γ⁻¹ * γ') k (by rw [mul_smul, h2, ← h1, inv_smul_smul])
      exact (inv_mul_eq_one.1 h3)
    · refine ⟨{w | G.pr w.1 ≠ G.pr w.2}, (isOpen_ne_fun (G.pr_cont.comp continuous_fst)
        (G.pr_cont.comp continuous_snd)).mem_nhds h, ?_⟩
      refine Set.finite_empty.subset ?_
      rintro γ ⟨w, hw, hγ⟩
      exact absurd (show G.pr w.1 = G.pr w.2 by rw [← hγ, G.pr_deck]) hw
  choose O hO hfin using hloc
  obtain ⟨t, -, ht⟩ := (hK.prod hL).elim_nhds_subcover O fun z _ => hO z
  refine (t.finite_toSet.biUnion fun z _ => hfin z).subset ?_
  intro γ hγ
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hγ
  have h1 := ht (show (x, γ • x) ∈ K ×ˢ L from ⟨hx, hy⟩)
  simp only [mem_iUnion] at h1 ⊢
  obtain ⟨z, hz, h2⟩ := h1
  exact ⟨z, hz, (x, γ • x), h2, rfl⟩

/-- the structure `FlatInputs` from properness of `M̃ → M` modulo the deck group -/
theorem flatInputs (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) : FlatInputs G where
  properDisc := properDisc G
  proper := hG

/-! ## 4. The geometric half of Lemma 7.2 (tex 2224–2247) -/

/-- the developing map is locally injective -/
theorem isLocallyInjective_dev (G : Cover (g := g) (κ := κ) μ) : IsLocallyInjective G.dev := by
  refine isLocallyInjective_iff_nhds.2 fun p => ?_
  obtain ⟨E, hE, hdE⟩ := G.dev_local p
  refine ⟨E.source, E.open_source.mem_nhds hE, fun q hq q' hq' h => E.injOn hq hq' ?_⟩
  rw [← hdE]
  exact Subtype.ext h

/-- **Uniform local sections over a compact set** ("lift its finitely many return charts to the
corresponding sheets. Their margins in the local flat norms are uniform", tex 2227–2229): over a
compact set of the cover, every first-row displacement of norm below one `ε` can be made by a
continuous section of the developing map. -/
theorem exists_margin (G : Cover (g := g) (κ := κ) μ) {L : Set G.Mt} (hL : IsCompact L) :
    ∃ ε > 0, ∀ r ∈ L, ∃ σ : (Fin G.V.dV → ℝ) → G.Mt,
      ContinuousOn σ {v | ‖v‖ < ε ∧ G.V.Ωf v (G.dev r).2 = 0} ∧ σ 0 = r ∧
      ∀ v, ‖v‖ < ε → G.V.Ωf v (G.dev r).2 = 0 →
        G.dev (σ v) = ((G.dev r).1 + v, (G.dev r).2) := by
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ r ∈ L, ∃ σ : (Fin G.V.dV → ℝ) → G.Mt,
      ContinuousOn σ {v | ‖v‖ < ε ∧ G.V.Ωf v (G.dev r).2 = 0} ∧ σ 0 = r ∧
      ∀ v, ‖v‖ < ε → G.V.Ωf v (G.dev r).2 = 0 →
        G.dev (σ v) = ((G.dev r).1 + v, (G.dev r).2) := by
    refine hL.eventually_forall_of_forall_eventually fun q₀ _ => ?_
    obtain ⟨E, hE, hdE⟩ := G.dev_local q₀
    have hEd : ∀ r, (E r).1 = G.dev r := fun r => by rw [← hdE]
    obtain ⟨B, hB, hBt⟩ := isOpen_induced_iff.1 E.open_target
    have hqB : G.dev q₀ ∈ B := by
      have h1 : E q₀ ∈ Subtype.val ⁻¹' B := by rw [hBt]; exact E.map_source hE
      have h2 : (E q₀).1 ∈ B := h1
      rwa [hEd] at h2
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hB _ hqB
    have h1 : ∀ᶠ z : ℝ × G.Mt in 𝓝 (0, q₀), z.1 < ε₀ / 2 :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < ε₀ / 2 from half_pos hε₀))
    have h2 : ∀ᶠ z : ℝ × G.Mt in 𝓝 (0, q₀), z.2 ∈ E.source :=
      continuous_snd.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds hE)
    have h3 : ∀ᶠ z : ℝ × G.Mt in 𝓝 (0, q₀), G.dev z.2 ∈ Metric.ball (G.dev q₀) (ε₀ / 2) :=
      (G.dev_cont.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (half_pos hε₀))
    filter_upwards [h1, h2, h3] with ⟨ε, r⟩ hε hr hrb
    simp only at hε hr hrb
    obtain ⟨s, hs⟩ : ∃ s : (Fin G.V.dV → ℝ) →
        {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1},
        ∀ v, G.V.Ωf v (G.dev r).2 = 0 → (s v).1 = ((G.dev r).1 + v, (G.dev r).2) := by
      classical
      refine ⟨fun v => if hv : G.V.Ωf v (G.dev r).2 = 0 then ⟨((G.dev r).1 + v, (G.dev r).2), by
        rw [LinearMap.map_add₂, hv, add_zero, G.dev_area]⟩ else E r, fun v hv => ?_⟩
      simp only [hv, ↓reduceDIte]
    have hst : ∀ v, ‖v‖ < ε → G.V.Ωf v (G.dev r).2 = 0 → s v ∈ E.target := by
      intro v hv hvy
      rw [← hBt]
      refine hball ?_
      rw [hs v hvy, Metric.mem_ball]
      have h4 : dist ((G.dev r).1 + v, (G.dev r).2) (G.dev r) < ε₀ / 2 := by
        have h5 : dist ((G.dev r).1 + v, (G.dev r).2) (G.dev r) = ‖v‖ := by
          rw [Prod.dist_eq]
          simp
        rw [h5]; exact hv.trans hε
      calc dist ((G.dev r).1 + v, (G.dev r).2) (G.dev q₀)
          ≤ dist ((G.dev r).1 + v, (G.dev r).2) (G.dev r) + dist (G.dev r) (G.dev q₀) :=
            dist_triangle _ _ _
        _ < ε₀ / 2 + ε₀ / 2 := add_lt_add h4 hrb
        _ = ε₀ := add_halves _
    have hsc : ContinuousOn s {v | ‖v‖ < ε ∧ G.V.Ωf v (G.dev r).2 = 0} := by
      have h6 : ContinuousOn (Subtype.val ∘ s) {v | ‖v‖ < ε ∧ G.V.Ωf v (G.dev r).2 = 0} :=
        ContinuousOn.congr (f := fun v => ((G.dev r).1 + v, (G.dev r).2))
          ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
          fun v hv => hs v hv.2
      exact fun v hv => tendsto_subtype_rng.2 (h6 v hv)
    refine ⟨fun v => E.symm (s v), E.continuousOn_symm.comp hsc fun v hv => hst v hv.1 hv.2, ?_, ?_⟩
    · have h5 : s 0 = E r := by
        refine Subtype.ext ?_
        rw [hs 0 (by rw [map_zero, LinearMap.zero_apply]), add_zero, hEd]
      show E.symm (s 0) = r
      rw [h5]
      exact E.left_inv hr
    · intro v hv hvy
      show G.dev (E.symm (s v)) = _
      rw [← hEd, E.right_inv (hst v hv hvy), hs v hvy]
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε / 2, half_pos hε, h (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)⟩

/-- **A section over a ball of any radius** ("take one such return so late … Invert the local chart
there and apply the lifted forward flow for time `l`. This gives a continuous map `Φ_R` of the whole
open ball, taking zero to `p`, whose developed rows are exactly `(x + w, y)`", tex 2231–2239). -/
theorem exists_section_ball (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) (p : G.Mt)
    (hy : G.YperpEventually p) (hr : G.LateCompactReturns p) (R : ℝ) :
    ∃ σ : (Fin G.V.dV → ℝ) → G.Mt,
      ContinuousOn σ {v | ‖v‖ < R ∧ G.V.Ωf v (G.dev p).2 = 0} ∧ σ 0 = p ∧
      ∀ v, ‖v‖ < R → G.V.Ωf v (G.dev p).2 = 0 →
        G.dev (σ v) = ((G.dev p).1 + v, (G.dev p).2) := by
  obtain ⟨Kc, hKc, hfr⟩ := hr
  obtain ⟨L, hL, hLp⟩ := hG Kc hKc
  obtain ⟨C, δ, hδ, hC⟩ := hy
  obtain ⟨C₁, hC₁, hcmp⟩ := G.harmQ_comparable_on_compact L hL
  obtain ⟨C₂, hC₂, hcmp₂⟩ := G.harmQ_comparable_on_compact {p} isCompact_singleton
  obtain ⟨ε, hε, hmar⟩ := exists_margin G hL
  have hlim : Tendsto (fun l : ℕ => C₁ * ((C * Real.exp (-(δ * l))) ^ 2 * (C₂ * R ^ 2))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ => Real.exp (-(δ * (l : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
    have h2 := (((h1.const_mul C).pow 2).mul_const (C₂ * R ^ 2)).const_mul C₁
    simpa using h2
  obtain ⟨l, hret, hyl, hsl⟩ := (hfr.and_eventually
    (hC.and (hlim.eventually (gt_mem_nhds (pow_pos hε 2))))).exists
  obtain ⟨γ, hγ⟩ := hLp (SL2.aSL (-(l : ℝ)) • p) (by rw [G.pr_smul]; exact hret)
  set r := γ • SL2.aSL (-(l : ℝ)) • p with hrdef
  have hrd : G.dev r = (G.ρ γ (Real.exp (-(l : ℝ)) • (G.dev p).1),
      G.ρ γ (Real.exp (l : ℝ) • (G.dev p).2)) := by
    rw [hrdef, G.dev_deck, G.dev_aSL, neg_neg]
  let T : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
    (G.ρ γ).toLinearMap ∘ₗ (Real.exp (-(l : ℝ)) • LinearMap.id)
  have hTa : ∀ w, T w = G.ρ γ (Real.exp (-(l : ℝ)) • w) := fun w => rfl
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hTy : ∀ w, G.V.Ωf w (G.dev p).2 = 0 → G.V.Ωf (T w) (G.dev r).2 = 0 := by
    intro w hw
    rw [hrd, hTa, G.ρ_symp]
    simp only [map_smul, LinearMap.smul_apply, hw, smul_zero]
  have hTn : ∀ w, ‖w‖ < R → G.V.Ωf w (G.dev p).2 = 0 → ‖T w‖ < ε := by
    intro w hwR hw
    have h1 := (hcmp r hγ (T w)).1
    rw [hrdef, hTa, G.harmQ_deck, G.harmQ_smul] at h1
    have h3 : Real.exp (-(l : ℝ)) ^ 2 = Real.exp (-(2 * (l : ℝ))) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h3] at h1
    have h5 : G.harmQ p w ≤ C₂ * R ^ 2 := (hcmp₂ p rfl w).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwR.le 2) hC₂.le)
    have h4 : ‖T w‖ ^ 2 < ε ^ 2 := by
      rw [hTa]
      exact ((h1.trans (mul_le_mul_of_nonneg_left ((hyl w hw).trans
        (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))) hC₁.le))).trans_lt hsl
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h4
  obtain ⟨σ, hσc, hσ0, hσd⟩ := hmar r hγ
  have hinv : ∀ u, G.ρ γ⁻¹ (G.ρ γ u) = u := fun u => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  refine ⟨fun w => SL2.aSL (l : ℝ) • γ⁻¹ • σ (T w), ?_, ?_, ?_⟩
  · exact ((G.continuous_smul_const _).comp (G.deck_cont γ⁻¹)).comp_continuousOn
      (hσc.comp hTc.continuousOn fun w hw => ⟨hTn w hw.1 hw.2, hTy w hw.2⟩)
  · simp only [map_zero, hσ0, hrdef, inv_smul_smul]
    rw [smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  · intro w hwR hw
    simp only
    rw [G.dev_aSL, G.dev_deck, hσd _ (hTn w hwR hw) (hTy w hw), hrd, hTa]
    simp only [← map_add, hinv, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel,
      neg_add_cancel, Real.exp_zero, one_smul]

/-- **A global section gives a complete component** ("Its image is closed in the fiber as well …
Connectedness now identifies the image with exactly the component of `p`", tex 2242–2247). -/
theorem complete_of_section (G : Cover (g := g) (κ := κ) μ) (p : G.Mt)
    (Φ : (Fin G.V.dV → ℝ) → G.Mt) (hΦc : ContinuousOn Φ {v | G.V.Ωf v (G.dev p).2 = 0})
    (hΦ0 : Φ 0 = p)
    (hΦd : ∀ v, G.V.Ωf v (G.dev p).2 = 0 → G.dev (Φ v) = ((G.dev p).1 + v, (G.dev p).2)) :
    G.comp p ∈ G.completeC := by
  set Y : Set (Fin G.V.dV → ℝ) := {v | G.V.Ωf v (G.dev p).2 = 0} with hY
  have hYc : IsPreconnected Y := by
    have h1 : Convex ℝ Y := by
      have : Y = (LinearMap.ker (G.V.Ωf.flip (G.dev p).2) : Set _) := rfl
      rw [this]; exact Submodule.convex _
    exact h1.isPreconnected
  have h0Y : (0 : Fin G.V.dV → ℝ) ∈ Y := by simp [hY]
  set F : Set G.Mt := {r | (G.dev r).2 = (G.dev p).2} with hF
  set C : Set G.Mt := connectedComponentIn F p with hC
  have hpF : p ∈ F := rfl
  have hcY : ∀ q ∈ F, (G.dev q).1 - (G.dev p).1 ∈ Y := by
    intro q hq
    have h1 := G.dev_area q
    rw [show (G.dev q).2 = (G.dev p).2 from hq] at h1
    show G.V.Ωf ((G.dev q).1 - (G.dev p).1) (G.dev p).2 = 0
    rw [map_sub, LinearMap.sub_apply, h1, G.dev_area, sub_self]
  -- every point of the component is the value of the section at its displacement
  have key : ∀ q ∈ C, Φ ((G.dev q).1 - (G.dev p).1) = q := by
    have hsub : C ⊆ F := connectedComponentIn_subset _ _
    refine (T2Space.isSeparatedMap G.dev).eqOn_of_comp_eqOn (isLocallyInjective_dev G)
      isPreconnected_connectedComponentIn ?_ continuousOn_id ?_ (mem_connectedComponentIn hpF) ?_
    · exact hΦc.comp ((continuous_fst.comp G.dev_cont).sub continuous_const).continuousOn
        fun q hq => hcY q (hsub hq)
    · intro q hq
      show G.dev (Φ _) = G.dev q
      rw [hΦd _ (hcY q (hsub hq)), add_sub_cancel]
      exact Prod.ext rfl (hsub hq).symm
    · show Φ _ = p
      rw [sub_self, hΦ0]
  refine ⟨p, rfl, fun w hw => ⟨Φ w, ?_, hΦd w hw⟩, fun q q' hq hq' h => ?_⟩
  · refine G.comp_eq_of_isPreconnected (hYc.image Φ hΦc) ⟨0, h0Y, hΦ0⟩ ⟨w, hw, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [hΦd v hv]
  · rw [← key q ((G.comp_iff p q).1 hq), ← key q' ((G.comp_iff p q').1 hq'), h]

/-- (D) the developing map has a continuous section through `p` over the displacements `w ∈ y^⊥` of
norm less than `R` -/
def HasSection (G : Cover (g := g) (κ := κ) μ) (p : G.Mt) (R : ℝ) : Prop :=
  ∃ σ : (Fin G.V.dV → ℝ) → G.Mt,
    ContinuousOn σ {v | ‖v‖ < R ∧ G.V.Ωf v (G.dev p).2 = 0} ∧ σ 0 = p ∧
    ∀ v, ‖v‖ < R → G.V.Ωf v (G.dev p).2 = 0 → G.dev (σ v) = ((G.dev p).1 + v, (G.dev p).2)

/-- **Sections over balls of every integer radius give a complete component** ("Gluing over integer
radii gives an injective local homeomorphism", tex 2239–2242). -/
theorem complete_of_balls (G : Cover (g := g) (κ := κ) μ) (p : G.Mt)
    (h : ∀ n : ℕ, HasSection G p (n + 1)) : G.comp p ∈ G.completeC := by
  choose σ hσc hσ0 hσd using h
  let D : ℕ → Set (Fin G.V.dV → ℝ) := fun n => {v | ‖v‖ < (n : ℝ) + 1 ∧ G.V.Ωf v (G.dev p).2 = 0}
  have hDc : ∀ n, IsPreconnected (D n) := fun n => by
    have h1 : D n = Metric.ball 0 ((n : ℝ) + 1) ∩
        (LinearMap.ker (G.V.Ωf.flip (G.dev p).2) : Set _) := by
      ext v; simp [D, LinearMap.mem_ker]
    rw [h1]
    exact ((convex_ball _ _).inter (Submodule.convex _)).isPreconnected
  have hD0 : ∀ n, (0 : Fin G.V.dV → ℝ) ∈ D n := fun n => ⟨by simp; positivity, by simp⟩
  have hmono : ∀ {a b : ℕ}, a ≤ b → D a ⊆ D b := fun h v hv =>
    ⟨hv.1.trans_le (by gcongr), hv.2⟩
  -- "Any two such maps agree on the smaller ball" (tex 2239–2241)
  have hag : ∀ {a b : ℕ}, a ≤ b → EqOn (σ a) (σ b) (D a) := by
    intro a b hab
    refine (T2Space.isSeparatedMap G.dev).eqOn_of_comp_eqOn (isLocallyInjective_dev G) (hDc a)
      (hσc a) ((hσc b).mono (hmono hab)) (fun v hv => ?_) (hD0 a) (by rw [hσ0, hσ0])
    show G.dev (σ a v) = G.dev (σ b v)
    rw [hσd a v hv.1 hv.2, hσd b v (hmono hab hv).1 hv.2]
  let N : (Fin G.V.dV → ℝ) → ℕ := fun v => ⌈‖v‖⌉₊
  have hN : ∀ v, G.V.Ωf v (G.dev p).2 = 0 → v ∈ D (N v) := fun v hv =>
    ⟨(Nat.le_ceil _).trans_lt (lt_add_one _), hv⟩
  refine complete_of_section G p (fun v => σ (N v) v) ?_ (hσ0 _)
    fun v hv => hσd _ v (hN v hv).1 hv
  intro v hv
  have h1 := (hσc (N v)) v (hN v hv)
  have hn : ∀ᶠ u in 𝓝[{v | G.V.Ωf v (G.dev p).2 = 0}] v, u ∈ D (N v) := by
    have h2 : ∀ᶠ u in 𝓝 v, ‖u‖ < (N v : ℝ) + 1 :=
      continuous_norm.continuousAt.eventually_lt_const (hN v hv).1
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  have h3 : ContinuousWithinAt (σ (N v)) {v | G.V.Ωf v (G.dev p).2 = 0} v :=
    h1.mono_of_mem_nhdsWithin hn
  refine h3.congr_of_eventuallyEq ?_ rfl
  filter_upwards [hn, self_mem_nhdsWithin] with u hu1 hu2
  rcases le_total (N u) (N v) with h | h
  · exact hag h (hN u hu2)
  · exact (hag h hu1).symm

/-- **The geometric half of Lemma 7.2** (tex 2224–2247): a center `p = (x, y)` with (5.4)
eventually and arbitrarily late compact returns downstairs lies on a complete component.  From the
cover and its properness modulo the deck group. -/
theorem complete_of (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) (p : G.Mt)
    (hy : G.YperpEventually p) (hr : G.LateCompactReturns p) : G.comp p ∈ G.completeC :=
  complete_of_balls G p fun n => exists_section_ball G hG p hy hr (n + 1)

/-! ## 5. The complete points form a `G_δ` set (tex 2249–2258) -/

/-- a complete point has sections over balls of every radius -/
theorem hasSection_of_complete (G : Cover (g := g) (κ := κ) μ) {p : G.Mt}
    (hp : G.comp p ∈ G.completeC) (R : ℝ) : HasSection G p R := by
  obtain ⟨x, y, ι, hι, hxy, hιy, hdev⟩ := G.dev_Φ _ hp
  obtain ⟨w₀, hw₀⟩ := G.surj_Φ _ hp p rfl
  have hpd : G.dev p = (x + ι w₀, y) := by rw [← hdev, hw₀]
  obtain ⟨l, hl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have hr : ∀ v, G.V.Ωf v y = 0 → ι (l v) = v := by
    intro v hv
    have h1 : v ∈ LinearMap.ker (G.V.Ωf.flip y) := hv
    rw [← G.range_ι_eq hι hxy hιy] at h1
    obtain ⟨u, rfl⟩ := h1
    exact congrArg ι (LinearMap.congr_fun hl u)
  refine ⟨fun v => G.Φ (G.comp p) (w₀ + l v), ?_, by simp only [map_zero, add_zero, hw₀], ?_⟩
  · exact ((continuous_Φ G _ hp).comp
      (continuous_const.add l.continuous_of_finiteDimensional)).continuousOn
  · intro v _ hv
    rw [hpd] at hv ⊢
    simp only
    rw [hdev, map_add, hr v hv, add_assoc]

/-- **Having a section over a ball larger than `R` is an open condition** ("Requiring this domain to
contain the whole closed ball of radius `m` over `p` is an open condition in `p`, by compactness in
a local trivialization", tex 2251–2254). -/
theorem isOpen_hasSection (G : Cover (g := g) (κ := κ) μ) (R : ℝ) :
    IsOpen {p : G.Mt | ∃ R' > R, HasSection G p R'} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨R', hR', σ, hσc, hσ0, hσd⟩
  by_cases hR0 : R < 0
  · refine Filter.mem_of_superset univ_mem fun q _ => ⟨0, hR0, fun _ => q, continuousOn_const, rfl,
      fun v hv => absurd hv (not_lt.2 (norm_nonneg _))⟩
  rw [not_lt] at hR0
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_between hR'
  have hR₁0 : 0 ≤ R₁ := hR0.trans hR₁.le
  let H := {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1}
  let F : G.Mt → H := fun p => ⟨G.dev p, G.dev_area p⟩
  have hF : IsLocalHomeomorph F := G.dev_local
  -- the compact image of the closed ball
  set Bc : Set (Fin G.V.dV → ℝ) := Metric.closedBall 0 R₁ ∩ {v | G.V.Ωf v (G.dev p).2 = 0} with hBc
  have hcl : IsClosed {v : Fin G.V.dV → ℝ | G.V.Ωf v (G.dev p).2 = 0} :=
    isClosed_eq (G.V.Ωf.flip (G.dev p).2).continuous_of_finiteDimensional continuous_const
  have hBcc : IsCompact Bc := (isCompact_closedBall 0 R₁).inter_right hcl
  have hBs : Bc ⊆ {v | ‖v‖ < R' ∧ G.V.Ωf v (G.dev p).2 = 0} := fun v hv =>
    ⟨(mem_closedBall_zero_iff.1 hv.1).trans_lt hR₁', hv.2⟩
  have hKc : IsCompact (σ '' Bc) := hBcc.image_of_continuousOn (hσc.mono hBs)
  have hinj : InjOn F (σ '' Bc) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    have h1 : G.dev (σ v) = G.dev (σ v') := congrArg Subtype.val h
    rw [hσd v (hBs hv).1 hv.2, hσd v' (hBs hv').1 hv'.2, Prod.mk.injEq] at h1
    rw [add_left_cancel h1.1]
  obtain ⟨t, hto, hct, htinj⟩ := hinj.exists_isOpen_superset hKc
    (fun r _ => hF.continuous.continuousAt) (fun r _ => by
      obtain ⟨E, hE, hEF⟩ := hF r
      exact ⟨E.source, E.open_source.mem_nhds hE, by rw [hEF]; exact E.injOn⟩)
  have : Nonempty G.Mt := ⟨p⟩
  let τ : H → G.Mt := Function.invFunOn F t
  have hτ : LeftInvOn τ F t := htinj.leftInvOn_invFunOn
  have hTo : IsOpen (F '' t) := hF.isOpenMap t hto
  have hτc : ContinuousOn τ (F '' t) :=
    (hF.isOpenMap.domRestrict hto).continuousOn_image_of_leftInvOn hτ
  have hτF : ∀ z ∈ F '' t, F (τ z) = z := by rintro _ ⟨r, hr, rfl⟩; rw [hτ hr]
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 hTo
  have hOt' : ∀ z : H, z.1 ∈ O ↔ z ∈ F '' t := fun z => by rw [← hOt]; rfl
  have h0B : (0 : Fin G.V.dV → ℝ) ∈ Bc := ⟨by simpa using hR₁0, by simp⟩
  have hpt : p ∈ t := hct ⟨0, h0B, hσ0⟩
  -- the closed ball at a nearby point: displacements with small pairing stay near the plane
  have hΩc : Continuous fun z : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) => G.V.Ωf z.1 z.2 := cont_Ω G.V
  have h1 : ∀ᶠ q in 𝓝 p, ∀ v ∈ Metric.closedBall (0 : Fin G.V.dV → ℝ) R₁,
      G.V.Ωf v (G.dev q).2 = 0 → ((G.dev q).1 + v, (G.dev q).2) ∈ O := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun v hv => ?_
    by_cases hvy : G.V.Ωf v (G.dev p).2 = 0
    · have h2 : ((G.dev p).1 + v, (G.dev p).2) ∈ O := by
        have h3 := (hOt' (F (σ v))).2 ⟨σ v, hct ⟨v, ⟨hv, hvy⟩, rfl⟩, rfl⟩
        have h4 : (F (σ v)).1 = ((G.dev p).1 + v, (G.dev p).2) := hσd v (hBs ⟨hv, hvy⟩).1 hvy
        rwa [h4] at h3
      have h5 : Continuous fun z : G.Mt × (Fin G.V.dV → ℝ) =>
          ((G.dev z.1).1 + z.2, (G.dev z.1).2) := by
        have := G.dev_cont
        fun_prop
      filter_upwards [h5.continuousAt.preimage_mem_nhds (hO.mem_nhds h2)] with z hz _
      exact hz
    · have h5 : Continuous fun z : G.Mt × (Fin G.V.dV → ℝ) => G.V.Ωf z.2 (G.dev z.1).2 :=
        hΩc.comp (continuous_snd.prodMk (continuous_snd.comp (G.dev_cont.comp continuous_fst)))
      filter_upwards [h5.continuousAt.eventually_ne hvy] with z hz h
      exact absurd h hz
  filter_upwards [h1, hto.mem_nhds hpt] with q hq hqt
  refine ⟨R₁, hR₁, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin G.V.dV → ℝ) → H, ∀ v, G.V.Ωf v (G.dev q).2 = 0 →
      (s v).1 = ((G.dev q).1 + v, (G.dev q).2) := by
    classical
    refine ⟨fun v => if hv : G.V.Ωf v (G.dev q).2 = 0 then ⟨((G.dev q).1 + v, (G.dev q).2), by
      rw [LinearMap.map_add₂, hv, add_zero, G.dev_area]⟩ else F q, fun v hv => ?_⟩
    simp only [hv, ↓reduceDIte]
  have hst : ∀ v, ‖v‖ < R₁ → G.V.Ωf v (G.dev q).2 = 0 → s v ∈ F '' t := fun v hv hvy => by
    rw [← hOt', hs v hvy]
    exact hq v (mem_closedBall_zero_iff.2 hv.le) hvy
  have hsc : ContinuousOn s {v | ‖v‖ < R₁ ∧ G.V.Ωf v (G.dev q).2 = 0} := by
    have h6 : ContinuousOn (Subtype.val ∘ s) {v | ‖v‖ < R₁ ∧ G.V.Ωf v (G.dev q).2 = 0} :=
      ContinuousOn.congr (f := fun v => ((G.dev q).1 + v, (G.dev q).2))
        ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        fun v hv => hs v hv.2
    exact fun v hv => tendsto_subtype_rng.2 (h6 v hv)
  refine ⟨fun v => τ (s v), hτc.comp hsc fun v hv => hst v hv.1 hv.2, ?_, ?_⟩
  · have h7 : s 0 = F q := by
      refine Subtype.ext ?_
      rw [hs 0 (by rw [map_zero, LinearMap.zero_apply]), add_zero]
    show τ (s 0) = q
    rw [h7, hτ hqt]
  · intro v hv hvy
    have h8 : (F (τ (s v))).1 = (s v).1 := congrArg Subtype.val (hτF _ (hst v hv hvy))
    show G.dev (τ (s v)) = _
    rw [← hs v hvy, ← h8]

/-- **The points on complete components form a `G_δ` set** ("Intersect over positive integers `m` …
Thus completeness defines a Borel union of entire components", tex 2254–2257). -/
theorem isGδ_complete (G : Cover (g := g) (κ := κ) μ) : IsGδ (G.comp ⁻¹' G.completeC) := by
  have h : G.comp ⁻¹' G.completeC = ⋂ n : ℕ, {p : G.Mt | ∃ R' > (n : ℝ), HasSection G p R'} := by
    ext p
    simp only [mem_iInter]
    constructor
    · exact fun hp n => ⟨n + 1, lt_add_one _, hasSection_of_complete G hp _⟩
    · intro hp
      refine complete_of_balls G p fun n => ?_
      obtain ⟨R', hR', σ, h1, h2, h3⟩ := hp (n + 1)
      push_cast at hR'
      exact ⟨σ, h1.mono fun v hv => ⟨hv.1.trans hR', hv.2⟩, h2,
        fun v hv => h3 v (hv.trans hR')⟩
  rw [h]
  exact IsGδ.iInter_of_isOpen fun n => isOpen_hasSection G n

end Sat8
end Thm18
end RationalBilliards
