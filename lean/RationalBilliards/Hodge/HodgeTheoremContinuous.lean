/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.HarmonicContinuity
import RationalBilliards.Hodge.HodgeTheoremPointwise

/-!
# The Hodge theorem with continuous dependence on the marked cover

Paper, tex 799–812, 1645–1649.

* `lch`: the period chart at a point whose structures are the linear family `a + Σ v_k θ_k`;
* `triv`: near a marked point the surfaces are identified with those of the linear family, and the
  pairing of the cover with the paths is constant;
* `CovDat.StarFlat`: the statement of [Fi16a, Theorem 1.3] on the constructed cover (proved in
  `Hodge/StarFlat.lean`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

/-- **a period chart with a linear family of structures** -/
theorem exists_lch {x : X} (C : PCh 𝔐 x) {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀}
    (hθ : Dual C θ) : ∃ C' : PCh 𝔐 x, C'.e = C.e ∧ C'.γ = C.γ ∧ kpV C' = kpV C ∧
      ∀ y ∈ C'.U, cv (C'.β y) = cv (C'.β x) + lin θ (C'.E y - C'.E x) := by
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β x) hθ.mem
  obtain ⟨ε', hε', hrep⟩ := rep C
  have hEc : ContinuousOn C.E C.e.source := (pcH _).continuous.comp_continuousOn C.e.continuousOn
  have hUo : IsOpen (C.U ∩ (fun y => C.E y - C.E x) ⁻¹' Metric.ball 0 (min ε ε')) :=
    ((hEc.mono C.sub).sub continuousOn_const).isOpen_inter_preimage C.isOpen Metric.isOpen_ball
  have hn : ∀ y ∈ C.U ∩ (fun y => C.E y - C.E x) ⁻¹' Metric.ball 0 (min ε ε'),
      ‖C.E y - C.E x‖ < ε ∧ ‖C.E y - C.E x‖ < ε' := fun y hy =>
    lt_min_iff.1 (mem_ball_zero_iff.1 hy.2)
  have hpr : ∀ u, C.pr (lin θ u) = u := pr_lin C hθ.mem hθ.dual
  let C' : PCh 𝔐 x :=
    { e := C.e
      he := C.he
      U := C.U ∩ (fun y => C.E y - C.E x) ⁻¹' Metric.ball 0 (min ε ε')
      β := fun y => B (C.E y - C.E x)
      γ := C.γ
      isOpen := hUo
      mem := ⟨C.mem, by
        rw [mem_preimage, sub_self]; exact Metric.mem_ball_self (lt_min hB.pos hε')⟩
      sub := inter_subset_left.trans C.sub
      fam := hB.family (g := fun y : ↥(C.U ∩ (fun y => C.E y - C.E x) ⁻¹'
          Metric.ball 0 (min ε ε')) => C.E y - C.E x)
        ((hEc.mono (inter_subset_left.trans C.sub)).domRestrict.sub continuous_const)
        fun y => (hn y y.2).1
      eqv := fun y hy => by
        obtain ⟨h1, h2⟩ := hn y hy
        have h3 := hrep (lin θ (C.E y - C.E x)) (lin_mem hθ.mem _) (hB.small _ h1)
          (by rw [hpr]; exact h2) _ (hB.cv_eq _ h1)
        rw [hpr] at h3
        have h4 : C.Z (C.E y - C.E x) = y := by
          rw [PCh.Z, add_sub_cancel, PCh.E, Homeomorph.symm_apply_apply, C.e.left_inv (C.sub hy.1)]
        rw [h4] at h3
        exact h3.symm
      adm := C.adm
      per := fun y hy j => by
        obtain ⟨h1, h2⟩ := hn y hy
        rw [hB.period h1 (C.adm j).1]
        have h3 : ∀ i, (C.E y - C.E x) i * fP (θ i) (C.γ j) =
            if i = j then (C.E y - C.E x) i else 0 := fun i => by
          rw [hθ.dual i j]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun i _ => h3 i, ← C.E_eq C.mem j]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.sub_apply]
        rw [add_sub_cancel]; rfl }
  refine ⟨C', rfl, rfl, rfl, fun y hy => ?_⟩
  show cv (B (C.E y - C.E x)) = cv (B (C.E x - C.E x)) + _
  rw [hB.cv_eq _ (hn y hy).1, sub_self, hB.cv_zero]; rfl

/-- the classes of paths in two charts with the same coordinates -/
lemma co_same {x x' y : X} {C : PCh 𝔐 x} {C' : PCh 𝔐 x'} (he : C'.e = C.e)
    {θ θ' : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} (hθ : Dual C θ) (hθ' : Dual C' θ')
    (hy : y ∈ C.U) (hy' : y ∈ C'.U) {i j : Fin m} {δ δ' : ℝ → 𝔐.S₀}
    (hδ : IsRelPath 𝔐.p₀ κ i j δ) (hδ' : IsRelPath 𝔐.p₀ κ i j δ')
    (h : ∀ᶠ z in 𝓝 y, (C.β z).pathPeriod δ = (C'.β z).pathPeriod δ') : coV θ δ = coV θ' δ' := by
  have key : coV θ δ - coV θ' δ' = 0 := by
    refine MkData.lin_zero_of_near (y := y) (isPer_chart C.he (C.sub hy)) ?_
    filter_upwards [h, C.isOpen.mem_nhds hy, C'.isOpen.mem_nhds hy'] with z h3 h4 h5
    rw [per' hθ hδ h4, per' hθ' hδ' h5] at h3
    have h6 := congrArg Complex.re h3
    have h8 : ∀ c : Fin (abelianPeriodDim g m) → ℝ,
        (∑ k, (c k : ℂ) * C.E z k).re = c ⬝ᵥ (C.e z).1 := fun c => by
      simp only [Complex.re_sum, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [PCh.E, pcH, Complex.mul_re]
    have h9 : C'.E z = C.E z := by rw [PCh.E, PCh.E, he]
    rw [h9, h8, h8] at h6
    rw [sub_dotProduct, h6, sub_self]
  exact sub_eq_zero.1 key

/-- **the surfaces near a marked point**, identified with those of a chart with the same
coordinates, with constant pairing -/
theorem triv (p : Fr (abelianPeriodDim g m) X) {C' : PCh 𝔐 p.base} (he : C'.e = (cht 𝔐 p.base).e)
    {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} (hθ : Dual C' θ) :
    ∀ᶠ q : Fr (abelianPeriodDim g m) X in 𝓝 p, q.base ∈ C'.U ∧ ∃ Ψ : 𝔐.S₀ ≃ₜ 𝔐.S₀,
      IsAffineHomeo (C'.β q.base) (𝔐.α q.base) 1 Ψ ∧ ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ →
        ∀ v, (mkData 𝔐).ev q (Ψ ∘ δ) (gl _ ((mkData 𝔐).T p) v) = coV θ δ ⬝ᵥ v := by
  induction p using Fr.ind with
  | h f x hf =>
  refine Fr.eventually_mk.2 ?_
  filter_upwards [(mkData 𝔐).near_T hf, hf.eventually, C'.isOpen.mem_nhds C'.mem]
    with y h1 h2 h3
  refine ⟨h2, h3, ?_⟩
  obtain ⟨hy, S, hS', hT⟩ := h1 h2
  obtain ⟨-, φ₁, hφ₁, hδ₁⟩ := (exists_trans C' (cht 𝔐 x) h3 hy).self_of_nhds
  obtain ⟨-, φ₂, hφ₂, hδ₂⟩ :=
    ((mkData 𝔐).trans x y y hy ((mkData 𝔐).D y).mem).self_of_nhds
  rw [one_smul, Matrix.SpecialLinearGroup.coe_one] at hφ₁ hφ₂
  have hΨ : IsAffineHomeo (C'.β y) (𝔐.α y) 1 (φ₁.trans (φ₂.trans ((mkData 𝔐).gm y))) := by
    have := hφ₁.trans (hφ₂.trans ((mkData 𝔐).gm_spec y))
    simpa only [Matrix.one_mul, Matrix.mul_one] using this
  refine ⟨_, hΨ, fun i j δ hδ v => ?_⟩
  have h7 : IsRelPath 𝔐.p₀ κ i j (φ₁ ∘ δ) := MkData.isRelPath_one hφ₁ hδ
  have h8 : IsRelPath 𝔐.p₀ κ i j (φ₂ ∘ φ₁ ∘ δ) := MkData.isRelPath_one hφ₂ h7
  have h6 : ((mkData 𝔐).gm y).symm ∘ (φ₁.trans (φ₂.trans ((mkData 𝔐).gm y))) ∘ δ = φ₂ ∘ φ₁ ∘ δ := by
    funext t; exact ((mkData 𝔐).gm y).symm_apply_apply _
  rw [(mkData 𝔐).ev_apply]
  show (mkData 𝔐).co y (((mkData 𝔐).gm y).symm ∘ _) ⬝ᵥ gl _ ((mkData 𝔐).T (Fr.mk f y h2))⁻¹ _ = _
  rw [h6, ← hT, ← gl_mul_apply, inv_mul_cancel_left,
    (mkData 𝔐).co_trans hy ((mkData 𝔐).D y).mem hS' h7 h8 (hδ₂ i j _ h7)]
  have h9 : coV (tht 𝔐 x) (φ₁ ∘ δ) = coV θ δ :=
    co_same (C := cht 𝔐 x) (C' := C') he (tht_spec 𝔐 x) hθ hy h3 h7 hδ (hδ₁ i j δ hδ)
  exact congrArg (fun c => c ⬝ᵥ v) h9

/-- the pull-back of a holomorphic form under an identification -/
lemma pull_form {a b : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {Ψ : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (h : IsAffineHomeo a b 1 Ψ) {ϑ : OneForm (Cx b)} (hϑ : ∀ x, ϑ.HolomorphicAt x) :
    ∃ η : OneForm (Cx a), (∀ x, η.HolomorphicAt x) ∧ ∀ δ : ℝ → 𝔐.S₀,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ → formPeriod a η δ = formPeriod b ϑ fun t => Ψ (δ t) := by
  refine ⟨Sat14.pull (α := a) Ψ ϑ, fun x => ?_, fun δ hδ => ?_⟩
  · exact Sat14.Pull.holomorphicAt (X := Cx a) (Y := Cx b) (f := Sat14.mapC a b Ψ) (x := x)
      (hϑ (Ψ x)) (Sat14.mdifferentiableAt_of_affine h) (Sat14.analyticAt_affine h
        (chart_mem_atlas ℂ (toC a x)) (chart_mem_atlas ℂ (toC b (Ψ x)))
        (mem_chart_source ℂ (toC a x)) (mem_chart_source ℂ (toC b (Ψ x))))
  · unfold Sat11Top.formPeriod
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hf := ((aff_c1 h).1 (δ t)).mdifferentiableAt one_ne_zero
    have hg := (hδ t).mdifferentiableAt one_ne_zero
    have h1 := Sat14.pull_apply h ϑ hf
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t ((NormedSpace.fromTangentSpace t).symm 1))
    have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => Ψ (δ t)) t = _ := mfderiv_comp t hf hg
    simp only
    rw [h2]
    exact h1

namespace CovDat

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- **the Hodge theorem, with continuous relative classes** (tex 1645–1649, 812): the field
`HodgeAsk.hodge_thm`, a theorem -/
theorem hodge_thm (a : Fin C.mc.V₀.N → ℝ) :
    ∃ h h' : C.mc.Mt → (Fin (abelianPeriodDim g m) → ℝ), Continuous h ∧
    Continuous h' ∧ ∀ p, (∃ f, h p = C.inc (C.mc.V₀.vec a 0) + C.kap f) ∧
      ∃ ϑ : @OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts,
        (∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts ϑ x) ∧
        ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
          C.ev p γ (h p) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re ∧
          C.ev p γ (h' p) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im := by
  choose h h' ϑ hf hϑ hev using C.hodge_point a
  have hm := hS.admissible.2.1
  -- the continuity at a point
  have key : ∀ p : C.mc.Mt, ∀ ε > 0, ∀ᶠ q in 𝓝 p,
      ‖gl _ ((mkData 𝔐).T p.1)⁻¹ (h q) - gl _ ((mkData 𝔐).T p.1)⁻¹ (h p)‖ ≤ ε ∧
        ‖gl _ ((mkData 𝔐).T p.1)⁻¹ (h' q) - gl _ ((mkData 𝔐).T p.1)⁻¹ (h' p)‖ ≤ ε := by
    intro p ε hε
    let P : Fr (abelianPeriodDim g m) X := p.1
    set T := (mkData 𝔐).T P with hTd
    obtain ⟨C', he, hγ, hkp, hcv⟩ := exists_lch (cht 𝔐 P.base) (tht_spec 𝔐 P.base)
    set θ := tht 𝔐 P.base with hθd
    have hθ : Dual C' θ := ⟨(tht_spec 𝔐 P.base).mem, fun k j => by
      rw [hγ]; exact (tht_spec 𝔐 P.base).dual k j, (tht_spec 𝔐 P.base).real⟩
    have hA : ∀ᶠ z in 𝓝 P.base, A z = stdOm hm (gl _ T (C'.e z).1) (gl _ T (C'.e z).2) := by
      rw [he]; exact area_frame_mt (mkData 𝔐) p.2
    have hrad : ∀ v, (∀ u, (stdOm (g := g) hm).compl₁₂ (gl _ T).toLinearMap (gl _ T).toLinearMap
        u v = 0) → ∃ f, kpV C' f = v := fun v hv => rad_eq C' T hA fun u => by
      have h1 : stdOm hm (gl _ T u) (gl _ T v) = 0 := hv u
      have h3 := stdOm_self hm (gl _ T u + gl _ T v)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, stdOm_self, stdOm_self,
        h1] at h3
      linarith
    have ht := triv P he hθ
    -- the periods of the classes in the family
    have hW : ∀ q : C.mc.Mt, q.1.base ∈ C'.U → ∀ Ψ : 𝔐.S₀ ≃ₜ 𝔐.S₀,
        IsAffineHomeo (C'.β q.1.base) (𝔐.α q.1.base) 1 Ψ →
        (∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ →
          ∀ v, (mkData 𝔐).ev q.1 (Ψ ∘ δ) (gl _ T v) = coV θ δ ⬝ᵥ v) →
        ∃ η : OneForm (Cx (C'.β q.1.base)), (∀ x, η.HolomorphicAt x) ∧
          ∀ k, gl _ T⁻¹ (h q) k = (formPeriod (C'.β q.1.base) η (C'.γ k)).re ∧
            gl _ T⁻¹ (h' q) k = (formPeriod (C'.β q.1.base) η (C'.γ k)).im := by
      intro q hq Ψ hΨ hevΨ
      let ϑq : OneForm (Cx (𝔐.α q.1.base)) := ϑ q
      have hϑq : ∀ x, ϑq.HolomorphicAt x := hϑ q
      obtain ⟨η, hη, hηp⟩ := pull_form hΨ hϑq
      have hθq := hθ.cen hq
      have h1 : ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → formPeriod (𝔐.α q.1.base) ϑq (Ψ ∘ δ) =
          ∑ k, (coV θ δ k : ℂ) * formPeriod (𝔐.α q.1.base) ϑq fun t => Ψ (C'.γ k t) :=
        fun i j δ hδ => formPeriod_chart (C := cen C' hq) hθq hΨ hϑq hδ
      have h2 : ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ →
          coV θ δ ⬝ᵥ gl _ T⁻¹ (h q) = (formPeriod (𝔐.α q.1.base) ϑq (Ψ ∘ δ)).re ∧
          coV θ δ ⬝ᵥ gl _ T⁻¹ (h' q) = (formPeriod (𝔐.α q.1.base) ϑq (Ψ ∘ δ)).im :=
        fun i j δ hδ => by
          have h3 := hev q i j _ (MkData.isRelPath_one hΨ hδ)
          rw [← hevΨ i j δ hδ, ← hevΨ i j δ hδ, MkData.gl_apply_inv, MkData.gl_apply_inv]
          exact h3
      refine ⟨η, hη, fun k => ?_⟩
      have h4 : gl _ T⁻¹ (h q) - (fun k => (formPeriod (𝔐.α q.1.base) ϑq fun t =>
          Ψ (C'.γ k t)).re) = 0 :=
        inj' hθ fun i j δ hδ => by
          rw [dotProduct_sub, (h2 i j δ hδ).1, h1 i j δ hδ, dot_re, sub_self]
      have h5 : gl _ T⁻¹ (h' q) - (fun k => (formPeriod (𝔐.α q.1.base) ϑq fun t =>
          Ψ (C'.γ k t)).im) = 0 :=
        inj' hθ fun i j δ hδ => by
          rw [dotProduct_sub, (h2 i j δ hδ).2, h1 i j δ hδ, dot_im, sub_self]
      rw [hηp _ (C'.adm k).1]
      exact ⟨congrFun (sub_eq_zero.1 h4) k, congrFun (sub_eq_zero.1 h5) k⟩
    -- the family
    obtain ⟨hp, Ψ₀, hΨ₀, hev₀⟩ := ht.self_of_nhds
    obtain ⟨η₀, hη₀, hper₀⟩ := hW p hp Ψ₀ hΨ₀ hev₀
    obtain ⟨δ, hδ, hcont⟩ := cont_fam C' hθ hA hrad (aff_id (C'.β P.base)) hη₀ hε
    have hEc : ContinuousAt C'.E P.base := (pcH _).continuous.continuousAt.comp
      (C'.e.continuousAt (C'.sub C'.mem))
    have hbase : Tendsto (fun q : C.mc.Mt => q.1.base) (𝓝 p) (𝓝 P.base) :=
      (Fr.continuous_base.comp continuous_subtypeVal).tendsto p
    have hE : ∀ᶠ q : C.mc.Mt in 𝓝 p, ‖C'.E q.1.base - C'.E P.base‖ < δ := by
      have h1 := (hEc.tendsto.comp hbase).eventually (Metric.ball_mem_nhds _ hδ)
      filter_upwards [h1] with q hq using mem_ball_iff_norm.1 hq
    filter_upwards [(continuous_subtypeVal.tendsto p).eventually ht, hE] with q hq hq2
    obtain ⟨hqU, Ψ, hΨ, hevΨ⟩ := hq
    obtain ⟨η, hη, hper⟩ := hW q hqU Ψ hΨ hevΨ
    have hk := hcont _ hq2 _ (hcv _ hqU) η hη (by
      obtain ⟨f₁, hf₁⟩ := hf q
      obtain ⟨f₂, hf₂⟩ := hf p
      refine ⟨f₁ - f₂, fun k => ?_⟩
      rw [← (hper k).1, ← (hper₀ k).1, hkp]
      have h2 : C.kap = (mkData 𝔐).kap p.1 := p.2.2.symm
      have h3 : gl _ T⁻¹ (h q) - gl _ T⁻¹ (h p) = kpV (cht 𝔐 P.base) (f₁ - f₂) := by
        rw [← map_sub, hf₁, hf₂, add_sub_add_left_eq_sub, ← map_sub, h2]
        exact MkData.gl_inv_apply _ _
      exact congrFun h3 k)
    refine ⟨(pi_norm_le_iff_of_nonneg hε.le).2 fun k => ?_,
      (pi_norm_le_iff_of_nonneg hε.le).2 fun k => ?_⟩
    · rw [Pi.sub_apply, (hper k).1, (hper₀ k).1]; exact (hk k).1
    · rw [Pi.sub_apply, (hper k).2, (hper₀ k).2]; exact (hk k).2
  have hcts : ∀ s : C.mc.Mt → (Fin (abelianPeriodDim g m) → ℝ), (∀ p : C.mc.Mt, ∀ ε > 0,
      ∀ᶠ q in 𝓝 p, ‖gl _ ((mkData 𝔐).T p.1)⁻¹ (s q) - gl _ ((mkData 𝔐).T p.1)⁻¹ (s p)‖ ≤ ε) →
      Continuous s := fun s hs => continuous_iff_continuousAt.2 fun p => by
    have h1 : Tendsto (fun q => gl _ ((mkData 𝔐).T p.1)⁻¹ (s q)) (𝓝 p)
        (𝓝 (gl _ ((mkData 𝔐).T p.1)⁻¹ (s p))) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hs p (ε / 2) (half_pos hε)] with q hq
      rw [dist_eq_norm]; exact hq.trans_lt (half_lt_self hε)
    have h2 : Continuous (gl _ ((mkData 𝔐).T p.1)) :=
      LinearMap.continuous_of_finiteDimensional (gl _ ((mkData 𝔐).T p.1)).toLinearMap
    have h3 := (h2.tendsto _).comp h1
    have h4 : (gl _ ((mkData 𝔐).T p.1) ∘ fun q => gl _ ((mkData 𝔐).T p.1)⁻¹ (s q)) = s :=
      funext fun q => MkData.gl_apply_inv _ _
    rw [h4, MkData.gl_apply_inv] at h3
    exact h3
  exact ⟨h, h', hcts h fun p ε hε => (key p ε hε).mono fun q hq => hq.1,
    hcts h' fun p ε hε => (key p ε hε).mono fun q hq => hq.2, fun p => ⟨hf p, ϑ p, hϑ p, hev p⟩⟩

/-- **[Fi16a, Theorem 1.3]**, as quoted in tex 801–804, on the constructed cover: the image of the
flat subbundle `𝒱_a` under the Hodge star is flat.  In the marking: there is a fixed subspace `W`
of relative classes which at every point `p` consists of the classes (up to coboundaries) of `Im ϑ`
for the holomorphic forms `ϑ` with the class of `Re ϑ` in `𝒱_a`.  Proved for ergodic `μ` and
`g ≥ 2` from the axiom `Fi17.no_zero_exponents`: `Sat19St.star_flat` -/
def StarFlat : Prop :=
  ∃ W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ), ∀ p c, c ∈ W ↔
    ∃ (a : Fin C.mc.V₀.N → ℝ) (f : Fin m → ℝ)
      (ϑ : @OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts),
      (∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts ϑ x) ∧
      C.Cls p a (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re) ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
        C.ev p γ (c + C.kap f) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im

/-- **the Hodge data of the constructed cover**: two of the three fields are theorems -/
theorem StarFlat.ask {C : CovDat (mkData 𝔐) μ} (h : C.StarFlat) : C.HodgeAsk :=
  ⟨C.hodge_thm, C.hodge_inner, h⟩

end CovDat

end Sat19Com
end RationalBilliards
