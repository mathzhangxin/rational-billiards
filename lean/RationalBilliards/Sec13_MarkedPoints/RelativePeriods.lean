/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.NearbyPoints

/-!
# Section 13: the periods of a chart determine all relative periods

"In period charts" (tex 5166): the class of strata gives period charts by the integrals along `N = 2
g + m - 1` paths.  Here it is proved that these paths generate the relative homology, in the form
that is used:

* `const_lift`: a path of structures with constant relative periods stays in one isomorphism class;
  `equiv_of_periods`: `a + ξ₀ ≅ a + ξ₁` if `ξ₀`, `ξ₁` are small and have the same relative
  periods;
* `relation`: of `N + 1` closed forms that vanish near the marked points some combination has zero
  relative periods (path lifting, finite fibres, the dimension of the chart and Baire's theorem);
* `exists_dual`: closed forms dual to the paths of the chart, with real periods;
* **`dep`**: a closed form whose integrals along the paths of the chart vanish has zero relative
  periods.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {x₀ : X}

/-! ## Constant periods -/

/-- **a path of structures with constant relative periods stays in one class** -/
theorem const_lift {b : unitInterval → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hb : TranslationStructure.IsContinuousFamily b)
    (hper : ∀ t δ, Adm 𝔐.p₀ δ → (b t).pathPeriod δ = (b 0).pathPeriod δ) {x : X}
    (h0 : (𝔐.α x).IsMarkedDiffeoEquiv (b 0)) (t : unitInterval) :
    (𝔐.α x).IsMarkedDiffeoEquiv (b t) := by
  obtain ⟨w, hwc, hw0, hw⟩ := 𝔐.spec.2.2.2.2.2.1 x b hb h0.symm
  have hloc : ∀ t₀, ∀ᶠ t in 𝓝 t₀, w t = w t₀ := by
    intro t₀
    by_contra hcon
    obtain ⟨s, hs, hsn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    obtain ⟨C, -⟩ := exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (w t₀))
      (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (w t₀))
    obtain ⟨n, f, hf, hnU, hn⟩ := (twist C C.mem ((hwc.tendsto t₀).comp hs)
      (Conv.of_family hb hs) (Eventually.frequently
        (Eventually.of_forall fun n => hw (s n)))).exists
    refine hsn n (C.E_inj hnU C.mem (funext fun j => (hn j).trans ?_))
    have hA := (C.adm j).comp hf
    rw [C.E_eq C.mem, ← period_aff hf (C.adm j).1, hper _ _ hA, hper t₀ _ hA]
  have h1 : w t = w 0 := (IsLocallyConstant.iff_eventually_eq w).2 hloc
    |>.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  rw [← hw0, ← h1]
  exact hw t

/-- **structures `a + ξ₀`, `a + ξ₁` with the same relative periods are isomorphic** -/
theorem equiv_of_periods {a b₀ b₁ : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {ξ₀ ξ₁ : FF 𝔐.S₀}
    (h₀ : ξ₀ ∈ VF 𝔐.p₀) (h₁ : ξ₁ ∈ VF 𝔐.p₀) (s₀ : Small a ξ₀) (s₁ : Small a ξ₁)
    (e₀ : cv b₀ = cv a + ξ₀) (e₁ : cv b₁ = cv a + ξ₁)
    (hper : ∀ δ, Adm 𝔐.p₀ δ → fP ξ₀ δ = fP ξ₁ δ) {x : X}
    (hx : (𝔐.α x).IsMarkedDiffeoEquiv b₀) : (𝔐.α x).IsMarkedDiffeoEquiv b₁ := by
  let η : Fin 2 → FF 𝔐.S₀ := ![ξ₀, ξ₁]
  have hη : ∀ i, η i ∈ VF 𝔐.p₀ := fun i => by fin_cases i <;> assumption
  let v : unitInterval → Fin 2 → ℂ := fun t => ![((1 - (t : ℝ) : ℝ) : ℂ), ((t : ℝ) : ℂ)]
  have hv : Continuous v := continuous_pi fun i => by
    fin_cases i <;> simp only [v] <;> simp <;> fun_prop
  have hs : ∀ t, Small a (lin η (v t)) := fun t x u => by
    rw [lin_apply, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ?_
    simp only [v, η, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
    have h1 := mul_le_mul_of_nonneg_left (s₀ x u) (sub_nonneg.2 t.2.2)
    have h2 := mul_le_mul_of_nonneg_left (s₁ x u) t.2.1
    linarith
  choose b hb using fun t => exists_add 𝔐.spec.1 a (lin_mem hη (v t)) (hs t)
  have hl0 : lin η (v 0) = ξ₀ := by
    funext x; ext u; rw [lin_apply, Fin.sum_univ_two]; simp [v, η]
  have hl1 : lin η (v 1) = ξ₁ := by
    funext x; ext u; rw [lin_apply, Fin.sum_univ_two]; simp [v, η]
  have hP : ∀ t δ, Adm 𝔐.p₀ δ → (b t).pathPeriod δ = a.pathPeriod δ + fP ξ₀ δ := fun t δ hδ => by
    rw [← fP_cv, hb, fP_add (isCl_cv a) (lin_mem hη (v t)).1 hδ.1, fP_cv,
      fP_lin (fun i => (hη i).1) (v t) hδ.1, Fin.sum_univ_two]
    simp only [v, η, Matrix.cons_val_zero, Matrix.cons_val_one, ← hper δ hδ]
    push_cast; ring
  have h2 := const_lift (family a (fun i => (hη i).1) hv hb)
    (fun t δ hδ => by rw [hP t δ hδ, hP 0 δ hδ])
    (hx.trans (equiv_of_cv (by rw [e₀, hb, hl0]))) 1
  exact h2.trans (equiv_of_cv (by rw [e₁, hb, hl1]))

/-! ## The dimension -/

/-- only finitely many matrices describe the action of the automorphisms of `a` on the integrals of
finitely many forms -/
lemma finite_twist (a : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) {d N : ℕ} {η : Fin d → FF 𝔐.S₀}
    (hη : ∀ i, η i ∈ VF 𝔐.p₀) {γ : Fin N → ℝ → 𝔐.S₀} (hγ : ∀ j, Adm 𝔐.p₀ (γ j)) :
    {M : Fin N → Fin d → ℂ | ∃ h : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo a a 1 h ∧
      M = fun j i => fP (η i) fun t => h (γ j t)}.Finite := by
  by_contra hinf
  let M := Set.Infinite.natEmbedding _ hinf
  choose h hh hM using fun n => (M n).2
  have hc : Conv (fun _ : ℕ => a) a := Conv.const a
  obtain ⟨h₀, hh₀, hcc⟩ := limit_aff hc hc hh (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
  have h1 := Filter.eventually_all.2 fun j => same_of_limit hh hh₀ hcc (hγ j)
  have h2 : ∀ᶠ n in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ),
      ((M n : _) : Fin N → Fin d → ℂ) = fun j i => fP (η i) fun t => h₀ (γ j t) := by
    filter_upwards [h1] with n hn
    rw [hM n]
    funext j i
    exact (hn j).fP 𝔐.spec.1 a ((hγ j).comp (hh n)).1 ((hγ j).comp hh₀).1 (hη i)
  obtain ⟨n, hn⟩ := h2.exists
  have h3 : ∀ᶠ k in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), k = n := by
    filter_upwards [h2] with k hk
    exact M.injective (Subtype.ext (hk.trans hn.symm))
  have h4 := (h3.and ((eventually_gt_atTop n).filter_mono (Ultrafilter.of_le atTop))).exists
  obtain ⟨k, rfl, hk⟩ := h4
  exact lt_irrefl _ hk

/-- the linear map of a matrix -/
noncomputable def mL {N d : ℕ} (M : Fin N → Fin d → ℂ) : (Fin d → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun v j := ∑ i, v i * M j i
  map_add' v w := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by funext j; simp [Finset.mul_sum, mul_assoc]

lemma mL_cont {N d : ℕ} (M : Fin N → Fin d → ℂ) : Continuous (mL M) :=
  LinearMap.continuous_of_finiteDimensional _

/-- **near points of the stratum that represent the structures of a linear family**, with their
periods -/
lemma LinFam.near_twist (C : PCh 𝔐 x₀) {d : ℕ} {η : Fin d → FF 𝔐.S₀} {ε : ℝ}
    {B : (Fin d → ℂ) → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} (h : LinFam (C.β x₀) η ε B) {O : Set X}
    (hO : O ∈ 𝓝 x₀) : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀,
      IsAffineHomeo (C.β x₀) (C.β x₀) 1 f ∧ ∃ x ∈ O, x ∈ C.U ∧
        (𝔐.α x).IsMarkedDiffeoEquiv (B v) ∧
        C.E x = C.E x₀ + mL (fun j i => fP (η i) fun t => f (C.γ j t)) v := by
  by_contra hcon
  have hball : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), ‖v‖ < ε := by
    filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) h.pos] with v hv using mem_ball_zero_iff.1 hv
  obtain ⟨v, hv, hvn⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually hball)
  obtain ⟨x, hx, hxe⟩ := h.near (v₀ := 0) (by rw [norm_zero]; exact h.pos)
    ((C.eqv _ C.mem).symm.trans h.zero.symm) (fun n => (hvn n).2) hv
  obtain ⟨n, ⟨f, hf, hU, hn⟩, hnO⟩ := ((twist C C.mem hx (h.conv_zero (fun n => (hvn n).2) hv)
    (Eventually.frequently (Eventually.of_forall hxe))).and_eventually
      (hx.eventually hO)).exists
  refine (hvn n).1 ⟨f, hf, x n, hnO, hU, hxe n, funext fun j => ?_⟩
  rw [hn j, h.period (hvn n).2 ((C.adm j).comp hf).1, period_aff hf (C.adm j).1, Pi.add_apply,
    C.E_eq C.mem]
  rfl

/-- **`N + 1` closed forms that vanish near the marked points are dependent on the relative
paths** -/
theorem relation (C : PCh 𝔐 x₀) {η : Fin (abelianPeriodDim g m + 1) → FF 𝔐.S₀}
    (hη : ∀ i, η i ∈ VF 𝔐.p₀) : ∃ u : Fin (abelianPeriodDim g m + 1) → ℂ, u ≠ 0 ∧
      ∀ δ, Adm 𝔐.p₀ δ → ∑ i, u i * fP (η i) δ = 0 := by
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β x₀) hη
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (C.isOpen.mem_nhds C.mem)
  set 𝒜 := {M : Fin (abelianPeriodDim g m) → Fin (abelianPeriodDim g m + 1) → ℂ |
    ∃ h : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β x₀) (C.β x₀) 1 h ∧
      M = fun j i => fP (η i) fun t => h (C.γ j t)} with h𝒜
  have hfin : 𝒜.Finite := finite_twist (C.β x₀) hη C.adm
  obtain ⟨r, hr, hrn⟩ := Metric.eventually_nhds_iff_ball.1 (hB.near_twist C hK)
  obtain ⟨ρ, hρ, hρr, hρε⟩ : ∃ ρ > 0, ρ < r ∧ ρ < ε :=
    ⟨min r ε / 2, half_pos (lt_min hr hB.pos), (half_lt_self (lt_min hr hB.pos)).trans_le
      (min_le_left _ _), (half_lt_self (lt_min hr hB.pos)).trans_le (min_le_right _ _)⟩
  let S : 𝒜 → Set (Fin (abelianPeriodDim g m + 1) → ℂ) := fun M =>
    {v | ‖v‖ ≤ ρ ∧ ∃ x ∈ K, (𝔐.α x).IsMarkedDiffeoEquiv (B v) ∧ C.E x = C.E x₀ + mL M.1 v}
  have hSc : ∀ M, IsClosed (S M) := fun M => by
    refine IsSeqClosed.isClosed fun v v₀ hv hl => ?_
    choose hvρ x hxK hxe hxE using hv
    have hv₀ : ‖v₀‖ ≤ ρ := le_of_tendsto hl.norm (Eventually.of_forall hvρ)
    obtain ⟨y, hy, φ, hφ, hlx⟩ := hKc.tendsto_subseq hxK
    have hl' := hl.comp hφ.tendsto_atTop
    refine ⟨hv₀, y, hy, equiv_limit hlx (hB.conv (fun n => (hvρ (φ n)).trans_lt hρε)
      (hv₀.trans_lt hρε) hl') (Eventually.frequently (Eventually.of_forall fun n => hxe (φ n))), ?_⟩
    exact tendsto_nhds_unique (((C.E_cont (hKU hy)).tendsto).comp hlx)
      ((((mL_cont M.1).tendsto v₀).comp hl').const_add (C.E x₀) |>.congr fun n => (hxE (φ n)).symm)
  have : Finite 𝒜 := hfin
  obtain ⟨M, hM⟩ : ∃ M, (interior (S M)).Nonempty := by
    by_contra hno
    push Not at hno
    have h1 : Dense (⋂ M, (S M)ᶜ) := dense_iInter_of_isOpen (fun M => (hSc M).isOpen_compl)
      fun M => interior_eq_empty_iff_dense_compl.1 (hno M)
    obtain ⟨v, hv, hvS⟩ := h1.inter_open_nonempty (ball 0 ρ) isOpen_ball ⟨0, mem_ball_self hρ⟩
    obtain ⟨f, hf, x, hxK, -, hxe, hxE⟩ := hrn v (ball_subset_ball hρr.le hv)
    exact (mem_iInter.1 hvS ⟨_, f, hf, rfl⟩) ⟨(mem_ball_zero_iff.1 hv).le, x, hxK, hxe, hxE⟩
  obtain ⟨v₀, hv₀⟩ := hM
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := mL M.1) (by simp))
  refine ⟨u, hu0, fun δ hδ => ?_⟩
  -- a segment in the direction of the kernel
  let s : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hs0 : ∀ n, s n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (by positivity)
  have hs : Tendsto s atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [Complex.ofReal_zero] at this
  have hl : Tendsto (fun n => v₀ + s n • u) atTop (𝓝 v₀) := by
    have := (hs.smul_const u).const_add v₀
    rwa [zero_smul, add_zero] at this
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hl.eventually (mem_interior_iff_mem_nhds.1 hv₀))
  have hSn : ∀ n, v₀ + s (n + n₀) • u ∈ S M := fun n => hn₀ _ (Nat.le_add_left n₀ n)
  obtain ⟨hvρ, y, hyK, hye, hyE⟩ := interior_subset hv₀
  have hiso : ∀ n, ∃ f, IsAffineHomeo (B (v₀ + s (n + n₀) • u)) (B v₀) 1 f := fun n => by
    obtain ⟨-, x, hxK, hxe, hxE⟩ := hSn n
    have : x = y := C.E_inj (hKU hxK) (hKU hyK) (by
      rw [hxE, hyE, map_add, map_smul, LinearMap.mem_ker.1 hu, smul_zero, add_zero])
    subst this
    exact IsAffineHomeo.of_markedDiffeo (hxe.symm.trans hye)
  choose f hf using hiso
  obtain ⟨f₀, hf₀, hcc⟩ := limit_aff (hB.conv (fun n => (hSn n).1.trans_lt hρε)
    (hvρ.trans_lt hρε) (hl.comp (tendsto_add_atTop_nat n₀))) (Conv.const (B v₀)) hf
    (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
  obtain ⟨n, hn⟩ := (same_of_limit hf hf₀ hcc hδ).exists
  have h1 := hn (B v₀)
  rw [period_aff (hf n) hδ.1, period_aff hf₀ hδ.1, hB.period ((hSn n).1.trans_lt hρε) hδ.1,
    hB.period (hvρ.trans_lt hρε) hδ.1] at h1
  have h2 := add_left_cancel h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum] at h2
  have h3 : s (n + n₀) * ∑ i, u i * fP (η i) δ = 0 := by linear_combination h2
  exact (mul_eq_zero.1 h3).resolve_left (hs0 _)

/-! ## Dual forms -/

/-- the real part of a form -/
noncomputable def reF {S : Type} (η : FF S) : FF S := fun x =>
  (Complex.ofRealCLM.comp Complex.reCLM).comp (η x)

lemma reF_mem {ξ : FF 𝔐.S₀} (h : ξ ∈ VF 𝔐.p₀) : reF ξ ∈ VF 𝔐.p₀ := by
  refine ⟨fun x => ?_, fun i => by
    filter_upwards [h.2 i] with y hy; rw [reF, hy, ContinuousLinearMap.comp_zero]⟩
  obtain ⟨f, hf, hfd⟩ := h.1 x
  let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  refine ⟨fun x => R (f x), R.contDiff.contMDiff.contMDiffAt.comp x hf, ?_⟩
  filter_upwards [hfd] with y hy using hy.outer R.hasFDerivAt

lemma fP_reF {ξ : FF 𝔐.S₀} (h : IsCl ξ) {δ : ℝ → 𝔐.S₀} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) :
    fP (reF ξ) δ = ((fP ξ δ).re : ℂ) :=
  (Complex.ofRealCLM.comp Complex.reCLM).intervalIntegral_comp_comm
    ((h.continuous_fv hδ).intervalIntegrable _ _)

/-- **closed forms dual to the paths of a period chart**, with real integrals along every path -/
theorem exists_dual (C : PCh 𝔐 x₀) : ∃ θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀,
    (∀ i, θ i ∈ VF 𝔐.p₀) ∧ (∀ i j, fP (θ i) (C.γ j) = if i = j then 1 else 0) ∧
      ∀ i δ, Adm 𝔐.p₀ δ → (fP (θ i) δ).im = 0 := by
  let Λ : VF 𝔐.p₀ →ₗ[ℂ] (Fin (abelianPeriodDim g m) → ℂ) :=
    { toFun := fun ξ j => fP ξ.1 (C.γ j)
      map_add' := fun ξ ζ => funext fun j => fP_add ξ.2.1 ζ.2.1 (C.adm j).1
      map_smul' := fun c ξ => funext fun j => fP_smul c ξ.1 _ }
  have hmem : ∀ x ∈ C.U, C.E x - C.E x₀ ∈ LinearMap.range Λ := fun x hx => by
    obtain ⟨ξ, hξ, hP⟩ := exists_cut 𝔐.spec.1
      ((isCl_cv (C.β x)).add ((isCl_cv (C.β x₀)).smul (-1)))
    refine ⟨⟨ξ, hξ⟩, funext fun j => ?_⟩
    change fP ξ (C.γ j) = _
    rw [hP _ (C.adm j), fP_add (isCl_cv _) ((isCl_cv _).smul _) (C.adm j).1, fP_smul, fP_cv,
      fP_cv, Pi.sub_apply, C.E_eq hx, C.E_eq C.mem]
    ring
  have htop : LinearMap.range Λ = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [C.Z_near] with v hv
    have := hmem _ hv.2.1
    rwa [hv.2.2, add_sub_cancel_left] at this
  choose θ hθ using fun i => LinearMap.range_eq_top.1 htop (Pi.single i 1)
  refine ⟨fun i => reF (θ i).1, fun i => reF_mem (θ i).2, fun i j => ?_, fun i δ hδ => ?_⟩
  · rw [fP_reF (θ i).2.1 (C.adm j).1, show fP (θ i).1 (C.γ j) = _ from congrFun (hθ i) j,
      Pi.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [fP_reF (θ i).2.1 hδ.1, Complex.ofReal_im]

/-- **the integrals along the paths of a chart determine all relative periods** -/
theorem dep (C : PCh 𝔐 x₀) {ξ : FF 𝔐.S₀} (hξ : ξ ∈ VF 𝔐.p₀) (h0 : ∀ j, fP ξ (C.γ j) = 0)
    {δ : ℝ → 𝔐.S₀} (hδ : Adm 𝔐.p₀ δ) : fP ξ δ = 0 := by
  obtain ⟨θ, hθ, hdual, -⟩ := exists_dual C
  let η : Fin (abelianPeriodDim g m + 1) → FF 𝔐.S₀ := Fin.cons ξ θ
  obtain ⟨u, hu, hP⟩ := relation C (η := η) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hξ
    · exact hθ i)
  have h1 : ∀ j, u (Fin.succ j) = 0 := fun j => by
    have := hP _ (C.adm j)
    rw [Fin.sum_univ_succ] at this
    simp only [η, Fin.cons_zero, Fin.cons_succ, h0, mul_zero, zero_add, hdual, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    exact this
  have h2 : u 0 ≠ 0 := fun h => hu (funext fun i => Fin.cases h h1 i)
  have h3 := hP δ hδ
  rw [Fin.sum_univ_succ] at h3
  simp only [h1, zero_mul, Finset.sum_const_zero, add_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left h2

/-- closed forms with the same integrals along the paths of a chart have the same relative
periods -/
theorem dep_eq (C : PCh 𝔐 x₀) {ξ ζ : FF 𝔐.S₀} (hξ : ξ ∈ VF 𝔐.p₀) (hζ : ζ ∈ VF 𝔐.p₀)
    (h0 : ∀ j, fP ξ (C.γ j) = fP ζ (C.γ j)) {δ : ℝ → 𝔐.S₀} (hδ : Adm 𝔐.p₀ δ) :
    fP ξ δ = fP ζ δ := by
  have h1 := dep C (Submodule.add_mem _ hξ (Submodule.smul_mem _ (-1 : ℂ) hζ)) (fun j => by
    rw [fP_add hξ.1 (hζ.1.smul _) (C.adm j).1, fP_smul, h0]; ring) hδ
  rw [fP_add hξ.1 (hζ.1.smul _) hδ.1, fP_smul] at h1
  linear_combination h1

end Sec13
end RationalBilliards
