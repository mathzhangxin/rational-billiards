/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ConeAtlasSmooth

/-!
# Section 13: closed forms on a surface and small changes of a translation structure

For Lemma 13.2 (i) (tex 5166–5185: "in period charts, `q` is the restriction of a linear
isomorphism …") the period charts are compared with closed one-forms on the fixed surface.

* `IsCl η`: the `ℂ`-valued form `η` has `C¹` primitives; `cv a` is the form of a structure;
* `fP η δ`: the integral of `η` along the path `δ`.
* `VF p₀`: the closed forms that vanish near the marked points; every closed form has the periods
  of such a form on the paths between marked points (`exists_cut`);
* `Small a η`: `|η| ≤ |a| / 2`; `exists_add`: then `a + η` is the form of a translation structure
  with the same zeros.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

/-- (D) a field of real-linear maps to `ℂ` on the tangent planes -/
abbrev FF (S : Type) := S → ℂ →L[ℝ] ℂ

section Basic

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T]

/-- (D) `f` has the derivative `L` at `x` -/
def HD (f : S → T) (L : ℂ →L[ℝ] ℂ) (x : S) : Prop := HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x L

/-- the derivative -/
noncomputable def dm (f : S → T) (x : S) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x

lemma HD.of_contMDiffAt {f : S → T} {x : S} (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x) :
    HD f (dm f x) x := (h.mdifferentiableAt one_ne_zero).hasMFDerivAt

lemma HD.unique {f : S → T} {L M : ℂ →L[ℝ] ℂ} {x : S} (h : HD f L x) (h' : HD f M x) : L = M :=
  hasMFDerivAt_unique h h'

lemma HD.dm_eq {f : S → T} {L : ℂ →L[ℝ] ℂ} {x : S} (h : HD f L x) : dm f x = L := h.mfderiv

lemma HD.congr {f g : S → T} {L : ℂ →L[ℝ] ℂ} {x : S} (h : HD f L x) (hg : g =ᶠ[𝓝 x] f) :
    HD g L x := HasMFDerivAt.congr_of_eventuallyEq h hg

lemma HD.comp {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {g : T → R} {f : S → T}
    {L M : ℂ →L[ℝ] ℂ} {x : S} (hg : HD g M (f x)) (hf : HD f L x) :
    HD (fun x => g (f x)) (M.comp L) x := HasMFDerivAt.comp x hg hf

lemma HD.id (x : S) : HD (fun x : S => x) (ContinuousLinearMap.id ℝ ℂ) x := hasMFDerivAt_id x

lemma HD.continuousAt {f : S → T} {L : ℂ →L[ℝ] ℂ} {x : S} (h : HD f L x) : ContinuousAt f x :=
  HasMFDerivAt.continuousAt h

lemma hd_iff {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {x : ℂ} : HD f L x ↔ HasFDerivAt f L x :=
  hasMFDerivAt_iff_hasFDerivAt

lemma HD.outer {f : S → ℂ} {L M : ℂ →L[ℝ] ℂ} {x : S} {φ : ℂ → ℂ} (hφ : HasFDerivAt φ M (f x))
    (hf : HD f L x) : HD (fun x => φ (f x)) (M.comp L) x := HD.comp (hd_iff.2 hφ) hf

lemma HD.add {f g : S → ℂ} {L M : ℂ →L[ℝ] ℂ} {x : S} (hf : HD f L x) (hg : HD g M x) :
    HD (fun x => f x + g x) (L + M) x := HasMFDerivAt.add hf hg

lemma HD.const_smul {f : S → ℂ} {L : ℂ →L[ℝ] ℂ} {x : S} (hf : HD f L x) (c : ℂ) :
    HD (fun x => c * f x) (c • L) x := by
  have h : HasFDerivAt (fun z : ℂ => c * z) (c • ContinuousLinearMap.id ℝ ℂ) (f x) := by
    have := ((hasFDerivAt_id (𝕜 := ℝ) (f x)).const_smul c)
    exact this
  refine (hf.outer h : HD _ _ x) |> fun h' => ?_
  have e : (c • ContinuousLinearMap.id ℝ ℂ).comp L = c • L := by ext; simp
  rwa [e] at h'

lemma HD.const (c : ℂ) (x : S) : HD (fun _ : S => c) 0 x := hasMFDerivAt_const c x

/-- (D) **closed forms**: near every point there is a `C¹` primitive -/
def IsCl (η : FF S) : Prop :=
  ∀ x, ∃ f : S → ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ ∀ᶠ y in 𝓝 x, HD f (η y) y

lemma IsCl.add {η θ : FF S} (h : IsCl η) (h' : IsCl θ) : IsCl (η + θ) := fun x => by
  obtain ⟨f, hf, hfd⟩ := h x
  obtain ⟨g, hg, hgd⟩ := h' x
  exact ⟨fun x => f x + g x, hf.add hg, by filter_upwards [hfd, hgd] with y a b using a.add b⟩

lemma IsCl.smul {η : FF S} (h : IsCl η) (c : ℂ) : IsCl (c • η) := fun x => by
  obtain ⟨f, hf, hfd⟩ := h x
  refine ⟨fun x => c * f x, ?_, by filter_upwards [hfd] with y a using a.const_smul c⟩
  have : ContDiffAt ℝ 1 (fun z : ℂ => c * z) (f x) := by fun_prop
  exact this.contMDiffAt.comp x hf

lemma IsCl.zero : IsCl (0 : FF S) := fun x =>
  ⟨fun _ => 0, contMDiffAt_const, Eventually.of_forall fun y => HD.const 0 y⟩

/-- the pull-back of a form -/
noncomputable def pul (f : T → S) (η : FF S) : FF T := fun x => (η (f x)).comp (dm f x)

lemma IsCl.pul {η : FF S} (h : IsCl η) {f : T → S} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) :
    IsCl (pul f η) := fun x => by
  obtain ⟨g, hg, hgd⟩ := h (f x)
  refine ⟨fun x => g (f x), hg.comp x (hf x), ?_⟩
  filter_upwards [(hf.continuous.tendsto x).eventually hgd] with y hy
  exact hy.comp (HD.of_contMDiffAt (hf y))

/-- the differential of a function -/
lemma isCl_dm {G : S → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) : IsCl (dm G) := fun x =>
  ⟨G, hG x, Eventually.of_forall fun y => HD.of_contMDiffAt (hG y)⟩

/-! ## Integrals along paths -/

/-- the velocity of a path measured by a form -/
noncomputable def fv (η : FF S) (δ : ℝ → S) (t : ℝ) : ℂ :=
  η (δ t) ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t) 1)

/-- (D) the integral of a form along a path -/
noncomputable def fP (η : FF S) (δ : ℝ → S) : ℂ := ∫ t in (0 : ℝ)..1, fv η δ t

lemma hasDerivAt_fv {η : FF S} {f : S → ℂ} {δ : ℝ → S} {t : ℝ} (hf : HD f (η (δ t)) (δ t))
    (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t) : HasDerivAt (fun s => f (δ s)) (fv η δ t) t := by
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t
  have h1 : HasFDerivAt (f ∘ δ) ((η (δ t)).comp D) t :=
    (HasMFDerivAt.comp t hf hδ.hasMFDerivAt).hasFDerivAt
  exact h1.hasDerivAt

lemma IsCl.continuous_fv {η : FF S} (h : IsCl η) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) : Continuous (fv η δ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨f, hf, hfp⟩ := h (δ t)
  have h1 : ContDiffAt ℝ 1 (fun s => f (δ s)) t := contMDiffAt_iff_contDiffAt.1 (hf.comp t (hδ t))
  have h2 : ContinuousAt (deriv fun s => f (δ s)) t :=
    (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine h2.congr ?_
  filter_upwards [hδ.continuous.continuousAt.eventually hfp] with s hs
  exact (hasDerivAt_fv hs (hδ.mdifferentiable one_ne_zero s)).deriv

lemma fP_add {η θ : FF S} (h : IsCl η) (h' : IsCl θ) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) : fP (η + θ) δ = fP η δ + fP θ δ :=
  intervalIntegral.integral_add ((h.continuous_fv hδ).intervalIntegrable _ _)
    ((h'.continuous_fv hδ).intervalIntegrable _ _)

lemma fP_smul (c : ℂ) (η : FF S) (δ : ℝ → S) : fP (c • η) δ = c * fP η δ :=
  intervalIntegral.integral_const_mul c _

lemma fP_zero (δ : ℝ → S) : fP (0 : FF S) δ = 0 := by simp [fP, fv]

lemma fP_pul {η : FF S} {f : T → S} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) {δ : ℝ → T}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) : fP (pul f η) δ = fP η (fun t => f (δ t)) := by
  unfold fP
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 := (HasMFDerivAt.comp t ((hf (δ t)).mdifferentiableAt one_ne_zero).hasMFDerivAt
    (hδ.mdifferentiable one_ne_zero t).hasMFDerivAt).mfderiv
  exact (congrArg (fun L : ℝ →L[ℝ] ℂ => η (f (δ t)) (L 1)) h1).symm

lemma fP_dm {G : S → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) : fP (dm G) δ = G (δ 1) - G (δ 0) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_fv (HD.of_contMDiffAt (hG (δ t))) (hδ.mdifferentiable one_ne_zero t))
    (((isCl_dm hG).continuous_fv hδ).intervalIntegrable _ _)

end Basic

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the form of a structure as a field of linear maps -/
noncomputable def cv (a : TranslationStructure S₀ p₀ κ) : FF S₀ := fun x =>
  ((show ℂ →L[ℂ] ℂ from om a (toC a x)).restrictScalars ℝ).comp
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) x)

lemma cv_apply (a : TranslationStructure S₀ p₀ κ) (x : S₀) (v : ℂ) :
    cv a x v = a.complexCovector x v := rfl

lemma isPrimAt_iff {a : TranslationStructure S₀ p₀ κ} {f : S₀ → ℂ} {y : S₀} :
    IsPrimAt a f y ↔ HD f (cv a y) y :=
  ⟨fun ⟨L, hL, h⟩ => by
    have : (show ℂ →L[ℝ] ℂ from L) = cv a y := ContinuousLinearMap.ext h
    exact this ▸ (hL : HD f L y), fun h => ⟨_, h, fun _ => rfl⟩⟩

lemma isCl_cv (a : TranslationStructure S₀ p₀ κ) : IsCl (cv a) := fun x => by
  obtain ⟨f, hf, hfp⟩ := exists_c1_prim a x
  exact ⟨f, hf, hfp.mono fun y hy => isPrimAt_iff.1 hy⟩

lemma fP_cv (a : TranslationStructure S₀ p₀ κ) (δ : ℝ → S₀) : fP (cv a) δ = a.pathPeriod δ := rfl

lemma cv_inj (a : TranslationStructure S₀ p₀ κ) {x : S₀} (hx : x ∉ range p₀) {v : ℂ}
    (h : cv a x v = 0) : v = 0 := Sat10Top.covector_inj a hx h

/-- the form in a smooth chart -/
noncomputable def ch (η : FF S₀) (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (η (c.symm z)).comp (dm c.symm z)

lemma ch_cv (a : TranslationStructure S₀ p₀ κ) (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) :
    ch (cv a) c z = cvL a c z := rfl

lemma IsCl.continuousOn_ch {η : FF S₀} (h : IsCl η) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) : ContinuousOn (ch η c) c.target := fun z hz => by
  obtain ⟨f, hf, hfp⟩ := h (c.symm z)
  have h1 : ContDiffAt ℝ 1 (fun w => f (c.symm w)) z :=
    contMDiffAt_iff_contDiffAt.1 (hf.comp z (contMDiffAt_cs hc hz))
  refine ContinuousAt.continuousWithinAt ((h1.continuousAt_fderiv one_ne_zero).congr ?_)
  filter_upwards [(c.continuousAt_symm hz).eventually hfp, c.open_target.mem_nhds hz] with w hw hwt
  exact (hd_iff.1 (hw.comp (HD.of_contMDiffAt (contMDiffAt_cs hc hwt)))).fderiv

/-- two functions with the same derivative differ by a constant near each point -/
lemma const_of_hd {f g : S₀ → ℂ} {x : S₀} {η : FF S₀} (hf : ∀ᶠ y in 𝓝 x, HD f (η y) y)
    (hg : ∀ᶠ y in 𝓝 x, HD g (η y) y) : ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hx : x ∈ c.source := mem_chart_source ℂ _
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hx)).and
      ((hsy.eventually hf).and (hsy.eventually hg)))
  have hd : ∀ z ∈ ball (c x) r, HasFDerivAt (fun z => f (c.symm z) - g (c.symm z))
      (0 : ℂ →L[ℝ] ℂ) z := fun z hz => by
    have d := HD.of_contMDiffAt (contMDiffAt_cs hc (hb z hz).1)
    have := (hd_iff.1 ((hb z hz).2.1.comp d)).sub (hd_iff.1 ((hb z hz).2.2.comp d))
    rwa [sub_self] at this
  filter_upwards [(c.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hx, mem_ball_self (x := c x) hr⟩] with y hy
  have h3 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hy.2 (mem_ball_self hr)
  simpa only [c.left_inv hx, c.left_inv hy.1] using h3

/-! ## Forms that vanish near the marked points -/

/-- (D) the closed forms that vanish near the marked points -/
def VF (p₀ : Fin m → S₀) : Submodule ℂ (FF S₀) where
  carrier := {η | IsCl η ∧ ∀ i, ∀ᶠ y in 𝓝 (p₀ i), η y = 0}
  add_mem' h h' := ⟨h.1.add h'.1, fun i => by
    filter_upwards [h.2 i, h'.2 i] with y a b
    rw [Pi.add_apply, a, b, add_zero]⟩
  zero_mem' := ⟨IsCl.zero, fun i => Eventually.of_forall fun _ => rfl⟩
  smul_mem' c η h := ⟨h.1.smul c, fun i => by
    filter_upwards [h.2 i] with y a
    rw [Pi.smul_apply, a]; exact smul_zero (A := ℂ →L[ℝ] ℂ) c⟩

/-- a relative path: `C¹`, with ends at marked points -/
def Adm (p₀ : Fin m → S₀) (δ : ℝ → S₀) : Prop :=
  ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ ∧ δ 0 ∈ range p₀ ∧ δ 1 ∈ range p₀

/-- a function that is `C¹` near a point agrees near it with a `C¹` function on the surface with
small support -/
lemma exists_ext {f : S₀ → ℂ} {x : S₀} (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x) {O : Set S₀}
    (hO : O ∈ 𝓝 x) : ∃ g : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g ∧ g =ᶠ[𝓝 x] f ∧
      ∀ y ∉ O, g =ᶠ[𝓝 y] fun _ => 0 := by
  have := isManifold_one (S₀ := S₀)
  have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) x).mem_iff.1
    (inter_mem h1 hO)
  have hχs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 χ := (χ.contMDiff).of_le (by simp)
  have hout : ∀ y ∉ tsupport χ, (fun y => (χ y : ℂ) * f y) =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz]; simp
  refine ⟨fun y => (χ y : ℂ) * f y, fun y => ?_, ?_, fun y hy => hout y fun h => hy (hχ h).2⟩
  · by_cases hy : y ∈ tsupport χ
    · have a1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => (χ y : ℂ)) y := by
        have : ContDiff ℝ 1 (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
        exact this.contMDiff.contMDiffAt.comp y (hχs y)
      have a2 : ContDiffAt ℝ 1 (fun q : ℂ × ℂ => q.1 * q.2) ((χ y : ℂ), f y) := by fun_prop
      exact a2.contMDiffAt.comp y (a1.prodMk_space (hχ hy).1)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hout y hy)
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy]; simp

/-- **every closed form has the relative periods of a form that vanishes near the marked points** -/
theorem exists_cut (hinj : Function.Injective p₀) {ω : FF S₀} (h : IsCl ω) :
    ∃ ξ ∈ VF p₀, ∀ δ, Adm p₀ δ → fP ξ δ = fP ω δ := by
  classical
  choose f hf hfd using fun i => h (p₀ i)
  have hO : ∀ i, (range p₀ \ {p₀ i})ᶜ ∈ 𝓝 (p₀ i) := fun i =>
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  choose g hg hgf hg0 using fun i => exists_ext
    (f := fun y => f i y - f i (p₀ i)) ((hf i).sub contMDiffAt_const) (hO i)
  have hgij : ∀ i j, i ≠ j → g i =ᶠ[𝓝 (p₀ j)] fun _ => 0 := fun i j hij =>
    hg0 i _ fun h => h ⟨mem_range_self j, fun e => hij (hinj e).symm⟩
  let G : S₀ → ℂ := fun y => ∑ i, g i y
  have hGc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G := contMDiff_finsetSum fun i _ => hg i
  have hGe : ∀ j, G =ᶠ[𝓝 (p₀ j)] fun y => f j y - f j (p₀ j) := fun j => by
    have h1 : ∀ᶠ y in 𝓝 (p₀ j), ∀ i, i ≠ j → g i y = 0 :=
      Filter.eventually_all.2 fun i => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · exact (hgij i j hij).mono fun _ h _ => h
    filter_upwards [h1, hgf j] with y h1 h2
    change ∑ i, g i y = _
    rw [Finset.sum_eq_single j (fun i _ hi => h1 i hi) (by simp), h2]
  have hG0 : ∀ j, G (p₀ j) = 0 := fun j =>
    (hGe j).self_of_nhds.trans (sub_self _)
  have hdG := isCl_dm hGc
  refine ⟨ω + (-1 : ℂ) • dm G, ⟨h.add (hdG.smul _), fun j => ?_⟩, fun δ hδ => ?_⟩
  · filter_upwards [(hGe j).eventually_nhds, hfd j] with y h1 h2
    have h3 : HD (fun y => f j y - f j (p₀ j)) (ω y) y := by
      have := h2.add (HD.const (-f j (p₀ j)) y)
      rw [add_zero] at this
      exact this.congr (Eventually.of_forall fun z => sub_eq_add_neg _ _)
    rw [Pi.add_apply, Pi.smul_apply, (h3.congr h1).dm_eq]
    exact (by module : ω y + (-1 : ℂ) • ω y = 0)
  · rw [fP_add h (hdG.smul _) hδ.1, fP_smul, fP_dm hGc hδ.1]
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
    rw [← hi, ← hj, hG0, hG0]; simp

end Surface

end Sec13
end RationalBilliards
