/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.AreasOfStructures
import RationalBilliards.Sec13_MarkedPoints.RelativePeriods
import RationalBilliards.Hodge.HolomorphicEnergy

/-!
# Real one-forms in units of the abelian differential, and the density of the area

`a` is a translation structure on the surface, `ω` its form.  A real one-form `u` is `Re (q ω)` for
one function `q` off the zeros (`IsQ`, `exists_q`, `IsQ.unique`); `q` is continuous there for a
closed
form (`IsQ.continuousOn`) and bounded when `u` vanishes near the zeros (`IsQ.bounded`).

* `foF`: a one-form of the Riemann surface as a field of linear maps; it is closed (`isCl_foF`), its
  real part has `q = ϑ/ω` (`isQ_re`);
* `isQ_dm`: for a real function `G`, `q (dG) = gr G` (`Sat17.gr`);
* `flatArea_density`: if `b = a + u₁ + i u₂`, the area of `b` is the integral of
  `|Im ((1 + q₁) conj (q₂ - i))|` against the area of `a`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

section General

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [Nonempty X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ) 1 Y] [CompactSpace Y] [Nonempty Y]

/-- **change of variables for the energy with a density** -/
theorem energy_density [T1Space X] [T1Space Y] {η : OneForm X} {η' : OneForm Y} {ν : Measure X}
    {ν' : Measure Y} (hη : ∀ x, η.HolomorphicAt x) (h : IsEnergy η ν) (h' : IsEnergy η' ν')
    (f : X ≃ₜ Y) {F : Set X} (hF : F.Finite) {d : X → ℝ} (hd : ∀ x ∉ F, 0 ≤ d x)
    (hD : ∀ z ∈ atlas ℂ X, ∀ w ∈ atlas ℂ Y, ∀ u ∈ z.target, z.symm u ∉ F →
      f (z.symm u) ∈ w.source → ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => w (f (z.symm u))) D u ∧
        |D.det| * ‖η'.coeff w (w (f (z.symm u)))‖ ^ 2 = d (z.symm u) * ‖η.coeff z u‖ ^ 2) :
    ν' univ = ∫⁻ x, ENNReal.ofReal (d x) ∂ν := by
  classical
  obtain ⟨z, D, hz, hDs, hDm, hDd, hDu⟩ := exists_atlas_cover (X := X)
  obtain ⟨w, C, hw, hCs, hCm, hCd, hCu⟩ := exists_atlas_cover (X := Y)
  have hpiece : ∀ n k, ∀ s ⊆ D n ∩ f ⁻¹' C k, s ⊆ Fᶜ → MeasurableSet s →
      ν' (f '' s) = ∫⁻ x in s, ENNReal.ofReal (d x) ∂ν := by
    intro n k s hs hsF hm
    have hsz : s ⊆ (z n).source := fun x hx => hDs n (hs hx).1
    have hsw : ∀ x ∈ s, f x ∈ (w k).source := fun x hx => hCs k (hs hx).2
    have hsub : f '' s ⊆ (w k).source := by rintro _ ⟨x, hx, rfl⟩; exact hsw x hx
    have hfm : MeasurableSet (f '' s) := f.toMeasurableEquiv.measurableSet_image.2 hm
    rw [h' (w k) (IsManifold.subset_maximalAtlas (hw k)) _ hsub hfm,
      Sat17.lintegral_chart hη h (IsManifold.subset_maximalAtlas (hz n)) hsz hm]
    let G : ℂ → ℂ := fun u => w k (f ((z n).symm u))
    have h1 : w k '' (f '' s) = G '' (z n '' s) := by
      rw [image_image, image_image]
      exact image_congr fun y hy => by simp only [G]; rw [(z n).left_inv (hsz hy)]
    have h2 : InjOn G (z n '' s) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      simp only [G, (z n).left_inv (hsz hx), (z n).left_inv (hsz hy)] at e
      rw [f.injective ((w k).injOn (hsw x hx) (hsw y hy) e)]
    have h3 : ∀ u ∈ z n '' s, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt G D u ∧
        |D.det| * ‖η'.coeff (w k) (G u)‖ ^ 2 = d ((z n).symm u) * ‖η.coeff (z n) u‖ ^ 2 := by
      rintro _ ⟨x, hx, rfl⟩
      have e := (z n).left_inv (hsz hx)
      exact hD (z n) (hz n) (w k) (hw k) _ ((z n).map_source (hsz hx)) (by rw [e]; exact hsF hx)
        (by rw [e]; exact hsw x hx)
    let G' : ℂ → ℂ →L[ℝ] ℂ := fun u => if hu : u ∈ z n '' s then (h3 u hu).choose else 0
    have h4 : ∀ u ∈ z n '' s, HasFDerivAt G (G' u) u ∧ |(G' u).det| *
        ‖η'.coeff (w k) (G u)‖ ^ 2 = d ((z n).symm u) * ‖η.coeff (z n) u‖ ^ 2 := fun u hu => by
      simp only [G', dite_eq_left hu]; exact (h3 u hu).choose_spec
    rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (measurableSet_image (z n) hsz hm)
      (fun u hu => (h4 u hu).1.hasFDerivWithinAt) h2]
    refine setLIntegral_congr_fun (measurableSet_image (z n) hsz hm) fun u hu => ?_
    have hd0 : 0 ≤ d ((z n).symm u) := by
      obtain ⟨x, hx, rfl⟩ := hu
      rw [(z n).left_inv (hsz hx)]; exact hd x (hsF hx)
    have e := congrArg ENNReal.ofReal (h4 u hu).2
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hd0,
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm] at e
    exact e.trans (mul_comm _ _)
  let P : ℕ × ℕ → Set X := fun i => Fᶜ ∩ (D i.1 ∩ f ⁻¹' C i.2)
  have hPm : ∀ i, MeasurableSet (P i) := fun i =>
    hF.measurableSet.compl.inter ((hDm i.1).inter (f.continuous.measurable (hCm i.2)))
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    rintro ⟨n, k⟩ ⟨n', k'⟩ hne
    rw [Function.onFun, disjoint_left]
    rintro x ⟨-, hx1, hx2⟩ ⟨-, hy1, hy2⟩
    by_cases e : n = n'
    · subst e
      have : k ≠ k' := fun e => hne (by rw [e])
      exact disjoint_left.1 (hCd this) hx2 hy2
    · exact disjoint_left.1 (hDd e) hx1 hy1
  have hPu : ⋃ i, P i = Fᶜ := by
    ext x
    simp only [P, mem_iUnion, mem_inter_iff, mem_preimage, Prod.exists]
    refine ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hDu.symm ▸ mem_univ x : x ∈ ⋃ n, D n)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCu.symm ▸ mem_univ (f x) : f x ∈ ⋃ n, C n)
    exact ⟨n, k, hx, hn, hk⟩
  have e1 : ∫⁻ x, ENNReal.ofReal (d x) ∂ν = ∑' i, ∫⁻ x in P i, ENNReal.ofReal (d x) ∂ν := by
    rw [← lintegral_iUnion hPm hPd, hPu]
    refine (setLIntegral_univ _).symm.trans (setLIntegral_congr ?_)
    refine (eventuallyEqSet_iff.2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.finite hF)] with x hx
    simp [hx]
  have e2 : ν' univ = ∑' i, ν' (f '' P i) := by
    rw [← measure_iUnion (fun i j hij => (disjoint_image_iff f.injective).2 (hPd hij))
      (fun i => f.toMeasurableEquiv.measurableSet_image.2 (hPm i)), ← image_iUnion, hPu]
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    calc ν' univ = ν' (f '' F ∪ f '' Fᶜ) := by
          rw [← image_union, union_compl_self, image_univ, f.surjective.range_eq]
      _ ≤ ν' (f '' F) + ν' (f '' Fᶜ) := measure_union_le _ _
      _ = ν' (f '' Fᶜ) := by rw [h'.finite (hF.image f), zero_add]
  rw [e1, e2]
  exact tsum_congr fun i => hpiece i.1 i.2 _ inter_subset_right inter_subset_left (hPm i)

end General

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}

/-- (D) `u = Re (q ω)` off the zeros -/
def IsQ (a : TranslationStructure S₀ p₀ κ) (u : FF S₀) (q : S₀ → ℂ) : Prop :=
  ∀ x ∉ range p₀, ∀ v, u x v = (((q x * cv a x v).re : ℝ) : ℂ)

/-- the form `ω` is onto at a regular point -/
lemma cv_surj (a : TranslationStructure S₀ p₀ κ) {x : S₀} (hx : x ∉ range p₀) :
    Function.Surjective (cv a x) :=
  LinearMap.surjective_of_injective (f := (cv a x).toLinearMap)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun _ h => cv_inj a hx h))

theorem exists_q (a : TranslationStructure S₀ p₀ κ) {u : FF S₀} (hr : ∀ x v, (u x v).im = 0) :
    ∃ q, IsQ a u q := by
  classical
  have h : ∀ x : {x // x ∉ range p₀}, ∃ q : ℂ, ∀ v, u x v = (((q * cv a x v).re : ℝ) : ℂ) := by
    rintro ⟨x, hx⟩
    let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (cv a x).toLinearMap
      ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun _ h => cv_inj a hx h), cv_surj a hx⟩
    let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((u x).comp (LinearMap.toContinuousLinearMap
      e.symm.toLinearMap))
    refine ⟨(L 1 : ℝ) - Complex.I * (L Complex.I : ℝ), fun v => ?_⟩
    have h1 : L (cv a x v) = (u x v).re := by
      show (u x (e.symm (e v))).re = _
      rw [e.symm_apply_apply]
    have h2 := Sat17.lin_apply L (cv a x v)
    refine Complex.ext ?_ (hr x v)
    rw [Complex.ofReal_re, ← h1, h2]
    simp; ring
  choose q hq using h
  exact ⟨fun x => if hx : x ∉ range p₀ then q ⟨x, hx⟩ else 0, fun x hx v => by
    beta_reduce; rw [dite_eq_left hx]; exact hq ⟨x, hx⟩ v⟩

lemma eq_of_re {z w : ℂ} (h : ∀ t : ℂ, (z * t).re = (w * t).re) : z = w := by
  have h1 := h 1
  have h2 := h Complex.I
  simp at h1 h2
  exact Complex.ext h1 (by linarith)

lemma IsQ.unique_at {u : FF S₀} {q : S₀ → ℂ} (h : IsQ a u q) {x : S₀} (hx : x ∉ range p₀) {z : ℂ}
    (hz : ∀ v, u x v = (((z * cv a x v).re : ℝ) : ℂ)) : q x = z :=
  eq_of_re fun t => by
    obtain ⟨v, rfl⟩ := cv_surj a hx t
    exact Complex.ofReal_injective ((h x hx v).symm.trans (hz v))

lemma IsQ.add {u u' : FF S₀} {q q' : S₀ → ℂ} (h : IsQ a u q) (h' : IsQ a u' q') :
    IsQ a (u + u') (q + q') := fun x hx v => by
  show u x v + u' x v = _
  rw [h x hx, h' x hx, ← Complex.ofReal_add, ← Complex.add_re, Pi.add_apply, add_mul]

/-- the function of a form that vanishes near the zeros is bounded -/
theorem IsQ.bounded {u : FF S₀} {q : S₀ → ℂ} (h : IsQ a u q) (hu : u ∈ VF p₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∉ range p₀, ‖q x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_bound a hu
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := cv_surj a hx (conj (q x))
  have h1 := hb x v
  rw [h x hx v, hv, Complex.mul_conj, Complex.ofReal_re, Complex.norm_real, Complex.norm_conj,
    Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq] at h1
  rcases (norm_nonneg (q x)).eq_or_lt with h2 | h2
  · rw [← h2]; exact hC
  · exact le_of_mul_le_mul_right h1 h2

/-! ### One-forms of the Riemann surface -/

/-- (D) a one-form of the Riemann surface as a field of linear maps -/
noncomputable def foF (a : TranslationStructure S₀ p₀ κ) (ϑ : OneForm (Cx a)) : FF S₀ := fun x =>
  ((show ℂ →L[ℂ] ℂ from ϑ (toC a x)).restrictScalars ℝ).comp
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) x)

lemma cv_eq_foF (a : TranslationStructure S₀ p₀ κ) : cv a = foF a (om a) := rfl

/-- the form in the coordinate `z` -/
lemma foF_coeff (ϑ : OneForm (Cx a)) {z : OpenPartialHomeomorph (Cx a) ℂ} (hz : z ∈ atlas ℂ (Cx a))
    {y : S₀} (hy : toC a y ∈ z.source) (v : ℂ) : foF a ϑ y v = ϑ.coeff z (Z a z y) *
      dm (Z a z) y v := by
  obtain ⟨L, hL, hLv⟩ := Sat10Top.hasMFDerivAt_real (S := Cx a)
    (mdifferentiableAt_atlas (I := 𝓘(ℂ)) hz hy)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) y :=
    (contMDiff_toC a y).mdifferentiableAt one_ne_zero
  have h2 := (HasMFDerivAt.comp y hL h1.hasMFDerivAt).mfderiv
  have h3 := (ϑ.coeff_eq_iff (IsManifold.subset_maximalAtlas hz) hy).1 rfl
  have h4 : dm (Z a z) y v =
      (show ℂ →L[ℝ] ℂ from L) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) y) v) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h2
  rw [h4]
  show (show ℂ →L[ℂ] ℂ from ϑ (toC a y)) _ = _
  rw [← h3]
  exact congrArg (fun t : ℂ => ϑ.coeff z (Z a z y) * t) (hLv _).symm

/-- **a holomorphic form is closed** -/
theorem isCl_foF {ϑ : OneForm (Cx a)} (hϑ : ∀ x, ϑ.HolomorphicAt x) : IsCl (foF a ϑ) := fun x => by
  set z : OpenPartialHomeomorph (Cx a) ℂ := chartAt ℂ (toC a x)
  have hz : z ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  have hx : toC a x ∈ z.source := mem_chart_source ℂ (toC a x)
  obtain ⟨r, hr, F, hF⟩ : ∃ r > 0, ∃ F : ℂ → ℂ, ∀ w ∈ ball (z (toC a x)) r,
      HasDerivAt F (ϑ.coeff z w) w := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 z.open_target _ (z.map_source hx)
    have hh : DifferentiableOn ℂ (ϑ.coeff z) z.target :=
      Sat17.continuousOn_coeff hϑ (IsManifold.subset_maximalAtlas hz)
    set c := z (toC a x) with hc
    obtain ⟨F, -, hF⟩ := exists_prim_zero (h := fun w => ϑ.coeff z (w + c)) (half_pos hr)
      fun w hw => by
        have h1 : w + c ∈ z.target := hb (by
          rw [mem_ball_iff_norm, add_sub_cancel_right]
          exact (mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self hr))
        exact ((hh.analyticAt (z.open_target.mem_nhds h1)).comp_of_eq
          (analyticAt_id.add analyticAt_const) rfl)
    refine ⟨r / 2, half_pos hr, fun w => F (w - c), fun w hw => ?_⟩
    have h1 := hF (w - c) (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hw))
    rw [sub_add_cancel] at h1
    exact h1.comp_sub_const w c
  have hFd : DifferentiableOn ℂ F (ball (z (toC a x)) r) := fun w hw =>
    (hF w hw).differentiableAt.differentiableWithinAt
  have hZ := contMDiffAt_Z hz hx
  have hN : ∀ᶠ y in 𝓝 x, toC a y ∈ z.source ∧ Z a z y ∈ ball (z (toC a x)) r :=
    ((contMDiff_toC a).continuous.continuousAt.eventually (z.open_source.mem_nhds hx)).and
      (hZ.continuousAt.eventually (ball_mem_nhds _ hr))
  refine ⟨fun y => F (Z a z y), ?_, ?_⟩
  · have h1 : ContDiffAt ℝ 1 F (Z a z x) :=
      (((hFd.analyticOnNhd isOpen_ball) _ (mem_ball_self hr)).contDiffAt (n :=
          1)).restrict_scalars ℝ
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := F) (f := Z a z) x h1.contMDiffAt hZ
  · filter_upwards [hN] with y hy
    have h1 := (hF _ hy.2).hasFDerivAt.restrictScalars ℝ
    have h2 := (HD.of_contMDiffAt (contMDiffAt_Z hz hy.1)).outer h1
    convert h2 using 1
    exact ContinuousLinearMap.ext fun v => (foF_coeff ϑ hz hy.1 v).trans (mul_comm _ _)

/-- `ϑ = (ϑ/ω) ω` off the zeros -/
lemma foF_rat (ϑ : OneForm (Cx a)) {x : S₀} (hx : x ∉ range p₀) (v : ℂ) :
    foF a ϑ x v = Sat17.rat ϑ (om a) (toC a x) * cv a x v := by
  have hz : chartAt ℂ (toC a x) ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  have hs : toC a x ∈ (chartAt ℂ (toC a x)).source := mem_chart_source ℂ _
  rw [cv_eq_foF, foF_coeff ϑ hz hs, foF_coeff (om a) hz hs, ← mul_assoc]
  congr 1
  exact Sat17.rat_spec (IsManifold.subset_maximalAtlas hz) hs (Sat17.om_ne_zero a _ hx)

/-- the real part of a one-form -/
lemma isQ_re (ϑ : OneForm (Cx a)) : IsQ a (reF (foF a ϑ)) fun x => Sat17.rat ϑ (om a) (toC a x) :=
  fun x hx v => by
    show (((foF a ϑ x v).re : ℝ) : ℂ) = _
    rw [foF_rat ϑ hx]

/-- the differential of a real function at a point -/
lemma isQ_hd {G : S₀ → ℂ} {L : ℂ →L[ℝ] ℂ} {x : S₀} (hx : x ∉ range p₀) (hG : HD G L x)
    (hr : ∀ v, (L v).im = 0) (v : ℂ) :
    L v = (((Sat17.gr (om a) (fun y : Cx a => (G y).re) (toC a x) * cv a x v).re : ℝ) : ℂ) ∧
      DifferentiableAt ℝ (fun w => (G ((chartAt ℂ (toC a x)).symm w)).re)
        (chartAt ℂ (toC a x) (toC a x)) := by
  set z : OpenPartialHomeomorph (Cx a) ℂ := chartAt ℂ (toC a x)
  have hz : z ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  have hs : toC a x ∈ z.source := mem_chart_source ℂ _
  have ht := z.map_source hs
  have h0 : Zs a z (z (toC a x)) = x := Zs_Z hs
  have h1 : HD (Zs a z) (dm (Zs a z) (z (toC a x))) (z (toC a x)) :=
    HD.of_contMDiffAt (contMDiffAt_Zs hz ht)
  have h2 : HD (fun w => G (Zs a z w)) (L.comp (dm (Zs a z) (z (toC a x)))) (z (toC a x)) :=
    HD.comp (g := G) (by rw [h0]; exact hG) h1
  have h3 : HasFDerivAt (fun w => (G (Zs a z w)).re)
      (Complex.reCLM.comp (L.comp (dm (Zs a z) (z (toC a x))))) (z (toC a x)) :=
    Complex.reCLM.hasFDerivAt.comp _ (hd_iff.1 h2)
  refine ⟨?_, h3.differentiableAt⟩
  have h4 := Sat17.gr_spec (η := om a) (f := fun y : Cx a => (G y).re)
    (IsManifold.subset_maximalAtlas hz) hs (Sat17.om_ne_zero a _ hx) h3.differentiableAt
  have h5 : dm (Zs a z) (z (toC a x)) (dm (Z a z) x v) = v := by
    have h6 : HD (fun y => Zs a z (Z a z y)) ((dm (Zs a z) (z (toC a x))).comp (dm (Z a z) x)) x :=
      HD.comp (g := Zs a z) (f := Z a z) h1 (HD.of_contMDiffAt (contMDiffAt_Z hz hs))
    have h7 : HD (fun y : S₀ => y) ((dm (Zs a z) (z (toC a x))).comp (dm (Z a z) x)) x := by
      refine h6.congr ?_
      filter_upwards [(contMDiff_toC a).continuous.continuousAt.eventually
        (z.open_source.mem_nhds hs)] with y hy using (Zs_Z hy).symm
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h7.unique (HD.id x))
  have h8 : cv a x v = (om a).coeff z (z (toC a x)) * dm (Z a z) x v := foF_coeff (om a) hz hs v
  refine Complex.ext ?_ (hr v)
  rw [Complex.ofReal_re, h8, ← mul_assoc, ← h4, ← Sat17.fderiv_eq_cg]
  have h9 := congrArg (fun T : ℂ →L[ℝ] ℝ => T (dm (Z a z) x v)) h3.fderiv
  refine Eq.trans ?_ h9.symm
  show _ = (L (dm (Zs a z) (z (toC a x)) (dm (Z a z) x v))).re
  rw [h5]

/-- **`q (dG) = gr G`** for a real function -/
lemma isQ_dm {G : S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) (hr : ∀ x, (G x).im = 0) :
    IsQ a (dm G) fun x => Sat17.gr (om a) (fun y : Cx a => (G y).re) (toC a x) := fun x hx v => by
  have h1 : HD G (dm G x) x := HD.of_contMDiffAt (hG x)
  refine (isQ_hd hx h1 (fun v => ?_) v).1
  have h2 : HD (fun y => (((G y).re : ℝ) : ℂ))
      ((Complex.ofRealCLM.comp Complex.reCLM).comp (dm G x)) x :=
    h1.outer (φ := fun z : ℂ => ((z.re : ℝ) : ℂ))
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
  have h3 : HD G ((Complex.ofRealCLM.comp Complex.reCLM).comp (dm G x)) x :=
    h2.congr (Eventually.of_forall fun y => Complex.ext rfl (hr y))
  rw [h1.unique h3]; exact Complex.ofReal_im _

/-- **the function of a closed real form is continuous off the zeros** -/
theorem IsQ.continuousOn {u : FF S₀} {q : S₀ → ℂ} (h : IsQ a u q) (hu : IsCl u)
    (hr : ∀ x v, (u x v).im = 0) : ContinuousOn q (range p₀)ᶜ := fun x hx => by
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨P, hP, hPd⟩ := hu x
  set z : OpenPartialHomeomorph (Cx a) ℂ := chartAt ℂ (toC a x)
  have hz : z ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  have hs : toC a x ∈ z.source := mem_chart_source ℂ _
  have ht := z.map_source hs
  have hU : ∀ᶠ y in 𝓝 x, y ∉ range p₀ := (isOpen_unmarked p₀).mem_nhds hx
  have hzs : ∀ᶠ y in 𝓝 x, toC a y ∈ z.source :=
    (contMDiff_toC a).continuous.continuousAt.eventually (z.open_source.mem_nhds hs)
  -- the function in the chart
  have h1 : ContDiffAt ℝ 1 (fun w => (P (Zs a z w)).re) (Z a z x) := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun w => P (Zs a z w)) (Z a z x) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := P) (f := Zs a z) (Z a z x)
        (by rw [Zs_Z hs]; exact hP) (contMDiffAt_Zs hz ht)
    exact Complex.reCLM.contDiff.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.1 h2)
  have h3 : ContinuousAt (Sat17.cg fun w => (P (Zs a z w)).re) (Z a z x) := by
    have h4 := h1.continuousAt_fderiv one_ne_zero
    unfold Sat17.cg
    exact (Complex.continuous_ofReal.continuousAt.comp (h4.clm_apply continuousAt_const)).sub
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        (h4.clm_apply continuousAt_const)))
  have hZ : ContinuousAt (Z a z) x := (contMDiffAt_Z hz hs).continuousAt
  have h5 : ContinuousAt ((om a).coeff z) (Z a z x) :=
    (Sat17.continuousOn_coeff (Sat17.om_holo a)
        (IsManifold.subset_maximalAtlas hz)).continuousOn.continuousAt
      (z.open_target.mem_nhds ht)
  have h6 : (om a).coeff z (Z a z x) ≠ 0 :=
    Sat17.coeff_ne_zero (IsManifold.subset_maximalAtlas hz) hs (Sat17.om_ne_zero a _ hx)
  have h7 : ContinuousAt (fun y => Sat17.cg (fun w => (P (Zs a z w)).re) (Z a z y) /
      (om a).coeff z (Z a z y)) x :=
    (ContinuousAt.comp (f := Z a z) h3 hZ).div (ContinuousAt.comp (f := Z a z) h5 hZ) h6
  refine h7.congr ?_
  have h8 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w => (P (Zs a z w)).re) (Z a z y) :=
    hZ.eventually ((h1.eventually (by simp)).mono fun w hw => hw.differentiableAt one_ne_zero)
  filter_upwards [hU, hzs, hPd, h8] with y a1 a2 a3 a4
  rw [h.unique_at a1 fun v => (isQ_hd (a := a) a1 a3 (hr y) v).1]
  exact (Sat17.gr_eq (η := om a) (f := fun y : Cx a => (P y).re)
    (IsManifold.subset_maximalAtlas hz) a2 (Sat17.om_ne_zero a _ a1) a4).symm

/-! ### The density of the area -/

/-- the matrix of `w ↦ Re (p w) + i Re (r w)` -/
def reM (p r : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![p.re, -p.im; r.re, -r.im]

lemma reM_det (p r : ℂ) : (reM p r).det = (p * conj r).im := by
  rw [reM, Matrix.det_fin_two_of]; simp

lemma matC_reM (p r w : ℂ) :
    matC (reM p r) w = (((p * w).re : ℝ) : ℂ) + Complex.I * (((r * w).re : ℝ) : ℂ) := by
  refine matC_apply _ ?_
  ext i
  fin_cases i <;> simp [reM, Matrix.mulVec, dotProduct] <;> ring

/-- **the area of a changed structure** -/
theorem flatArea_density {p r : S₀ → ℂ} (hb : ∀ x ∉ range p₀, ∀ v,
      cv b x v = (((p x * cv a x v).re : ℝ) : ℂ) + Complex.I * (((r x * cv a x v).re : ℝ) : ℂ))
    (h0 : ∀ x ∉ range p₀, 0 ≤ (p x * conj (r x)).im) {ν : Measure (Cx a)}
    (hν : IsEnergy (om a) ν) :
    flatArea b = ∫⁻ x, ENNReal.ofReal (p x * conj (r x)).im ∂ν := by
  have h2 : IsEnergy (X := Cx b) (om b) (energyMeas (S₀ := S₀) b b.ω) := energyMeas_spec b b.ω
  refine energy_density (X := Cx a) (Y := Cx b) (Sat17.om_holo a) hν h2 (Homeomorph.refl S₀)
    (finite_range p₀) (d := fun x => (p x * conj (r x)).im) h0 ?_
  intro z hz w hw u hu hp hfu
  change Zs a z u ∉ range p₀ at hp
  change toC b (Zs a z u) ∈ w.source at hfu
  have hd1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd2 := ((contMDiffAt_Z hw (y := Zs a z u) hfu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd3 := HasMFDerivAt.comp u hd2 hd1
  let D : ℂ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z b w) (Zs a z u)).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs a z) u)
  refine ⟨D, hd3.hasFDerivAt, ?_⟩
  set β : ℂ := (om b).coeff w (Z b w (Zs a z u)) with hβ
  set α : ℂ := (om a).coeff z u with hα
  have key : ∀ v : ℂ, β * D v = matC (reM (p (Zs a z u)) (r (Zs a z u))) (α * v) := by
    intro v
    let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs a z) u) v
    have e1 := hb _ hp v'
    have e2 : cv a (Zs a z u) v' = α * v := by
      refine (cov_coeff hz (Zs_mem hu) v').trans ?_
      rw [mfderiv_Z_Zs hz hu, Z_Zs hu]
    rw [e2, ← matC_reM] at e1
    rw [← e1]
    exact (cov_coeff hw hfu _).symm
  have hdet := Sat17.det_affine key
  rw [reM_det] at hdet
  have h3 := congrArg abs hdet
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖β‖), abs_of_nonneg (sq_nonneg ‖α‖),
    abs_of_nonneg (h0 _ hp)] at h3
  exact (mul_comm _ _).trans h3

end Surface

end Sat19Com
end RationalBilliards
