/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.DirichletAffine
import RationalBilliards.Hodge.FormsOverDifferential

/-!
# Dirichlet's principle with a competitor

For [Fi16a, Theorem 1.3].  `φ : (S₀, α) → (S₀, β)` is affine with linear part `B ∈ SL(2, ℝ)`.
`dirichlet_add`: if `φ^* Re ϑ` and `Re ϑ'` have the same periods, then the energy of `ϑ'` is at most
that of `φ^* (Re ϑ + dG)`, for every real `C¹` function `G` with square integrable gradient,
computed
on the surface of `β`.  (`Sat17.dirichlet` is the case `G = 0`.)
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real MatrixGroups ComplexConjugate

namespace RationalBilliards
namespace Sat19St

set_option linter.unusedSectionVars false

open TauCeti.RiemannSurface Sat11Top Sat12Com Sat13 Sat17 Cx Sec13 Sat19Com

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α β : TranslationStructure S₀ p₀ κ}

/-- the homeomorphism as a map of the two complex structures -/
def mC (α β : TranslationStructure S₀ p₀ κ) (φ : S₀ ≃ₜ S₀) : Cx α → Cx β := fun x => toC β (φ x)

/-- **an affine homeomorphism preserves the area** -/
theorem measPres {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B.val φ)
    {ν : Measure (Cx α)} (h : IsEnergy (om α) ν) {ν' : Measure (Cx β)} (h' : IsEnergy (om β) ν') :
    MeasurePreserving (mC α β φ) ν ν' := by
  have hc : Continuous (mC α β φ) := φ.continuous
  have hm : Measurable (mC α β φ) := hc.measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  classical
  let ψ : Cx β → ℂ := s.indicator fun _ => 1
  have hP : (range p₀).Finite := finite_range p₀
  have h1 := lintegral_ratφ hφ (ψ • om β) h
  have h2 := lintegral_rat (om_holo β) h' hP (om_ne_zero β) (energyMeas_spec β (ψ • om β))
  have hr : ∀ x : Cx β, x ∉ range p₀ → rat (ψ • om β) (om β) x = ψ x := fun x hx => by
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
    have hs := mem_chart_source ℂ x
    rw [rat_eq hc hs (om_ne_zero β x hx), OneForm.coeff_smul]
    simp only [Pi.mul_apply, Function.comp_apply, (chartAt ℂ x).left_inv hs]
    exact mul_div_cancel_right₀ _ (coeff_ne_zero hc hs (om_ne_zero β x hx))
  have h3 : ∀ x : Cx β, ‖ψ x‖ₑ ^ 2 = s.indicator 1 x := fun x => by
    by_cases hx : x ∈ s <;> simp [ψ, hx]
  have e1 : energy (S₀ := S₀) β (ψ • om β) = ν (mC α β φ ⁻¹' s) := by
    rw [h1, ← lintegral_indicator_one (hm hs)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_notMem h hP] with x hx
    have : ratφ φ (ψ • om β) x = ψ (toC β (φ x)) := hr _ (hφ.notMem hx)
    rw [this, h3]; rfl
  have e2 : energy (S₀ := S₀) β (ψ • om β) = ν' s := by
    rw [← lintegral_indicator_one hs]
    refine h2.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_notMem h' hP] with x hx
    rw [hr x hx, h3]
  rw [← e1, e2]

lemma cg_add {f g : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) :
    cg (fun w => f w + g w) w = cg f w + cg g w := by
  refine cg_of_hasFDerivAt (hf.hasFDerivAt.add hg.hasFDerivAt) fun v => ?_
  simp only [add_apply, fderiv_eq_cg, add_mul, Complex.add_re]

/-- the differential of `G ∘ φ` -/
theorem gr_comp {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B.val φ) {G : S₀ → ℝ}
    {x : S₀} (hx : x ∉ range p₀)
    (hG : DifferentiableAt ℝ (fun w => G ((chartAt ℂ (toC β (φ x))).symm w))
      (chartAt ℂ (toC β (φ x)) (φ x))) :
    DifferentiableAt ℝ (fun w => G (φ ((chartAt ℂ (toC α x)).symm w))) (chartAt ℂ (toC α x) x) ∧
      gr (om α) (fun y : Cx α => G (φ y)) x = tw B.val (gr (om β) (fun y : Cx β => G y) (φ x)) := by
  set z : OpenPartialHomeomorph (Cx α) ℂ := chartAt ℂ (toC α x) with hz
  set W : OpenPartialHomeomorph (Cx β) ℂ := chartAt ℂ (toC β (φ x)) with hW
  have hza : z ∈ atlas ℂ (Cx α) := chart_mem_atlas ℂ _
  have hWa : W ∈ atlas ℂ (Cx β) := chart_mem_atlas ℂ _
  have hzx : toC α x ∈ z.source := mem_chart_source ℂ (toC α x)
  have hWx : toC β (φ x) ∈ W.source := mem_chart_source ℂ (toC β (φ x))
  set w₀ : ℂ := Z α z x with hw₀
  have hw₀t : w₀ ∈ z.target := z.map_source hzx
  have hx₀ : Zs α z w₀ = x := Zs_Z hzx
  obtain ⟨T, hT, key⟩ := chart_affine hφ hza hWa hw₀t (by rwa [hx₀]) (by rwa [hx₀])
  have hsymm : Tendsto (fun w => φ (Zs α z w)) (𝓝 w₀) (𝓝 (φ x)) := by
    have := (contMDiffAt_Zs hza hw₀t).continuousAt.tendsto
    rw [hx₀] at this
    exact (φ.continuous.tendsto x).comp this
  have hev : (fun w => G (φ (Zs α z w))) =ᶠ[𝓝 w₀] fun w => G (W.symm (Z β W (φ (Zs α z w)))) := by
    filter_upwards [hsymm.eventually (W.open_source.mem_nhds hWx)] with w hw
    exact congrArg G (W.left_inv hw).symm
  have hG' : HasFDerivAt (fun w => G (W.symm w)) (fderiv ℝ (fun w => G (W.symm w)) (Z β W (φ x)))
      (Z β W (φ (Zs α z w₀))) := by
    rw [hx₀]; exact hG.hasFDerivAt
  have h1 := (hG'.comp w₀ hT).congr_of_eventuallyEq hev
  refine ⟨h1.differentiableAt, ?_⟩
  have hne' : (om β).coeff W (Z β W (φ x)) ≠ 0 :=
    coeff_ne_zero (IsManifold.subset_maximalAtlas hWa) hWx (om_ne_zero β _ (hφ.notMem hx))
  have hr1 : cg (fun w => G (W.symm w)) (Z β W (φ x)) =
      gr (om β) (fun y : Cx β => G y) (φ x) * (om β).coeff W (Z β W (φ x)) :=
    (div_mul_cancel₀ _ hne').symm
  have hcg : cg (fun w => G (φ (Zs α z w))) w₀ =
      tw B.val (gr (om β) (fun y : Cx β => G y) (φ x)) * (om α).coeff z w₀ := by
    refine cg_of_hasFDerivAt h1 fun v => ?_
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_cg, hr1, mul_assoc]
    have h2 := key v
    rw [hx₀] at h2
    rw [h2, tw_spec, mul_assoc]
  have hne : (om α).coeff z w₀ ≠ 0 :=
    coeff_ne_zero (IsManifold.subset_maximalAtlas hza) hzx (om_ne_zero α x hx)
  exact (div_eq_iff hne).2 hcg

lemma tw_add (B : Matrix (Fin 2) (Fin 2) ℝ) (k l : ℂ) : tw B (k + l) = tw B k + tw B l := by
  unfold tw
  rw [add_mul, add_mul, Complex.add_re, Complex.add_re]
  push_cast; ring

lemma tw_le (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℂ) :
    ‖tw B k‖ ^ 2 ≤ (‖matC B 1‖ + ‖matC B Complex.I‖) ^ 2 * ‖k‖ ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold tw
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, add_mul]
  refine add_le_add ?_ ?_
  · exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, mul_comm])
  · exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, mul_comm])

/-- **Dirichlet's principle with a competitor** -/
theorem dirichlet_add {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B.val φ)
    {ϑ : OneForm (Cx β)} {ϑ' : OneForm (Cx α)} (hϑ : ∀ x, ϑ.HolomorphicAt x)
    (hϑ' : ∀ x, ϑ'.HolomorphicAt x) (i : Fin m) (hper : ∀ γ, IsRelPath p₀ κ i i γ →
      (formPeriod β ϑ (φ ∘ γ)).re - (formPeriod α ϑ' γ).re = 0)
    {ν' : Measure (Cx β)} (h' : IsEnergy (om β) ν')
    (hfin' : energy (S₀ := S₀) α ϑ' ≠ ⊤) {G : S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G)
    (l1' : MemLp (rat ϑ (om β)) 2 ν')
    (l2' : MemLp (gr (om β) fun y : Cx β => (G y).re) 2 ν') :
    energy (S₀ := S₀) α ϑ' ≤ ENNReal.ofReal (∫ x, ‖tw B.val (rat ϑ (om β) x +
      gr (om β) (fun y : Cx β => (G y).re) x)‖ ^ 2 ∂ν') := by
  have h : IsEnergy (om α) (energyMeas (S₀ := S₀) α α.ω) := energyMeas_spec α α.ω
  set ν : Measure (Cx α) := energyMeas (S₀ := S₀) α α.ω with hνd
  have hP : (range p₀).Finite := finite_range p₀
  have hPc : IsClosed (X := Cx α) (range p₀) := hP.isClosed
  have hae := ae_notMem h hP
  have hmp := measPres hφ h h'
  let K : Cx β → ℂ := fun x => rat ϑ (om β) x + gr (om β) (fun y : Cx β => (G y).re) x
  let k : Cx α → ℂ := fun x => K (mC α β φ x)
  have lK : MemLp K 2 ν' := l1'.add l2'
  have lk : MemLp k 2 ν := lK.comp_measurePreserving hmp
  -- measurability
  have hc1 : ContinuousOn (rat ϑ' (om α)) (range p₀)ᶜ :=
    continuousOn_rat (om_holo α) hPc (om_ne_zero α) hϑ'
  have m1 : AEStronglyMeasurable (rat ϑ' (om α)) ν := by
    have h1 := hc1.aestronglyMeasurable (μ := ν) hPc.isOpen_compl.measurableSet
    have h2 : ν.restrict (range p₀)ᶜ = ν := Measure.restrict_eq_self_of_ae_mem hae
    rwa [h2] at h1
  have m3 : AEStronglyMeasurable (fun x => tw B.val (k x)) ν :=
    (continuous_tw _).comp_aestronglyMeasurable lk.aestronglyMeasurable
  have e1 : energy (S₀ := S₀) α ϑ' = ∫⁻ x, ‖rat ϑ' (om α) x‖ₑ ^ 2 ∂ν :=
    lintegral_rat (om_holo α) h hP (om_ne_zero α) (energyMeas_spec α ϑ')
  obtain ⟨i1, l1⟩ := sq_integrable m1 (e1 ▸ hfin')
  have i2 : Integrable (fun x => ‖k x‖ ^ 2) ν := lk.integrable_norm_pow (by norm_num)
  have i3 : Integrable (fun x => ‖tw B.val (k x)‖ ^ 2) ν :=
    (i2.const_mul ((‖matC B.val 1‖ + ‖matC B.val Complex.I‖) ^ 2)).mono' (m3.norm.pow 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact tw_le _ _)
  have e3 : ∫ x, ‖tw B.val (k x)‖ ^ 2 ∂ν = ∫ x, ‖tw B.val (K x)‖ ^ 2 ∂ν' := by
    have := integral_map (μ := ν) hmp.measurable.aemeasurable (f := fun x => ‖tw B.val (K x)‖ ^ 2)
      (by rw [hmp.map_eq]
          exact ((continuous_tw _).comp_aestronglyMeasurable lK.aestronglyMeasurable).norm.pow 2)
    rw [hmp.map_eq] at this
    exact this.symm
  rw [← e3]
  -- the primitive
  have hD : ∀ x, ∃ D : Loc (α := α) φ ϑ ϑ' x, D.c = ch α x ∧ D.C = ch β (φ x) := fun x =>
    exists_local (φ := φ) hϑ hϑ' x (ch_mem α x) (ch_mem β (φ x)) (mem_ch α x) (mem_ch β _)
  choose D hDc hDC using hD
  obtain ⟨u, hu⟩ := exists_primitive hφ hϑ hϑ' i hper D
  choose a ha using hu
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => by
    have h1 : ContinuousAt (fun y => (D x).f y + a x) x :=
      ((D x).continuousOn_f.continuousAt ((D x).isOpen_N.mem_nhds (D x).mem_N)).add
        continuousAt_const
    refine h1.congr ?_
    filter_upwards [(D x).isOpen_N.mem_nhds (D x).mem_N] with y hy using (ha x y hy).symm
  have hgr := fun x (hx : x ∉ range p₀) => gr_primitive hφ hx (D x) (hDc x) (hDC x) (ha x)
  let u' : S₀ → ℝ := fun x => u x + (G (φ x)).re
  have huc' : Continuous u' := huc.add (Complex.continuous_re.comp
      (hG.continuous.comp φ.continuous))
  have hgr' : ∀ x : S₀, x ∉ range p₀ →
      DifferentiableAt ℝ (fun w => u' ((chartAt ℂ (toC α x)).symm w)) (chartAt ℂ (toC α x) x) ∧
      gr (om α) u' x = tw B.val (k x) - rat ϑ' (om α) x := fun x hx => by
    obtain ⟨d1, g1⟩ := hgr x hx
    have hGd : DifferentiableAt ℝ (fun w => (G ((chartAt ℂ (toC β (φ x))).symm w)).re)
        (chartAt ℂ (toC β (φ x)) (φ x)) := by
      have hWa : chartAt ℂ (toC β (φ x)) ∈ atlas ℂ (Cx β) := chart_mem_atlas ℂ _
      have hWx := mem_chart_source ℂ (toC β (φ x))
      have h1 := (contMDiffAt_Zs hWa ((chartAt ℂ (toC β (φ x))).map_source hWx))
      have h2 := (hG _).comp _ h1
      exact Complex.reCLM.differentiableAt.comp _
        (h2.contDiffAt.differentiableAt one_ne_zero)
    obtain ⟨d2, g2⟩ := gr_comp hφ (G := fun y => (G y).re) hx hGd
    refine ⟨d1.add d2, ?_⟩
    have h3 : gr (om α) u' x = gr (om α) u x + gr (om α) (fun y : Cx α => (G (φ y)).re) x := by
      unfold gr
      rw [← add_div]
      congr 1
      exact cg_add d1 d2
    rw [h3, g1, g2]
    show _ = tw B.val (rat ϑ (om β) (toC β (φ x)) + _) - _
    rw [tw_add]
    show tw B.val (ratφ φ ϑ x) - _ + _ = tw B.val (ratφ φ ϑ x) +
      tw B.val (gr (om β) (fun y : Cx β => (G y).re) (φ x)) - _
    ring
  obtain ⟨ι, _, c, ρ, hc, hρc, hρ, hρs, hρ1⟩ := exists_partition α
  -- the product is integrable
  have hprod : ∀ g : Cx α → ℂ, AEStronglyMeasurable g ν → Integrable (fun x => ‖g x‖ ^ 2) ν →
      Integrable (fun x => rat ϑ' (om α) x * conj (g x)) ν := fun g hg hgi => by
    refine ((i1.add hgi).mono' (m1.mul (Complex.continuous_conj.comp_aestronglyMeasurable hg)) ?_)
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, RCLike.norm_conj, Pi.add_apply]
    nlinarith [sq_nonneg (‖rat ϑ' (om α) x‖ - ‖g x‖), sq_nonneg ‖rat ϑ' (om α) x‖,
      sq_nonneg ‖g x‖]
  have j1 := hprod _ m3 i3
  have j2 := hprod _ m1 i1
  have hgrae : (fun x => rat ϑ' (om α) x * conj (gr (om α) u' x)) =ᵐ[ν] fun x =>
      rat ϑ' (om α) x * conj (tw B.val (k x)) -
        rat ϑ' (om α) x * conj (rat ϑ' (om α) x) := by
    filter_upwards [hae] with x hx
    rw [(hgr' x hx).2, map_sub, mul_sub]
  have hst := stokes (om_holo α) h hP (om_ne_zero α) hϑ' huc' (fun x hx => (hgr' x hx).1)
    ((j1.sub j2).congr hgrae.symm) hc hρc hρ hρs hρ1
  rw [integral_congr_ae hgrae, integral_sub j1 j2, sub_eq_zero] at hst
  have r1 : ∫ x, ‖rat ϑ' (om α) x‖ ^ 2 ∂ν =
      (∫ x, rat ϑ' (om α) x * conj (tw B.val (k x)) ∂ν).re := by
    rw [hst]
    have : (fun x => rat ϑ' (om α) x * conj (rat ϑ' (om α) x)) = fun x =>
        ((‖rat ϑ' (om α) x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [Complex.mul_conj']; push_cast; rfl
    rw [this, integral_complex_ofReal, Complex.ofReal_re]
  have r2 : (∫ x, rat ϑ' (om α) x * conj (tw B.val (k x)) ∂ν).re =
      ∫ x, (rat ϑ' (om α) x * conj (tw B.val (k x))).re ∂ν :=
    (integral_re j1).symm
  have r3 : ∫ x, (rat ϑ' (om α) x * conj (tw B.val (k x))).re ∂ν ≤
      ∫ x, (1 / 2 * ‖rat ϑ' (om α) x‖ ^ 2 + 1 / 2 * ‖tw B.val (k x)‖ ^ 2) ∂ν := by
    refine integral_mono (Complex.reCLM.integrable_comp j1)
      ((i1.const_mul _).add (i3.const_mul _)) fun x => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖rat ϑ' (om α) x‖ - ‖tw B.val (k x)‖)]
  rw [integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul] at r3
  rw [e1, ← l1]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Sat19St
end RationalBilliards
