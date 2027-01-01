/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.StokesSurface
import RationalBilliards.Hodge.PathPrimitive

/-!
# Dirichlet's principle for the image of a harmonic form under an affine homeomorphism

`φ : (S₀, α) → (S₀, β)` is affine with linear part `B ∈ SL(2, ℝ)`; `ϑ'` is a holomorphic form of
`α` and `ϑ` one of `β`, such that `φ^* Re ϑ` and `Re ϑ'` have the same periods on the relative paths
from one zero to itself.  In the flat coordinates of `α`, `φ^* Re ϑ = Re (e ω)` with
`e = tw B (ϑ/ω_β ∘ φ)`.

* `lintegral_rat`, `lintegral_ratφ`: the energies of `ϑ'` and `ϑ` as integrals over `(S₀, α)`;
* `dirichlet`: `energy ϑ' ≤ ∫ |e|² dA`: the harmonic form `Re ϑ'` has the least energy in its class.
  By Stokes (`Hodge/StokesSurface.lean`) for the function `u` with `du = φ^* Re ϑ - Re ϑ'`
  (`Hodge/PathPrimitive.lean`).
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real MatrixGroups ComplexConjugate

namespace RationalBilliards
namespace Sat17

set_option linter.unusedSectionVars false

open TauCeti.RiemannSurface Sat11Top Sat12Com Sat13

/-- the real form `Re (k B(·))` is `Re (tw B k ·)` -/
noncomputable def tw (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℂ) : ℂ :=
  ((k * matC B 1).re : ℝ) - Complex.I * ((k * matC B Complex.I).re : ℝ)

lemma tw_spec (B : Matrix (Fin 2) (Fin 2) ℝ) (k v : ℂ) : (k * matC B v).re = (tw B k * v).re := by
  have h : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  unfold tw
  generalize matC B 1 = p
  generalize matC B Complex.I = q
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im]
  ring

lemma continuous_tw (B : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (tw B) := by
  have h : ∀ w : ℂ, Continuous fun k : ℂ => (((k * w).re : ℝ) : ℂ) := fun w =>
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  exact (h _).sub (continuous_const.mul (h _))

/-! ## Energies as integrals against the area -/

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [MeasurableSpace X] [BorelSpace X] {η : OneForm X} {ν : Measure X}

/-- integrals of nonnegative functions in a chart -/
lemma lintegral_chart (hη : ∀ x, η.HolomorphicAt x) (h : IsEnergy η ν)
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {s : Set X}
    (hs : s ⊆ c.source) (hsm : MeasurableSet s) (f : X → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂ν = ∫⁻ w in c '' s, ‖η.coeff c w‖ₑ ^ 2 * f (c.symm w) := by
  have hi := c.symm.isOpenEmbedding_restrict.measurableEmbedding
  have e0 : ∫⁻ x in s, f x ∂ν = ∫⁻ x in c.source, s.indicator f x ∂ν := by
    rw [setLIntegral_indicator hsm, inter_eq_left.2 hs]
  rw [e0, restrict_eq h hc, hi.lintegral_map]
  have e1 := lintegral_subtype_comap (μ := volume.withDensity fun w => ‖η.coeff c w‖ₑ ^ 2)
    (c.symm.open_source.measurableSet) fun w => s.indicator f (c.symm w)
  refine e1.trans ?_
  change ∫⁻ w in c.target, _ ∂_ = _
  rw [restrict_withDensity c.open_target.measurableSet,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_density hη hc)
      (Eventually.of_forall fun w => by finiteness)]
  have hst : c '' s ⊆ c.target := by rintro _ ⟨x, hx, rfl⟩; exact c.map_source (hs hx)
  have e2 : ∫⁻ w in c '' s, ‖η.coeff c w‖ₑ ^ 2 * f (c.symm w) =
      ∫⁻ w in c.target, (c '' s).indicator (fun w => ‖η.coeff c w‖ₑ ^ 2 * f (c.symm w)) w := by
    rw [setLIntegral_indicator (measurableSet_image c hs hsm), inter_eq_left.2 hst]
  rw [e2]
  refine setLIntegral_congr_fun c.open_target.measurableSet fun w hw => ?_
  by_cases hws : c.symm w ∈ s
  · have h1 : w ∈ c '' s := ⟨_, hws, c.right_inv hw⟩
    simp only [Pi.mul_apply, indicator_of_mem hws, indicator_of_mem h1]
  · have h1 : w ∉ c '' s := by
      rintro ⟨x, hx, rfl⟩
      exact hws (by rwa [c.left_inv (hs hx)])
    simp only [Pi.mul_apply, indicator_of_notMem hws, indicator_of_notMem h1, mul_zero]

/-- **the energy of a form is the integral of `|ϑ/η|²`** -/
theorem lintegral_rat [CompactSpace X] [Nonempty X] [T1Space X] (hη : ∀ x, η.HolomorphicAt x)
    (h : IsEnergy η ν) {P : Set X} (hP : P.Finite) (hP0 : ∀ x ∉ P, η x ≠ 0) {ϑ : OneForm X}
    {ν' : Measure X} (h' : IsEnergy ϑ ν') : ν' univ = ∫⁻ x, ‖rat ϑ η x‖ₑ ^ 2 ∂ν := by
  have h1 : IsEnergy ϑ (ν.withDensity fun x => ‖rat ϑ η x‖ₑ ^ 2) := by
    intro c hc s hs hsm
    rw [withDensity_apply _ hsm, lintegral_chart hη h hc hs hsm]
    refine setLIntegral_congr_fun_ae (measurableSet_image c hs hsm) ?_
    have hE : (c '' (P ∩ c.source)).Finite := (hP.inter_of_left _).image _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hE.countable.measure_zero volume)]
        with w hw hws
    obtain ⟨x, hx, rfl⟩ := hws
    have hxP : x ∉ P := fun hxP => hw ⟨x, ⟨hxP, hs hx⟩, rfl⟩
    rw [c.left_inv (hs hx), rat_spec (ϑ := ϑ) hc (hs hx) (hP0 x hxP), eNorm_mul, mul_pow, mul_comm]
  rw [h'.unique h1, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

/-- `ϑ/η` is continuous off the zeros -/
lemma continuousOn_rat (hη : ∀ x, η.HolomorphicAt x) {P : Set X} (hPc : IsClosed P)
    (hP0 : ∀ x ∉ P, η x ≠ 0) {ϑ : OneForm X} (hϑ : ∀ x, ϑ.HolomorphicAt x) :
    ContinuousOn (rat ϑ η) Pᶜ := fun x hx => by
  refine ContinuousAt.continuousWithinAt ?_
  set c := chartAt ℂ x with hcd
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have hs := mem_chart_source ℂ x
  have hct := c.map_source hs
  have e1 : rat ϑ η =ᶠ[𝓝 x] fun y => ϑ.coeff c (c y) / η.coeff c (c y) := by
    filter_upwards [c.open_source.mem_nhds hs, hPc.isOpen_compl.mem_nhds hx] with y hy hyP
      using rat_eq hc hy (hP0 y hyP)
  refine ContinuousAt.congr ?_ e1.symm
  have a1 := ((continuousOn_coeff hϑ hc).continuousOn.continuousAt
    (c.open_target.mem_nhds hct)).comp (c.continuousAt hs)
  have a2 := ((continuousOn_coeff hη hc).continuousOn.continuousAt
    (c.open_target.mem_nhds hct)).comp (c.continuousAt hs)
  exact a1.div a2 (coeff_ne_zero hc hs (hP0 x hx))

end General

/-! ## The affine homeomorphism -/

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

open Cx

variable {α β : TranslationStructure S₀ p₀ κ}

lemma om_holo (α : TranslationStructure S₀ p₀ κ) : ∀ x, (om α).HolomorphicAt x := α.holomorphic

lemma om_ne_zero (α : TranslationStructure S₀ p₀ κ) (x : Cx α) (hx : x ∉ (range p₀ : Set S₀)) :
    om α x ≠ 0 := Sat10Top.ω_ne_zero α hx

/-- **an affine homeomorphism in complex coordinates**: `b D v = B (a v)` -/
lemma chart_affine {B : Matrix (Fin 2) (Fin 2) ℝ} {f : S₀ ≃ₜ S₀} (hf : IsAffineHomeo α β B f)
    {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α))
    {w : OpenPartialHomeomorph (Cx β) ℂ} (hw : w ∈ atlas ℂ (Cx β)) {u : ℂ} (hu : u ∈ z.target)
    (hp : Zs α z u ∉ range p₀) (hfu : toC β (f (Zs α z u)) ∈ w.source) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => Z β w (f (Zs α z u))) D u ∧
      ∀ v, (om β).coeff w (Z β w (f (Zs α z u))) * D v = matC B ((om α).coeff z u * v) := by
  have hd1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd2 := ((contMDiffAt_Z hw (y := f (Zs α z u)) hfu).mdifferentiableAt
    one_ne_zero).hasMFDerivAt
  have hd3 := HasMFDerivAt.comp u
    (HasMFDerivAt.comp (Zs α z u) hd2 (hf.mdifferentiableAt hp).hasMFDerivAt) hd1
  refine ⟨_, hd3.hasFDerivAt, fun v => ?_⟩
  let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u) v
  have e1 : ![_, _] = B.mulVec ![_, _] := hf.form (Zs α z u) hp v'
  have e2 := matC_apply B e1
  rw [cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu] at e2
  rw [e2]
  exact (cov_coeff hw hfu _).symm

lemma det_affine {B : Matrix (Fin 2) (Fin 2) ℝ} {D : ℂ →L[ℝ] ℂ} {a b : ℂ}
    (key : ∀ v, b * D v = matC B (a * v)) : ‖b‖ ^ 2 * D.det = B.det * ‖a‖ ^ 2 := by
  have e3 : ((ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp D =
      (matC B).comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) :=
    ContinuousLinearMap.ext fun v => by
      have := key v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_comm, this, mul_comm v a]
  have e4 := congrArg ContinuousLinearMap.det e3
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at e4
  have e5 := det_mul_complex b
  have e6 := det_mul_complex a
  have e7 := matC_det B
  simp only [ContinuousLinearMap.det] at e5 e6 e7
  rw [e5, e6, e7] at e4
  exact e4

/-- the function `ϑ/ω_β` seen on the surface of `α` -/
noncomputable def ratφ (φ : S₀ ≃ₜ S₀) (ϑ : OneForm (Cx β)) (x : S₀) : ℂ :=
  rat ϑ (om β) (toC β (φ x))

/-- **the energy of `ϑ`, on the surface of `α`** -/
theorem lintegral_ratφ {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B.val φ)
    (ϑ : OneForm (Cx β)) {ν : Measure (Cx α)} (h : IsEnergy (om α) ν) :
    energy (S₀ := S₀) β ϑ = ∫⁻ x, ‖ratφ φ ϑ x‖ₑ ^ 2 ∂ν := by
  let ψ : Cx α → ℂ := fun x => ratφ φ ϑ x
  have hP : (range p₀).Finite := finite_range p₀
  obtain ⟨ν₁, h₁⟩ := exists_isEnergy (X := Cx α) (ψ • om α)
  have h2 : IsEnergy (X := Cx β) ϑ (energyMeas (S₀ := S₀) β ϑ) := energyMeas_spec β ϑ
  have h3 := energy_homeo (X := Cx α) (Y := Cx β) h₁ h2 φ hP zero_le_one ?_
  · rw [ENNReal.ofReal_one, one_mul] at h3
    refine h3.trans ?_
    rw [lintegral_rat (om_holo α) h hP (om_ne_zero α) h₁]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_notMem h hP] with x hx
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
    have hs := mem_chart_source ℂ x
    have : rat (ψ • om α) (om α) x = ψ x := by
      rw [rat_eq hc hs (om_ne_zero α x hx), OneForm.coeff_smul]
      simp only [Pi.mul_apply, Function.comp_apply, (chartAt ℂ x).left_inv hs]
      exact mul_div_cancel_right₀ _ (coeff_ne_zero hc hs (om_ne_zero α x hx))
    rw [this]
  intro z hz w hw u hu hp hfu
  obtain ⟨D, hD, key⟩ := chart_affine hφ hz hw hu hp hfu
  refine ⟨D, hD, ?_⟩
  have hdet := det_affine key
  rw [B.2, one_mul] at hdet
  have hr : ϑ.coeff w (Z β w (φ (Zs α z u))) = ratφ φ ϑ (Zs α z u) *
      (om β).coeff w (Z β w (φ (Zs α z u))) :=
    rat_spec (IsManifold.subset_maximalAtlas hw) hfu (om_ne_zero β _ (hφ.notMem hp))
  have hr' : (ψ • om α).coeff z u = ratφ φ ϑ (Zs α z u) * (om α).coeff z u := by
    rw [OneForm.coeff_smul]; rfl
  have h3 : |D.det| = D.det ∨ ‖(om β).coeff w (Z β w (φ (Zs α z u)))‖ = 0 := by
    rcases (norm_nonneg ((om β).coeff w (Z β w (φ (Zs α z u))))).eq_or_lt with h | h
    · exact Or.inr h.symm
    · refine Or.inl (abs_of_nonneg ?_)
      have : 0 ≤ ‖(om β).coeff w (Z β w (φ (Zs α z u)))‖ ^ 2 * D.det := by
        rw [hdet]; positivity
      exact nonneg_of_mul_nonneg_right this (by positivity)
  change |D.det| * ‖ϑ.coeff w (Z β w (φ (Zs α z u)))‖ ^ 2 = 1 * ‖(ψ • om α).coeff z u‖ ^ 2
  rw [hr, hr', norm_mul, norm_mul, mul_pow, mul_pow, one_mul, ← hdet]
  rcases h3 with h3 | h3
  · rw [h3]; ring
  · rw [h3]; ring

/-! ## The primitive in the coordinates of `α` -/

/-- **`du = Re ((e - ϑ'/ω) ω)`** for the primitive `u` of `φ^* Re ϑ - Re ϑ'` -/
theorem gr_primitive {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B.val φ)
    {ϑ : OneForm (Cx β)} {ϑ' : OneForm (Cx α)} {x : S₀} (hx : x ∉ range p₀)
    (D : Loc (α := α) φ ϑ ϑ' x) (hDc : D.c = ch α x) (hDC : D.C = ch β (φ x)) {u : S₀ → ℝ} {a : ℝ}
    (hu : ∀ y ∈ D.N, u y = D.f y + a) :
    DifferentiableAt ℝ (fun w => u ((chartAt ℂ (toC α x)).symm w)) (chartAt ℂ (toC α x) x) ∧
      gr (om α) u x = tw B.val (ratφ φ ϑ x) - rat ϑ' (om α) x := by
  set z : OpenPartialHomeomorph (Cx α) ℂ := chartAt ℂ (toC α x) with hz
  set W : OpenPartialHomeomorph (Cx β) ℂ := chartAt ℂ (toC β (φ x)) with hW
  have hDc' : D.c = z := hDc
  have hDC' : D.C = W := hDC
  have hza : z ∈ atlas ℂ (Cx α) := chart_mem_atlas ℂ _
  have hWa : W ∈ atlas ℂ (Cx β) := chart_mem_atlas ℂ _
  have hzx : toC α x ∈ z.source := mem_chart_source ℂ (toC α x)
  have hWx : toC β (φ x) ∈ W.source := mem_chart_source ℂ (toC β (φ x))
  set w₀ : ℂ := Z α z x with hw₀
  have hw₀t : w₀ ∈ z.target := z.map_source hzx
  have hx₀ : Zs α z w₀ = x := Zs_Z hzx
  obtain ⟨T, hT, key⟩ := chart_affine hφ hza hWa hw₀t (by rwa [hx₀]) (by rwa [hx₀])
  have hxN := D.mem_N
  -- the function near the point
  have hsymm : Tendsto (Zs α z) (𝓝 w₀) (𝓝 x) := by
    have := (contMDiffAt_Zs hza hw₀t).continuousAt.tendsto
    rwa [hx₀] at this
  have hev : (fun w => u (Zs α z w)) =ᶠ[𝓝 w₀] fun w =>
      (D.F (Z β W (φ (Zs α z w)))).re - (D.G w).re + a := by
    filter_upwards [hsymm.eventually (D.isOpen_N.mem_nhds hxN), z.open_target.mem_nhds hw₀t]
      with w hw hwt
    rw [hu _ hw]
    change (D.F (D.C (φ (Zs α z w)))).re - (D.G (D.c (Zs α z w))).re + a = _
    rw [hDc', hDC']
    exact congrArg (fun q : ℂ => (D.F (Z β W (φ (Zs α z w)))).re - (D.G q).re + a) (Z_Zs hwt)
  have hF : HasDerivAt D.F (ϑ.coeff W (Z β W (φ (Zs α z w₀)))) (Z β W (φ (Zs α z w₀))) := by
    have := D.hF x hxN.1 hxN.2
    rw [hDC'] at this
    rw [hx₀]; exact this
  have hG : HasDerivAt D.G (ϑ'.coeff z w₀) w₀ := by
    have h1 := D.hG (D.c x) (mem_ball_self D.hr)
    rw [hDc'] at h1
    exact h1
  have h1 := Complex.reCLM.hasFDerivAt.comp w₀
    ((hF.hasFDerivAt.restrictScalars ℝ).comp w₀ hT)
  have h2 := Complex.reCLM.hasFDerivAt.comp w₀ (hG.hasFDerivAt.restrictScalars ℝ)
  have h3 := ((h1.sub h2).add_const a).congr_of_eventuallyEq hev
  refine ⟨h3.differentiableAt, ?_⟩
  have hr1 : ϑ.coeff W (Z β W (φ (Zs α z w₀))) = ratφ φ ϑ x *
      (om β).coeff W (Z β W (φ (Zs α z w₀))) := by
    rw [hx₀]
    exact rat_spec (IsManifold.subset_maximalAtlas hWa) hWx (om_ne_zero β _ (hφ.notMem hx))
  have hr2 : ϑ'.coeff z w₀ = rat ϑ' (om α) x * (om α).coeff z w₀ :=
    rat_spec (IsManifold.subset_maximalAtlas hza) hzx (om_ne_zero α x hx)
  have hcg : cg (fun w => u (Zs α z w)) w₀ =
      (tw B.val (ratφ φ ϑ x) - rat ϑ' (om α) x) * (om α).coeff z w₀ := by
    refine cg_of_hasFDerivAt h3 fun v => ?_
    have e1 : (ϑ.coeff W (Z β W (φ (Zs α z w₀))) * T v).re =
        (tw B.val (ratφ φ ϑ x) * ((om α).coeff z w₀ * v)).re := by
      rw [hr1, mul_assoc, key, tw_spec]
    have e2 : (ϑ'.coeff z w₀ * v).re = (rat ϑ' (om α) x * ((om α).coeff z w₀ * v)).re := by
      rw [hr2, mul_assoc]
    have e3 : ((tw B.val (ratφ φ ϑ x) - rat ϑ' (om α) x) * (om α).coeff z w₀ * v).re =
        (ϑ.coeff W (Z β W (φ (Zs α z w₀))) * T v).re - (ϑ'.coeff z w₀ * v).re := by
      rw [e1, e2, ← Complex.sub_re]; congr 1; ring
    rw [e3, mul_comm (ϑ.coeff W _), mul_comm (ϑ'.coeff z w₀)]
    rfl
  have hne : (om α).coeff z w₀ ≠ 0 :=
    coeff_ne_zero (IsManifold.subset_maximalAtlas hza) hzx (om_ne_zero α x hx)
  exact (div_eq_iff hne).2 hcg

/-- a finite partition of unity by functions that are `C¹` in the charts of `α`, with supports in
charts -/
lemma exists_partition (α : TranslationStructure S₀ p₀ κ) : ∃ (ι : Type) (_ : Fintype ι)
    (c : ι → OpenPartialHomeomorph S₀ ℂ) (ρ : ι → S₀ → ℝ),
    (∀ i, c i ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts) ∧
    (∀ i, Continuous (ρ i)) ∧
    (∀ i, ∀ c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts,
      ContDiffOn ℝ 1 (fun w => ρ i (c.symm w)) c.target) ∧
    (∀ i, tsupport (ρ i) ⊆ (c i).source) ∧ ∀ x, ∑ i, ρ i x = 1 := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : S₀ => (ch α x).source)
    fun x _ => (ch α x).open_source.mem_nhds (mem_ch α x)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_univ (X := S₀))
    (fun i : t => (ch α (i : S₀)).source) (fun i => (ch α (i : S₀)).open_source) (by
      refine ht.2.trans (iUnion₂_subset fun x hx => ?_)
      exact subset_iUnion (fun i : t => (ch α (i : S₀)).source) ⟨x, hx⟩)
  refine ⟨t, inferInstance, fun i => ch α (i : S₀), fun i (x : S₀) => f i x,
    fun i => ch_mem α (i : S₀), fun i => (f i).contMDiff.continuous, fun i c hc w hw => ?_,
    fun i => hf i, fun x => ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (fun y => f i y) (c.symm w) :=
      ((f i).contMDiff.of_le (by simp)) _
    have h2 := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun y : S₀ => f i y) (f := c.symm) w h1
      (contMDiffAt_chart_symm α hc hw)
    exact h2.contDiffAt.contDiffWithinAt
  · have := f.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at this

/-! ## Dirichlet's principle -/

lemma sq_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ}
    (hf : AEStronglyMeasurable f ν) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≠ ⊤) :
    Integrable (fun x => ‖f x‖ ^ 2) ν ∧
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂ν) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have e : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2) = ‖f x‖ₑ ^ 2 := fun x => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h1 : Integrable (fun x => ‖f x‖ ^ 2) ν := by
    refine ⟨(hf.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    simp_rw [e]
    exact h.lt_top
  refine ⟨h1, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun x => sq_nonneg _)]
  simp_rw [e]

/-- **Dirichlet's principle**: the harmonic form `Re ϑ'` has at most the energy of `φ^* Re ϑ` -/
theorem dirichlet {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B.val φ)
    {ϑ : OneForm (Cx β)} {ϑ' : OneForm (Cx α)} (hϑ : ∀ x, ϑ.HolomorphicAt x)
    (hϑ' : ∀ x, ϑ'.HolomorphicAt x) (i : Fin m) (hper : ∀ γ, IsRelPath p₀ κ i i γ →
      (formPeriod β ϑ (φ ∘ γ)).re - (formPeriod α ϑ' γ).re = 0) {ν : Measure (Cx α)}
    (h : IsEnergy (om α) ν) (hfin : energy (S₀ := S₀) β ϑ ≠ ⊤)
    (hfin' : energy (S₀ := S₀) α ϑ' ≠ ⊤) :
    Integrable (fun x => ‖ratφ φ ϑ x‖ ^ 2) ν ∧
    Integrable (fun x => ‖tw B.val (ratφ φ ϑ x)‖ ^ 2) ν ∧
    ENNReal.ofReal (∫ x, ‖ratφ φ ϑ x‖ ^ 2 ∂ν) = energy (S₀ := S₀) β ϑ ∧
    energy (S₀ := S₀) α ϑ' ≤ ENNReal.ofReal (∫ x, ‖tw B.val (ratφ φ ϑ x)‖ ^ 2 ∂ν) := by
  have hP : (range p₀).Finite := finite_range p₀
  have hPc : IsClosed (X := Cx α) (range p₀) := hP.isClosed
  have hae := ae_notMem h hP
  -- measurability
  have hms : ∀ g : Cx α → ℂ, ContinuousOn g (range p₀)ᶜ → AEStronglyMeasurable g ν := fun g hg => by
    have h1 := hg.aestronglyMeasurable (μ := ν) hPc.isOpen_compl.measurableSet
    have h2 : ν.restrict (range p₀)ᶜ = ν := Measure.restrict_eq_self_of_ae_mem hae
    rwa [h2] at h1
  have hc1 : ContinuousOn (rat ϑ' (om α)) (range p₀)ᶜ :=
    continuousOn_rat (om_holo α) hPc (om_ne_zero α) hϑ'
  have hc2 : ContinuousOn (ratφ φ ϑ) (range p₀)ᶜ :=
    (continuousOn_rat (X := Cx β) (om_holo β) hP.isClosed (om_ne_zero β) hϑ).comp
      φ.continuous.continuousOn fun x hx => hφ.notMem hx
  have hc3 : ContinuousOn (fun x => tw B.val (ratφ φ ϑ x)) (range p₀)ᶜ :=
    (continuous_tw _).comp_continuousOn hc2
  have m1 := hms _ hc1
  have m2 := hms _ hc2
  have m3 := hms _ hc3
  have e1 : energy (S₀ := S₀) α ϑ' = ∫⁻ x, ‖rat ϑ' (om α) x‖ₑ ^ 2 ∂ν :=
    lintegral_rat (om_holo α) h hP (om_ne_zero α) (energyMeas_spec α ϑ')
  have e2 := lintegral_ratφ hφ ϑ h
  obtain ⟨i1, l1⟩ := sq_integrable m1 (e1 ▸ hfin')
  obtain ⟨i2, l2⟩ := sq_integrable m2 (e2 ▸ hfin)
  have hle : ∀ k, ‖tw B.val k‖ ^ 2 ≤ (‖matC B.val 1‖ + ‖matC B.val Complex.I‖) ^ 2 * ‖k‖ ^ 2 :=
    fun k => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      unfold tw
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, add_mul]
      refine add_le_add ?_ ?_
      · exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, mul_comm])
      · exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, mul_comm])
  have i3 : Integrable (fun x => ‖tw B.val (ratφ φ ϑ x)‖ ^ 2) ν :=
    (i2.const_mul ((‖matC B.val 1‖ + ‖matC B.val Complex.I‖) ^ 2)).mono' (m3.norm.pow 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle _)
  refine ⟨i2, i3, l2.trans e2.symm, ?_⟩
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
  have hgrae : (fun x => rat ϑ' (om α) x * conj (gr (om α) u x)) =ᵐ[ν] fun x =>
      rat ϑ' (om α) x * conj (tw B.val (ratφ φ ϑ x)) -
        rat ϑ' (om α) x * conj (rat ϑ' (om α) x) := by
    filter_upwards [hae] with x hx
    rw [(hgr x hx).2, map_sub, mul_sub]
  have hst := stokes (om_holo α) h hP (om_ne_zero α) hϑ' huc (fun x hx => (hgr x hx).1)
    ((j1.sub j2).congr hgrae.symm) hc hρc hρ hρs hρ1
  rw [integral_congr_ae hgrae, integral_sub j1 j2, sub_eq_zero] at hst
  have r1 : ∫ x, ‖rat ϑ' (om α) x‖ ^ 2 ∂ν =
      (∫ x, rat ϑ' (om α) x * conj (tw B.val (ratφ φ ϑ x)) ∂ν).re := by
    rw [hst]
    have : (fun x => rat ϑ' (om α) x * conj (rat ϑ' (om α) x)) = fun x =>
        ((‖rat ϑ' (om α) x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [Complex.mul_conj']; push_cast; rfl
    rw [this, integral_complex_ofReal, Complex.ofReal_re]
  have r2 : (∫ x, rat ϑ' (om α) x * conj (tw B.val (ratφ φ ϑ x)) ∂ν).re =
      ∫ x, (rat ϑ' (om α) x * conj (tw B.val (ratφ φ ϑ x))).re ∂ν :=
    (integral_re j1).symm
  have r3 : ∫ x, (rat ϑ' (om α) x * conj (tw B.val (ratφ φ ϑ x))).re ∂ν ≤
      ∫ x, (1 / 2 * ‖rat ϑ' (om α) x‖ ^ 2 + 1 / 2 * ‖tw B.val (ratφ φ ϑ x)‖ ^ 2) ∂ν := by
    refine integral_mono (Complex.reCLM.integrable_comp j1)
      ((i1.const_mul _).add (i3.const_mul _)) fun x => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖rat ϑ' (om α) x‖ - ‖tw B.val (ratφ φ ϑ x)‖)]
  rw [integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul] at r3
  rw [e1, ← l1]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- there is a regular point -/
lemma nonempty_unmarked (α : TranslationStructure S₀ p₀ κ) : (range p₀)ᶜ.Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hcon
  have hfin : (univ : Set S₀).Finite := hcon ▸ finite_range p₀
  obtain ⟨x⟩ := (inferInstance : Nonempty S₀)
  exact infinite_of_mem_nhds _ ((ch α x).open_target.mem_nhds ((ch α x).map_source (mem_ch α x)))
    ((hfin.image (ch α x)).subset fun w hw => ⟨_, mem_univ _, (ch α x).right_inv hw⟩)

/-- **A form whose quotient by `ω` has real part zero almost everywhere is an imaginary multiple of
`ω`**: "closedness and co-closedness then make it tautological" (tex 1040–1042); the quotient is
holomorphic with real part zero, hence constant -/
theorem eq_smul_of_re {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B.val φ)
    {ϑ : OneForm (Cx β)} (hϑ : ∀ x, ϑ.HolomorphicAt x) {ν : Measure (Cx α)}
    (h : IsEnergy (om α) ν) (hre : ∀ᵐ x ∂ν, (ratφ φ ϑ x).re = 0) (hne : (range p₀)ᶜ.Nonempty) :
    ∃ c : ℝ, ϑ = ((c : ℂ) * Complex.I) • om β := by
  have hP : (range p₀).Finite := finite_range p₀
  have hPc : IsClosed (range p₀) := hP.isClosed
  have hc2 : ContinuousOn (ratφ φ ϑ) (range p₀)ᶜ :=
    (continuousOn_rat (X := Cx β) (om_holo β) hP.isClosed (om_ne_zero β) hϑ).comp
      φ.continuous.continuousOn fun x hx => hφ.notMem hx
  -- the real part vanishes at every regular point
  have h0 : ∀ x ∉ range p₀, (ratφ φ ϑ x).re = 0 := by
    intro x hx
    by_contra hcon
    have h1 : ContinuousAt (fun x => (ratφ φ ϑ x).re) x :=
      Complex.continuous_re.continuousAt.comp (hc2.continuousAt (hPc.isOpen_compl.mem_nhds hx))
    set c : OpenPartialHomeomorph (Cx α) ℂ := chartAt ℂ (toC α x) with hc
    have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx α) := IsManifold.chart_mem_maximalAtlas _
    have hcx : toC α x ∈ c.source := mem_chart_source ℂ _
    have h2 : ∀ᶠ y : Cx α in 𝓝 (toC α x), (ratφ φ ϑ y).re ≠ 0 ∧ y ∈ c.source ∧ y ∉ range p₀ :=
      (h1.eventually_ne hcon).and ((c.open_source.eventually_mem hcx).and
        (hPc.isOpen_compl.eventually_mem hx))
    obtain ⟨(O : Set (Cx α)), hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 h2
    have hOs : O ⊆ c.source := fun y hy => (hO hy).2.1
    have h3 : ν O = 0 := measure_mono_null (fun y hy => (hO hy).1) (ae_iff.1 hre)
    rw [h c hcm O hOs hOo.measurableSet] at h3
    have hcO : IsOpen (c '' O) := c.isOpen_image_of_subset_source hOo hOs
    have hcOt : c '' O ⊆ c.target := by rintro _ ⟨y, hy, rfl⟩; exact c.map_source (hOs hy)
    have h4 : AEMeasurable (fun w => ‖(om α).coeff c w‖ₑ ^ 2) (volume.restrict (c '' O)) :=
      (aemeasurable_density (om_holo α) hcm).mono_measure (Measure.restrict_mono hcOt le_rfl)
    rw [lintegral_eq_zero_iff' h4] at h3
    have h5 : (volume.restrict (c '' O)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (hcO.measure_pos volume ⟨_, _, hxO, rfl⟩).ne'
    have : NeZero (volume.restrict (c '' O)) := ⟨h5⟩
    obtain ⟨w, hw, hwO⟩ := (h3.and (ae_restrict_mem hcO.measurableSet)).exists
    obtain ⟨y, hy, rfl⟩ := hwO
    have h6 : (om α).coeff c (c y) = 0 := by simpa using hw
    exact coeff_ne_zero hcm (hOs hy) (om_ne_zero α y (hO hy).2.2) h6
  have h0' : ∀ y ∉ range p₀, (rat ϑ (om β) (toC β y)).re = 0 := fun y hy => by
    have := h0 (φ.symm y) (hφ.symm_notMem hy)
    rwa [ratφ, φ.apply_symm_apply] at this
  obtain ⟨y₀, hy₀⟩ := hne
  set c : OpenPartialHomeomorph (Cx β) ℂ := chartAt ℂ (toC β y₀) with hc
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Cx β) := IsManifold.chart_mem_maximalAtlas _
  have hcy : toC β y₀ ∈ c.source := mem_chart_source ℂ _
  have hne₀ := coeff_ne_zero hcm hcy (om_ne_zero β y₀ hy₀)
  let q : ℂ → ℂ := fun w => ϑ.coeff c w / (om β).coeff c w
  have hq : AnalyticAt ℂ q (c y₀) :=
    ((OneForm.holomorphicAt_iff_of_mem_maximalAtlas hcm hcy).1 (hϑ y₀)).div
      ((OneForm.holomorphicAt_iff_of_mem_maximalAtlas hcm hcy).1 (om_holo β y₀)) hne₀
  have hev : ∀ᶠ w in 𝓝 (c y₀), w ∈ c.target ∧ c.symm w ∉ range p₀ := by
    have h1 : Tendsto c.symm (𝓝 (c y₀)) (𝓝 (toC β y₀)) := by
      have := (c.continuousAt_symm (c.map_source hcy)).tendsto
      rwa [c.left_inv hcy] at this
    exact (c.open_target.eventually_mem (c.map_source hcy)).and
      (h1.eventually (IsOpen.mem_nhds (X := Cx β) hPc.isOpen_compl hy₀))
  have hqr : ∀ w ∈ c.target, c.symm w ∉ range p₀ → q w = rat ϑ (om β) (c.symm w) :=
    fun w hw hwP => by
      have := rat_eq (ϑ := ϑ) hcm (c.map_target hw) (om_ne_zero β _ hwP)
      rw [c.right_inv hw] at this
      exact this.symm
  have hq0 : ∀ᶠ w in 𝓝 (c y₀), (q w).re = 0 := hev.mono fun w hw => by
    rw [hqr w hw.1 hw.2]; exact h0' _ hw.2
  have hconst : ∀ᶠ w in 𝓝 (c y₀), q w = q (c y₀) := by
    refine hq.eventually_constant_or_nhds_le_map_nhds.resolve_right fun hle => ?_
    have h1 : {ζ : ℂ | ζ.re = 0} ∈ 𝓝 (q (c y₀)) := hle hq0
    have h2 : Tendsto (fun t : ℝ => q (c y₀) + (t : ℂ)) (𝓝[≠] 0) (𝓝 (q (c y₀))) := by
      have : ContinuousAt (fun t : ℝ => q (c y₀) + (t : ℂ)) 0 := by fun_prop
      have h3 := this.tendsto
      simp only [Complex.ofReal_zero, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    have h4 : (q (c y₀)).re = 0 := hq0.self_of_nhds
    have h5 : (q (c y₀) + (t : ℂ)).re = 0 := ht
    rw [Complex.add_re, h4, Complex.ofReal_re, zero_add] at h5
    exact ht0 h5
  have hq0' : q (c y₀) = ((q (c y₀)).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa using hq0.self_of_nhds
    · simp
  refine ⟨(q (c y₀)).im, sub_eq_zero.1 ?_⟩
  rw [← hq0']
  set ζ : OneForm (Cx β) := ϑ - q (c y₀) • om β with hζ
  have hζh : ∀ x, ζ.HolomorphicAt x := fun x => (hϑ x).sub ((om_holo β x).const_smul _)
  have : PreconnectedSpace (Cx β) := inferInstanceAs (PreconnectedSpace S₀)
  refine (Sat10Top.OneFormAux.order_eq_top_iff_eq_zero (X := Cx β) hζh (toC β y₀)).1 ?_
  rw [OneForm.order_def, meromorphicOrderAt_eq_top_iff]
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [hconst, hev] with w hw hw'
  have hb := coeff_ne_zero hcm (c.map_target hw'.1) (om_ne_zero β _ hw'.2)
  rw [c.right_inv hw'.1] at hb
  have h1 : ζ.coeff c w = ϑ.coeff c w - q (c y₀) * (om β).coeff c w := by
    rw [hζ, OneForm.coeff_sub, OneForm.coeff_const_smul]; rfl
  change ζ.coeff c w = 0
  rw [h1, ← hw]
  simp only [q]
  rw [div_mul_cancel₀ _ hb, sub_self]

end Surface

end Sat17
end RationalBilliards
