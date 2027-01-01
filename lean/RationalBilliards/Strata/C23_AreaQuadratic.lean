/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C21_PeriodManifold

/-!
# Construction of a stratum, 23: the area is a quadratic polynomial of the periods

* `QP`: real quadratic polynomials; `QP.eq_of_eventually`: they are determined on open sets;
* **`qp_area`**: along a linear family the flat area is a quadratic polynomial;
* **`IsPC.area`**: in every period chart the area is a quadratic polynomial of the coordinates;
* `rb P`: the Riemann bilinear form in the coordinates `P w`; **`rb_propagates`**: if the area is of
  this form in a chart at one point, then it is, with some `P'`, in every chart that meets the
  component of the point (the clause of `surfaceModel` on the area, from one point).

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-! ### Quadratic polynomials -/

section Poly

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- (D) a real quadratic polynomial -/
def QP (f : V → ℝ) : Prop :=
  ∃ (c : ℝ) (l : V →ₗ[ℝ] ℝ) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), ∀ v, f v = c + l v + q v v

lemma QP.comp_linear {f : V → ℝ} (h : QP f) (T : W →ₗ[ℝ] V) : QP fun w => f (T w) := by
  obtain ⟨c, l, q, h⟩ := h
  exact ⟨c, l.comp T, q.compl₁₂ T T, fun w => by simp [h]⟩

lemma QP.comp_add {f : V → ℝ} (h : QP f) (v₀ : V) : QP fun v => f (v + v₀) := by
  obtain ⟨c, l, q, h⟩ := h
  refine ⟨c + l v₀ + q v₀ v₀, l + q.flip v₀ + q v₀, q, fun v => ?_⟩
  simp only [h, map_add, LinearMap.add_apply, LinearMap.flip_apply]
  ring

/-- a quadratic polynomial of one variable with three zeros `0, s, -s` vanishes -/
lemma quad_zero {α β γ s : ℝ} (hs : s ≠ 0) (h0 : α = 0) (h1 : α + β * s + γ * s ^ 2 = 0)
    (h2 : α - β * s + γ * s ^ 2 = 0) : α + β + γ = 0 := by
  have h3 : β * s = 0 := by linarith
  have h4 : γ * s ^ 2 = 0 := by linarith
  have h5 := (mul_eq_zero.1 h3).resolve_right hs
  have h6 := (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 hs)
  rw [h0, h5, h6]; ring

/-- **quadratic polynomials are determined on open sets** -/
theorem QP.eq_of_eventually [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {f g : V → ℝ} (hf : QP f) (hg : QP g) {v₀ : V} (h : ∀ᶠ v in 𝓝 v₀, f v = g v) (v : V) :
    f v = g v := by
  obtain ⟨c, l, q, hf⟩ := hf
  obtain ⟨c', l', q', hg⟩ := hg
  set u := v - v₀ with hu
  have h1 : Continuous fun t : ℝ => v₀ + t • u := by fun_prop
  have h2 : Tendsto (fun t : ℝ => v₀ + t • u) (𝓝 0) (𝓝 v₀) := by simpa using h1.tendsto 0
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h2.eventually h)
  have key : ∀ t : ℝ, |t| < δ → (f v₀ - g v₀) +
      ((l u - l' u) + (q v₀ u + q u v₀ - q' v₀ u - q' u v₀)) * t +
        (q u u - q' u u) * t ^ 2 = 0 := by
    intro t ht
    have h3 := hb (y := t) (by simpa [Real.dist_eq] using ht)
    rw [hf, hg] at h3
    rw [hf v₀, hg v₀]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    linear_combination h3
  have hs : δ / 2 ≠ 0 := (half_pos hδ).ne'
  have k0 := key 0 (by simpa using hδ)
  have k1 := key (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have k2 := key (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have k3 := quad_zero (s := δ / 2) hs (by linear_combination k0) k1 (by linear_combination k2)
  have e : v = v₀ + u := by rw [hu]; abel
  have k4 : f v - g v = 0 := by
    rw [e, hf, hg]
    rw [hf v₀, hg v₀] at k3
    simp only [map_add, LinearMap.add_apply]
    linear_combination k3
  linarith

end Poly

/-! ### The determinant as a bilinear form -/

/-- (D) the bilinear form of the determinant -/
def bd (L L' : ℂ →L[ℝ] ℂ) : ℝ := (L 1).re * (L' Complex.I).im - (L Complex.I).re * (L' 1).im

/-- (D) the sign -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma abs_sgn (x : ℝ) : |sgn x| = 1 := by unfold sgn; split_ifs <;> simp

lemma sgn_mul (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- a small change does not change the sign of the determinant -/
lemma abs_det_add {L₀ η : ℂ →L[ℝ] ℂ} (h : ∀ v, ‖η v‖ ≤ 1 / 2 * ‖L₀ v‖) :
    |(L₀ + η).det| = sgn L₀.det * bd (L₀ + η) (L₀ + η) := by
  have e : bd (L₀ + η) (L₀ + η) = (L₀ + η).det := (det_plane _).symm
  rw [e]
  by_cases h0 : L₀.det = 0
  · have h1 : |(L₀ + η).det| ≤ (3 / 2) ^ 2 * |L₀.det| := det_le_of_le fun v => by
      refine (norm_add_le (L₀ v) (η v)).trans ?_
      have := h v
      linarith
    rw [h0, abs_zero, mul_zero] at h1
    have h2 : (L₀ + η).det = 0 := abs_nonpos_iff.1 h1
    rw [h2]; simp
  · have h5 : IsUnit (L₀ : ℂ →ₗ[ℝ] ℂ) := LinearMap.isUnit_iff_isUnit_det _ |>.2 (Ne.isUnit h0)
    obtain ⟨T, hT⟩ := h5.exists_right_inv
    have hT' : ∀ v, L₀ (T v) = v := fun v => congrArg (fun L : ℂ →ₗ[ℝ] ℂ => L v) hT
    have h7 : T * (L₀ : ℂ →ₗ[ℝ] ℂ) = 1 := by
      obtain ⟨u, hu⟩ := h5
      rw [← hu] at hT ⊢
      rw [← Units.inv_eq_of_mul_eq_one_right hT, Units.inv_mul]
    let Q : ℂ →L[ℝ] ℂ := (L₀ + η).comp (LinearMap.toContinuousLinearMap T)
    have h6 : Q.det * L₀.det = (L₀ + η).det := by
      have h8 : (((L₀ + η : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) * T) * (L₀ : ℂ →ₗ[ℝ] ℂ) =
          ((L₀ + η : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by rw [mul_assoc, h7, mul_one]
      have h9 := congrArg LinearMap.det h8
      rw [map_mul] at h9
      exact h9
    have hQ : ∀ v, Q v = v + η (T v) := fun v => by
      change L₀ (T v) + η (T v) = _
      rw [hT']
    have hη : ∀ v, ‖η (T v)‖ ≤ 1 / 2 * ‖v‖ := fun v => by
      have := h (T v); rwa [hT'] at this
    have h8 : 0 ≤ Q.det := by
      rw [det_plane, hQ, hQ]
      have a1 := hη 1
      have a2 := hη Complex.I
      rw [norm_one, mul_one] at a1
      rw [Complex.norm_I, mul_one] at a2
      have b1 := abs_le.1 ((Complex.abs_re_le_norm _).trans a1)
      have b2 := abs_le.1 ((Complex.abs_im_le_norm _).trans a1)
      have b3 := abs_le.1 ((Complex.abs_re_le_norm _).trans a2)
      have b4 := abs_le.1 ((Complex.abs_im_le_norm _).trans a2)
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, zero_add]
      set p := (η (T 1)).re
      set p' := (η (T 1)).im
      set r := (η (T Complex.I)).re
      set r' := (η (T Complex.I)).im
      have c1 : 1 / 4 ≤ (1 + p) * (1 + r') := by nlinarith
      have c2 : r * p' ≤ 1 / 4 := by nlinarith
      linarith
    rw [← h6, abs_mul, abs_of_nonneg h8, ← sgn_mul]
    ring

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### A finite measurable cover -/

variable (S₀) in
/-- (D) finitely many disjoint measurable pieces that cover the surface, each in a compact part of a
chart -/
structure Cov where
  /-- the number of pieces -/
  N : ℕ
  /-- the charts -/
  c : ℕ → OpenPartialHomeomorph S₀ ℂ
  /-- the pieces -/
  D : ℕ → Set S₀
  /-- the compact sets -/
  K : ℕ → Set ℂ
  mem : ∀ n, c n ∈ atlas ℂ S₀
  cpt : ∀ n, IsCompact (K n)
  sub : ∀ n, K n ⊆ (c n).target
  src : ∀ n, D n ⊆ (c n).source
  img : ∀ n, c n '' D n ⊆ K n
  meas : ∀ n, @MeasurableSet S₀ (borel S₀) (D n)
  disj : Pairwise (Function.onFun Disjoint D)
  cover : ⋃ n, D n = univ
  fin : ∀ n, N ≤ n → D n = ∅

variable (S₀) in
lemma exists_cov : Nonempty (Cov S₀) := by
  classical
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have h1 : ∀ x : S₀, ∃ r > 0, closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  choose r hr hb using h1
  let O : S₀ → Set S₀ := fun x =>
    (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (r x)
  have hO : ∀ x, IsOpen (O x) := fun x => (chartAt ℂ x).isOpen_inter_preimage isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover O fun x _ =>
    (hO x).mem_nhds ⟨mem_chart_source ℂ x, mem_ball_self (x := chartAt ℂ x x) (hr x)⟩
  obtain ⟨x₀⟩ : Nonempty S₀ := inferInstance
  let f : ℕ → S₀ := fun n => if h : n < s.card then (s.equivFin.symm ⟨n, h⟩ : s) else x₀
  let O' : ℕ → Set S₀ := fun n => if n < s.card then O (f n) else ∅
  have hO'm : ∀ n, MeasurableSet (O' n) := fun n => by
    simp only [O']; split_ifs
    · exact (hO _).measurableSet
    · exact MeasurableSet.empty
  have hO'O : ∀ n, O' n ⊆ O (f n) := fun n => by
    simp only [O']; split_ifs
    · exact subset_rfl
    · exact empty_subset _
  refine ⟨⟨s.card, fun n => chartAt ℂ (f n), disjointed O',
    fun n => closedBall (chartAt ℂ (f n) (f n)) (r (f n)), fun n => chart_mem_atlas ℂ _,
    fun n => isCompact_closedBall _ _, fun n => hb _,
    fun n => (disjointed_subset _ n).trans ((hO'O n).trans inter_subset_left), fun n => ?_,
    fun n => MeasurableSet.disjointed hO'm n, disjoint_disjointed _, ?_, fun n hn => ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ball_subset_closedBall (hO'O n (disjointed_subset _ n hy)).2
  · rw [iUnion_disjointed]
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs.2 (mem_univ y))
    refine mem_iUnion.2 ⟨s.equivFin ⟨x, hx⟩, ?_⟩
    have h2 : ((s.equivFin ⟨x, hx⟩ : Fin s.card) : ℕ) < s.card := (s.equivFin ⟨x, hx⟩).2
    have h3 : f (s.equivFin ⟨x, hx⟩) = x := by simp [f]
    simp only [O', h2, ↓reduceIte, h3]
    exact hy
  · refine subset_empty_iff.1 ((disjointed_subset _ n).trans ?_)
    simp only [O', not_lt.2 hn, ↓reduceIte]; exact subset_rfl

namespace Cov

variable (𝒞 : Cov S₀)

/-- (D) the piece in the plane -/
noncomputable def E (n : ℕ) : Set ℂ := 𝒞.c n '' 𝒞.D n

lemma measurable_E (n : ℕ) : MeasurableSet (𝒞.E n) := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  exact measurableSet_image (𝒞.c n) (𝒞.src n) (𝒞.meas n)

lemma integrableOn {n : ℕ} {f : ℂ → ℝ} (h : ContinuousOn f (𝒞.c n).target) :
    IntegrableOn f (𝒞.E n) :=
  ((h.mono (𝒞.sub n)).integrableOn_compact (𝒞.cpt n)).mono_set (𝒞.img n)

/-- the coefficients in a chart are continuous -/
lemma cont {ξ : FF S₀} (hξ : IsCl ξ) (n : ℕ) (v : ℂ) :
    ContinuousOn (fun z => ch ξ (𝒞.c n) z v) (𝒞.c n).target :=
  (hξ.continuousOn_ch (𝒞.mem n)).clm_apply continuousOn_const

lemma cont_bd {ξ ξ' : FF S₀} (hξ : IsCl ξ) (hξ' : IsCl ξ') (n : ℕ) :
    ContinuousOn (fun z => bd (ch ξ (𝒞.c n) z) (ch ξ' (𝒞.c n) z)) (𝒞.c n).target :=
  ((Complex.continuous_re.comp_continuousOn (𝒞.cont hξ n 1)).mul
    (Complex.continuous_im.comp_continuousOn (𝒞.cont hξ' n Complex.I))).sub
      ((Complex.continuous_re.comp_continuousOn (𝒞.cont hξ n Complex.I)).mul
        (Complex.continuous_im.comp_continuousOn (𝒞.cont hξ' n 1)))

/-- **the area as a finite sum of integrals** -/
theorem area (b : TranslationStructure S₀ p₀ κ) : (flatArea b).toReal =
    ∑ n ∈ Finset.range 𝒞.N, ∫ z in 𝒞.E n, |(cvL b (𝒞.c n) z).det| := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have h1 : flatArea b = ∑ n ∈ Finset.range 𝒞.N, energyMeas b b.ω (𝒞.D n) := by
    change energyMeas b b.ω univ = _
    rw [← 𝒞.cover, measure_iUnion 𝒞.disj 𝒞.meas]
    refine tsum_eq_sum fun n hn => ?_
    rw [𝒞.fin n (by simpa using hn), measure_empty]
  have h2 : ∀ n, energyMeas b b.ω (𝒞.D n) =
      ENNReal.ofReal (∫ z in 𝒞.E n, |(cvL b (𝒞.c n) z).det|) := fun n => by
    rw [meas_chart b (𝒞.mem n) (𝒞.src n) (𝒞.meas n)]
    refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
    · refine 𝒞.integrableOn (ContinuousOn.abs ?_)
      refine (𝒞.cont_bd (isCl_cv b) (isCl_cv b) n).congr fun z _ => ?_
      exact det_plane _
    · exact Eventually.of_forall fun z => abs_nonneg _
  rw [h1, ENNReal.toReal_sum fun n _ => by rw [h2]; exact ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [h2, ENNReal.toReal_ofReal (integral_nonneg fun z => abs_nonneg _)]

variable (a : TranslationStructure S₀ p₀ κ)

/-- (D) the integral of `ξ ∧ ξ'`, with the orientation of `a` -/
noncomputable def Om (ξ ξ' : FF S₀) : ℝ :=
  ∑ n ∈ Finset.range 𝒞.N, ∫ z in 𝒞.E n,
    sgn (cvL a (𝒞.c n) z).det * bd (ch ξ (𝒞.c n) z) (ch ξ' (𝒞.c n) z)

lemma om_int {ξ ξ' : FF S₀} (hξ : IsCl ξ) (hξ' : IsCl ξ') (n : ℕ) : IntegrableOn (fun z =>
    sgn (cvL a (𝒞.c n) z).det * bd (ch ξ (𝒞.c n) z) (ch ξ' (𝒞.c n) z)) (𝒞.E n) := by
  have h1 := 𝒞.integrableOn (𝒞.cont_bd hξ hξ' n)
  have h2 : ContinuousOn (fun z => (cvL a (𝒞.c n) z).det) (𝒞.c n).target :=
    (𝒞.cont_bd (isCl_cv a) (isCl_cv a) n).congr fun z _ => det_plane _
  have h3 : AEMeasurable (fun z => (cvL a (𝒞.c n) z).det) (volume.restrict (𝒞.E n)) :=
    (h2.mono ((𝒞.img n).trans (𝒞.sub n))).aemeasurable (𝒞.measurable_E n)
  refine Integrable.mono h1 ((measurable_sgn.comp_aemeasurable h3).aestronglyMeasurable.mul
    h1.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_sgn, one_mul]

lemma om_add_left {ξ ξ' ζ : FF S₀} (hξ : IsCl ξ) (hξ' : IsCl ξ') (hζ : IsCl ζ) :
    𝒞.Om a (ξ + ξ') ζ = 𝒞.Om a ξ ζ + 𝒞.Om a ξ' ζ := by
  simp only [Om, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← integral_add (𝒞.om_int a hξ hζ n) (𝒞.om_int a hξ' hζ n)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e : ∀ v, ch (ξ + ξ') (𝒞.c n) z v = ch ξ (𝒞.c n) z v + ch ξ' (𝒞.c n) z v := fun v => rfl
  simp only [bd, e, Complex.add_re]; ring

lemma om_add_right {ξ ζ ζ' : FF S₀} (hξ : IsCl ξ) (hζ : IsCl ζ) (hζ' : IsCl ζ') :
    𝒞.Om a ξ (ζ + ζ') = 𝒞.Om a ξ ζ + 𝒞.Om a ξ ζ' := by
  simp only [Om, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← integral_add (𝒞.om_int a hξ hζ n) (𝒞.om_int a hξ hζ' n)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e : ∀ v, ch (ζ + ζ') (𝒞.c n) z v = ch ζ (𝒞.c n) z v + ch ζ' (𝒞.c n) z v := fun v => rfl
  simp only [bd, e, Complex.add_im]; ring

lemma om_smul_left (r : ℝ) (ξ ζ : FF S₀) :
    𝒞.Om a ((r : ℂ) • ξ) ζ = r * 𝒞.Om a ξ ζ := by
  simp only [Om, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e : ∀ v, ch ((r : ℂ) • ξ) (𝒞.c n) z v = (r : ℂ) * ch ξ (𝒞.c n) z v := fun v => rfl
  simp only [bd, e, Complex.re_ofReal_mul]; ring

lemma om_smul_right (r : ℝ) (ξ ζ : FF S₀) :
    𝒞.Om a ξ ((r : ℂ) • ζ) = r * 𝒞.Om a ξ ζ := by
  simp only [Om, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e : ∀ v, ch ((r : ℂ) • ζ) (𝒞.c n) z v = (r : ℂ) * ch ζ (𝒞.c n) z v := fun v => rfl
  simp only [bd, e, Complex.im_ofReal_mul]; ring

end Cov

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀} {a : TranslationStructure S₀ p₀ κ}
  {ε : ℝ} {F : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}

lemma lin_rsmul (θ : Fin d → FF S₀) (r : ℝ) (v : Fin d → ℂ) :
    lin θ (r • v) = (r : ℂ) • lin θ v := by
  funext x; ext u
  change _ = (r : ℂ) * lin θ v x u
  rw [lin_apply, lin_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, Complex.real_smul]; ring

/-- **along a linear family the area is a quadratic polynomial** -/
theorem qp_area (hθ : ∀ i, θ i ∈ VF p₀) (hF : LinFam a θ ε F) (hsm : ∀ v, ‖v‖ < ε →
    Small a (lin θ v)) : ∃ f : (Fin d → ℂ) → ℝ, QP f ∧
      ∀ v, ‖v‖ < ε → (flatArea (F v)).toReal = f v := by
  obtain ⟨𝒞⟩ := exists_cov S₀
  have hl : ∀ v, IsCl (lin θ v) := fun v => (lin_mem hθ v).1
  have ha := isCl_cv a
  refine ⟨fun v => 𝒞.Om a (cv a + lin θ v) (cv a + lin θ v), ?_, fun v hv => ?_⟩
  · refine ⟨𝒞.Om a (cv a) (cv a),
      { toFun := fun v => 𝒞.Om a (cv a) (lin θ v) + 𝒞.Om a (lin θ v) (cv a)
        map_add' := fun v w => by
          rw [lin_add, 𝒞.om_add_right a ha (hl v) (hl w), 𝒞.om_add_left a (hl v) (hl w) ha]; ring
        map_smul' := fun r v => by
          rw [lin_rsmul, 𝒞.om_smul_right, 𝒞.om_smul_left, RingHom.id_apply, smul_eq_mul]; ring },
      LinearMap.mk₂ ℝ (fun v w => 𝒞.Om a (lin θ v) (lin θ w))
        (fun v v' w => by rw [lin_add, 𝒞.om_add_left a (hl v) (hl v') (hl w)])
        (fun r v w => by rw [lin_rsmul, 𝒞.om_smul_left, smul_eq_mul])
        (fun v w w' => by rw [lin_add, 𝒞.om_add_right a (hl v) (hl w) (hl w')])
        (fun r v w => by rw [lin_rsmul, 𝒞.om_smul_right, smul_eq_mul]), fun v => ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
    rw [𝒞.om_add_left a ha (hl v) (ha.add (hl v)), 𝒞.om_add_right a ha ha (hl v),
      𝒞.om_add_right a (hl v) ha (hl v)]
    ring
  · rw [𝒞.area]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e : cvL (F v) (𝒞.c n) z = cvL a (𝒞.c n) z + ch (lin θ v) (𝒞.c n) z := by
      rw [← ch_cv, ← ch_cv, hF.cv_eq v hv]; rfl
    simp only
    rw [e, abs_det_add (L₀ := cvL a (𝒞.c n) z) (η := ch (lin θ v) (𝒞.c n) z)
      fun u => hsm v hv _ _]
    rfl

/-- **in a period chart the area is a quadratic polynomial of the coordinates** -/
theorem IsPC.area (C : Coord p₀ γ θ) {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)}
    (he : IsPC γ θ e) : ∃ f : (Fin d → ℂ) → ℝ, QP f ∧ ∀ x ∈ e.source, ar x = f (e x) := by
  obtain ⟨a, ε, ρ, F, hF, hρ, hρε, hs, hp⟩ := he
  obtain ⟨f, hf, hfa⟩ := qp_area C.dual.1 hF hF.small
  refine ⟨fun w => f (w + fun j => -a.pathPeriod (γ j)), hf.comp_add _, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hs ▸ hx
  have hvε : ‖v‖ < ε := (mem_ball_zero_iff.1 hv).trans_le hρε
  rw [hp v hv, ar_mk, hfa v hvε]
  congr 1
  funext j
  rw [Pi.add_apply, C.dual.period C.gens hF hvε j]; ring

/-! ### The Riemann bilinear form -/

/-- (D) the Riemann bilinear form in the coordinates `P w` -/
noncomputable def rb (g : ℕ) (P : Matrix (Fin d) (Fin d) ℤ) (h : 2 * g ≤ d) (w : Fin d → ℂ) : ℝ :=
  riemannBilinearArea (fun k : Fin g => ∑ i, ((P ⟨k, by omega⟩ i : ℤ) : ℂ) * w i)
    (fun k : Fin g => ∑ i, ((P ⟨g + k, by omega⟩ i : ℤ) : ℂ) * w i)

/-- (D) a row of the matrix as a real-linear map -/
noncomputable def row (P : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) : (Fin d → ℂ) →ₗ[ℝ] ℂ where
  toFun w := ∑ i, ((P j i : ℤ) : ℂ) * w i
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  map_smul' r v := by
    rw [RingHom.id_apply, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, Complex.real_smul]; ring

lemma qp_rb (g : ℕ) (P : Matrix (Fin d) (Fin d) ℤ) (h : 2 * g ≤ d) : QP (rb g P h) := by
  let im2 : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => (starRingEnd ℂ u * v).im)
    (fun u u' v => by simp [add_mul]) (fun r u v => by
      simp [Complex.real_smul, mul_assoc]) (fun u v v' => by simp [mul_add])
    (fun r u v => by simp [Complex.real_smul]; ring)
  refine ⟨0, 0, ∑ k : Fin g, im2.compl₁₂ (row P ⟨k, by omega⟩) (row P ⟨g + k, by omega⟩),
    fun w => ?_⟩
  simp only [LinearMap.zero_apply, zero_add, LinearMap.sum_apply, LinearMap.compl₁₂_apply]
  rfl

/-- the form in other integral coordinates -/
lemma rb_mul (g : ℕ) (P M : Matrix (Fin d) (Fin d) ℤ) (h : 2 * g ≤ d) (w : Fin d → ℂ) :
    rb g P h (fun j => ∑ i, ((M j i : ℤ) : ℂ) * w i) = rb g (P * M) h w := by
  have key : ∀ k : Fin d, ∑ j, ((P k j : ℤ) : ℂ) * ∑ i, ((M j i : ℤ) : ℂ) * w i =
      ∑ i, (((P * M) k i : ℤ) : ℂ) * w i := fun k => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [rb, key]

/-- (D) in the chart `e` the area is the Riemann bilinear form for some integral basis -/
def Rb (g : ℕ) (h : 2 * g ≤ d) (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin d) ℤ, ∀ x ∈ e.source, ar x = rb g P.val h (e x)

/-- if the formula holds near one point of a chart it holds in the chart -/
lemma IsPC.rb_of_near (C : Coord p₀ γ θ) {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)}
    (he : IsPC γ θ e) {g : ℕ} {h : 2 * g ≤ d} (P : Matrix.GeneralLinearGroup (Fin d) ℤ)
    {x : Sp p₀ κ} (hx : x ∈ e.source) (hP : ∀ᶠ y in 𝓝 x, ar y = rb g P.val h (e y)) :
    Rb g h e := by
  obtain ⟨f, hf, hfa⟩ := he.area C
  have h1 : ∀ᶠ w in 𝓝 (e x), f w = rb g P.val h w := by
    have h2 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have := (e.continuousAt_symm (e.map_source hx)).tendsto
      rwa [e.left_inv hx] at this
    filter_upwards [h2.eventually hP, h2.eventually (e.open_source.mem_nhds hx),
      e.open_target.mem_nhds (e.map_source hx)] with w a1 a2 a3
    rw [hfa _ a2, e.right_inv a3] at a1
    exact a1
  exact ⟨P, fun y hy => by rw [hfa y hy, hf.eq_of_eventually (qp_rb g P.val h) h1]⟩

/-- the formula passes from a chart to every chart that meets it -/
lemma IsPC.rb_transfer (C : Coord p₀ γ θ) {e e' : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)}
    (he : IsPC γ θ e) (he' : IsPC γ θ e') {g : ℕ} {h : 2 * g ≤ d} (hr : Rb g h e')
    {x : Sp p₀ κ} (hx : x ∈ e.source) (hx' : x ∈ e'.source) : Rb g h e := by
  obtain ⟨P, hP⟩ := hr
  obtain ⟨M, hM⟩ := he.transition C he' hx hx'
  refine he.rb_of_near C (P * M) hx ?_
  filter_upwards [hM, e'.open_source.mem_nhds hx'] with y a1 a2
  rw [hP y a2, show e' y = fun j => ∑ i, ((M.val j i : ℤ) : ℂ) * e y i from funext a1, rb_mul]
  rfl

/-- **from one point to its component** -/
theorem rb_propagates (C : Coord p₀ γ θ) {g : ℕ} {h : 2 * g ≤ d} {x₀ : Sp p₀ κ}
    {e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)} (he₀ : IsPC γ θ e₀) (hx₀ : x₀ ∈ e₀.source)
    (hr : Rb g h e₀) {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)} (he : IsPC γ θ e)
    {x : Sp p₀ κ} (hx : x ∈ e.source) (hxc : x ∈ connectedComponent x₀) : Rb g h e := by
  let A : Set (Sp p₀ κ) := {y | ∃ e', IsPC γ θ e' ∧ y ∈ e'.source ∧ Rb g h e'}
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun y ⟨e', h1, h2, h3⟩ => by
    filter_upwards [e'.open_source.mem_nhds h2] with z hz using ⟨e', h1, hz, h3⟩
  have hAc : IsClosed A := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    obtain ⟨e', h1, h2⟩ := exists_isPC C y
    filter_upwards [e'.open_source.mem_nhds h2] with z hz
    rintro ⟨e'', h3, h4, h5⟩
    exact hy ⟨e', h1, h2, h1.rb_transfer C h3 h5 hz h4⟩
  obtain ⟨e', h1, h2, h3⟩ := IsClopen.connectedComponent_subset ⟨hAc, hAo⟩
    (show x₀ ∈ A from ⟨e₀, he₀, hx₀, hr⟩) hxc
  exact he.rb_transfer C h1 h3 hx h2

end Sat19
end RationalBilliards
