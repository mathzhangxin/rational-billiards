/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.FormNearPoint

/-!
# PaperLib's class of strata is empty for `g ≥ 2`

At a zero of order `k ≥ 1` the primitives of the forms of a surface and of its deformation by `B`,
in one smooth chart, are `a (L u)^{k+1} + o` and `a' (L' u)^{k+1} + o` with real-linear
isomorphisms `L`, `L'` (`prim_asymp`). For `B = diag (2, 1/2)` this is impossible. So PaperLib's
class of strata, which asks for deformations that are `C¹` at the zeros, has no instance for
`g ≥ 2`; the class of `Strata/AbelianStratum.lean` corrects this. No other file depends on this one.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold ContDiff ComplexConjugate MatrixGroups

namespace RationalBilliards
namespace PaperLibFalse

/-! ## algebra -/
/-- the real matrix `diag (2, 1/2)` on `ℂ` -/
noncomputable def Bt (w : ℂ) : ℂ := (5/4 : ℂ) * w + (3/4 : ℂ) * conj w

lemma poly_ne {p q C D : ℂ} {n : ℕ} (hn : 2 ≤ n) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (p * z + q * conj z) ^ n = C * z ^ n + D * conj z ^ n) : False := by
  open Polynomial in
  have key : (Polynomial.C p * X + Polynomial.C q) ^ n =
      Polynomial.C C * X ^ n + Polynomial.C D := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := Metric.sphere (0 : ℂ) 1) (fun s hs => ?_) ?_
    · have hs1 : ‖s‖ = 1 := by simpa using hs
      obtain ⟨z, hz⟩ := IsSquare.exists_sq (a := s) (IsAlgClosed.isSquare s)
      have hz1 : ‖z‖ = 1 := by
        have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, ← hz, hs1]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
      have hzc : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; simp
      have h1 := h z hz1
      have h2 := congrArg (fun t => z ^ n * t) h1
      simp only [← mul_pow] at h2
      have e1 : z * (p * z + q * conj z) = p * s + q := by
        rw [hz]; linear_combination q * hzc
      have e2 : z ^ n * (C * z ^ n + D * conj z ^ n) = C * s ^ n + D := by
        rw [hz]
        have : z ^ n * conj z ^ n = 1 := by rw [← mul_pow, hzc, one_pow]
        linear_combination D * this
      rw [e1, e2] at h2
      simpa using h2
    · exact (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
        (0:ℂ) 1).infinite_of_nontrivial
        ⟨1, by simp, -1, by simp, by norm_num⟩
  have e0 := congrArg (Polynomial.eval 0) key
  have e1 := congrArg (fun P => Polynomial.eval 0 (Polynomial.derivative P)) key
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  simp [hn0, Polynomial.derivative_pow, hn1] at e0 e1
  have hq : q ≠ 0 := by rintro rfl; rw [zero_pow hn0] at e0; exact hD e0.symm
  have hp : p = 0 := by tauto
  subst hp
  have e2 := congrArg (Polynomial.eval 1) key
  simp [e0] at e2
  exact hC e2

/-- **no real-linear `M` with `(M z)^n = c · diag(2,1/2)(a z^n)`, `n ≥ 2`** -/
lemma lin_ne (M : ℂ →ₗ[ℝ] ℂ) {a b : ℂ} {n : ℕ} (hn : 2 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ z, b * M z ^ n = Bt (a * z ^ n)) : False := by
  set p := (M 1 - Complex.I * M Complex.I) / 2
  set q := (M 1 + Complex.I * M Complex.I) / 2
  have hM : ∀ z, M z = p * z + q * conj z := fun z => by
    have h1 : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.re_add_im]
    have h2 : M z = z.re * M 1 + z.im * M Complex.I := by
      conv_lhs => rw [h1]
      rw [map_add, map_smul, map_smul]; simp
    rw [h2]
    have h3 : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
    have h4 : conj z = z.re - z.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [h4]
    conv_rhs => rw [show p * z = p * (z.re + z.im * Complex.I) from by rw [← h3]]
    simp only [p, q]
    linear_combination ((z.im : ℂ) * M Complex.I) * Complex.I_mul_I
  refine poly_ne (p := p) (q := q) (C := (5/4) * a / b) (D := (3/4) * conj a / b) hn
    (div_ne_zero (mul_ne_zero (by norm_num) ha) hb)
    (div_ne_zero (mul_ne_zero (by norm_num) (by simpa using ha)) hb) fun z _ => ?_
  have h1 := h z
  rw [hM z, Bt, map_mul, map_pow] at h1
  rw [show (p * z + q * conj z) ^ n = (b * (p * z + q * conj z) ^ n) / b from by field_simp, h1]
  field_simp

/-! ## asymptotics -/
open Sat10Top

lemma asymp_core {F ψ G : ℂ → ℂ} {z₀ u₀ : ℂ} {L : ℂ →L[ℝ] ℂ} {n : ℕ}
    (hG : ContinuousAt G z₀) (hF : ∀ᶠ z in 𝓝 z₀, F z - F z₀ = (z - z₀) ^ n * G z)
    (hψ : HasFDerivAt ψ L u₀) (h0 : ψ u₀ = z₀) (e : ℂ) :
    Tendsto (fun t : ℝ => (F (ψ (u₀ + (t : ℂ) * e)) - F (ψ u₀)) / (t : ℂ) ^ n) (𝓝[>] 0)
      (𝓝 (G z₀ * L e ^ n)) := by
  have hγ : HasDerivAt (fun t : ℝ => ψ (u₀ + (t : ℂ) * e)) (L e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => u₀ + (t : ℂ) * e) e 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add u₀
      simpa using this
    have h2 : HasFDerivAt ψ L (u₀ + ((0 : ℝ) : ℂ) * e) := by simpa using hψ
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hs : Tendsto (fun t : ℝ => (ψ (u₀ + (t : ℂ) * e) - z₀) / (t : ℂ)) (𝓝[>] 0) (𝓝 (L e)) := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 hγ).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from
        fun t ht => ne_of_gt (show (0:ℝ) < t from ht)))
    refine h3.congr fun t => ?_
    rw [slope_def_module]
    simp [h0, div_eq_inv_mul]
  have hc : Tendsto (fun t : ℝ => ψ (u₀ + (t : ℂ) * e)) (𝓝[>] 0) (𝓝 z₀) := by
    have h4 := hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [h0] using h4
  have h5 := (hG.tendsto.comp hc).mul (hs.pow n)
  refine h5.congr' ?_
  filter_upwards [hc.eventually hF] with t ht
  rw [h0, ht, Function.comp_apply, div_pow]
  ring

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the total order of the zero at `x` -/
noncomputable def ordN (p₀ : Fin m → S₀) (κ : Fin m → ℕ) (x : S₀) : ℕ := by
  classical exact ∑ i, if p₀ i = x then κ i else 0

lemma order_eq (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    @TauCeti.RiemannSurface.OneForm.order S₀ _ α.complexCharts α.ω x = ((ordN p₀ κ x : ℕ) : ℤ) := by
  classical
  have hmer : ∀ y, @TauCeti.RiemannSurface.OneForm.MeromorphicAt S₀ _ α.complexCharts α.ω y :=
    fun y => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.meromorphicAt S₀ _ α.complexCharts α.ω y
      (α.holomorphic y)
  have h2 : @TauCeti.RiemannSurface.OneForm.order S₀ _ α.complexCharts α.ω x ≠ ⊤ := fun h => by
    obtain ⟨y, hy⟩ := α.ne_zero
    have h3 := (@OneFormAux.order_eq_top_iff_eq_zero S₀ _ α.complexCharts α.isRiemannSurface α.ω _
      α.holomorphic x).1 h
    exact hy (congrFun h3 y)
  rw [← @TauCeti.RiemannSurface.OneForm.coe_coeff_divisor S₀ _ α.complexCharts α.isRiemannSurface
    α.ω x _ hmer h2, α.divisor_eq]
  congr 1
  have hadd : ∀ s : Finset (Fin m), TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      (∑ i ∈ s, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)) x =
        ((∑ i ∈ s, if p₀ i = x then κ i else 0 : ℕ) : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add, ih,
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, Finset.sum_insert hi]
      by_cases h : p₀ i = x
      · simp [h]
      · simp [h, Ne.symm h]
  rw [hadd]; simp [ordN]

/-- the differential of the identity from the base structure to the complex charts is injective -/
lemma id_inj (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    ∃ J : ℂ →L[ℝ] ℂ, @HasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts id x J ∧ ∀ v, J v = 0 → v = 0 := by
  have h1 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id x 1 (α.contMDiff_id_toComplex x) one_ne_zero
  have h1' := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts id x h1
  have h2 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) S₀ _ bc id x 1 (α.contMDiff_id_fromComplex x) one_ne_zero
  have h2' := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) S₀ _ bc id x h2
  have h3 := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc id x id _ _ h2' h1'
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S₀ → S₀) x
    (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x)) := hasMFDerivAt_id x
  have h5 := hasMFDerivAt_unique h3 h4
  refine ⟨_, h1', fun v hv => ?_⟩
  have h11 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h5
  have h12 : (show ℂ →L[ℝ] ℂ from @mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) S₀ _ bc id x) ((show ℂ →L[ℝ] ℂ from
      @mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts id x) v) = v := h11
  have hv' : (show ℂ →L[ℝ] ℂ from @mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts id x) v = 0 := hv
  rw [hv', map_zero] at h12
  exact h12.symm

/-- **the primitive at a point of order `N`** in a chart of the base structure -/
theorem prim_asymp (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    ∃ (φ : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ) (a : ℂ), a ≠ 0 ∧ (∀ v, L v = 0 → v = 0) ∧
      (∀ᶠ u in 𝓝 (chartAt ℂ x x), HasFDerivAt φ (eta α (chartAt ℂ x) u) u) ∧
      ∀ e : ℂ, Tendsto (fun t : ℝ => (φ (chartAt ℂ x x + (t : ℂ) * e) - φ (chartAt ℂ x x)) /
        (t : ℂ) ^ (ordN p₀ κ x + 1)) (𝓝[>] 0) (𝓝 (a * L e ^ (ordN p₀ κ x + 1))) := by
  set c := chartAt ℂ x with hcdef
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  have hxt : c x ∈ c.target := c.map_source hxs
  obtain ⟨f, hf, hdf⟩ := @OneFormAux.exists_mvfderiv_eventuallyEq
    S₀ _ α.complexCharts α.isRiemannSurface α.ω x (α.holomorphic x)
  let zc : OpenPartialHomeomorph S₀ ℂ := @chartAt ℂ _ S₀ _ α.complexCharts x
  have hzx : x ∈ zc.source := @mem_chart_source ℂ S₀ _ _ α.complexCharts x
  have hzm := @IsManifold.chart_mem_maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts
    α.isRiemannSurface x
  have hzt : zc x ∈ zc.target := zc.map_source hzx
  let F : ℂ → ℂ := f ∘ zc.symm
  have hsy : Tendsto zc.symm (𝓝 (zc x)) (𝓝 x) := by
    have := zc.continuousAt_symm hzt
    rw [ContinuousAt, zc.left_inv hzx] at this; exact this
  have hFd : ∀ᶠ z in 𝓝 (zc x), DifferentiableAt ℂ F z := by
    filter_upwards [hsy.eventually hf, zc.open_target.mem_nhds hzt] with z h1 h2
    have h3 := @mdifferentiableAt_atlas_symm ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts zc
      α.isRiemannSurface (@chart_mem_atlas ℂ S₀ _ _ α.complexCharts x) z h2
    exact (@MDifferentiableAt.comp ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts
      ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ zc.symm z f h1 h3).differentiableAt
  have hFa : AnalyticAt ℂ F (zc x) := Complex.analyticAt_iff_eventually_differentiableAt.2 hFd
  have hdF : deriv F =ᶠ[𝓝 (zc x)]
      @TauCeti.RiemannSurface.OneForm.coeff S₀ _ α.complexCharts α.ω zc := by
    filter_upwards [hsy.eventually hdf, zc.open_target.mem_nhds hzt] with z h1 h2
    rw [← @TauCeti.RiemannSurface.OneForm.coeff_mvfderiv S₀ _ α.complexCharts zc f hzm z h2]
    unfold TauCeti.RiemannSurface.OneForm.coeff
    rw [h1]
  have hoF : analyticOrderAt (deriv F) (zc x) = (ordN p₀ κ x : ℕ) := by
    have h1 := order_eq α x
    rw [@TauCeti.RiemannSurface.OneForm.order_def S₀ _ α.complexCharts α.ω x] at h1
    have h2 : meromorphicOrderAt (deriv F) (zc x) = ((ordN p₀ κ x : ℕ) : ℤ) := by
      rw [meromorphicOrderAt_congr (hdF.filter_mono nhdsWithin_le_nhds)]; exact h1
    rw [hFa.deriv.meromorphicOrderAt_eq] at h2
    cases hn : analyticOrderAt (deriv F) (zc x) with
    | top => rw [hn] at h2; simp at h2
    | coe n =>
      rw [hn] at h2
      have : ((n : ℤ) : WithTop ℤ) = ((ordN p₀ κ x : ℕ) : ℤ) := by simpa using h2
      have h3 : (n : ℤ) = (ordN p₀ κ x : ℕ) := by exact_mod_cast this
      have h4 : n = ordN p₀ κ x := by exact_mod_cast h3
      rw [h4]
  have ho1 := hFa.analyticOrderAt_deriv_add_one
  rw [hoF] at ho1
  have ho2 : analyticOrderAt (F · - F (zc x)) (zc x) = ((ordN p₀ κ x + 1 : ℕ) : ℕ∞) := by
    rw [← ho1]; push_cast; rfl
  obtain ⟨G, hGa, hG0, hG⟩ := (hFa.sub analyticAt_const).analyticOrderAt_eq_natCast.1 ho2
  -- the change of coordinates
  obtain ⟨J, hJ, hJi⟩ := id_inj α x
  have hzd : @MDifferentiableAt ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ zc x :=
    @mdifferentiableAt_atlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts zc α.isRiemannSurface
      (@chart_mem_atlas ℂ S₀ _ _ α.complexCharts x) x hzx
  obtain ⟨L₁, hL₁, hL₁v⟩ := @hasMFDerivAt_real S₀ _ α.complexCharts zc x hzd
  have hL₁i : ∀ v : ℂ, (show ℂ →L[ℝ] ℂ from L₁) v = 0 → v = 0 := by
    intro v hv
    have h1 : (show ℂ →L[ℂ] ℂ from @mfderiv ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts
        ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ zc x) v = 0 :=
      (hL₁v v).symm.trans hv
    by_contra h0
    refine @TauCeti.RiemannSurface.OneForm.mvfderiv_ne_zero S₀ _ α.complexCharts zc hzm x hzx ?_
    have h8 : (show ℂ →L[ℂ] ℂ from @mfderiv ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts
        ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ zc x) = 0 := by
      refine ContinuousLinearMap.ext_ring ?_
      have h9 := (show ℂ →L[ℂ] ℂ from @mfderiv ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) S₀ _ α.complexCharts
        ℂ _ _ ℂ _ 𝓘(ℂ) ℂ _ _ zc x).map_smul v 1
      rw [smul_eq_mul, mul_one, h1] at h9
      simpa using (smul_eq_zero.1 h9.symm).resolve_left h0
    exact h8
  have hcs : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x)) :=
    (mdifferentiableAt_atlas_symm hc hxt).hasMFDerivAt
  have hlx : c.symm (c x) = x := c.left_inv hxs
  have hb := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
    α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ id x zc _ _ hL₁ hJ
  have hb' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => zc y) (c.symm (c x))
      ((show ℂ →L[ℝ] ℂ from L₁).comp J : ℂ →L[ℝ] ℂ) := by rw [hlx]; exact hb
  have hψ := (HasMFDerivAt.comp (c x) hb' hcs).hasFDerivAt
  let Lψ : ℂ →L[ℝ] ℂ := ((show ℂ →L[ℝ] ℂ from L₁).comp J).comp
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c x))
  have hψ' : HasFDerivAt (fun u => zc (c.symm u)) Lψ (c x) := hψ
  refine ⟨f ∘ c.symm, Lψ, G (zc x), hG0, fun v hv => ?_, ?_, fun e => ?_⟩
  · exact mfderiv_symm_inj hc hxt (hJi _ (hL₁i _ hv))
  · have hsyc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      have := c.continuousAt_symm hxt
      rw [ContinuousAt, hlx] at this; exact this
    filter_upwards [hsyc.eventually hf, hsyc.eventually hdf, c.open_target.mem_nhds hxt]
      with w h1 h2 hwt
    obtain ⟨L, hL, hLv⟩ := @hasMFDerivAt_real S₀ _ α.complexCharts f (c.symm w) h1
    have h3 := @ContMDiffAt.mdifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts id (c.symm w) 1 (α.contMDiff_id_toComplex _) one_ne_zero
    have h5 := @MDifferentiableAt.hasMFDerivAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts id (c.symm w) h3
    have h4 := @HasMFDerivAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      α.complexCharts ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ id (c.symm w) f _ _ hL h5
    have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm w := mdifferentiableAt_atlas_symm hc hwt
    have h7 := (HasMFDerivAt.comp w h4 h6.hasMFDerivAt).hasFDerivAt
    have h8 : ∀ v : TangentSpace 𝓘(ℝ, ℂ) (c.symm w), α.complexCovector (c.symm w) v =
        L (@mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ bc ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ α.complexCharts id
          (c.symm w) v) :=
      fun v => by
        rw [TranslationStructure.complexCovector_def, ← h2]
        exact (hLv _).symm
    refine h7.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => (h8 _).symm.trans (eta_apply α c w v).symm
  · have hev : (fun t : ℝ => ((f ∘ c.symm) (c x + (t : ℂ) * e) - (f ∘ c.symm) (c x)) /
        (t : ℂ) ^ (ordN p₀ κ x + 1)) =ᶠ[𝓝[>] 0] fun t : ℝ =>
        (F (zc (c.symm (c x + (t : ℂ) * e))) - F (zc (c.symm (c x)))) /
          (t : ℂ) ^ (ordN p₀ κ x + 1) := by
      have h1 : Tendsto (fun t : ℝ => c.symm (c x + (t : ℂ) * e)) (𝓝[>] 0) (𝓝 x) := by
        have h2 : Tendsto (fun t : ℝ => c x + (t : ℂ) * e) (𝓝[>] 0) (𝓝 (c x)) := by
          have : Continuous fun t : ℝ => c x + (t : ℂ) * e := by fun_prop
          have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using h3
        have h4 := c.continuousAt_symm hxt
        rw [ContinuousAt, hlx] at h4
        exact h4.comp h2
      filter_upwards [h1.eventually (zc.open_source.mem_nhds hzx)] with t ht
      have ht' : c.symm (c x + (t : ℂ) * e) ∈ zc.source := ht
      simp only [F, Function.comp_apply, zc.left_inv ht', hlx, zc.left_inv hzx]
    refine Tendsto.congr' hev.symm ?_
    refine asymp_core (z₀ := zc x) hGa.continuousAt ?_ hψ' (by simp only [hlx]) e
    filter_upwards [hG] with z hz
    have hz' : F z - F (zc x) = (z - zc x) ^ (ordN p₀ κ x + 1) • G z := hz
    rwa [smul_eq_mul] at hz'


noncomputable def BtL : ℂ →L[ℝ] ℂ :=
  (5/4 : ℝ) • ContinuousLinearMap.id ℝ ℂ + (3/4 : ℝ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

lemma BtL_apply (w : ℂ) : BtL w = Bt w := by simp [BtL, Bt]

/-- `diag (2, 1/2)` in `SL(2, ℝ)` -/
noncomputable def D2 : SL(2, ℝ) := ⟨!![2, 0; 0, 1/2], by simp [Matrix.det_fin_two]⟩

/-- **No translation structure with a zero is the image of another one on the same smooth surface
under `diag (2, 1/2)`**: PaperLib's `IsLinearlyDeformedBy` with `C¹`-compatible charts. -/
theorem not_deformed {α β : TranslationStructure S₀ p₀ κ} {i : Fin m} (hi : 1 ≤ κ i)
    (h : α.IsLinearlyDeformedBy D2.val β) : False := by
  set x := p₀ i
  set c := chartAt ℂ x
  have hord : 1 ≤ ordN p₀ κ x := by
    classical
    unfold ordN
    refine hi.trans ((le_of_eq (by simp [x])).trans
      (Finset.single_le_sum (f := fun j => if p₀ j = x then κ j else 0) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)))
  obtain ⟨φ, L, a, ha, hL, hφ, hφt⟩ := prim_asymp α x
  obtain ⟨φ', L', a', ha', hL', hφ', hφt'⟩ := prim_asymp β x
  set n := ordN p₀ κ x + 1
  have heta : ∀ u v, eta β c u v = BtL (eta α c u v) := fun u v => by
    rw [eta_apply, eta_apply]
    set y := c.symm u
    set w : TangentSpace 𝓘(ℝ, ℂ) y := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm u v
    have h1 := h y w
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    simp [TranslationStructure.realCovector, D2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at e0 e1
    refine Complex.ext ?_ ?_
    · rw [BtL_apply]; simp [Bt, e0]; ring
    · rw [BtL_apply]; simp [Bt, e1]; ring
  -- the two primitives are related near the point
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.and hφ')
  have hrel : ∀ u ∈ ball (c x) r, φ' u - φ' (c x) = BtL (φ u - φ (c x)) := by
    intro u hu
    have hd : ∀ v ∈ ball (c x) r, HasFDerivAt (fun v => φ' v - BtL (φ v)) (0 : ℂ →L[ℝ] ℂ) v := by
      intro v hv
      have h1 := (hb v hv).2.sub (BtL.hasFDerivAt.comp v (hb v hv).1)
      refine h1.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w => ?_
      change eta β c v w - BtL (eta α c v w) = 0
      rw [heta, sub_self]
    have h2 := (Metric.isOpen_ball).is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball (c x) r).isPreconnected
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hd v hv).fderiv) hu (mem_ball_self hr)
    rw [map_sub]
    linear_combination h2
  have hlim : ∀ e : ℂ, a' * L' e ^ n = Bt (a * L e ^ n) := by
    intro e
    rw [← BtL_apply]
    refine tendsto_nhds_unique (hφt' e) ?_
    refine ((BtL.continuous.tendsto _).comp (hφt e)).congr' ?_
    have h2 : Tendsto (fun t : ℝ => c x + (t : ℂ) * e) (𝓝[>] 0) (𝓝 (c x)) := by
      have : Continuous fun t : ℝ => c x + (t : ℂ) * e := by fun_prop
      have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h3
    filter_upwards [h2.eventually (ball_mem_nhds _ hr)] with t ht
    have h4 := hrel _ ht
    simp only [Function.comp_apply]
    rw [h4]
    have h5 : ∀ w : ℂ, w / (t : ℂ) ^ n = ((t ^ n)⁻¹ : ℝ) • w := fun w => by
      rw [Complex.real_smul]; push_cast; rw [div_eq_inv_mul]
    rw [h5, h5, map_smul]
  have hbij : Function.Bijective (L : ℂ →ₗ[ℝ] ℂ) := by
    have hinj : Function.Injective (L : ℂ →ₗ[ℝ] ℂ) :=
      (injective_iff_map_eq_zero _).2 fun v hv => hL v hv
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let E := LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ) hbij
  refine lin_ne ((L' : ℂ →ₗ[ℝ] ℂ) ∘ₗ E.symm.toLinearMap) (n := n) (by omega) ha ha' fun z => ?_
  have h1 := hlim (E.symm z)
  have h2 : L (E.symm z) = z := E.apply_symm_apply z
  rw [h2] at h1
  exact h1

/-- **PaperLib's class `Dynamics.IsAbelianStratum g κ A` is empty as soon as there is a zero**
(`κ i ≥ 1`) -/
theorem not_paperLib_isAbelianStratum_of_zero {g : ℕ} {m : ℕ} {κ : Fin m → ℕ}
    {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} {i : Fin m} (hi : 1 ≤ κ i)
    (hS : Dynamics.IsAbelianStratum g κ A) : False := by
  obtain ⟨x₀⟩ := hS.connected_unitArea.toNonempty
  obtain ⟨S₀, i1, i2, i3, i4, i5, i6, p₀, α, -, -, hB, -⟩ := hS.surfaceModel
  obtain ⟨β, h1, -⟩ := hB D2 x₀.1
  exact not_deformed hi h1

/-- **PaperLib's class is empty in genus `g ≥ 2`** -/
theorem not_paperLib_isAbelianStratum {g : ℕ} {m : ℕ} {κ : Fin m → ℕ}
    {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} (hg : 2 ≤ g) :
    ¬ Dynamics.IsAbelianStratum g κ A := fun hS => by
  have h := hS.admissible.2.2
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, κ i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at h
    omega
  exact not_paperLib_isAbelianStratum_of_zero (Nat.one_le_iff_ne_zero.2 hi) hS

end PaperLibFalse
end RationalBilliards
