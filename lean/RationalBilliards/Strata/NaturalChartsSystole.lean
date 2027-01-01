/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.DisksFromCharts
import RationalBilliards.Strata.EmbeddedDisks
import RationalBilliards.Strata.NaturalCoordinates

/-!
# The natural charts of Lemma 5.2, from the systole

Paper, proof of Lemma 5.2 (tex 1661–1668): "There are disjoint embedded cone disks of radius
`10 r_Z` at the zeros, and embedded flat disks of radius `r_Z` at distance at least `2 r_Z` from
them."

* `saddle_of_bad`: a radial path from a zero to a zero is a saddle connection;
* `natCharts_of_saddle`: if there is a marked point, `r > 0` and every saddle connection has length
  at least `50 r`, then `NatCharts α r`;
* `natCharts_of_rsys`: `NatCharts` at the scale `r_Z` wherever `r_Z > 0`.

So the first step of the proof of Lemma 5.2 is a theorem, for every point of the stratum with
positive systole; the measure and its support do not occur.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sat13

open Sat11Top Sat12Com TauCeti.RiemannSurface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

open Classical in
/-- the order of `ω` at a point: the sum of the orders of the marked points there -/
theorem order_eq_sum (α : TranslationStructure S₀ p₀ κ) (x : S₀) :
    @OneForm.order S₀ _ α.complexCharts α.ω x =
      (((∑ i, if p₀ i = x then κ i else 0 : ℕ) : ℤ) : WithTop ℤ) := by
  have hmer : ∀ y, @OneForm.MeromorphicAt S₀ _ α.complexCharts α.ω y :=
    fun y => @OneForm.HolomorphicAt.meromorphicAt S₀ _ α.complexCharts α.ω y (α.holomorphic y)
  have h1 := @OneForm.coeff_divisor S₀ _ α.complexCharts α.isRiemannSurface α.ω _ hmer x
  have h2 : @OneForm.order S₀ _ α.complexCharts α.ω x ≠ ⊤ := fun h => by
    obtain ⟨y, hy⟩ := α.ne_zero
    have h3 := (@Sat10Top.OneFormAux.order_eq_top_iff_eq_zero S₀ _ α.complexCharts
      α.isRiemannSurface α.ω _ α.holomorphic x).1 h
    exact hy (congrFun h3 y)
  rw [α.divisor_eq] at h1
  have hadd : ∀ s : Finset (Fin m), TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      (∑ i ∈ s, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (p₀ i)) x =
        ((∑ i ∈ s, if p₀ i = x then κ i else 0 : ℕ) : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add, ih,
        TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul, Finset.sum_insert hi]
      push_cast
      congr 1
      by_cases h : p₀ i = x
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [hadd] at h1
  rw [← WithTop.coe_untop₀_of_ne_top h2, ← h1]

open Classical in
/-- the order as a function -/
noncomputable def ordFun (p₀ : Fin m → S₀) (κ : Fin m → ℕ) (x : S₀) : ℕ :=
  ∑ i, if p₀ i = x then κ i else 0

omit [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma ordFun_marked (hp : Function.Injective p₀) (i : Fin m) : ordFun p₀ κ (p₀ i) = κ i := by
  unfold ordFun
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hp h)) (by simp)]
  simp

omit [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma ordFun_unmarked {x : S₀} (hx : x ∉ range p₀) : ordFun p₀ κ x = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hx ⟨i, h⟩

/-- the natural coordinates of `α` -/
def IsNatural (α : TranslationStructure S₀ p₀ κ) (𝓛 : FlatLoc S₀ (range p₀)) : Prop :=
  𝓛.k = ordFun p₀ κ ∧ ∀ x,
    𝓛.c x ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts ∧
      ∀ w ∈ ball (0 : ℂ) (𝓛.δ x),
        @OneForm.coeff S₀ _ α.complexCharts α.ω (𝓛.c x) w = (𝓛.k x + 1 : ℂ) * w ^ 𝓛.k x

theorem exists_natural (α : TranslationStructure S₀ p₀ κ) :
    ∃ 𝓛 : FlatLoc S₀ (range p₀), IsNatural α 𝓛 := by
  obtain ⟨𝓛, h1, h2⟩ := @exists_flatLoc S₀ _ α.complexCharts α.isRiemannSurface α.ω _
    α.holomorphic (range p₀) (finite_range p₀) (ordFun p₀ κ) (order_eq_sum α)
    fun x hx => ordFun_unmarked hx
  exact ⟨𝓛, h1, fun x => ⟨(h2 x).1, by rw [h1]; exact (h2 x).2⟩⟩

/-- **a radial path that joins two zeros is a saddle connection** -/
theorem saddle_of_bad {α : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) {p : S₀} (hp : p ∈ range p₀) {e : ℂ → S₀} {ζ : ℂ} (hζ : ζ ≠ 0)
    (he : Exp 𝓛 p e ‖ζ‖) (hb : Bad 𝓛 p e ζ) :
    ∃ γ, IsSaddleConnection α γ (ζ ^ (𝓛.k p + 1)) := by
  obtain ⟨y, hy, hev⟩ := hb
  have hζn := norm_pos_iff.2 hζ
  set n := 𝓛.k p with hn
  let γ : ℝ → S₀ := fun t => if t < 1 then e (ray n ζ t) else y
  have hγ : ∀ t < 1, γ =ᶠ[𝓝 t] fun t => e (ray n ζ t) := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp only [γ, show s < 1 from hs, ↓reduceIte]
  have hγ1 : γ 1 = y := by simp [γ]
  have hsol : ∀ t ∈ Ioo (0 : ℝ) 1,
      Sol 𝓛 γ (fun t => (t : ℂ) * ζ ^ (n + 1)) t := fun t ht =>
    (he.sol_ray hζ le_rfl ht).congr (hγ t ht.2)
  -- the local expression of the path
  have hloc : ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ∧
      pathVelocity α γ t = ζ ^ (n + 1) := fun t ht => by
    have hs := hsol t ht
    set c := 𝓛.c (γ t) with hc
    obtain ⟨hcm, hco⟩ := h𝓛.2 (γ t)
    have h0 : (0 : ℂ) ∈ c.target := 𝓛.ball_sub _ (mem_ball_self (𝓛.δ_pos _))
    have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ c.source :=
      hs.cont.eventually (c.open_source.mem_nhds (𝓛.mem _))
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm (0 : ℂ) := by
      have h2 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface c hcm 0 h0
      exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
        ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc c.symm 1 id 0
        (α.contMDiff_id_fromComplex (c.symm 0)) h2
    let θ : ℝ → ℂ := fun s => ((s - t : ℝ) : ℂ) * ζ ^ (n + 1)
    have hθ0 : θ t = 0 := by simp [θ]
    have hθ : HasDerivAt θ (ζ ^ (n + 1)) t := by
      have h2 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
        ((hasDerivAt_id t).sub_const t).ofReal_comp
      exact (h2.mul_const _).congr_deriv (by simp)
    have hcγ : (fun s => c (γ s)) =ᶠ[𝓝 t] θ := by
      filter_upwards [hs.dev] with s h2
      rw [h2]; simp only [θ]; push_cast; ring
    have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t := by
      have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s => c.symm (θ s)) t :=
        MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ)) t (g := c.symm) (f := θ)
          (by rw [hθ0]; exact h1.mdifferentiableAt one_ne_zero)
          hθ.differentiableAt.mdifferentiableAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hcγ, hsrc] with s h3 h4
      rw [← h3, c.left_inv h4]
    refine ⟨hmd, ?_⟩
    obtain ⟨w', hw', hη⟩ := exists_vel_chart α hcm hmd (𝓛.mem _)
    have h3 := hη α.ω
    rw [formVel_ω, 𝓛.c_self, hco 0 (mem_ball_self (𝓛.δ_pos _)), 𝓛.k_zero _ hs.notMem] at h3
    rw [h3, (hw'.congr_of_eventuallyEq hcγ.symm).unique hθ]
    simp
  refine ⟨γ, ⟨?_, ?_, ?_, fun t ht => (hsol t ht).notMem, pow_ne_zero _ hζ,
    fun t ht => (hloc t ht).1, fun t ht => (hloc t ht).2⟩⟩
  · intro t ht
    rcases ht.2.lt_or_eq with h1 | h1
    · refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt (fun t => e (ray n ζ t)) t := by
        refine ContinuousAt.comp (g := e) (he.continuousAt (mem_ball_zero_iff.2 ?_))
          (continuous_ray n ζ).continuousAt
        exact norm_ray_lt n hζ ht.1 h1
      exact h2.congr (hγ t h1).symm
    · subst h1
      obtain ⟨a, ha⟩ := hev.choice
      have h2 : Tendsto (fun τ => a τ ^ (𝓛.k y + 1)) (𝓝[<] 1) (𝓝 0) := by
        have h3 : ContinuousAt (fun τ : ℝ => ((τ - 1 : ℝ) : ℂ) * ζ ^ (n + 1)) 1 := by fun_prop
        have h4 := h3.tendsto
        simp only [sub_self, Complex.ofReal_zero, zero_mul] at h4
        exact (h4.mono_left nhdsWithin_le_nhds).congr' (ha.mono fun τ h => h.2.2.symm)
      have h5 : Tendsto γ (𝓝[<] 1) (𝓝 (γ 1)) := by
        rw [hγ1]
        refine (tendsto_center (𝓛 := 𝓛) y h2).congr' ?_
        filter_upwards [ha, self_mem_nhdsWithin] with τ h3 h4
        simp only [γ, show τ < 1 from h4, ↓reduceIte]
        exact h3.2.1.symm
      have h6 : ContinuousWithinAt γ (Iic 1) 1 := by
        rw [← insert_Iio, continuousWithinAt_insert_self]; exact h5
      exact h6.mono fun s hs => hs.2
  · have : γ 0 = p := by simp only [γ, zero_lt_one, ↓reduceIte, ray_zero, he.zero]
    rw [this]; exact hp
  · rw [hγ1]; exact hy

/-- the root of a positive number of order `k + 1` -/
noncomputable def rt (k : ℕ) (s : ℝ) : ℝ := s ^ (((k + 1 : ℕ) : ℝ)⁻¹)

lemma rt_pow (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : rt k s ^ (k + 1) = s :=
  Real.rpow_inv_natCast_pow hs (Nat.succ_ne_zero k)

lemma rt_pos (k : ℕ) {s : ℝ} (hs : 0 < s) : 0 < rt k s := Real.rpow_pos_of_pos hs _

lemma lt_rt (k : ℕ) {s : ℝ} (hs : 0 ≤ s) {w : ℂ} : ‖w‖ < rt k s ↔ ‖w‖ ^ (k + 1) < s := by
  conv_rhs => rw [← rt_pow k hs]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hs _) (Nat.succ_ne_zero k)).symm

/-- **The natural charts from a lower bound of the saddle connections** (tex 1661–1668) -/
theorem natCharts_of_saddle [Nonempty (Fin m)] (hp : Function.Injective p₀)
    (α : TranslationStructure S₀ p₀ κ) {r : ℝ} (hr : 0 < r)
    (hσ : ∀ ℓ ∈ saddleLengths α, 50 * r ≤ ℓ) : Nonempty (NatCharts α r) := by
  classical
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  have hZ : (range p₀).Nonempty := range_nonempty p₀
  have hk : ∀ i, 𝓛.k (p₀ i) = κ i := fun i => by rw [h𝓛.1, ordFun_marked hp]
  have hbad : ∀ p ∈ range p₀, ∀ R e ζ, 0 < R → Exp 𝓛 p e R → ‖ζ‖ = R → Bad 𝓛 p e ζ →
      50 * r ≤ ‖ζ‖ ^ (𝓛.k p + 1) := fun p hpZ R e ζ hR he hζ hb => by
    subst hζ
    obtain ⟨γ, hγ⟩ := saddle_of_bad h𝓛 hpZ (norm_pos_iff.1 hR) he hb
    exact (hσ _ ⟨γ, _, hγ, rfl⟩).trans (norm_pow _ _).le
  have h50 : 0 < 50 * r := by positivity
  have h25 : 0 < 25 * r := by positivity
  have h10 : 0 < 10 * r := by positivity
  have hex : ∀ i, ∃ e, Exp 𝓛 (p₀ i) e (rt (𝓛.k (p₀ i)) (50 * r)) := fun i =>
    cone_exp hbad ⟨i, rfl⟩ (rt_pos _ h50) (rt_pow _ h50.le).le
  choose f hf using hex
  have hcone : ∀ {i j : Fin m} {e e' : ℂ → S₀} {R R' : ℝ}, 0 < R → 0 < R' → Exp 𝓛 (p₀ i) e R →
      Exp 𝓛 (p₀ j) e' R' → 50 * r ≤ R ^ (𝓛.k (p₀ i) + 1) → 50 * r ≤ R' ^ (𝓛.k (p₀ j) + 1) →
      ∀ {w₁ w₂ : ℂ}, ‖w₁‖ < rt (𝓛.k (p₀ i)) (25 * r) → ‖w₂‖ < rt (𝓛.k (p₀ j)) (25 * r) →
        e w₁ = e' w₂ → p₀ i = p₀ j ∧ w₁ = w₂ := fun hR hR' he he' h1 h2 _ _ h3 h4 h5 =>
    cone_inj (mem_range_self _) (mem_range_self _) hR hR' he he' (s := 25 * r) (by linarith)
      (by linarith) ((lt_rt _ h25.le).1 h3) ((lt_rt _ h25.le).1 h4) h5
  have hfR : ∀ i, 50 * r ≤ rt (𝓛.k (p₀ i)) (50 * r) ^ (𝓛.k (p₀ i) + 1) := fun i =>
    (rt_pow _ h50.le).ge
  have hle : ∀ (k : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → rt k s ≤ rt k t := fun k s t hs hst =>
    Real.rpow_le_rpow hs hst (by positivity)
  have hC := fun i => @exists_natChart S₀ _ α.complexCharts α.isRiemannSurface α.ω (range p₀) 𝓛
    h𝓛.2 (p₀ i) (f i) _ (rt (𝓛.k (p₀ i)) (25 * r)) (hf i) (hle _ h25.le (by linarith))
    fun w hw z hz h => (hcone (rt_pos _ h50) (rt_pos _ h50) (hf i) (hf i) (hfR i) (hfR i)
      (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hz) h).2
  choose C hCm hCs hCt hCe hCω using hC
  have h1025 : ∀ i, rt (𝓛.k (p₀ i)) (10 * r) < rt (𝓛.k (p₀ i)) (25 * r) := fun i =>
    Real.rpow_lt_rpow h10.le (by linarith) (by positivity)
  have hsub : ∀ i, ball (0 : ℂ) (rt (𝓛.k (p₀ i)) (10 * r)) ⊆ ball 0 (rt (𝓛.k (p₀ i)) (25 * r)) :=
    fun i => ball_subset_ball (h1025 i).le
  have h0b : ∀ i, (0 : ℂ) ∈ ball (0 : ℂ) (rt (𝓛.k (p₀ i)) (25 * r)) := fun i =>
    mem_ball_self (rt_pos _ h25)
  -- a point of the source, seen in the developed disk
  have hback : ∀ i, ∀ y ∈ (C i).source, ‖C i y‖ < rt (𝓛.k (p₀ i)) (25 * r) ∧ f i (C i y) = y :=
    fun i y hy => by
      have h1 := (C i).map_source hy
      rw [hCt] at h1
      exact ⟨mem_ball_zero_iff.1 h1, by rw [← hCe i _ h1, (C i).left_inv hy]⟩
  have hp0s : ∀ i, p₀ i ∈ (C i).source := fun i => by
    rw [hCs]; exact ⟨0, h0b i, (hf i).zero⟩
  have hp00 : ∀ i, C i (p₀ i) = 0 := fun i => by
    have h1 : (C i).symm 0 = p₀ i := by rw [hCe i 0 (h0b i), (hf i).zero]
    rw [← h1, (C i).right_inv (by rw [hCt]; exact h0b i)]
  refine ⟨⟨C, fun i => rt (𝓛.k (p₀ i)) (10 * r), hCm, hp0s, hp00, fun i => rt_pos _ h10,
    fun i => ?_, fun i => ?_, fun i w hw => ?_, fun i j hij y hy hyR hy' hyR' => ?_,
    fun y hy => ?_⟩⟩
  · rw [← hk i]; exact rt_pow _ h10.le
  · rw [hCt]; exact closedBall_subset_ball (h1025 i)
  · rw [hCω i w (hsub i hw), hk i]
  · obtain ⟨a1, a2⟩ := hback i y hy
    obtain ⟨b1, b2⟩ := hback j y hy'
    exact hij (hp (hcone (rt_pos _ h50) (rt_pos _ h50) (hf i) (hf j) (hfR i) (hfR j) a1 b1
      (a2.trans b2.symm)).1)
  · have hyZ : y ∉ range p₀ := by
      rintro ⟨i, rfl⟩
      have h1 := hy i (hp0s i) (by rw [hp00, norm_zero]; exact rt_pos _ h10)
      rw [hp00, norm_zero, zero_pow (Nat.succ_ne_zero _)] at h1
      linarith
    obtain ⟨e, he, hinj⟩ := flat_disk (𝓛 := 𝓛) hZ hr (fun p hpZ => by
      obtain ⟨i, rfl⟩ := hpZ
      exact ⟨f i, _, rt_pos _ h50, hf i, hfR i⟩) hyZ (fun p hpZ f' R' hf' hR' w hw hwy => by
        obtain ⟨i, rfl⟩ := hpZ
        by_contra hlt
        have hlt' := not_le.1 hlt
        have h1 : ‖w‖ < rt (𝓛.k (p₀ i)) (10 * r) := (lt_rt _ h10.le).2 (by linarith)
        have h2 : ‖w‖ < rt (𝓛.k (p₀ i)) (50 * r) :=
          h1.trans_le (hle _ h10.le (by linarith))
        have h3 : f' w = f i w := (hf'.mono (min_le_left _ _)).eqOn
          ((hf i).mono (min_le_right _ _)) (mem_ball_zero_iff.2 (lt_min hw h2))
        have hwb : w ∈ ball (0 : ℂ) (rt (𝓛.k (p₀ i)) (25 * r)) :=
          mem_ball_zero_iff.2 (h1.trans (h1025 i))
        have h4 : y = (C i).symm w := by rw [hCe i w hwb, ← h3, hwy]
        have h5 : C i y = w := by rw [h4, (C i).right_inv (by rw [hCt]; exact hwb)]
        have h6 := hy i (by rw [h4]; exact (C i).map_target (by rw [hCt]; exact hwb))
          (by rw [h5]; exact h1)
        rw [h5, ← hk i] at h6
        exact hlt h6)
    obtain ⟨D, hD, hDs, hDt, hDe, hDω⟩ := @exists_natChart S₀ _ α.complexCharts α.isRiemannSurface
      α.ω (range p₀) 𝓛 h𝓛.2 y e _ r he (by linarith) hinj
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    have h1 : D.symm 0 = y := by rw [hDe 0 h0, he.zero]
    refine ⟨D, hD, ?_, ?_, hDt.ge, fun w hw => ?_⟩
    · rw [hDs]; exact ⟨0, h0, he.zero⟩
    · rw [← h1, D.right_inv (by rw [hDt]; exact h0)]
    · rw [hDω w hw, 𝓛.k_zero y hyZ]; simp

section Stratum

open Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **The natural charts at the scale `r_Z`** (tex 1661–1668), at every point of the stratum with a
positive systole -/
theorem natCharts_of_rsys (𝔐 : SurfaceModel g κ A) (x : unitAreaLocus A) (hr : 0 < rsys 𝔐 x) :
    Nonempty (NatCharts (𝔐.α x) (rsys 𝔐 x)) := by
  have hsys : 0 < 𝔐.sys (x : X) := by
    by_contra h
    have h1 : min 1 (𝔐.sys (x : X)) ≤ 0 := (min_le_right _ _).trans (not_lt.1 h)
    have h2 : rsys 𝔐 x ≤ 0 := by rw [rsys]; linarith
    linarith
  have hne : (saddleLengths (𝔐.α (x : X))).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [SurfaceModel.sys, systole, h] at hsys
  obtain ⟨_, γ, c, hγ, -⟩ := hne
  obtain ⟨i, -⟩ := hγ.left
  have : Nonempty (Fin m) := ⟨i⟩
  refine natCharts_of_saddle 𝔐.spec.1 _ hr fun ℓ hℓ => ?_
  have h1 : 𝔐.sys (x : X) ≤ ℓ := csInf_le ⟨0, by
    rintro ℓ ⟨γ, c, -, rfl⟩; exact norm_nonneg c⟩ hℓ
  have h2 : rsys 𝔐 x ≤ 𝔐.sys (x : X) / 100 := by
    rw [rsys]; have := min_le_right (1 : ℝ) (𝔐.sys (x : X)); linarith
  linarith

end Stratum

end Sat13
end RationalBilliards
