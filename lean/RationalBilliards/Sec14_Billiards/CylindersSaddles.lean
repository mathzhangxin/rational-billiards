/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylinderBoundary
import RationalBilliards.Sec14_Billiards.CylinderVectorCounting
import RationalBilliards.Strata.NaturalChartsSystole

/-!
# The number of cylinders is at most a constant times the number of saddle connections

Paper, Proposition 14.1, steps "Local finiteness" and "Integrability" (tex 5330–5342,
5407–5424): "A cylinder of circumference at most `B` can therefore be charged to a saddle connection
of length at most `B` and one of its two sides.  There is at most one cylinder on each side in that
direction … If one counts holonomies without multiplicity, the number of segments with one vector is
bounded by the number of outgoing prongs in its direction."

* `sol_of_geo`, `vel_of_sol`: regular geodesics in the natural coordinates;
* `Cylinder.exists_strip`: the band contains a strip that meets a zero on its upper boundary line;
* `cylCount_le`: `N_α(L) ≤ C · #(V(α) ∩ B̄(0, L))` with `C = m (Σ κ_i + 1)`, for every marked
  translation surface.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- **a path with flat coordinate `t v` is a geodesic with velocity `v`** -/
theorem vel_of_sol (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {v : ℂ} {t : ℝ}
    (hs : Sol 𝓛 γ (fun t => (t : ℂ) * v) t) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ∧ pathVelocity α γ t = v := by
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
  let θ : ℝ → ℂ := fun s => ((s - t : ℝ) : ℂ) * v
  have hθ0 : θ t = 0 := by simp [θ]
  have hθ : HasDerivAt θ v t := by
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

/-- **a regular geodesic with velocity `v` has flat coordinate `t v`** -/
theorem sol_of_vel (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {v : ℂ} {t : ℝ} (hc : ContinuousAt γ t)
    (hreg : γ t ∉ range p₀) (hd : ∀ᶠ s in 𝓝 t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s ∧
      pathVelocity α γ s = v) : Sol 𝓛 γ (fun t => (t : ℂ) * v) t := by
  refine ⟨hc, hreg, ?_⟩
  set c := 𝓛.c (γ t) with hcd
  obtain ⟨hcm, hco⟩ := h𝓛.2 (γ t)
  have hk : 𝓛.k (γ t) = 0 := 𝓛.k_zero _ hreg
  have h1 : ∀ᶠ s in 𝓝 t, γ s ∈ c.source ∧ c (γ s) ∈ ball (0 : ℂ) (𝓛.δ (γ t)) := by
    refine (hc.eventually (c.open_source.mem_nhds (𝓛.mem _))).and ?_
    refine ((c.continuousAt (𝓛.mem _)).comp hc).eventually (isOpen_ball.mem_nhds ?_)
    show c (γ t) ∈ _
    rw [𝓛.c_self]; exact mem_ball_self (𝓛.δ_pos _)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hd)
  have hder : ∀ s ∈ ball t ε, HasDerivAt (fun s => c (γ s) - (s : ℂ) * v) 0 s := fun s hs => by
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hb s hs
    obtain ⟨w', hw', hη⟩ := exists_vel_chart α hcm h4 h2
    have h6 := hη α.ω
    rw [formVel_ω, hco _ h3, hk, h5] at h6
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul] at h6
    have h7 : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const v
      simpa using this
    have := hw'.sub h7
    rwa [← h6, sub_self] at this
  have hconst := (convex_ball t ε).isPreconnected
  filter_upwards [ball_mem_nhds t hε] with s hs
  have h8 := isOpen_ball.is_const_of_deriv_eq_zero hconst
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hder s hs).deriv) hs (mem_ball_self hε)
  have h9 : c (γ t) = 0 := 𝓛.c_self _
  rw [h9] at h8
  linear_combination h8

theorem sol_of_geo (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {v : ℂ} (h : IsGeo α γ v) (t : ℝ) :
    Sol 𝓛 γ (fun t => (t : ℂ) * v) t :=
  sol_of_vel h𝓛 h.cont.continuousAt (h.notMem t) (Eventually.of_forall fun s => ⟨h.mdiff s,
      h.vel s⟩)

theorem geo_of_sol (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {v : ℂ}
    (h : ∀ t, Sol 𝓛 γ (fun t => (t : ℂ) * v) t) : IsGeo α γ v :=
  ⟨continuous_iff_continuousAt.2 fun t => (h t).cont, fun t => (h t).notMem,
    fun t => (vel_of_sol h𝓛 (h t)).1, fun t => (vel_of_sol h𝓛 (h t)).2⟩

/-- the horizontal lines of a strip are geodesics -/
lemma Str.line {v : ℂ} {E : ℂ → S₀} {a b : ℝ} (h : Str 𝓛 v E a b) {z : ℂ} (h1 : a < z.im)
    (h2 : z.im < b) (t : ℝ) : Sol 𝓛 (fun t : ℝ => E (z + t)) (fun t => (t : ℂ) * v) t := by
  have h3 := Sol.comp (g := fun t : ℝ => z + t) (t' := t)
    (h.sol (z + t) (by simpa using h1) (by simpa using h2)) (by fun_prop)
  exact h3.congr_coord (-(z * v)) (Eventually.of_forall fun s => by
    simp only [Function.comp_apply]; ring)

/-- **a strip lies in the union of the closed geodesics**, if one of its lines does and it is run
once -/
theorem Str.subset_core (h𝓛 : IsNatural α 𝓛) {v : ℂ} (hv : v ≠ 0) {E : ℂ → S₀} {a b : ℝ}
    (h : Str 𝓛 v E a b) {z₀ : ℂ} (h1 : a < z₀.im) (h2 : z₀.im < b)
    (hprim : ∀ t ∈ Ioo (0 : ℝ) 1, E (z₀ + t) ≠ E z₀) {z : ℂ} (h3 : a < z.im) (h4 : z.im < b) :
    E z ∈ core α v := by
  refine ⟨fun t : ℝ => E (z + t), ⟨geo_of_sol h𝓛 (h.line h3 h4), hv, fun t => ?_,
    fun t ht e => hprim t ht ?_⟩, by simp⟩
  · have := h.per (z + t) (by simpa using h3) (by simpa using h4)
    rw [← this]; congr 1; push_cast; ring
  · simp only [Complex.ofReal_zero, add_zero] at e
    refine Sol.eqOn' (𝓛 := 𝓛) (convex_strip a b).isPreconnected (t * v)
      (e₁ := fun z => E (z + t)) (e₂ := E) (Φ := fun w => w * v + t * v) (Φ₂ := fun w => w * v)
      (fun z hz => ?_) (fun z hz => h.sol z hz.1 hz.2) (fun s => rfl) (s₀ := z) ⟨h3, h4⟩ e ⟨h1, h2⟩
    have := Sol.comp (g := fun z : ℂ => z + t) (t' := z)
      (h.sol (z + t) (by simpa using hz.1) (by simpa using hz.2)) (by fun_prop)
    exact this.congr_coord 0 (Eventually.of_forall fun s => by
      simp only [Function.comp_apply]; ring)

lemma Str.continuousOn {v : ℂ} {E : ℂ → S₀} {a b : ℝ} (h : Str 𝓛 v E a b) :
    ContinuousOn E {z | a < z.im ∧ z.im < b} := fun z hz =>
  (h.sol z hz.1 hz.2).cont.continuousWithinAt

/-- a strip that lies in the core and meets a band is part of the band -/
theorem Str.subset_band {v : ℂ} {E : ℂ → S₀} {a b : ℝ} (h : Str 𝓛 v E a b) (c : Cylinder α)
    (hv : c.vec = v) (hsub : ∀ z : ℂ, a < z.im → z.im < b → E z ∈ core α v) {z₀ : ℂ}
    (h1 : a < z₀.im) (h2 : z₀.im < b) (h0 : E z₀ ∈ c.band) {z : ℂ} (h3 : a < z.im)
    (h4 : z.im < b) : E z ∈ c.band := by
  obtain ⟨-, hb⟩ := c.band_eq h0
  rw [hb, hv]
  refine ((convex_strip a b).isPreconnected.image E h.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem E (show z₀ ∈ _ from ⟨h1, h2⟩)) ?_ (mem_image_of_mem E (show z ∈ _ from ⟨h3,
        h4⟩))
  rintro _ ⟨w, hw, rfl⟩
  exact hsub w hw.1 hw.2

/-- **a cylinder contains a strip that meets a zero on its upper boundary line** -/
theorem Cylinder.exists_strip [Nonempty (Fin m)] (h𝓛 : IsNatural α 𝓛) (c : Cylinder α) :
    ∃ (E : ℂ → S₀) (a b : ℝ), a < b ∧ Str 𝓛 c.vec E a b ∧
      (∀ z : ℂ, a < z.im → z.im < b → E z ∈ c.band) ∧ ∃ t y A ρ, BadTop 𝓛 c.vec E b t y A ρ := by
  obtain ⟨x, hx⟩ := c.nonempty
  obtain ⟨⟨q, hq, hq0⟩, -⟩ := c.band_eq hx
  obtain ⟨d, hd, E₀, hE₀, hE₀q⟩ := tube (𝓛 := 𝓛) c.vec_ne (sol_of_geo h𝓛 hq.toIsGeo) hq.periodic
  obtain ⟨b, hb, E, hE, hEE, t, -, hbad⟩ := exists_top (range_nonempty p₀) c.vec_ne hE₀
    (by linarith : -d < d)
  have h0 : ∀ t : ℝ, E t = q t := fun t => by
    rw [hEE t (by simpa using hd) (by simpa using hd), hE₀q]
  refine ⟨E, -d, b, by linarith, hE, fun z h1 h2 => ?_, t, hbad⟩
  have hz₀ : (-d < (0 : ℂ).im) ∧ (0 : ℂ).im < b := by
    simp only [Complex.zero_im]; constructor <;> linarith
  have e0 : E 0 = q 0 := by simpa using h0 0
  refine hE.subset_band c rfl (fun z h1 h2 => hE.subset_core h𝓛 c.vec_ne hz₀.1 hz₀.2 ?_ h1 h2)
    hz₀.1 hz₀.2 (by rw [e0, hq0]; exact hx) h1 h2
  intro t ht
  rw [zero_add, h0, e0]
  exact hq.primitive t ht

/-- **period vectors in one direction through one point agree** -/
theorem vec_unique (h𝓛 : IsNatural α 𝓛) {v v' : ℂ} {r : ℝ} (hr : 0 < r) (hv' : v' = r * v) {x : S₀}
    (h : x ∈ core α v) (h' : x ∈ core α v') : v = v' := by
  have key : ∀ {v v' : ℂ} {r : ℝ}, 0 < r → v' = r * v → x ∈ core α v → x ∈ core α v' → 1 ≤ r := by
    rintro v v' r hr hv' ⟨q, hq, hq0⟩ ⟨q', hq', hq0'⟩
    by_contra hlt
    have h1 : EqOn q' (fun t => q (r * t)) univ := by
      refine Sol.eqOn (𝓛 := 𝓛) isPreconnected_univ (Φ := fun t : ℝ => (t : ℂ) * v')
        (fun t _ => sol_of_geo h𝓛 hq'.toIsGeo t) (fun t _ => ?_) (mem_univ 0) (by simp [hq0, hq0'])
      have h2 := Sol.comp (g := fun t : ℝ => r * t) (t' := t)
        (sol_of_geo h𝓛 hq.toIsGeo (r * t)) (by fun_prop)
      exact h2.congr_coord 0 (Eventually.of_forall fun s => by
        simp only [Function.comp_apply, hv']; push_cast; ring)
    have h3 := h1 (mem_univ 1)
    simp only [mul_one] at h3
    refine hq.primitive r ⟨hr, not_le.1 hlt⟩ ?_
    rw [← h3, hq0, ← hq0']
    have := hq'.periodic 0
    simpa using this
  have h1 := key hr hv' h h'
  have h2 := key (inv_pos.2 hr) (v := v') (v' := v) (by
    rw [hv', ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one,
      one_mul]) h' h
  have h3 : r = 1 := le_antisymm ((one_le_inv₀ hr).1 h2) h1
  rw [hv', h3, Complex.ofReal_one, one_mul]

lemma cpow_real_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hz), Complex.cpow_def_of_ne_zero hrC,
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, ← Complex.exp_add,
    Complex.ofReal_log hr.le]
  ring_nf

/-- **the charge of a cylinder** (tex 5334–5336): a saddle connection in its direction, not longer
than its circumference, with a side at its initial point -/
theorem Cylinder.exists_charge [Nonempty (Fin m)] (h𝓛 : IsNatural α 𝓛) (c : Cylinder α) :
    ∃ s ∈ Ioc (0 : ℝ) 1, (s : ℂ) * c.vec ∈ saddleHol α ∧ ∃ (i : Fin m) (B : ℂ),
      B ^ (𝓛.k (p₀ i) + 1) = -Complex.I * (c.vec / ‖c.vec‖) ∧ ∃ ε > 0, ∀ ω : ℂ, ‖ω‖ < ε →
        (ω / (c.vec / ‖c.vec‖)).im < 0 → (𝓛.c (p₀ i)).symm (B * (ω / (c.vec / ‖c.vec‖) *
          Complex.I) ^ (((𝓛.k (p₀ i) + 1 : ℕ) : ℂ)⁻¹)) ∈ c.band := by
  obtain ⟨E, a, b, hab, hE, hband, t, y, A, ρ, hbad⟩ := c.exists_strip h𝓛
  obtain ⟨s, hs, γ, hγc, hγ0, hγ1, hγ⟩ := exists_boundary_saddle c.vec_ne hE hab hbad
  obtain ⟨⟨i, rfl⟩, hA, hρ, -, hEw⟩ := hbad
  have hv := c.vec_ne
  have hvn := norm_pos_iff.2 hv
  have hvC : ((‖c.vec‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hvn.ne'
  refine ⟨s, hs, ⟨γ, hγc.continuousOn, ⟨i, hγ0.symm⟩, hγ1, fun τ hτ => (hγ τ hτ).notMem,
    mul_ne_zero (by exact_mod_cast hs.1.ne') hv, fun τ hτ => (vel_of_sol h𝓛 (hγ τ hτ)).1,
    fun τ hτ => (vel_of_sol h𝓛 (hγ τ hτ)).2⟩, i, ?_⟩
  set k := 𝓛.k (p₀ i) with hk
  set σ : ℂ := ((‖c.vec‖⁻¹ : ℝ) : ℂ) ^ (((k + 1 : ℕ) : ℂ)⁻¹) with hσ
  have hσp : σ ^ (k + 1) = ((‖c.vec‖⁻¹ : ℝ) : ℂ) :=
    Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero k)
  refine ⟨A * σ, ?_, min ρ (b - a) * ‖c.vec‖, by
    have : 0 < min ρ (b - a) := lt_min hρ (by linarith)
    positivity, fun ω hω hωi => ?_⟩
  · rw [mul_pow, hA, hσp]; push_cast; field_simp
  · set u := c.vec / ‖c.vec‖ with hu
    have hω0 : ω / u * Complex.I ≠ 0 := by
      refine mul_ne_zero (fun h => ?_) Complex.I_ne_zero
      rw [h] at hωi; simp at hωi
    have h1 : ω / c.vec = ((‖c.vec‖⁻¹ : ℝ) : ℂ) * (ω / u) := by
      rw [hu]; push_cast; field_simp
    have h2 : (ω / c.vec).im < 0 := by
      rw [h1, Complex.im_ofReal_mul]; exact mul_neg_of_pos_of_neg (by positivity) hωi
    have h3 : ‖ω / c.vec‖ < min ρ (b - a) := by
      rw [norm_div, div_lt_iff₀ hvn]; exact hω
    have h4 := hEw (ω / c.vec) h2 (h3.trans_le (min_le_left _ _))
    have h5 : A * (ω / c.vec * Complex.I) ^ (((k + 1 : ℕ) : ℂ)⁻¹) =
        A * σ * (ω / u * Complex.I) ^ (((k + 1 : ℕ) : ℂ)⁻¹) := by
      rw [h1, mul_assoc ((‖c.vec‖⁻¹ : ℝ) : ℂ), cpow_real_mul (by positivity) hω0, ← hσ, mul_assoc]
    rw [← h5, ← h4]
    have h6 := (Complex.abs_im_le_norm (ω / c.vec)).trans_lt (h3.trans_le (min_le_right _ _))
    rw [abs_lt] at h6
    exact hband _ (by rw [pt_add_im]; linarith) (by rw [pt_add_im]; linarith)

/-- finitely many roots, labelled -/
lemma exists_label (k K : ℕ) (hK : k + 1 ≤ K) (a : ℂ) :
    ∃ f : ℂ → Fin K, InjOn f {B | B ^ (k + 1) = a} := by
  classical
  have hK0 : 0 < K := by omega
  set R := (Polynomial.nthRoots (k + 1) a).toFinset with hR
  have hc : R.card ≤ K := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_nthRoots _ _).trans hK)
  have hmem : ∀ B, B ^ (k + 1) = a → B ∈ R := fun B hB => by
    rw [hR, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.succ_pos k)]; exact hB
  refine ⟨fun B => if h : B ∈ R then Fin.castLE hc (R.equivFin ⟨B, h⟩) else ⟨0, hK0⟩, ?_⟩
  intro B hB B' hB' h
  have h1 := hmem B hB
  have h2 := hmem B' hB'
  simp only [h1, h2, ↓reduceDIte] at h
  have h3 := R.equivFin.injective (Fin.castLE_injective hc h)
  exact congrArg Subtype.val h3

/-- **Charging cylinders to saddle connections** (tex 5330–5342, 5415–5424): on every marked
translation surface the number of cylinders of circumference at most `L` is at most a constant,
which depends only on the orders, times the number of holonomies of saddle connections of length at
most `L`. -/
theorem cylCount_le (hp : Function.Injective p₀) [Nonempty (Fin m)]
    (α : TranslationStructure S₀ p₀ κ) (L : ℝ) :
    cylCount α L ≤ (saddleHol α ∩ closedBall 0 L).encard * ((m * (∑ i, κ i + 1) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  set K := ∑ i, κ i + 1 with hK
  have hk : ∀ i, 𝓛.k (p₀ i) + 1 ≤ K := fun i => by
    rw [h𝓛.1, ordFun_marked hp]
    have := Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  choose s hs hsad i B hB ε hε hpt using fun c : Cylinder α => c.exists_charge h𝓛
  choose f hf using fun (i : Fin m) (a : ℂ) => exists_label (𝓛.k (p₀ i)) K (hk i) a
  let F : Cylinder α → ℂ × (Fin m × Fin K) := fun c =>
    ((s c : ℂ) * c.vec, i c, f (i c) (-Complex.I * (c.vec / ‖c.vec‖)) (B c))
  have hmap : MapsTo F {c : Cylinder α | ‖c.vec‖ ≤ L}
      ((saddleHol α ∩ closedBall 0 L) ×ˢ (univ : Set (Fin m × Fin K))) := by
    intro c hc
    refine ⟨⟨hsad c, ?_⟩, mem_univ _⟩
    rw [mem_closedBall_zero_iff]
    show ‖(s c : ℂ) * c.vec‖ ≤ L
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs c).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hs c).2).trans hc
  have hinj : InjOn F {c : Cylinder α | ‖c.vec‖ ≤ L} := by
    intro c _ c' _ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hs0 := (hs c).1
    have hs0' := (hs c').1
    have hv := norm_pos_iff.2 c.vec_ne
    have hv' := norm_pos_iff.2 c'.vec_ne
    have hsC : ((s c' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0'.ne'
    -- the same direction
    have hvv : c'.vec = ((s c / s c' : ℝ) : ℂ) * c.vec := by
      push_cast; field_simp; linear_combination -h1
    have hn : ‖c'.vec‖ = s c / s c' * ‖c.vec‖ := by
      rw [hvv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hu : c'.vec / ‖c'.vec‖ = c.vec / ‖c.vec‖ := by
      rw [hn, hvv]
      have : ((‖c.vec‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      have hsC' : ((s c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      push_cast; field_simp
    rw [← h2, hu] at h3
    have hB' := hB c'
    rw [← h2, hu] at hB'
    have h4 : B c = B c' := hf _ _ (hB c) hB' h3
    -- a common point
    set u := c.vec / ‖c.vec‖ with hud
    have hu0 : u ≠ 0 := div_ne_zero c.vec_ne (by exact_mod_cast hv.ne')
    have hun : ‖u‖ = 1 := by
      rw [hud, norm_div, Complex.norm_real, norm_norm, div_self hv.ne']
    set η := min (ε c) (ε c') / 2 with hη
    have hη0 : 0 < η := half_pos (lt_min (hε c) (hε c'))
    set ω : ℂ := -(η * Complex.I) * u with hω
    have hωn : ‖ω‖ = η := by
      rw [hω, norm_mul, hun, mul_one, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη0]
    have hωi : (ω / u).im < 0 := by
      rw [hω, mul_div_cancel_right₀ _ hu0]; simpa using hη0
    have hlt : η < min (ε c) (ε c') := half_lt_self (lt_min (hε c) (hε c'))
    have p1 := hpt c ω (by rw [hωn]; exact hlt.trans_le (min_le_left _ _)) hωi
    have p2 := hpt c' ω (by rw [hωn]; exact hlt.trans_le (min_le_right _ _)) (by rw [hu]; exact hωi)
    rw [← hud] at p1
    rw [hu, ← h2, ← h4] at p2
    obtain ⟨q1, q1'⟩ := c.band_eq p1
    obtain ⟨q2, q2'⟩ := c'.band_eq p2
    have hvec : c.vec = c'.vec := vec_unique h𝓛 (r := s c / s c') (by positivity) hvv q1 q2
    refine Cylinder.ext hvec ?_
    rw [q1', q2', hvec]
  have h1 := encard_le_encard_of_injOn hmap hinj
  rw [encard_prod, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h1
  exact h1

end Sat18Cnt
end RationalBilliards
