/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Developing a flat surface with cone points

Paper, proof of Lemma 5.2 (tex 1661–1668): embedded cone disks at the zeros and embedded flat
disks.  This file has the topological part.  A surface with natural coordinates (`FlatLoc`): around
`x` a chart `c x` onto a neighbourhood of `0`, in which the flat coordinate is `w ^ (k x + 1)`.

* `Sol e Φ t`: `e` is a map into the surface with flat coordinate `Φ` near `t`, off the zeros;
* `Sol.eqOn`: uniqueness of the continuation;
* `Exp`: the developed disk at a point; `exp_or_bad`: it exists up to the radius where a radial path
  meets a zero.
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sat13

/-- (D) natural coordinates of a flat surface with cone points `Z` -/
structure FlatLoc (S : Type*) [TopologicalSpace S] (Z : Set S) where
  k : S → ℕ
  δ : S → ℝ
  c : S → OpenPartialHomeomorph S ℂ
  δ_pos : ∀ x, 0 < δ x
  mem : ∀ x, x ∈ (c x).source
  c_self : ∀ x, c x x = 0
  ball_sub : ∀ x, ball 0 (δ x) ⊆ (c x).target
  k_zero : ∀ x, x ∉ Z → k x = 0
  notMem : ∀ x, ∀ w ∈ ball (0 : ℂ) (δ x), w ≠ 0 → (c x).symm w ∉ Z
  trans : ∀ x, ∀ w₀ ∈ ball (0 : ℂ) (δ x), w₀ ≠ 0 → ∀ᶠ w in 𝓝 w₀,
    c ((c x).symm w₀) ((c x).symm w) = w ^ (k x + 1) - w₀ ^ (k x + 1)

variable {S : Type*} [TopologicalSpace S] {Z : Set S} (𝓛 : FlatLoc S Z)

namespace FlatLoc

lemma symm_zero (x : S) : (𝓛.c x).symm 0 = x := by
  rw [← 𝓛.c_self x, (𝓛.c x).left_inv (𝓛.mem x)]

lemma continuousAt_symm (x : S) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (𝓛.δ x)) :
    ContinuousAt (𝓛.c x).symm w := (𝓛.c x).continuousAt_symm (𝓛.ball_sub x hw)

end FlatLoc

/-- (D) `e` has the flat coordinate `Φ` near `t`, off the zeros -/
structure Sol {T : Type*} [TopologicalSpace T] (e : T → S) (Φ : T → ℂ) (t : T) : Prop where
  cont : ContinuousAt e t
  notMem : e t ∉ Z
  dev : ∀ᶠ s in 𝓝 t, 𝓛.c (e t) (e s) = Φ s - Φ t

variable {T : Type*} [TopologicalSpace T] {e e₁ e₂ : T → S} {Φ : T → ℂ} {t : T}

variable {𝓛}

lemma Sol.comp {T' : Type*} [TopologicalSpace T'] {g : T' → T} {t' : T'} (h : Sol 𝓛 e Φ (g t'))
    (hg : ContinuousAt g t') : Sol 𝓛 (e ∘ g) (Φ ∘ g) t' :=
  ⟨h.cont.comp hg, h.notMem, hg.tendsto.eventually h.dev⟩

lemma Sol.congr_coord {Ψ : T → ℂ} (h : Sol 𝓛 e Φ t) (a : ℂ) (hΨ : ∀ᶠ s in 𝓝 t, Ψ s = Φ s + a) :
    Sol 𝓛 e Ψ t :=
  ⟨h.cont, h.notMem, by
    filter_upwards [h.dev, hΨ] with s h1 h2
    rw [h1, h2, hΨ.self_of_nhds]; ring⟩

lemma Sol.congr (h : Sol 𝓛 e₁ Φ t) (he : e₂ =ᶠ[𝓝 t] e₁) : Sol 𝓛 e₂ Φ t := by
  have h0 := he.self_of_nhds
  refine ⟨h.cont.congr he.symm, h0 ▸ h.notMem, ?_⟩
  filter_upwards [h.dev, he] with s h1 h2
  rw [h2, h0, h1]

/-- **uniqueness of the continuation** (tex 1666: "by uniqueness of geodesics") -/
theorem Sol.eqOn [T2Space S] {Ω : Set T} (hΩ : IsPreconnected Ω) (h₁ : ∀ s ∈ Ω, Sol 𝓛 e₁ Φ s)
    (h₂ : ∀ s ∈ Ω, Sol 𝓛 e₂ Φ s) {s₀ : T} (hs₀ : s₀ ∈ Ω) (h0 : e₁ s₀ = e₂ s₀) : EqOn e₁ e₂ Ω := by
  have hloc : ∀ s ∈ Ω, e₁ s = e₂ s → ∀ᶠ u in 𝓝 s, e₁ u = e₂ u := fun s hs h => by
    have a1 := (h₁ s hs).cont.tendsto.eventually ((𝓛.c (e₁ s)).open_source.mem_nhds (𝓛.mem _))
    have a2 := (h₂ s hs).cont.tendsto.eventually ((𝓛.c (e₂ s)).open_source.mem_nhds (𝓛.mem _))
    filter_upwards [a1, a2, (h₁ s hs).dev, (h₂ s hs).dev] with u b1 b2 b3 b4
    rw [← h] at b2 b4
    exact (𝓛.c (e₁ s)).injOn b1 b2 (b3.trans b4.symm)
  have key := hΩ.subset_left_of_subset_union (u := {s | ∀ᶠ u in 𝓝 s, e₁ u = e₂ u})
    (v := {s | ∀ᶠ u in 𝓝 s, e₁ u ≠ e₂ u}) isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds
    (Set.disjoint_left.2 fun s a b => b.self_of_nhds a.self_of_nhds) (fun s hs => ?_)
    ⟨s₀, hs₀, hloc s₀ hs₀ h0⟩
  · exact fun s hs => (key hs).self_of_nhds
  · by_cases h : e₁ s = e₂ s
    · exact Or.inl (hloc s hs h)
    · obtain ⟨U, V, hU, hV, hsU, hsV, hUV⟩ := t2_separation h
      refine Or.inr ?_
      filter_upwards [(h₁ s hs).cont.eventually (hU.mem_nhds hsU),
        (h₂ s hs).cont.eventually (hV.mem_nhds hsV)] with u h1 h2 h3
      exact Set.disjoint_left.1 hUV h1 (h3 ▸ h2)

/-- uniqueness, with the flat coordinates equal up to a constant -/
theorem Sol.eqOn' [T2Space S] {Ω : Set T} (hΩ : IsPreconnected Ω) {Φ₂ : T → ℂ} (a : ℂ)
    (h₁ : ∀ s ∈ Ω, Sol 𝓛 e₁ Φ s) (h₂ : ∀ s ∈ Ω, Sol 𝓛 e₂ Φ₂ s) (ha : ∀ s, Φ s = Φ₂ s + a) {s₀ : T}
    (hs₀ : s₀ ∈ Ω) (h0 : e₁ s₀ = e₂ s₀) : EqOn e₁ e₂ Ω :=
  Sol.eqOn hΩ h₁ (fun s hs => (h₂ s hs).congr_coord a (Eventually.of_forall ha)) hs₀ h0

/-- the natural chart as a solution -/
theorem Sol.chart (y : S) {b : T → ℂ} (hb : ContinuousAt b t) (hbt : b t ∈ ball (0 : ℂ) (𝓛.δ y))
    (hne : b t ≠ 0 ∨ y ∉ Z) (a : ℂ) (hΦ : ∀ᶠ s in 𝓝 t, b s ^ (𝓛.k y + 1) = Φ s + a) :
    Sol 𝓛 (fun s => (𝓛.c y).symm (b s)) Φ t := by
  have hc : ContinuousAt (fun s => (𝓛.c y).symm (b s)) t :=
    ContinuousAt.comp (g := (𝓛.c y).symm) (𝓛.continuousAt_symm y hbt) hb
  by_cases h0 : b t = 0
  · have hy : y ∉ Z := hne.resolve_left fun h => h h0
    have e0 : (𝓛.c y).symm (b t) = y := by rw [h0, 𝓛.symm_zero]
    refine ⟨hc, by rwa [e0], ?_⟩
    rw [e0]
    filter_upwards [hΦ, hb.eventually (isOpen_ball.mem_nhds hbt)] with s h1 h2
    have h3 := hΦ.self_of_nhds
    rw [h0, 𝓛.k_zero y hy] at h3
    rw [𝓛.k_zero y hy] at h1
    rw [(𝓛.c y).right_inv (𝓛.ball_sub y h2)]
    simp only [zero_add, pow_one] at h1 h3
    rw [h1, eq_sub_iff_add_eq, add_assoc, add_comm a, ← h3, add_zero]
  · refine ⟨hc, 𝓛.notMem y _ hbt h0, ?_⟩
    filter_upwards [hb.eventually (𝓛.trans y _ hbt h0), hΦ] with s h1 h2
    rw [h1, h2, hΦ.self_of_nhds]; ring

/-! ## Straight paths near a point -/

/-- a segment that starts at `1` and avoids `0` stays in the slit plane -/
lemma mem_slitPlane_of_line {u : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ s' ∈ Icc 0 s, 1 + (s' : ℂ) * u ≠ 0) :
    1 + (s : ℂ) * u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, add_zero] at h1 h2
  have hs0 : 0 < s := hs.lt_of_ne fun h0 => by rw [← h0] at h1; norm_num at h1
  have hu : u.im = 0 := (mul_eq_zero.1 h2).resolve_left hs0.ne'
  have hr : u.re < 0 := by
    by_contra hr
    have := mul_nonneg hs (not_lt.1 hr)
    linarith
  have hm : -(u.re)⁻¹ ∈ Icc 0 s := by
    refine ⟨by have := inv_lt_zero.2 hr; linarith, ?_⟩
    rw [← inv_neg, inv_le_iff_one_le_mul₀ (neg_pos.2 hr)]
    linarith
  refine h _ hm (Complex.ext ?_ ?_)
  · simp [hu, hr.ne]
  · simp [hu]

/-- **a branch of the root along a segment** that avoids `0` -/
theorem exists_root_path {a v : ℂ} (ha : a ≠ 0) (N : ℕ) (t₁ : ℝ) :
    ∃ b : ℝ → ℂ, b t₁ = a ∧ (∀ t, b t ^ (N + 1) = a ^ (N + 1) + ((t - t₁ : ℝ) : ℂ) * v) ∧
      ∀ t, t₁ ≤ t → (∀ s ∈ Icc t₁ t, a ^ (N + 1) + ((s - t₁ : ℝ) : ℂ) * v ≠ 0) →
        ContinuousAt b t := by
  set A := a ^ (N + 1) with hA
  have hA0 : A ≠ 0 := pow_ne_zero _ ha
  refine ⟨fun t => a * (1 + ((t - t₁ : ℝ) : ℂ) * (v / A)) ^ (((N + 1 : ℕ) : ℂ)⁻¹), ?_, fun t => ?_,
    fun t ht h => ?_⟩
  · simp
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ (Nat.succ_ne_zero N), ← hA]
    field_simp
  · refine continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_)
    refine mem_slitPlane_of_line (sub_nonneg.2 ht) fun s' hs' h0 => ?_
    refine h (t₁ + s') ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ ?_
    have h2 : A + ((t₁ + s' - t₁ : ℝ) : ℂ) * v = A * (1 + (s' : ℂ) * (v / A)) := by
      rw [add_sub_cancel_left]; field_simp
    rw [h2, h0, mul_zero]

/-- **a straight path that starts in a natural chart stays there** while its flat coordinate is
small and nonzero -/
theorem path_in_chart [T2Space S] (y : S) {q : ℝ → S} {a v : ℂ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (hq : ∀ t ∈ Ico t₁ t₂, Sol 𝓛 q (fun t => ((t - t₁ : ℝ) : ℂ) * v) t)
    (hqa : q t₁ = (𝓛.c y).symm a)
    (hsm : ∀ t ∈ Ico t₁ t₂, ‖a ^ (𝓛.k y + 1) + ((t - t₁ : ℝ) : ℂ) * v‖ < 𝓛.δ y ^ (𝓛.k y + 1))
    (hne : y ∉ Z ∨ ∀ t ∈ Ico t₁ t₂, a ^ (𝓛.k y + 1) + ((t - t₁ : ℝ) : ℂ) * v ≠ 0) :
    ∃ b : ℝ → ℂ, ∀ t ∈ Ico t₁ t₂, b t ∈ ball (0 : ℂ) (𝓛.δ y) ∧
      b t ^ (𝓛.k y + 1) = a ^ (𝓛.k y + 1) + ((t - t₁ : ℝ) : ℂ) * v ∧ q t = (𝓛.c y).symm (b t) := by
  have hδ := 𝓛.δ_pos y
  obtain ⟨b, hb0, hbN, hbc⟩ : ∃ b : ℝ → ℂ, b t₁ = a ∧
      (∀ t, b t ^ (𝓛.k y + 1) = a ^ (𝓛.k y + 1) + ((t - t₁ : ℝ) : ℂ) * v) ∧
      ∀ t ∈ Ico t₁ t₂, ContinuousAt b t := by
    by_cases hy : y ∈ Z
    · have h1 := hne.resolve_left fun h => h hy
      obtain ⟨b, b1, b2, b3⟩ := exists_root_path (a := a) (v := v)
        (fun h0 => h1 t₁ ⟨le_rfl, hlt⟩ (by simp [h0])) (𝓛.k y) t₁
      exact ⟨b, b1, b2, fun t ht => b3 t ht.1 fun s hs => h1 s ⟨hs.1, hs.2.trans_lt ht.2⟩⟩
    · refine ⟨fun t => a + ((t - t₁ : ℝ) : ℂ) * v, by simp, fun t => ?_, fun t _ => by fun_prop⟩
      rw [𝓛.k_zero y hy]; simp
  have hbb : ∀ t ∈ Ico t₁ t₂, b t ∈ ball (0 : ℂ) (𝓛.δ y) := fun t ht => by
    rw [mem_ball_zero_iff]
    have h1 := hsm t ht
    rw [← hbN t, norm_pow] at h1
    exact lt_of_pow_lt_pow_left₀ _ hδ.le h1
  have hE : EqOn q (fun t => (𝓛.c y).symm (b t)) (Ico t₁ t₂) := by
    refine Sol.eqOn isPreconnected_Ico hq (fun t ht => ?_) ⟨le_rfl, hlt⟩ (by rw [hqa, hb0])
    refine Sol.chart y (hbc t ht) (hbb t ht) ?_ (a ^ (𝓛.k y + 1))
      (Eventually.of_forall fun s => by rw [hbN s, add_comm])
    rcases hne with h | h
    · exact Or.inr h
    · refine Or.inl fun h0 => h t ht ?_
      rw [← hbN t, h0]; simp
  exact ⟨b, fun t ht => ⟨hbb t ht, hbN t, hE ht⟩⟩

lemma tendsto_zero_of_pow {T : Type*} {l : Filter T} {b : T → ℂ} {N : ℕ}
    (h : Tendsto (fun t => b t ^ (N + 1)) l (𝓝 0)) : Tendsto b l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ (N + 1)) (by positivity)] with t ht
  rw [dist_zero_right, norm_pow] at ht
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ _ hε.le ht

/-- the point of the chart with small flat coordinate tends to the centre -/
theorem tendsto_center (y : S) {T : Type*} {l : Filter T} {b : T → ℂ} {N : ℕ}
    (h : Tendsto (fun t => b t ^ (N + 1)) l (𝓝 0)) :
    Tendsto (fun t => (𝓛.c y).symm (b t)) l (𝓝 y) := by
  have h2 := (𝓛.continuousAt_symm y (mem_ball_self (𝓛.δ_pos y))).tendsto.comp
    (tendsto_zero_of_pow h)
  rwa [𝓛.symm_zero] at h2

/-- **a straight path cannot pass through a zero** -/
theorem ne_zero_of_path [T2Space S] {y : S} (hy : y ∈ Z) {q : ℝ → S} {a v : ℂ} {t₁ t₂ : ℝ}
    (hq : ∀ t ∈ Ico t₁ t₂, Sol 𝓛 q (fun t => ((t - t₁ : ℝ) : ℂ) * v) t)
    (hqa : q t₁ = (𝓛.c y).symm a)
    (hsm : ∀ t ∈ Ico t₁ t₂, ‖a ^ (𝓛.k y + 1) + ((t - t₁ : ℝ) : ℂ) * v‖ < 𝓛.δ y ^ (𝓛.k y + 1)) :
    ∀ t ∈ Ico t₁ t₂, a ^ (𝓛.k y + 1) + ((t - t₁ : ℝ) : ℂ) * v ≠ 0 := by
  intro t₀ ht₀ h0
  have hlt := ht₀.1.trans_lt ht₀.2
  have ha0 : a ≠ 0 := fun h => (hq t₁ ⟨le_rfl, hlt⟩).notMem (by rw [hqa, h, 𝓛.symm_zero]; exact hy)
  have ht : t₁ < t₀ := ht₀.1.lt_of_ne fun h => by
    rw [← h] at h0
    simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero] at h0
    exact pow_ne_zero _ ha0 h0
  have hav : ∀ t, a ^ (𝓛.k y + 1) + ((t - t₁ : ℝ) : ℂ) * v = ((t - t₀ : ℝ) : ℂ) * v := fun t => by
    have : a ^ (𝓛.k y + 1) = -(((t₀ - t₁ : ℝ) : ℂ) * v) := eq_neg_of_add_eq_zero_left h0
    rw [this]; push_cast; ring
  have hv : v ≠ 0 := fun h => by
    rw [h, mul_zero, add_zero] at h0; exact pow_ne_zero _ ha0 h0
  have hsub : Ico t₁ t₀ ⊆ Ico t₁ t₂ := Ico_subset_Ico_right ht₀.2.le
  obtain ⟨b, hb⟩ := path_in_chart y ht (fun t h => hq t (hsub h)) hqa
    (fun t h => hsm t (hsub h)) (Or.inr fun t h => by
      rw [hav]
      refine mul_ne_zero ?_ hv
      exact_mod_cast (sub_neg.2 h.2).ne)
  have h1 : Tendsto q (𝓝[<] t₀) (𝓝 y) := by
    have h2 : Tendsto (fun t => b t ^ (𝓛.k y + 1)) (𝓝[<] t₀) (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => ((t - t₀ : ℝ) : ℂ) * v) (𝓝[<] t₀) (𝓝 0) := by
        have h4 : ContinuousAt (fun t : ℝ => ((t - t₀ : ℝ) : ℂ) * v) t₀ := by fun_prop
        have := h4.tendsto
        simp only [sub_self, Complex.ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with t h
      rw [(hb t ⟨h.1.le, h.2⟩).2.1, hav]
    refine (tendsto_center (𝓛 := 𝓛) y h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t h
    exact (hb t ⟨h.1.le, h.2⟩).2.2.symm
  have h2 := tendsto_nhds_unique h1 ((hq t₀ ht₀).cont.tendsto.mono_left nhdsWithin_le_nhds)
  exact (hq t₀ ht₀).notMem (h2 ▸ hy)

/-! ## The developed disk -/

/-- (D) **the developed disk** of radius `R` in the root coordinate at `x`: near `0` the natural
chart, elsewhere a solution for the flat coordinate `w ^ (k x + 1)` -/
structure Exp (𝓛 : FlatLoc S Z) (x : S) (e : ℂ → S) (R : ℝ) : Prop where
  germ : ∀ᶠ w in 𝓝 (0 : ℂ), e w = (𝓛.c x).symm w
  sol : ∀ w ∈ ball (0 : ℂ) R, w ≠ 0 → Sol 𝓛 e (fun w => w ^ (𝓛.k x + 1)) w

variable {x : S} {e e₁ e₂ : ℂ → S} {R : ℝ}

lemma Exp.zero (h : Exp 𝓛 x e R) : e 0 = x := by rw [h.germ.self_of_nhds, 𝓛.symm_zero]

lemma Exp.mono (h : Exp 𝓛 x e R) {R' : ℝ} (hR : R' ≤ R) : Exp 𝓛 x e R' :=
  ⟨h.germ, fun w hw => h.sol w (ball_subset_ball hR hw)⟩

lemma exp_local (𝓛 : FlatLoc S Z) (x : S) : Exp 𝓛 x (𝓛.c x).symm (𝓛.δ x) :=
  ⟨Eventually.of_forall fun _ => rfl, fun w hw hw0 =>
    Sol.chart (b := id) x continuousAt_id hw (Or.inl hw0) 0 (by simp)⟩

/-- at a point that is not a zero the developed disk is a solution at the centre too -/
lemma Exp.sol_zero (h : Exp 𝓛 x e R) (hx : x ∉ Z) : Sol 𝓛 e (fun w => w ^ (𝓛.k x + 1)) 0 :=
  (Sol.chart (b := id) x continuousAt_id (mem_ball_self (𝓛.δ_pos x)) (Or.inr hx) 0 (by simp)).congr
    h.germ

lemma Exp.continuousAt (h : Exp 𝓛 x e R) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) : ContinuousAt e w := by
  by_cases h0 : w = 0
  · subst h0
    exact (𝓛.continuousAt_symm x (mem_ball_self (𝓛.δ_pos x))).congr
      (h.germ.mono fun _ h => h.symm)
  · exact (h.sol w hw h0).cont

theorem Exp.eqOn [T2Space S] (h₁ : Exp 𝓛 x e₁ R) (h₂ : Exp 𝓛 x e₂ R) :
    EqOn e₁ e₂ (ball (0 : ℂ) R) := by
  intro w hw
  by_cases h0 : w = 0
  · rw [h0, h₁.zero, h₂.zero]
  have hw' := mem_ball_zero_iff.1 hw
  have hc : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => (t : ℂ) * w) 0 := by fun_prop
    have := this.tendsto
    simp only [Complex.ofReal_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, h1, h2⟩ := (hI.and
    ((hc.eventually h₁.germ).and (hc.eventually h₂.germ))).exists
  have hsol : ∀ e, Exp 𝓛 x e R → ∀ t ∈ Ioc (0 : ℝ) 1,
      Sol 𝓛 (e ∘ fun t : ℝ => (t : ℂ) * w)
        ((fun w => w ^ (𝓛.k x + 1)) ∘ fun t : ℝ => (t : ℂ) * w) t := by
    intro e h t ht
    refine Sol.comp (h.sol _ ?_ (mul_ne_zero (by exact_mod_cast ht.1.ne') h0)) (by fun_prop)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw'
  have := Sol.eqOn isPreconnected_Ioc (hsol _ h₁) (hsol _ h₂) ht (h1.trans h2.symm)
    (right_mem_Ioc.2 zero_lt_one)
  simpa using this

/-- **union** of developed disks -/
theorem exp_union [T2Space S] (hR : 0 < R) (h : ∀ ρ, 0 < ρ → ρ < R → ∃ e, Exp 𝓛 x e ρ) :
    ∃ e, Exp 𝓛 x e R := by
  have : Nonempty (ℂ → S) := ⟨fun _ => x⟩
  choose! f hf using h
  let ρ : ℂ → ℝ := fun w => (‖w‖ + R) / 2
  have hρ : ∀ w ∈ ball (0 : ℂ) R, 0 < ρ w ∧ ρ w < R ∧ ‖w‖ < ρ w := fun w hw => by
    have h1 := mem_ball_zero_iff.1 hw
    have h2 := norm_nonneg w
    simp only [ρ]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have key : ∀ w₀ ∈ ball (0 : ℂ) R, (fun w => f (ρ w) w) =ᶠ[𝓝 w₀] f (ρ w₀) := fun w₀ hw₀ => by
    obtain ⟨h1, h2, h3⟩ := hρ w₀ hw₀
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3), isOpen_ball.mem_nhds hw₀]
      with w hw hw'
    obtain ⟨h4, h5, h6⟩ := hρ w hw'
    exact ((hf _ h4 h5).mono (min_le_left _ _)).eqOn ((hf _ h1 h2).mono (min_le_right _ _))
      (mem_ball_zero_iff.2 (lt_min h6 (mem_ball_zero_iff.1 hw)))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  refine ⟨fun w => f (ρ w) w, ?_, fun w hw hw0 => ?_⟩
  · filter_upwards [key 0 h0, (hf _ (hρ 0 h0).1 (hρ 0 h0).2.1).germ] with w h1 h2
    exact h1.trans h2
  · obtain ⟨h1, h2, h3⟩ := hρ w hw
    exact ((hf _ h1 h2).sol w (mem_ball_zero_iff.2 h3) hw0).congr (key w hw)

/-! ## Radial paths -/

/-- the radial path to `ζ`, parametrized by the flat length -/
noncomputable def ray (n : ℕ) (ζ : ℂ) (τ : ℝ) : ℂ := ((τ ^ (((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) * ζ

lemma ray_pow (n : ℕ) (ζ : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ray n ζ τ ^ (n + 1) = (τ : ℂ) * ζ ^ (n + 1) := by
  rw [ray, mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hτ (Nat.succ_ne_zero n)]

lemma ray_one (n : ℕ) (ζ : ℂ) : ray n ζ 1 = ζ := by simp [ray]

lemma continuous_ray (n : ℕ) (ζ : ℂ) : Continuous (ray n ζ) := by
  unfold ray
  exact (Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))).mul
    continuous_const

lemma norm_ray_lt (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    ‖ray n ζ τ‖ < ‖ζ‖ := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 hζ) (Real.rpow_lt_one h0 h1 (by positivity))

lemma ray_ne_zero (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) {τ : ℝ} (h0 : 0 < τ) : ray n ζ τ ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne') hζ

lemma Exp.sol_ray (h : Exp 𝓛 x e R) {ζ : ℂ} (hζ : ζ ≠ 0) (hR : ‖ζ‖ ≤ R) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Sol 𝓛 (e ∘ ray (𝓛.k x) ζ) (fun τ => (τ : ℂ) * ζ ^ (𝓛.k x + 1)) τ := by
  have h1 := (h.sol (ray (𝓛.k x) ζ τ)
    (mem_ball_zero_iff.2 ((norm_ray_lt _ hζ hτ.1.le hτ.2).trans_le hR))
    (ray_ne_zero _ hζ hτ.1)).comp (continuous_ray (𝓛.k x) ζ).continuousAt
  refine h1.congr_coord 0 ?_
  filter_upwards [Ioi_mem_nhds hτ.1] with s hs
  rw [add_zero, Function.comp_apply, ray_pow _ _ (le_of_lt hs)]

lemma Exp.sol_ray' (h : Exp 𝓛 x e R) {ζ : ℂ} (hζ : ζ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (hR : ‖ray (𝓛.k x) ζ τ‖ < R) :
    Sol 𝓛 (e ∘ ray (𝓛.k x) ζ) (fun τ => (τ : ℂ) * ζ ^ (𝓛.k x + 1)) τ := by
  have h1 := (h.sol (ray (𝓛.k x) ζ τ) (mem_ball_zero_iff.2 hR)
    (ray_ne_zero _ hζ hτ)).comp (continuous_ray (𝓛.k x) ζ).continuousAt
  refine h1.congr_coord 0 ?_
  filter_upwards [Ioi_mem_nhds hτ] with s hs
  rw [add_zero, Function.comp_apply, ray_pow _ _ (le_of_lt hs)]

/-- (D) the radial path to `ζ` ends in a zero -/
def Bad (𝓛 : FlatLoc S Z) (x : S) (e : ℂ → S) (ζ : ℂ) : Prop :=
  ∃ y ∈ Z, ∀ᶠ τ : ℝ in 𝓝[<] 1, ∃ a ∈ ball (0 : ℂ) (𝓛.δ y),
    e (ray (𝓛.k x) ζ τ) = (𝓛.c y).symm a ∧
      a ^ (𝓛.k y + 1) = ((τ - 1 : ℝ) : ℂ) * ζ ^ (𝓛.k x + 1)

/-- **the developed disk extends across a boundary point**, unless the radial path ends there in a
zero (compactness of the surface) -/
theorem Exp.local_ext [T2Space S] [CompactSpace S] (h : Exp 𝓛 x e R) {ζ : ℂ} (hR : 0 < R)
    (hζ : ‖ζ‖ = R) (hb : ¬ Bad 𝓛 x e ζ) : ∃ ε > 0, ∃ E : ℂ → S,
      (∀ z ∈ ball ζ ε, Sol 𝓛 E (fun w => w ^ (𝓛.k x + 1)) z) ∧
        ∀ z ∈ ball ζ ε, ‖z‖ < R → E z = e z := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ hR)
  set n := 𝓛.k x with hn
  set q : ℝ → S := e ∘ ray n ζ with hq
  have hqs : ∀ τ ∈ Ioo (0 : ℝ) 1, Sol 𝓛 q (fun τ => (τ : ℂ) * ζ ^ (n + 1)) τ := fun τ hτ =>
    h.sol_ray hζ0 hζ.le hτ
  obtain ⟨y, hy⟩ : ∃ y, MapClusterPt y (𝓝[<] (1 : ℝ)) q := exists_clusterPt_of_compactSpace _
  set N := 𝓛.k y with hN
  have hδ := 𝓛.δ_pos y
  set θ : ℝ := 𝓛.δ y ^ (N + 1) / 4 with hθ
  have hθ0 : 0 < θ := by positivity
  -- points near `y` have a small coordinate
  have hnear : ∀ η > 0, ∀ᶠ s in 𝓝 y, s ∈ (𝓛.c y).source ∧ ‖𝓛.c y s‖ < 𝓛.δ y ∧
      ‖𝓛.c y s‖ ^ (N + 1) < η := fun η hη => by
    have h1 : Tendsto (fun s => ‖𝓛.c y s‖) (𝓝 y) (𝓝 0) := by
      have := ((𝓛.c y).continuousAt (𝓛.mem y)).norm.tendsto
      rwa [𝓛.c_self, norm_zero] at this
    have h2 : Tendsto (fun s => ‖𝓛.c y s‖ ^ (N + 1)) (𝓝 y) (𝓝 0) := by
      simpa using h1.pow (N + 1)
    exact Eventually.and ((𝓛.c y).open_source.mem_nhds (𝓛.mem y))
      ((h1.eventually_lt_const hδ).and (h2.eventually_lt_const hη))
  have hlate : ∀ η > 0, ∀ᶠ τ : ℝ in 𝓝[<] 1, τ ∈ Ioo (0 : ℝ) 1 ∧
      (1 - τ) * ‖ζ ^ (n + 1)‖ < η ∧ ‖ray n ζ τ - ζ‖ < η := fun η hη => by
    have h1 : Tendsto (fun τ : ℝ => (1 - τ) * ‖ζ ^ (n + 1)‖) (𝓝[<] 1) (𝓝 0) := by
      have : ContinuousAt (fun τ : ℝ => (1 - τ) * ‖ζ ^ (n + 1)‖) 1 := by fun_prop
      have := this.tendsto
      simp only [sub_self, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun τ : ℝ => ‖ray n ζ τ - ζ‖) (𝓝[<] 1) (𝓝 0) := by
      have : ContinuousAt (fun τ : ℝ => ‖ray n ζ τ - ζ‖) 1 :=
        ((continuous_ray n ζ).sub continuous_const).norm.continuousAt
      have := this.tendsto
      rw [ray_one, sub_self, norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      ((h1.eventually_lt_const hη).and (h2.eventually_lt_const hη))
  by_cases hyZ : y ∈ Z
  · -- the path stays in the cone chart, and it must end at its centre
    exfalso
    refine hb ⟨y, hyZ, ?_⟩
    obtain ⟨τ₁, ⟨hs1, hs2, hs3⟩, ⟨ht1, ht2, -⟩⟩ :=
      ((hy.frequently (hnear θ hθ0)).and_eventually (hlate θ hθ0)).exists
    set a := 𝓛.c y (q τ₁) with ha
    have hqa : q τ₁ = (𝓛.c y).symm a := ((𝓛.c y).left_inv hs1).symm
    have hsub : Ico τ₁ 1 ⊆ Ioo 0 1 := fun t ht => ⟨ht1.1.trans_le ht.1, ht.2⟩
    have hq' : ∀ t ∈ Ico τ₁ 1, Sol 𝓛 q (fun t => ((t - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1)) t :=
      fun t ht => (hqs t (hsub ht)).congr_coord (-((τ₁ : ℂ) * ζ ^ (n + 1)))
        (Eventually.of_forall fun s => by push_cast; ring)
    have hsm : ∀ t ∈ Ico τ₁ 1,
        ‖a ^ (N + 1) + ((t - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1)‖ < 𝓛.δ y ^ (N + 1) := fun t ht => by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1),
        norm_pow a]
      have h1 : (t - τ₁) * ‖ζ ^ (n + 1)‖ ≤ (1 - τ₁) * ‖ζ ^ (n + 1)‖ := by
        gcongr; exact ht.2.le
      linarith
    have hne := ne_zero_of_path hyZ hq' hqa hsm
    obtain ⟨b, hbp⟩ := path_in_chart y ht1.2 hq' hqa hsm (Or.inr hne)
    have hend : a ^ (N + 1) + ((1 - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1) = 0 := by
      by_contra hcon
      have hpos := norm_pos_iff.2 hcon
      have h1 : Tendsto (fun t : ℝ => ‖a ^ (N + 1) + ((t - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1)‖) (𝓝[<] 1)
          (𝓝 ‖a ^ (N + 1) + ((1 - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1)‖) := by
        have : ContinuousAt
            (fun t : ℝ => ‖a ^ (N + 1) + ((t - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1)‖) 1 := by fun_prop
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨-, -, h2⟩, h3, h4⟩ := ((hy.frequently (hnear _ (half_pos hpos))).and_eventually
        ((h1.eventually_const_lt (half_lt_self hpos)).and (Ico_mem_nhdsLT ht1.2))).exists
      obtain ⟨h5, h6, h7⟩ := hbp t h4
      rw [h7, (𝓛.c y).right_inv (𝓛.ball_sub y h5), ← norm_pow, h6] at h2
      exact lt_asymm h2 h3
    filter_upwards [Ico_mem_nhdsLT ht1.2] with t ht
    obtain ⟨h5, h6, h7⟩ := hbp t ht
    refine ⟨b t, h5, h7, h6.trans ?_⟩
    rw [eq_neg_of_add_eq_zero_left hend]; push_cast; ring
  · -- a flat chart: extend by translation
    have hN0 : N = 0 := 𝓛.k_zero y hyZ
    have hcont : ContinuousAt (fun z : ℂ => ‖z ^ (n + 1) - ζ ^ (n + 1)‖) ζ := by fun_prop
    have h1 : ∀ᶠ z in 𝓝 ζ, ‖z ^ (n + 1) - ζ ^ (n + 1)‖ < θ :=
      hcont.eventually (gt_mem_nhds (by simpa using hθ0))
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1
      (h1.and (isOpen_ne.mem_nhds hζ0))
    obtain ⟨τ₁, ⟨hs1, hs2, hs3⟩, ⟨ht1, ht2, ht3⟩⟩ :=
      ((hy.frequently (hnear θ hθ0)).and_eventually (hlate (min θ ε) (lt_min hθ0 hε))).exists
    set a := 𝓛.c y (q τ₁) with ha
    have hqa : q τ₁ = (𝓛.c y).symm a := ((𝓛.c y).left_inv hs1).symm
    let b : ℂ → ℂ := fun z => a + (z ^ (n + 1) - (τ₁ : ℂ) * ζ ^ (n + 1))
    have hE : ∀ z ∈ ball ζ ε, Sol 𝓛 (fun z => (𝓛.c y).symm (b z)) (fun w => w ^ (n + 1)) z := by
      intro z hz
      refine Sol.chart y (by fun_prop) ?_ (Or.inr hyZ) (a - (τ₁ : ℂ) * ζ ^ (n + 1))
        (Eventually.of_forall fun s => by rw [← hN, hN0]; simp only [b]; ring)
      rw [mem_ball_zero_iff]
      have e1 : b z = a + (z ^ (n + 1) - ζ ^ (n + 1)) + ((1 - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1) := by
        simp only [b]; push_cast; ring
      have e2 : ‖((1 - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1)‖ < θ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht1.2])]
        exact ht2.trans_le (min_le_left _ _)
      have e3 : ‖a‖ < θ := by rw [hN0] at hs3; simpa using hs3
      have e4 : 𝓛.δ y = 4 * θ := by rw [hθ, hN0]; ring
      rw [e1, e4]
      have := norm_add₃_le (a := a) (b := z ^ (n + 1) - ζ ^ (n + 1))
        (c := ((1 - τ₁ : ℝ) : ℂ) * ζ ^ (n + 1))
      have := (hεb z hz).1
      linarith
    refine ⟨ε, hε, _, hE, fun z hz hzR => ?_⟩
    have hΩ : IsPreconnected (ball ζ ε ∩ ball 0 R) :=
      ((convex_ball ζ ε).inter (convex_ball 0 R)).isPreconnected
    refine Sol.eqOn hΩ (fun z hz => hE z hz.1) (fun z hz => h.sol z hz.2 (hεb z hz.1).2)
      (s₀ := ray n ζ τ₁) ⟨?_, ?_⟩ ?_ ⟨hz, mem_ball_zero_iff.2 hzR⟩
    · rw [mem_ball, dist_eq_norm]; exact ht3.trans_le (min_le_right _ _)
    · exact mem_ball_zero_iff.2 ((norm_ray_lt _ hζ0 ht1.1.le ht1.2).trans_le hζ.le)
    · simp only [b]
      rw [ray_pow _ _ ht1.1.le, sub_self, add_zero, ← hqa]; rfl

/-- **a larger disk**, when no radial path ends in a zero -/
theorem Exp.extend [T2Space S] [CompactSpace S] (h : Exp 𝓛 x e R) (hR : 0 < R)
    (hb : ∀ ζ, ‖ζ‖ = R → ¬ Bad 𝓛 x e ζ) : ∃ R' > R, ∃ e', Exp 𝓛 x e' R' := by
  classical
  have h1 := fun ζ : sphere (0 : ℂ) R => h.local_ext hR (mem_sphere_zero_iff_norm.1 ζ.2)
    (hb ζ (mem_sphere_zero_iff_norm.1 ζ.2))
  choose ε hε E hE hEe using h1
  obtain ⟨d, hd, hball⟩ := lebesgue_number_lemma_of_metric (c := fun ζ : sphere (0 : ℂ) R =>
    ball (ζ : ℂ) (ε ζ)) (isCompact_sphere (0 : ℂ) R) (fun ζ => isOpen_ball)
    fun ζ hζ => mem_iUnion.2 ⟨⟨ζ, hζ⟩, mem_ball_self (hε _)⟩
  have : Nonempty (sphere (0 : ℂ) R) := ⟨⟨(R : ℂ), by simp [abs_of_pos hR]⟩⟩
  choose! i hi using hball
  let F : ℂ → ℂ → S := fun ζ => E (i ζ)
  have hF : ∀ ζ, ‖ζ‖ = R → (∀ z ∈ ball ζ d, Sol 𝓛 (F ζ) (fun w => w ^ (𝓛.k x + 1)) z) ∧
      ∀ z ∈ ball ζ d, ‖z‖ < R → F ζ z = e z := fun ζ hζ => by
    have h2 := hi ζ (mem_sphere_zero_iff_norm.2 hζ)
    exact ⟨fun z hz => hE _ z (h2 hz), fun z hz => hEe _ z (h2 hz)⟩
  -- two extensions agree
  have hFF : ∀ ζ ζ₀, ‖ζ‖ = R → ‖ζ₀‖ = R → dist ζ ζ₀ < d → ∀ w ∈ ball ζ d ∩ ball ζ₀ d,
      F ζ w = F ζ₀ w := fun ζ ζ₀ hζ hζ₀ hdd w hw => by
    obtain ⟨s, hs0, hs1⟩ := exists_between (lt_min zero_lt_one (div_pos (sub_pos.2 hdd) hR))
    have hs2 : s * R < d - dist ζ ζ₀ := (lt_div_iff₀ hR).1 (hs1.trans_le (min_le_right _ _))
    have hs3 : s < 1 := hs1.trans_le (min_le_left _ _)
    set w' : ℂ := ((1 - s : ℝ) : ℂ) * ζ
    have hw'n : ‖w'‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hζ]
      nlinarith
    have hw'd : dist w' ζ = s * R := by
      rw [dist_eq_norm, show w' - ζ = ((-s : ℝ) : ℂ) * ζ by simp only [w']; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hs0, hζ]
    have a1 : w' ∈ ball ζ d := by
      rw [mem_ball, hw'd]; linarith [dist_nonneg (x := ζ) (y := ζ₀)]
    have a2 : w' ∈ ball ζ₀ d := by
      rw [mem_ball]; linarith [dist_triangle w' ζ ζ₀]
    exact Sol.eqOn ((convex_ball ζ d).inter (convex_ball ζ₀ d)).isPreconnected
      (fun z hz => (hF ζ hζ).1 z hz.1) (fun z hz => (hF ζ₀ hζ₀).1 z hz.2) ⟨a1, a2⟩
      (((hF ζ hζ).2 w' a1 hw'n).trans ((hF ζ₀ hζ₀).2 w' a2 hw'n).symm) hw
  let pr : ℂ → ℂ := fun w => ((R / ‖w‖ : ℝ) : ℂ) * w
  have hpr : ∀ w : ℂ, R ≤ ‖w‖ → ‖pr w‖ = R ∧ dist w (pr w) = ‖w‖ - R := fun w hw => by
    have hw0 : 0 < ‖w‖ := hR.trans_le hw
    constructor
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    · rw [dist_eq_norm, show w - pr w = ((1 - R / ‖w‖ : ℝ) : ℂ) * w by
        simp only [pr]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by rw [sub_nonneg, div_le_one hw0]; exact hw)]
      field_simp
  refine ⟨R + d / 4, by linarith, fun w => if ‖w‖ < R then e w else F (pr w) w, ?_,
    fun w₀ hw₀ hw₀0 => ?_⟩
  · filter_upwards [h.germ, isOpen_ball.mem_nhds (mem_ball_self hR : (0 : ℂ) ∈ ball 0 R)]
      with w h2 h3
    rw [ite_eq_left (mem_ball_zero_iff.1 h3), h2]
  · rcases lt_or_ge ‖w₀‖ R with h2 | h2
    · refine (h.sol w₀ (mem_ball_zero_iff.2 h2) hw₀0).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2)] with w h3
      rw [ite_eq_left (mem_ball_zero_iff.1 h3)]
    · obtain ⟨p1, p2⟩ := hpr w₀ h2
      have hw₀' := mem_ball_zero_iff.1 hw₀
      refine ((hF _ p1).1 w₀ (by rw [mem_ball, p2]; linarith)).congr ?_
      filter_upwards [ball_mem_nhds w₀ (by linarith : 0 < d / 8)] with w hw
      have hww := mem_ball.1 hw
      have h4 : dist w (pr w₀) < d := by linarith [dist_triangle w w₀ (pr w₀)]
      by_cases h3 : ‖w‖ < R
      · rw [ite_eq_left h3]; exact ((hF _ p1).2 w h4 h3).symm
      · rw [ite_eq_right h3]
        obtain ⟨p3, p4⟩ := hpr w (not_lt.1 h3)
        have h5 : ‖w‖ ≤ ‖w₀‖ + dist w w₀ := by
          have := norm_add_le w₀ (w - w₀)
          rwa [add_sub_cancel, ← dist_eq_norm] at this
        have h6 : dist (pr w) w = ‖w‖ - R := by rw [dist_comm]; exact p4
        refine hFF _ _ p3 p1 ?_ w ⟨by rw [mem_ball, p4]; linarith, h4⟩
        linarith [dist_triangle (pr w) w (pr w₀), dist_triangle w w₀ (pr w₀)]

/-- **the developed disk exists up to the radius where a radial path meets a zero** -/
theorem exp_or_bad [T2Space S] [CompactSpace S] (𝓛 : FlatLoc S Z) (x : S) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ e, Exp 𝓛 x e ρ) ∨ ∃ R e ζ, 0 < R ∧ R < ρ ∧ Exp 𝓛 x e R ∧ ‖ζ‖ = R ∧ Bad 𝓛 x e ζ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hno, hgood⟩ := hcon
  let A : Set ℝ := {R | 0 < R ∧ R ≤ ρ ∧ ∃ e, Exp 𝓛 x e R}
  have hA0 : min (𝓛.δ x) ρ ∈ A := ⟨lt_min (𝓛.δ_pos x) hρ, min_le_right _ _, _,
    (exp_local 𝓛 x).mono (min_le_left _ _)⟩
  have hAb : BddAbove A := ⟨ρ, fun R hR => hR.2.1⟩
  set R := sSup A with hRd
  have hR0 : 0 < R := hA0.1.trans_le (le_csSup hAb hA0)
  have hRρ : R ≤ ρ := csSup_le ⟨_, hA0⟩ fun R hR => hR.2.1
  obtain ⟨e, he⟩ : ∃ e, Exp 𝓛 x e R := exp_union hR0 fun R' h1 h2 => by
    obtain ⟨R'', h3, h4⟩ := exists_lt_of_lt_csSup ⟨_, hA0⟩ h2
    obtain ⟨-, -, e, he⟩ := h3
    exact ⟨e, he.mono h4.le⟩
  have hlt : R < ρ := hRρ.lt_of_ne fun h => hno e (h ▸ he)
  obtain ⟨R', hR', e', he'⟩ := he.extend hR0 fun ζ hζ => hgood R e ζ hR0 hlt he hζ
  have h1 : min R' ρ ∈ A := ⟨lt_min (hR0.trans hR') hρ, min_le_right _ _, e',
    he'.mono (min_le_left _ _)⟩
  exact absurd (le_csSup hAb h1) (not_le.2 (lt_min hR' hlt))

end Sat13
end RationalBilliards
