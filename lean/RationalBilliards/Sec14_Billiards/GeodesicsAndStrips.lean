/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.MaximalStrip
import RationalBilliards.Sec14_Billiards.StripLimits

/-!
# Comparison of closed geodesics with the lines of a strip

Paper, Proposition 14.1, step "Continuity" (tex 5375–5405).  "Every closed geodesic there is
parallel to the core, and its primitive length is the length of the new core period.  This rules
out a multiple traversal in the limit."

* `Str.line_eq`: a geodesic is a line of the strip as long as it stays in it;
* `Str.period_eq`: a closed geodesic that stays in a strip during one period has the period vector
  of the strip;
* `Str.exists_primitive`: a line of a strip is a closed geodesic run `k` times;
* `Cylinder.eq_of_mem`, `Str.subset_band'`;
* `Param`, `Cylinder.exists_center`: the maximal strip with its middle line at `im z = 0`.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

section Flat

variable {S : Type*} [TopologicalSpace S] {Z : Set S} {𝓛 : FlatLoc S Z}

/-- **a geodesic follows the lines of a strip** -/
lemma Str.line_eq [T2Space S] {u v : ℂ} {G : ℂ → S} {A B : ℝ} (hG : Str 𝓛 u G A B) (hu : u ≠ 0)
    {γ : ℝ → S} (hγ : ∀ t, Sol 𝓛 γ (fun t => (t : ℂ) * v) t) {w : ℂ} (h0 : γ 0 = G w)
    (h1 : A < w.im) (h2 : w.im < B) (h3 : A < w.im + (v / u).im) (h4 : w.im + (v / u).im < B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t = G (w + t * (v / u)) := by
  refine Sol.eqOn' (𝓛 := 𝓛) isPreconnected_Icc (-(w * u)) (fun t _ => hγ t)
    (e₂ := fun t : ℝ => G (w + t * (v / u))) (Φ₂ := fun t : ℝ => (w + t * (v / u)) * u)
    (fun s hs => ?_) (fun s => by field_simp; ring) (left_mem_Icc.2 zero_le_one) (by simp [h0]) ht
  have him : (w + s * (v / u)).im = (1 - s) * w.im + s * (w.im + (v / u).im) := by
    rw [Complex.add_im, Complex.im_ofReal_mul]; ring
  refine Sol.comp (g := fun t : ℝ => w + t * (v / u)) (t' := s) (hG.sol _ ?_ ?_) (by fun_prop)
  · rw [him]; exact (convex_Ioo A B ⟨h1, h2⟩ ⟨h3, h4⟩ (by linarith [hs.2]) hs.1 (by ring)).1
  · rw [him]; exact (convex_Ioo A B ⟨h1, h2⟩ ⟨h3, h4⟩ (by linarith [hs.2]) hs.1 (by ring)).2

/-- **a closed geodesic in a strip has the period of the strip** (tex 5400–5402) -/
theorem Str.period_eq [T2Space S] [CompactSpace S] [PreconnectedSpace S] (hZ : Z.Nonempty) {u v : ℂ}
    {G : ℂ → S} {A B : ℝ} (hG : Str 𝓛 u G A B) (hu : u ≠ 0)
    (hon : ∀ z : ℂ, A < z.im → z.im < B → Once G z)
    {γ : ℝ → S} (hγ : ∀ t, Sol 𝓛 γ (fun t => (t : ℂ) * v) t) (hper : γ 1 = γ 0)
    (hprim : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ γ 0) {w : ℂ} (h0 : γ 0 = G w)
    (h1 : A < w.im) (h2 : w.im < B) (h3 : A < w.im + (v / u).im) (h4 : w.im + (v / u).im < B)
    (hre : 0 < (v / u).re) : v = u := by
  have key := fun t (ht : t ∈ Icc (0 : ℝ) 1) => hG.line_eq hu hγ h0 h1 h2 h3 h4 ht
  have e1 : G w = G (w + v / u) := by
    have := key 1 (right_mem_Icc.2 zero_le_one)
    rw [Complex.ofReal_one, one_mul] at this
    rw [← this, hper, h0]
  obtain ⟨k, hk⟩ := hG.injective hZ hu hon h1 h2 (by rwa [Complex.add_im]) (by rwa [Complex.add_im])
    e1
  have hq : v / u = k := add_left_cancel hk
  rw [hq, Complex.intCast_re] at hre
  have hk0 : 0 < k := by exact_mod_cast hre
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 1 < k := by omega
    have hkR : (1 : ℝ) < k := by exact_mod_cast hk2
    have h5 : (k : ℝ)⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ hkR⟩
    refine hprim _ h5 ?_
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    rw [key _ ⟨h5.1.le, h5.2.le⟩, hq, h0]
    rw [show w + ((k : ℝ)⁻¹ : ℝ) * (k : ℂ) = w + 1 by push_cast; rw [inv_mul_cancel₀ hkC]]
    exact hG.per w h1 h2
  rw [hk1, Int.cast_one, div_eq_one_iff_eq hu] at hq
  exact hq

end Flat

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- **a line of a strip is a closed geodesic, possibly traversed repeatedly** (tex 5396–5399) -/
theorem Str.exists_primitive (h𝓛 : IsNatural α 𝓛) {v : ℂ} (hv : v ≠ 0) {F : ℂ → S₀} {a b : ℝ}
    (h : Str 𝓛 v F a b) {z : ℂ} (h1 : a < z.im) (h2 : z.im < b) :
    ∃ k : ℕ, 0 < k ∧ F z ∈ core α (v / k) := by
  set γ : ℝ → S₀ := fun t => F (z + t) with hγd
  have hγ : ∀ t, Sol 𝓛 γ (fun t => (t : ℂ) * v) t := fun t => h.line h1 h2 t
  have hshift : ∀ s, γ s = γ 0 → ∀ t, γ (t + s) = γ t := fun s hs t => by
    refine Sol.eqOn' (𝓛 := 𝓛) isPreconnected_univ (s * v) (e₁ := fun t => γ (t + s)) (e₂ := γ)
      (Φ := fun t : ℝ => (((t + s : ℝ)) : ℂ) * v) (Φ₂ := fun t : ℝ => (t : ℂ) * v)
      (fun t _ => Sol.comp (g := fun t : ℝ => t + s) (t' := t) (hγ (t + s)) (by fun_prop))
      (fun t _ => hγ t) (fun t => by push_cast; ring) (mem_univ 0) (by simpa using hs) (mem_univ t)
  let H : AddSubgroup ℝ :=
    { carrier := {s | γ s = γ 0}
      zero_mem' := rfl
      add_mem' := fun {s t} hs ht => (hshift t ht s).trans hs
      neg_mem' := fun {s} hs => by
        have := hshift s hs (-s)
        rw [neg_add_cancel] at this
        exact this.symm }
  have h1H : (1 : ℝ) ∈ H := by
    show F (z + (1 : ℝ)) = F (z + (0 : ℝ))
    rw [Complex.ofReal_one, Complex.ofReal_zero, add_zero]; exact h.per z h1 h2
  -- isolated
  obtain ⟨ε, hε, hd⟩ : ∃ ε > 0, Disjoint (H : Set ℝ) (Ioo 0 ε) := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hγ 0).dev
    refine ⟨ε, hε, Set.disjoint_left.2 fun s hs hs' => ?_⟩
    have h3 := hb s (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos hs'.1]; exact hs'.2)
    rw [show γ s = γ 0 from hs, 𝓛.c_self] at h3
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h3
    exact mul_ne_zero (by exact_mod_cast hs'.1.ne') hv h3.symm
  have hbot : H ≠ ⊥ := fun h => one_ne_zero (AddSubgroup.mem_bot.1 (h ▸ h1H))
  obtain ⟨s, hs⟩ := AddSubgroup.exists_isLeast_pos hbot hε hd
  have hcl := AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hs
  have h1c := h1H
  rw [← hcl, AddSubgroup.mem_zmultiples_iff] at h1c
  obtain ⟨n, hn⟩ := h1c
  have hs0 : 0 < s := hs.1.2
  rw [zsmul_eq_mul] at hn
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := pos_of_mul_pos_left (by rw [hn]; exact one_pos) hs0.le
    exact_mod_cast this
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
  have hk0 : 0 < k := by exact_mod_cast hn0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hsk : s = (k : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact_mod_cast hn)
  refine ⟨k, hk0, fun t => γ (s * t), ⟨geo_of_sol h𝓛 fun t => ?_, div_ne_zero hv hkC, fun t => ?_,
    fun t ht e => ?_⟩, by simp [hγd]⟩
  · refine (Sol.comp (g := fun t : ℝ => s * t) (t' := t) (hγ (s * t)) (by fun_prop)).congr_coord 0
      (Eventually.of_forall fun r => ?_)
    simp only [Function.comp_apply, hsk]
    push_cast; field_simp; ring
  · show γ (s * (t + 1)) = γ (s * t)
    rw [mul_add, mul_one]; exact hshift s hs.1.1 _
  · rw [mul_zero] at e
    have h5 : s ≤ s * t := hs.2 ⟨e, mul_pos hs0 ht.1⟩
    nlinarith [ht.2]

/-- the band of a cylinder, for either core vector -/
lemma Cylinder.band_eq' (c : Cylinder α) {v : ℂ} (hv : c.vec = v ∨ c.vec = -v) {x : S₀}
    (hx : x ∈ c.band) : x ∈ core α v ∧ c.band = connectedComponentIn (core α v) x := by
  have := c.band_eq hx
  rcases hv with h | h <;> rw [h] at this
  · exact this
  · rwa [core_neg] at this

lemma vec_eq_of_pm {c c' : Cylinder α} (h : c.vec = c'.vec ∨ c.vec = -c'.vec) :
    c.vec = c'.vec := by
  refine h.resolve_right fun h => ?_
  have := c.pos
  rw [h] at this
  exact not_pos_neg c'.pos this

/-- **two cylinders with a common point and the same core vector are equal** (tex 5385–5391) -/
lemma Cylinder.eq_of_mem {c c' : Cylinder α} {v : ℂ} (hv : c.vec = v ∨ c.vec = -v)
    (hv' : c'.vec = v ∨ c'.vec = -v) {x : S₀} (hx : x ∈ c.band) (hx' : x ∈ c'.band) : c = c' := by
  refine Cylinder.ext (vec_eq_of_pm ?_) ?_
  · rcases hv with h | h <;> rcases hv' with h' | h' <;> rw [h, h'] <;> simp
  · rw [(c.band_eq' hv hx).2, (c'.band_eq' hv' hx').2]

/-- a strip that lies in the core and meets a band is part of the band, for either core vector -/
theorem Str.subset_band' {v : ℂ} {E : ℂ → S₀} {a b : ℝ} (h : Str 𝓛 v E a b) (c : Cylinder α)
    (hv : c.vec = v ∨ c.vec = -v) (hsub : ∀ z : ℂ, a < z.im → z.im < b → E z ∈ core α v) {z₀ : ℂ}
    (h1 : a < z₀.im) (h2 : z₀.im < b) (h0 : E z₀ ∈ c.band) {z : ℂ} (h3 : a < z.im)
    (h4 : z.im < b) : E z ∈ c.band := by
  rw [(c.band_eq' hv h0).2]
  refine ((convex_strip a b).isPreconnected.image E h.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem E (show z₀ ∈ _ from ⟨h1, h2⟩)) ?_ (mem_image_of_mem E (show z ∈ _ from ⟨h3,
        h4⟩))
  rintro _ ⟨w, hw, rfl⟩
  exact hsub w hw.1 hw.2

/-- (D) the maximal strip of a cylinder, with middle line `im z = 0` -/
structure Param (𝓛 : FlatLoc S₀ (range p₀)) (c : Cylinder α) (E : ℂ → S₀) (h₀ : ℝ) : Prop where
  pos : 0 < h₀
  str : Str 𝓛 c.vec E (-h₀) h₀
  once : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → Once E z
  mem : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → E z ∈ c.band
  surj : ∀ x ∈ c.band, ∃ z : ℂ, -h₀ < z.im ∧ z.im < h₀ ∧ E z = x

theorem Cylinder.exists_center [Nonempty (Fin m)] (h𝓛 : IsNatural α 𝓛) (c : Cylinder α) :
    ∃ E h₀, Param 𝓛 c E h₀ := by
  obtain ⟨E, a, b, hab, hE, hon, hmem, hsur, -⟩ := c.exists_param h𝓛
  set d : ℂ := (((a + b) / 2 : ℝ) : ℂ) * Complex.I with hd
  have hdi : d.im = (a + b) / 2 := by rw [hd]; simp
  have hT := hE.translate d
  rw [hdi, show a - (a + b) / 2 = -((b - a) / 2) by ring, show b - (a + b) / 2 = (b - a)
      / 2 by ring]
    at hT
  refine ⟨fun z => E (z + d), (b - a) / 2, by linarith, hT, fun z h1 h2 t ht e => ?_,
    fun z h1 h2 => hmem _ ?_ ?_, fun x hx => ?_⟩
  · refine hon (z + d) ?_ ?_ t ht ?_
    · rw [Complex.add_im, hdi]; linarith
    · rw [Complex.add_im, hdi]; linarith
    · rw [← e]; congr 1; ring
  · rw [Complex.add_im, hdi]; linarith
  · rw [Complex.add_im, hdi]; linarith
  · obtain ⟨z, h1, h2, h3⟩ := hsur x hx
    refine ⟨z - d, ?_, ?_, by simp only [sub_add_cancel]; exact h3⟩ <;>
      rw [Complex.sub_im, hdi] <;> linarith

end Surface

end Sat18Cnt
end RationalBilliards
