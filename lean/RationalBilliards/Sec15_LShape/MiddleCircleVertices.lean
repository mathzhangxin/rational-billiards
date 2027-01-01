/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Diagonals
import RationalBilliards.Sec15_LShape.FiniteTimeCurves
import RationalBilliards.Sec15_LShape.MiddleCircleExchange
import RationalBilliards.Sec15_LShape.CylinderToFamily

/-!
# The middle circle: its two regular vertices

"Its two fixed points cut the middle circle into halves that fold to the same diagonal"
(tex 5680–5682).  A periodic trajectory of the unfolded L that starts at a regular vertex meets the
regular vertices exactly twice in a period, at the beginning and after half a period
(`exists_half_time`, `wst_time`); the half-turn exchanges the two halves (`sym_time`).  The first
half folds to a generalized diagonal (`isDiagonal_fold`).
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem

lemma IsPer.of_eq {ι : Type*} {S : PolySystem ι} (hW : S.WellFormed) {c : ℝ → State ι}
    (h : S.IsCurve c) {L : ℝ} (hL : IsPer c L) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (he : c a = c b) : IsPer c (b - a) := by
  refine ⟨sub_pos.2 hab, fun t ht => ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_gt (a / L)
  have h1 : a < q * L := (div_lt_iff₀ hL.1).1 hq
  have h2 := h.eq_add hW ha (ha.trans hab.le) he (s := t + q * L - a) (by linarith)
  rw [show a + (t + q * L - a) = t + q * L by ring,
    show b + (t + q * L - a) = t + (b - a) + q * L by ring, hL.nat q ht,
    hL.nat q (by linarith)] at h2
  exact h2.symm

namespace Dims

variable {D : Dims} {v : ℂ}

/-- (D) the three shapes of a trajectory near a time, together -/
def Shape (D : Dims) (k k' : Fin 3) (y₁ y₂ z₁ z₂ : ℝ) : Prop :=
  (k' = k ∧ z₁ = y₁ ∧ z₂ = y₂ ∧ |y₁| < D.wd k ∧ |y₂| < D.hg k) ∨
  (k' = r k ∧ y₁ = D.wd k ∧ z₁ = -D.wd (r k) ∧ z₂ = y₂ ∧ |y₂| < D.hg k) ∨
  (k' = u k ∧ y₂ = D.hg k ∧ z₂ = -D.hg (u k) ∧ z₁ = y₁ ∧ |y₁| < D.wd k)

/-- the opposite of a shape -/
lemma Shape.opp {k k' l l' : Fin 3} {y₁ y₂ z₁ z₂ w₁ w₂ x₁ x₂ : ℝ}
    (h : D.Shape k k' y₁ y₂ z₁ z₂) (h' : D.Shape l l' w₁ w₂ x₁ x₂) (hl : l = k') (h1 : w₁ = -z₁)
    (h2 : w₂ = -z₂) : l' = k ∧ x₁ = -y₁ ∧ x₂ = -y₂ := by
  subst hl h1 h2
  rcases h with ⟨rfl, rfl, rfl, g1, g2⟩ | ⟨rfl, rfl, rfl, rfl, g2⟩ | ⟨rfl, rfl, rfl, rfl, g2⟩
  · rw [abs_lt] at g1 g2
    rcases h' with ⟨rfl, rfl, rfl, -, -⟩ | ⟨-, g3, -⟩ | ⟨-, g3, -⟩
    · exact ⟨rfl, rfl, rfl⟩
    · linarith [g1.1]
    · linarith [g2.1]
  · have b := D.wd_pos (r k)
    rw [neg_neg] at h'
    rcases h' with ⟨-, -, -, g3, -⟩ | ⟨rfl, -, rfl, rfl, -⟩ | ⟨-, -, -, -, g3⟩
    · rw [abs_of_pos b] at g3; exact absurd g3 (lt_irrefl _)
    · rw [r_r]; exact ⟨rfl, rfl, rfl⟩
    · rw [abs_of_pos b] at g3; exact absurd g3 (lt_irrefl _)
  · have b := D.hg_pos (u k)
    rw [neg_neg] at h'
    rcases h' with ⟨-, -, -, -, g3⟩ | ⟨-, -, -, -, g3⟩ | ⟨rfl, -, rfl, rfl, -⟩
    · rw [abs_of_pos b] at g3; exact absurd g3 (lt_irrefl _)
    · rw [abs_of_pos b] at g3; exact absurd g3 (lt_irrefl _)
    · rw [u_u]; exact ⟨rfl, rfl, rfl⟩

lemma Shape.lt {k k' : Fin 3} {y₁ y₂ z₁ z₂ : ℝ} (h : D.Shape k k' y₁ y₂ z₁ z₂) :
    z₁ < D.wd k' ∧ z₂ < D.hg k' := by
  rcases h with ⟨rfl, rfl, rfl, g1, g2⟩ | ⟨rfl, rfl, rfl, rfl, g2⟩ | ⟨rfl, rfl, rfl, rfl, g2⟩
  · exact ⟨(abs_lt.1 g1).2, (abs_lt.1 g2).2⟩
  · rw [D.hg_r]; exact ⟨by linarith [D.wd_pos (r k)], (abs_lt.1 g2).2⟩
  · rw [D.wd_u]; exact ⟨(abs_lt.1 g2).2, by linarith [D.hg_pos (u k)]⟩

section

variable (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0)
include hv₁ hv₂

lemma exists_shape {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) (hv : (c 0).vel = v) {t : ℝ}
    (ht : 0 < t) : ∃ k k' y₁ y₂ z₁ z₂, c t = D.ct v k' z₁ z₂ ∧ D.Near v c t k k' y₁ y₂ z₁ z₂ ∧
      D.Shape k k' y₁ y₂ z₁ z₂ := by
  rcases near_cases h hv hv₁ hv₂ ht with ⟨k, y₁, y₂, h1, h2, h3, h4⟩ | ⟨k, y₂, h1, h2, h4⟩ |
    ⟨k, y₁, h1, h2, h4⟩
  · exact ⟨_, _, _, _, _, _, h1, h4, Or.inl ⟨rfl, rfl, rfl, h2, h3⟩⟩
  · exact ⟨_, _, _, _, _, _, h1, h4, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h2⟩)⟩
  · exact ⟨_, _, _, _, _, _, h1, h4, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, h2⟩)⟩

/-- **the half-turn of a trajectory run backwards** -/
theorem refl_curve {c c' : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) (h' : D.surf.IsCurve c')
    (hv : (c 0).vel = v) (hv' : (c' 0).vel = v) {T : ℝ}
    (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), c' s = D.half (c (T - s))) {s : ℝ} (hs : 0 < s) (hsT : s < T)
    (hp : D.surf.Pt (c (T - s))) : c' s = D.half (c (T - s)) := by
  let G : Set ℝ := {s | 0 ≤ s ∧ s ≤ T ∧ ∀ r, 0 < r → r < s → D.surf.Pt (c (T - r)) →
    c' r = D.half (c (T - r))}
  have hT : 0 < T := hs.trans hsT
  have hbd : BddAbove G := ⟨T, fun s hs => hs.2.1⟩
  have hne : G.Nonempty := ⟨0, le_rfl, hT.le, fun r h1 h2 => absurd h1 (lt_asymm h2)⟩
  obtain ⟨S, hS⟩ : ∃ S, S = sSup G := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact le_csSup hbd ⟨le_rfl, hT.le, fun r h1 h2 =>
    absurd h1 (lt_asymm h2)⟩
  have hST : S ≤ T := by rw [hS]; exact csSup_le hne fun s hs => hs.2.1
  have hPS : ∀ r, 0 < r → r < S → D.surf.Pt (c (T - r)) → c' r = D.half (c (T - r)) :=
    fun r h1 h2 h3 => by
      rw [hS] at h2
      obtain ⟨s, h4, h5⟩ := exists_lt_of_lt_csSup hne h2
      exact h4.2.2 r h1 h5 h3
  have hfin : S = T := by
    by_contra hcon
    have hlt : S < T := lt_of_le_of_ne hST hcon
    have hext : ∃ ε > 0, ∀ r, 0 < r → S ≤ r → r < S + ε → D.surf.Pt (c (T - r)) →
        c' r = D.half (c (T - r)) := by
      rcases hS0.eq_or_lt with h1 | h1
      · obtain ⟨ε, h2, h3⟩ := exists_of_ev h0
        exact ⟨ε, h2, fun r h4 _ h5 _ => h3 r h4 (by linarith)⟩
      · obtain ⟨k, k', y₁, y₂, z₁, z₂, g1, g2, g3⟩ := exists_shape hv₁ hv₂ h hv (sub_pos.2 hlt)
        obtain ⟨l, l', w₁, w₂, x₁, x₂, g1', g2', g3'⟩ := exists_shape hv₁ hv₂ h' hv' h1
        obtain ⟨ε, e0, e1, e2⟩ := g2.ex
        obtain ⟨ε', e0', e1', e2'⟩ := g2'.ex
        have hm : 0 < min (min ε ε') S := lt_min (lt_min e0 e0') h1
        obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (min ε ε') S / 2 := ⟨_, rfl⟩
        have m1 := min_le_left (min ε ε') S
        have m2 := min_le_right (min ε ε') S
        have m3 := min_le_left ε ε'
        have m4 := min_le_right ε ε'
        have hρ0 : 0 < ρ := by linarith
        have k1 := e2 ρ hρ0.le (by linarith)
        have k2 := (e1' ρ hρ0 (by linarith)).1
        have k3 := hPS (S - ρ) (by linarith) (by linarith)
          (by rw [show T - (S - ρ) = T - S + ρ by ring, k1.1]
              exact (D.pt_ct _ _ _ _).2 (k1.2 hρ0))
        rw [show T - (S - ρ) = T - S + ρ by ring, k1.1, half_ct, k2] at k3
        obtain ⟨k4, k5, k6⟩ := D.ct_inj k3
        obtain ⟨k7, k8, k9⟩ := g3.opp g3' k4 (by linarith) (by linarith)
        subst k7 k8 k9
        refine ⟨min ε ε', lt_min e0 e0', fun r _ r2 r3 r4 => ?_⟩
        rcases r2.eq_or_lt with r5 | r5
        · subst r5
          rw [g1'] ; rw [g1] at r4 ⊢
          have r6 := (D.pt_ct _ _ _ _).1 r4
          rcases g3 with ⟨rfl, rfl, rfl, -, -⟩ | ⟨rfl, -, rfl, -, -⟩ | ⟨rfl, -, rfl, -, -⟩
          · rw [half_ct]
          · rw [abs_neg, abs_of_pos (D.wd_pos _)] at r6; exact absurd r6.1 (lt_irrefl _)
          · rw [abs_neg, abs_of_pos (D.hg_pos _)] at r6; exact absurd r6.2 (lt_irrefl _)
        · have r6 := (e2' (r - S) (by linarith) (by linarith)).1
          have r7 := (e1 (r - S) (by linarith) (by linarith)).1
          rw [add_sub_cancel] at r6
          rw [show T - S - (r - S) = T - r by ring] at r7
          rw [r6, r7, half_ct]
          congr 1 <;> ring
    obtain ⟨ε, h1, h2⟩ := hext
    have hm : 0 < min ε (T - S) := lt_min h1 (sub_pos.2 hlt)
    have m1 := min_le_left ε (T - S)
    have m2 := min_le_right ε (T - S)
    have h3 : S + min ε (T - S) ∈ G := by
      refine ⟨by linarith, by linarith, fun r h4 h5 h6 => ?_⟩
      rcases lt_or_ge r S with h7 | h7
      · exact hPS r h4 h7 h6
      · exact h2 r h4 h7 (by linarith) h6
    have h4 := le_csSup hbd h3
    rw [← hS] at h4
    linarith
  exact hPS s hs (by rw [hfin]; exact hsT) hp

/-- a trajectory is symmetric about a regular vertex -/
lemma germ_of_wst {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) (hv : (c 0).vel = v) {T : ℝ}
    (hT : 0 < T) {i : Fin 5} (hi : c T = D.wst v i) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c (T + s) = D.half (c (T - s)) := by
  obtain ⟨k, k', y₁, y₂, z₁, z₂, g1, g2, g3⟩ := exists_shape hv₁ hv₂ h hv hT
  obtain ⟨ε, e0, e1, e2⟩ := g2.ex
  rw [g1] at hi
  obtain ⟨h1, h2, h3⟩ := D.ct_inj hi
  have key : k' = k ∧ z₁ = -y₁ ∧ z₂ = -y₂ := by
    rcases D.w_cases i with ⟨h4, h5⟩ | ⟨-, h4, h5, h6⟩ | ⟨-, h4, h5, h6⟩
    · rw [h4] at h2; rw [h5] at h3
      rcases g3 with ⟨rfl, rfl, rfl, -, -⟩ | ⟨rfl, -, g4, -, -⟩ | ⟨rfl, -, g4, -, -⟩
      · rw [h2, h3, neg_zero]; exact ⟨rfl, rfl, rfl⟩
      · linarith [D.wd_pos (r k)]
      · linarith [D.hg_pos (u k)]
    · rw [h4] at h1; rw [h5] at h2; rw [h6] at h3
      rcases g3 with ⟨rfl, rfl, rfl, -, g4⟩ | ⟨rfl, -, g4, -, -⟩ | ⟨rfl, g4, g5, g6, -⟩
      · rw [h3, h1, abs_neg, abs_of_pos (D.hg_pos 1)] at g4; exact absurd g4 (lt_irrefl _)
      · linarith [D.wd_pos (r k)]
      · have h7 : ∀ k : Fin 3, u k = 1 → k = 1 := by decide
        obtain rfl := h7 k h1
        refine ⟨rfl, by linarith, ?_⟩
        rw [g5, g4]; rfl
    · rw [h4] at h1; rw [h5] at h2; rw [h6] at h3
      rcases g3 with ⟨rfl, rfl, rfl, g4, -⟩ | ⟨rfl, g4, g5, g6, -⟩ | ⟨rfl, -, g4, -, -⟩
      · rw [h2, h1, abs_neg, abs_of_pos (D.wd_pos 2)] at g4; exact absurd g4 (lt_irrefl _)
      · have h7 : ∀ k : Fin 3, r k = 2 → k = 2 := by decide
        obtain rfl := h7 k h1
        refine ⟨rfl, ?_, by linarith⟩
        rw [g5, g4]; rfl
      · linarith [D.hg_pos (u k)]
  obtain ⟨rfl, h5, h6⟩ := key
  filter_upwards [ev_of_lt e0] with s hs
  rw [(e2 s hs.1.le hs.2).1, (e1 s hs.1 hs.2).1, half_ct, h5, h6]
  congr 1 <;> ring

/-- a centre of symmetry is a regular vertex -/
lemma wst_of_germ {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) (hv : (c 0).vel = v) {T : ℝ}
    (hT : 0 < T) (hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), D.surf.Pt (c (T - s)) →
      c (T + s) = D.half (c (T - s))) : ∃ i, c T = D.wst v i := by
  obtain ⟨k, k', y₁, y₂, z₁, z₂, g1, g2, g3⟩ := exists_shape hv₁ hv₂ h hv hT
  obtain ⟨ε, e0, e1, e2⟩ := g2.ex
  obtain ⟨s, hs, hs'⟩ := (hs.and (ev_of_lt e0)).exists
  have k1 := e1 s hs'.1 hs'.2
  have k2 := hs (by rw [k1.1]; exact (D.pt_ct _ _ _ _).2 k1.2)
  rw [(e2 s hs'.1.le hs'.2).1, k1.1, half_ct] at k2
  obtain ⟨k3, k4, k5⟩ := D.ct_inj k2
  rw [g1]
  rcases g3 with ⟨rfl, rfl, rfl, -, -⟩ | ⟨rfl, g4, rfl, rfl, -⟩ | ⟨rfl, g4, rfl, rfl, -⟩
  · have h1 : z₁ = 0 := by linarith
    have h2 : z₂ = 0 := by linarith
    refine ⟨![0, 1, 4] k', ?_⟩
    rw [h1, h2]; fin_cases k' <;> rfl
  · have h7 : ∀ k : Fin 3, r k = k → k = 2 := by decide
    obtain rfl := h7 k k3
    have h2 : z₂ = 0 := by linarith
    exact ⟨3, by rw [h2]; rfl⟩
  · have h7 : ∀ k : Fin 3, u k = k → k = 1 := by decide
    obtain rfl := h7 k k3
    have h2 : z₁ = 0 := by linarith
    exact ⟨2, by rw [h2]; rfl⟩

lemma wst_of_wp {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) (hv : (c 0).vel = v) {T : ℝ}
    (hT : 0 < T) (hw : D.Wp v (c T)) : ∃ i, c T = D.wst v i := by
  obtain ⟨k, k', y₁, y₂, z₁, z₂, g1, -, g3⟩ := exists_shape hv₁ hv₂ h hv hT
  obtain ⟨l, x₁, x₂, h1, h2⟩ := hw
  rw [g1] at h1 ⊢
  obtain ⟨rfl, rfl, rfl⟩ := D.ct_inj h1
  obtain ⟨g4, g5⟩ := g3.lt
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, h2, rfl⟩ | ⟨rfl, h2, rfl⟩
  · exact ⟨![0, 1, 4] k', by fin_cases k' <;> rfl⟩
  · rcases (abs_eq (D.wd_pos 2).le).1 h2 with h3 | h3
    · linarith
    · exact ⟨3, by rw [h3]; rfl⟩
  · rcases (abs_eq (D.hg_pos 1).le).1 h2 with h3 | h3
    · linarith
    · exact ⟨2, by rw [h3]; rfl⟩

/-! ### A periodic trajectory from a regular vertex -/

variable {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) {i : Fin 5} (hi : c 0 = D.wst v i)
  {L : ℝ} (hL : IsLeast {L | IsPer c L} L)
include h hi hL

omit hv₁ hv₂ h hL in
lemma vel_wst : (c 0).vel = v := by rw [hi]; rfl

/-- the half-turn exchanges the two halves -/
lemma sym_time {s : ℝ} (hs : 0 < s) (hsL : s < L) (hp : D.surf.Pt (c (L - s))) :
    c s = D.half (c (L - s)) := by
  have hv := vel_wst hi
  have h1 : c L = D.wst v i := by
    have := hL.1.2 0 le_rfl
    rw [zero_add] at this
    rw [this, hi]
  refine refl_curve hv₁ hv₂ h h hv hv ?_ hs hsL hp
  filter_upwards [germ_of_wst hv₁ hv₂ h hv hL.1.1 h1, self_mem_nhdsWithin] with s h2 h3
  rw [← h2, add_comm, hL.1.2 s (le_of_lt h3)]

/-- after half a period the trajectory is at a regular vertex -/
theorem exists_half_time : ∃ j, c (L / 2) = D.wst v j := by
  have hL0 := hL.1.1
  refine wst_of_germ hv₁ hv₂ h (vel_wst hi) (half_pos hL0) ?_
  filter_upwards [ev_of_lt (half_pos hL0)] with s hs hp
  have h1 := sym_time hv₁ hv₂ h hi hL (s := L / 2 + s) (by linarith [hs.1]) (by linarith [hs.2])
    (by rwa [show L - (L / 2 + s) = L / 2 - s by ring])
  rwa [show L - (L / 2 + s) = L / 2 - s by ring] at h1

/-- there are no other regular vertices in the period -/
theorem wst_time {t : ℝ} (ht : 0 < t) (htL : t < L) {j : Fin 5} (hj : c t = D.wst v j) :
    t = L / 2 := by
  have hW := D.isTranslationSurface.wellFormed
  have hv := vel_wst hi
  have hg := germ_of_wst hv₁ hv₂ h hv ht hj
  have hv' : (c (t + 0)).vel = v := by rw [add_zero, hj]; rfl
  obtain ⟨ε, h1, h2⟩ := h.start
  have hm : 0 < min ε t := lt_min h1 ht
  have m1 := min_le_left ε t
  have m2 := min_le_right ε t
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min ε t / 2 := ⟨_, rfl⟩
  have hp := (h2 ρ (by linarith) (by linarith)).2
  have h3 := refl_curve hv₁ hv₂ h (h.shift ht.le) hv hv' hg (s := t - ρ) (by linarith)
    (by linarith) (by rwa [show t - (t - ρ) = ρ by ring])
  have h4 := sym_time hv₁ hv₂ h hi hL (s := L - ρ) (by linarith) (by linarith)
    (by rwa [show L - (L - ρ) = ρ by ring])
  rw [show t - (t - ρ) = ρ by ring, show t + (t - ρ) = 2 * t - ρ by ring] at h3
  rw [show L - (L - ρ) = ρ by ring, ← h3] at h4
  rcases lt_trichotomy (2 * t) L with h5 | h5 | h5
  · have := hL.2 (IsPer.of_eq hW h hL.1 (a := 2 * t - ρ) (b := L - ρ) (by linarith) (by linarith)
      h4.symm)
    linarith
  · linarith
  · have := hL.2 (IsPer.of_eq hW h hL.1 (a := L - ρ) (b := 2 * t - ρ) (by linarith) (by linarith)
      h4)
    linarith

omit hv₁ hv₂ in
/-- the two regular vertices are different -/
lemma ne_half {j : Fin 5} (hj : c (L / 2) = D.wst v j) : i ≠ j := by
  rintro rfl
  have hL0 := hL.1.1
  have := hL.2 (IsPer.of_eq D.isTranslationSurface.wellFormed h hL.1 (a := 0) (b := L / 2) le_rfl
    (by linarith) (by rw [hi, hj]))
  linarith

end

/-! ### Folding the first half -/

/-- (D) the convex corner number `i` of the table -/
noncomputable def cr (D : Dims) (i : Fin 5) : ℂ :=
  ⟨D.c₁ (kk i) + e₁ (kk i) * |D.w₁ i|, D.c₂ (kk i) + e₂ (kk i) * |D.w₂ i|⟩

/-- (D) the direction into the table at the corner `i`, parallel to `v` up to sign changes -/
noncomputable def dir (D : Dims) (v : ℂ) (i : Fin 5) : ℂ :=
  ⟨e₁ (kk i) * sg (D.w₁ i) * |v.re|, e₂ (kk i) * sg (D.w₂ i) * |v.im|⟩

lemma fold_wst (i : Fin 5) : D.fold (D.wst v i) = ⟨(), D.cr i, D.dir v i⟩ := D.fold_ct _ _ _ _

lemma cr_val : D.cr 0 = ⟨0, 0⟩ ∧ D.cr 1 = ⟨D.a₀ + D.a₁, 0⟩ ∧ D.cr 2 = ⟨D.a₀ + D.a₁, D.b₀⟩ ∧
    D.cr 3 = ⟨D.a₀, D.b₀ + D.b₁⟩ ∧ D.cr 4 = ⟨0, D.b₀ + D.b₁⟩ := by
  have z : |(0 : ℝ)| = 0 := abs_zero
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_,
    Complex.ext ?_ ?_⟩
  · show 0 + 1 * |(0 : ℝ)| = 0; rw [z]; ring
  · show 0 + 1 * |(0 : ℝ)| = 0; rw [z]; ring
  · show D.a₀ + D.a₁ + -1 * |(0 : ℝ)| = _; rw [z]; ring
  · show 0 + 1 * |(0 : ℝ)| = 0; rw [z]; ring
  · show D.a₀ + D.a₁ + -1 * |(0 : ℝ)| = _; rw [z]; ring
  · show 0 + 1 * |-D.b₀| = D.b₀; rw [abs_neg, abs_of_pos D.hb₀]; ring
  · show 0 + 1 * |-D.a₀| = D.a₀; rw [abs_neg, abs_of_pos D.ha₀]; ring
  · show D.b₀ + D.b₁ + -1 * |(0 : ℝ)| = _; rw [z]; ring
  · show 0 + 1 * |(0 : ℝ)| = 0; rw [z]; ring
  · show D.b₀ + D.b₁ + -1 * |(0 : ℝ)| = _; rw [z]; ring

lemma cr_not_mem (i : Fin 5) : D.cr i ∉ D.tab.carrier := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  obtain ⟨h0, h1, h2, h3, h4⟩ := D.cr_val
  fin_cases i
  · show D.cr 0 ∉ _
    rw [h0, D.mem_tab]; rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
  · show D.cr 1 ∉ _
    rw [h1, D.mem_tab]; rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
  · show D.cr 2 ∉ _
    rw [h2, D.mem_tab]; rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
  · show D.cr 3 ∉ _
    rw [h3, D.mem_tab]; rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith
  · show D.cr 4 ∉ _
    rw [h4, D.mem_tab]; rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;> linarith

lemma dir_norm (hv : ‖v‖ = 1) (i : Fin 5) : ‖D.dir v i‖ = 1 := by
  have h3 : ∀ k, e₁ k * e₁ k = 1 ∧ e₂ k * e₂ k = 1 := fun k => by
    fin_cases k <;> constructor <;> norm_num [e₁, e₂]
  have h4 : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv, one_pow]
  unfold dir
  rw [Complex.norm_def, Real.sqrt_eq_one, ← h4, Complex.normSq_mk, Complex.normSq_apply]
  have s1 := sg_sq (D.w₁ i)
  have s2 := sg_sq (D.w₂ i)
  linear_combination (sg (D.w₁ i) * sg (D.w₁ i) * (|v.re| * |v.re|)) * (h3 (kk i)).1 +
    (|v.re| * |v.re|) * s1 + abs_mul_abs_self v.re +
    (sg (D.w₂ i) * sg (D.w₂ i) * (|v.im| * |v.im|)) * (h3 (kk i)).2 +
    (|v.im| * |v.im|) * s2 + abs_mul_abs_self v.im

lemma fold_vel {A : State (Fin 3)} (hA : ‖A.vel‖ = 1) : ‖(D.fold A).vel‖ = 1 := by
  obtain ⟨y₁, y₂, h1⟩ := D.exists_ct A
  rw [h1, fold_ct]
  show ‖(⟨_, _⟩ : ℂ)‖ = 1
  have h3 : ∀ k, e₁ k * e₁ k = 1 ∧ e₂ k * e₂ k = 1 := fun k => by
    fin_cases k <;> constructor <;> norm_num [e₁, e₂]
  have h4 : Complex.normSq A.vel = 1 := by rw [Complex.normSq_eq_norm_sq, hA, one_pow]
  rw [Complex.norm_def, Real.sqrt_eq_one, ← h4, Complex.normSq_mk, Complex.normSq_apply]
  linear_combination (sg y₁ * sg y₁ * (|A.vel.re| * |A.vel.re|)) * (h3 A.piece).1 +
    (|A.vel.re| * |A.vel.re|) * sg_sq y₁ + abs_mul_abs_self A.vel.re +
    (sg y₂ * sg y₂ * (|A.vel.im| * |A.vel.im|)) * (h3 A.piece).2 +
    (|A.vel.im| * |A.vel.im|) * sg_sq y₂ + abs_mul_abs_self A.vel.im

/-- **the first half of the middle circle folds to a generalized diagonal** whose length is the
length of the circle -/
theorem isDiagonal_fold (hQ : D.tab.IsPolygonalDomain) (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0)
    (hv : ‖v‖ = 1) {c : ℝ → State (Fin 3)} (h : D.surf.IsCurve c) {i : Fin 5}
    (hi : c 0 = D.wst v i) {L : ℝ} (hL : IsLeast {L | IsPer c L} L) {j : Fin 5}
    (hj : c (L / 2) = D.wst v j) : D.tab.IsDiagonal (D.cr i) (D.cr j) (D.dir v i) L := by
  have hW := hQ.billiard_wellFormed
  have hL0 := hL.1.1
  have hv0 := vel_wst hi
  have hS := D.isTranslationSurface
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  set C : ℝ → State Unit := fun s => D.fold (c (s / 2)) with hC
  have hC0 : C 0 = ⟨(), D.cr i, D.dir v i⟩ := by
    show D.fold (c (0 / 2)) = _
    rw [zero_div, hi, fold_wst]
  have hst := fold_start h hv0 hv₁ hv₂
  have hT : D.tab.billiard.TCurve C L := by
    refine ⟨hL0, fun t ht _ => fold_vel (h.vel _ (by linarith)), hst, fun t ht htL => ?_⟩
    have := fold_pt h hv0 hv₁ hv₂ (half_pos ht) fun hw => by
      obtain ⟨l, hl⟩ := wst_of_wp hv₁ hv₂ h hv0 (half_pos ht) hw
      have := wst_time hv₁ hv₂ h hi hL (half_pos ht) (by linarith) hl
      linarith
    rwa [mul_div_cancel₀ t (two_ne_zero)] at this
  -- the end
  have hshift := h.shift (half_pos hL0).le
  have hvj : (c (L / 2 + 0)).vel = v := by rw [add_zero, hj]; rfl
  obtain ⟨ε₁, h1, h2⟩ := fold_start hshift hvj hv₁ hv₂
  obtain ⟨ε₂, h3, h4⟩ := h.after (half_pos hL0).le
  obtain ⟨ε₃, h5, -, h6⟩ := near_abs (D.w₁ j)
  obtain ⟨ε₄, h7, -, h8⟩ := near_abs (D.w₂ j)
  obtain ⟨ε, e0, e1⟩ := exists_of_ev ((((ev_of_lt h1).and (ev_of_lt h3)).and
    ((ev_of_lt (div_pos h5 a1)).and (ev_of_lt (div_pos h7 a2)))).and (ev_of_lt hL0))
  have hend : ∀ s, 0 < s → s < ε →
      C (L - s) = (⟨(), D.cr j, -D.dir v j⟩ : State Unit).fwd (-s) ∧
        D.tab.billiard.Pt (C (L - s)) := fun s hs hs' => by
    obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5⟩ := e1 s hs hs'
    have k3' := (lt_div_iff₀ a1).1 k3.2
    have k4' := (lt_div_iff₀ a2).1 k4.2
    have g1 := h4 (s / 2) (by linarith) (by linarith [k2.2])
    have g2 := sym_time hv₁ hv₂ h hi hL (s := (L - s) / 2) (by linarith [k5.2]) (by linarith)
      (by rw [show L - (L - s) / 2 = L / 2 + s / 2 by ring]; exact g1.2)
    rw [show L - (L - s) / 2 = L / 2 + s / 2 by ring] at g2
    have g3 := h2 s hs k1.2
    rw [zero_div, add_zero, hj, fold_wst] at g3
    have g4 : c (L / 2 + s / 2) = D.ct v (kk j) (D.w₁ j + |v.re| * s) (D.w₂ j + |v.im| * s) := by
      rw [g1.1, hj]; unfold wst; rw [ct_fwd]; congr 1 <;> ring
    have g5 : C (L - s) = (D.fold (c (L / 2 + s / 2))).rev := by
      show D.fold (c ((L - s) / 2)) = _
      rw [g2, g4, half_ct, fold_neg]
      · exact (h6 _ (by positivity) (by linarith)).2.2 (by positivity)
      · exact (h8 _ (by positivity) (by linarith)).2.2 (by positivity)
    rw [g5]
    refine ⟨?_, g3.2.1, Finset.notMem_empty _⟩
    rw [g3.1]
    refine State.ext rfl ?_ rfl
    show D.cr j + s • D.dir v j = D.cr j + (-s) • -D.dir v j
    rw [neg_smul, smul_neg, neg_neg]
  obtain ⟨n, l1, l2, l3⟩ := hT.last hW e0 hend
  obtain ⟨-, l4, l5⟩ := l1 n le_rfl
  have l6 : D.tab.billiard.hitTime (C (D.tab.billiard.times C n)) =
      L - D.tab.billiard.times C n := by
    refine le_antisymm ?_ (by linarith)
    by_contra hlt
    have l7 := mem_piece_of_lt_hitTime (C (D.tab.billiard.times C n)) (sub_pos.2 l5)
      (not_le.1 hlt)
    have l8 := congrArg State.pos l3
    have l9 : (C (D.tab.billiard.times C n)).pos + (L - D.tab.billiard.times C n) •
      (C (D.tab.billiard.times C n)).vel = D.cr j := l8
    rw [l9] at l7
    exact D.cr_not_mem j l7
  refine ⟨dir_norm hv i, ?_, n, C (D.tab.billiard.times C n), ?_, ?_, ?_⟩
  · obtain ⟨ε, k1, k2⟩ := hst
    filter_upwards [ev_of_lt k1] with s hs
    have k3 := k2 s hs.1 hs.2
    rw [k3.1, zero_div, hi, fold_wst] at k3
    exact k3.2.1
  · rw [← hC0]; exact (l1 n le_rfl).1
  · rw [hitPoint_eq, l6]
    exact congrArg State.pos l3
  · have hsum : ∀ m ≤ n + 1, D.tab.billiard.times C m = ∑ l ∈ Finset.range m,
        D.tab.billiard.segLength (D.tab.billiard.orbit ⟨(), D.cr i, D.dir v i⟩ l) := fun m => by
      induction m with
      | zero => intro _; simp [times]
      | succ m ih =>
        intro hm
        obtain ⟨k1, k2, k3⟩ := l1 m (by omega)
        rw [Finset.sum_range_succ, ← ih (by omega), ← hC0, k1]
        show _ + _ = _ + _ * ‖_‖
        rw [hT.vel _ k2 k3, mul_one]
    rw [← hsum (n + 1) le_rfl]
    show L = D.tab.billiard.times C n + _
    rw [l6]; ring

end Dims
end PolySystem
end RationalBilliards
