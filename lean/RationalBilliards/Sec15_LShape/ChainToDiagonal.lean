/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.DiagonalsCount

/-!
# Lemma 15.4: a closed chain through the rectangles gives a generalized diagonal

`exists_diag_of_seq`: a periodic exchange sequence of the L-shaped surface, with the displacement
`2 T v` over one period, gives a generalized diagonal of the table between two different convex
corners, parallel to `v` up to sign changes, of length at most `T` (the middle circle of the
cylinder, Lemma 15.2, tex 5679–5688).
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem
namespace Dims

variable {D : Dims} {v : ℂ}

open Classical in
/-- (D) the displacement of the centre of the rectangle in one step, twice the true size -/
noncomputable def ds (D : Dims) (v : ℂ) (p : Fin 3 × ℝ) : ℝ × ℝ :=
  if p.2 < D.th v p.1 then (D.wd p.1 + D.wd (r p.1), 0) else (0, D.hg p.1 + D.hg (u p.1))

/-- (D) the displacement of `n` steps -/
noncomputable def dsp (D : Dims) (v : ℂ) (p : ℕ → Fin 3 × ℝ) (n : ℕ) : ℝ × ℝ :=
  ∑ j ∈ Finset.range n, D.ds v (p j)

lemma dsp_shift {p : ℕ → Fin 3 × ℝ} {P : ℕ} (hp : ∀ j, p (j + P) = p j) (l : ℕ) :
    D.dsp v (fun j => p (j + l)) P = D.dsp v p P := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← ih]
    unfold dsp
    have h1 := Finset.sum_range_succ (fun j => D.ds v (p (j + l))) P
    have h2 := Finset.sum_range_succ' (fun j => D.ds v (p (j + l))) P
    rw [h1] at h2
    have h3 : p (P + l) = p (0 + l) := by rw [add_comm P l, hp, zero_add]
    rw [h3] at h2
    have h4 := add_right_cancel h2
    rw [h4]
    exact Finset.sum_congr rfl fun j _ => by
      show D.ds v (p (j + (l + 1))) = _
      rw [show j + (l + 1) = j + 1 + l by ring]

section

variable (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0)
include hv₁ hv₂

/-- the time of a curve along a sequence -/
lemma time_of_seq {p : ℕ → Fin 3 × ℝ} (hp : ∀ j, D.Nxt v (p j) (p (j + 1)))
    (hb : ∀ j, |(p j).2| < D.bd v (p j).1) {c : ℝ → State (Fin 3)} (hc : D.surf.IsCurve c)
    {y₁ y₂ : ℝ} (h0 : c 0 = D.ct v (p 0).1 y₁ y₂) (h1 : -D.wd (p 0).1 ≤ y₁)
    (h1' : y₁ < D.wd (p 0).1) (h2 : -D.hg (p 0).1 ≤ y₂) (h2' : y₂ < D.hg (p 0).1)
    (h3 : |v.re| * y₂ - |v.im| * y₁ = (p 0).2) (n : ℕ) :
    ∃ z₁ z₂, c (D.surf.times c n) = D.ct v (p n).1 z₁ z₂ ∧ -D.wd (p n).1 ≤ z₁ ∧ z₁ < D.wd (p n).1 ∧
      -D.hg (p n).1 ≤ z₂ ∧ z₂ < D.hg (p n).1 ∧ |v.re| * z₂ - |v.im| * z₁ = (p n).2 ∧
      z₁ + (D.dsp v p n).1 = y₁ + 2 * |v.re| * D.surf.times c n ∧
      z₂ + (D.dsp v p n).2 = y₂ + 2 * |v.im| * D.surf.times c n := by
  have hW := D.isTranslationSurface.wellFormed
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  induction n with
  | zero => exact ⟨y₁, y₂, h0, h1, h1', h2, h2', h3, by simp [dsp, times], by simp [dsp, times]⟩
  | succ n ih =>
    obtain ⟨z₁, z₂, g0, g1, g1', g2, g2', g3, g4, g5⟩ := ih
    have k0 : D.surf.times c (n + 1) = D.surf.times c n +
      D.surf.hitTime (c (D.surf.times c n)) := rfl
    have k1 := (hc.leg hW (hc.times_nonneg hW n)).2.2.2
    rw [← k0, g0] at k1
    rw [g0] at k0
    have k2 : D.dsp v p (n + 1) = D.dsp v p n + D.ds v (p n) := Finset.sum_range_succ _ _
    have k3 := ((hp n).bound (hb n)).1
    rcases hp n with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩
    · have hlt : |v.re| * z₂ - |v.im| * z₁ < |v.re| * D.hg (p n).1 - |v.im| * D.wd (p n).1 := by
        rw [g3]; exact m1
      rw [step_H hv₁ hv₂ g1 g1' g2 hlt] at k1
      have k1 := (Option.some.inj k1).symm
      have hT : 0 < (D.wd (p n).1 - z₁) / (2 * |v.re|) := div_pos (by linarith) (by positivity)
      have e1 : z₁ + 2 * |v.re| * ((D.wd (p n).1 - z₁) / (2 * |v.re|)) = D.wd (p n).1 := by
        field_simp; ring
      have e2 : z₂ + 2 * |v.im| * ((D.wd (p n).1 - z₁) / (2 * |v.re|)) =
          z₂ + |v.im| * (D.wd (p n).1 - z₁) / |v.re| := by field_simp
      have e3 : z₂ + |v.im| * (D.wd (p n).1 - z₁) / |v.re| < D.hg (p n).1 := by
        rw [← lt_sub_iff_add_lt', div_lt_iff₀ a1]; linarith
      have e4 : 0 < |v.im| * (D.wd (p n).1 - z₁) / |v.re| := div_pos (mul_pos a2 (by linarith)) a1
      rw [hitTime_ct hv₁ hv₂ g1 g2 hT e1.le (by rw [e2]; exact e3.le) (Or.inl e1)] at k0
      have hw := D.wd_pos (r (p n).1)
      refine ⟨-D.wd (p (n + 1)).1, z₂ + |v.im| * (D.wd (p n).1 - z₁) / |v.re|, by rw [k1, m2],
        le_rfl, by rw [m2]; linarith, by rw [m2, D.hg_r]; linarith, by rw [m2, D.hg_r]; exact e3,
        ?_, ?_, ?_⟩
      · rw [m2, m3, ← g3]; field_simp; ring
      · rw [k2, k0, m2]
        unfold ds; rw [ite_eq_left m1, Prod.fst_add]
        linear_combination g4 - e1
      · rw [k2, k0]
        unfold ds; rw [ite_eq_left m1, Prod.snd_add]
        dsimp only
        linear_combination g5 - e2
    · have hlt : |v.re| * D.hg (p n).1 - |v.im| * D.wd (p n).1 < |v.re| * z₂ - |v.im| * z₁ := by
        rw [g3]; exact m1
      rw [step_V hv₁ hv₂ g1 g2 g2' hlt] at k1
      have k1 := (Option.some.inj k1).symm
      have hT : 0 < (D.hg (p n).1 - z₂) / (2 * |v.im|) := div_pos (by linarith) (by positivity)
      have e1 : z₂ + 2 * |v.im| * ((D.hg (p n).1 - z₂) / (2 * |v.im|)) = D.hg (p n).1 := by
        field_simp; ring
      have e2 : z₁ + 2 * |v.re| * ((D.hg (p n).1 - z₂) / (2 * |v.im|)) =
          z₁ + |v.re| * (D.hg (p n).1 - z₂) / |v.im| := by field_simp
      have e3 : z₁ + |v.re| * (D.hg (p n).1 - z₂) / |v.im| < D.wd (p n).1 := by
        rw [← lt_sub_iff_add_lt', div_lt_iff₀ a2]; linarith
      have e4 : 0 < |v.re| * (D.hg (p n).1 - z₂) / |v.im| := div_pos (mul_pos a1 (by linarith)) a2
      rw [hitTime_ct hv₁ hv₂ g1 g2 hT (by rw [e2]; exact e3.le) e1.le (Or.inr e1)] at k0
      have hw := D.hg_pos (u (p n).1)
      have m1' : ¬ (p n).2 < D.th v (p n).1 := lt_asymm m1
      refine ⟨z₁ + |v.re| * (D.hg (p n).1 - z₂) / |v.im|, -D.hg (p (n + 1)).1, by rw [k1, m2],
        by rw [m2, D.wd_u]; linarith, by rw [m2, D.wd_u]; exact e3, le_rfl, by rw [m2]; linarith,
        ?_, ?_, ?_⟩
      · rw [m2, m3, ← g3]; field_simp; ring
      · rw [k2, k0]
        unfold ds; rw [ite_eq_right m1', Prod.fst_add]
        dsimp only
        linear_combination g4 - e2
      · rw [k2, k0, m2]
        unfold ds; rw [ite_eq_right m1', Prod.snd_add]
        linear_combination g5 - e1

/-- the period of the middle circle is at most the time of the sequence -/
lemma per_of_seq {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) {i : Fin 5} (h0 : p 0 = D.wl v i)
    {c : ℝ → State (Fin 3)} (hc : D.surf.IsCurve c) (hi : c 0 = D.wst v i)
    (hL : ∃ L, IsPer c L) {T : ℝ}
    (hT : D.dsp v p P = (2 * |v.re| * T, 2 * |v.im| * T)) : IsPer c T := by
  have hW := D.isTranslationSurface.wellFormed
  have a1 := abs_pos.2 hv₁
  obtain ⟨y₁, y₂, w0, w1, w2, w3, w4, w5⟩ := on_wst (D := D) hv₁ hv₂ i
  rw [← hi, ← h0] at w0
  rw [← h0] at w1 w2 w3 w4 w5
  have h1 := orbit_en hv₁ hv₂ h.nxt (h.bd 0) w1 w2 w3 w4 w5
  rw [← w0] at h1
  have h2 : ∀ j, c (D.surf.times c (j + 1)) = D.en v (p (j + 1)).1 (p (j + 1)).2 := fun j => by
    have := (h1 j).2
    rw [hc.orbit_eq hW] at this
    exact Option.some.inj this
  obtain ⟨z₁, z₂, g0, -, -, -, -, -, g4, -⟩ :=
    time_of_seq hv₁ hv₂ h.nxt h.bd hc w0 w1 w2 w3 w4 w5 1
  obtain ⟨x₁, x₂, k0, -, -, -, -, -, k4, -⟩ :=
    time_of_seq hv₁ hv₂ h.nxt h.bd hc w0 w1 w2 w3 w4 w5 (P + 1)
  have e1 : c (D.surf.times c (P + 1)) = c (D.surf.times c 1) := by
    rw [h2 P, h2 0, show P + 1 = 0 + 1 + P by ring, h.per]
  rw [g0, k0] at e1
  obtain ⟨-, e2, -⟩ := D.ct_inj e1
  have e3 : D.dsp v p (P + 1) = D.dsp v p 1 + D.dsp v p P := by
    have := dsp_shift (D := D) (v := v) h.per 1
    rw [← this]
    unfold dsp
    rw [add_comm P 1, Finset.sum_range_add]
    simp only [add_comm 1]
  rw [e3, hT, e2, Prod.fst_add] at k4
  dsimp only at k4
  have e4 : D.surf.times c (P + 1) - D.surf.times c 1 = T := by
    have : 2 * |v.re| * (D.surf.times c (P + 1) - D.surf.times c 1 - T) = 0 := by
      linear_combination g4 - k4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  have hmono := hc.times_strictMono hW
  have hpos : 0 < T := by rw [← e4]; exact sub_pos.2 (hmono (by have := h.pos; omega))
  have h3 : c (D.surf.times c (P + 1)) = c (D.surf.times c 1) := by
    rw [h2 P, h2 0, show P + 1 = 0 + 1 + P by ring, h.per]
  obtain ⟨L, hL⟩ := hL
  refine ⟨hpos, fun t ht => ?_⟩
  have t1 : 0 ≤ D.surf.times c 1 := hc.times_nonneg hW 1
  obtain ⟨q, hq⟩ := exists_nat_gt (D.surf.times c 1 / L)
  have h5 : D.surf.times c 1 < q * L := (div_lt_iff₀ hL.1).1 hq
  rw [← hL.nat q ht, ← hL.nat q (add_nonneg ht hpos.le)]
  have h6 := hc.eq_add hW (hc.times_nonneg hW (P + 1)) t1 h3
    (s := t + q * L - D.surf.times c 1) (by linarith)
  rw [add_sub_cancel] at h6
  rw [← h6, ← e4]
  congr 1; ring

/-- the middle sequence of a sequence: the same rectangles, through a regular vertex -/
lemma exists_middle_seq {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) :
    ∃ (s : ℕ → Fin 3 × ℝ) (i : Fin 5), D.Seq v s P ∧ s 0 = D.wl v i ∧
      D.dsp v s P = D.dsp v p P := by
  obtain ⟨hn, hp, hb, hper⟩ := h
  obtain ⟨q, hqper, hq, hqb, hqp, hth, m, hm⟩ := exists_reversed hn hper hp hb
  have hP : D.Seq v p P := ⟨hn, hp, hb, hper⟩
  have hQ : D.Seq v q P := ⟨hn, hq, hqb, hqper⟩
  let s : ℕ → Fin 3 × ℝ := fun j => ((p j).1, ((p j).2 + (q j).2) / 2)
  have hS : D.Seq v s P := by
    refine ⟨hn, fun j => ?_, fun j => ?_, fun j => by simp only [s]; rw [hper, hqper]⟩
    · have e0 := hqp j
      have e1 := hqp (j + 1)
      rcases hp j with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases hq j with ⟨a', b', c'⟩ | ⟨a', b', c'⟩
      · rw [e0] at a' c'
        refine Or.inl ⟨by show (_ + _) / 2 < D.th v (p j).1; linarith, b, ?_⟩
        show ((p (j + 1)).2 + (q (j + 1)).2) / 2 = _
        rw [c, c']; ring
      · rw [b, b', e0] at e1; exact absurd e1.symm (ru_ne _)
      · rw [b, b', e0] at e1; exact absurd e1 (ru_ne _)
      · rw [e0] at a' c'
        refine Or.inr ⟨by show D.th v (p j).1 < (_ + _) / 2; linarith, b, ?_⟩
        show ((p (j + 1)).2 + (q (j + 1)).2) / 2 = _
        rw [c, c']; ring
    · have e1 := abs_lt.1 (hb j)
      have e2 := hqb j
      rw [hqp] at e2
      have e2 := abs_lt.1 e2
      show |((p j).2 + (q j).2) / 2| < D.bd v (p j).1
      rw [abs_lt]; constructor <;> linarith
  have hds : ∀ j, D.ds v (s j) = D.ds v (p j) := fun j => by
    have e0 := hqp j
    have e1 : (s j).2 < D.th v (s j).1 ↔ (p j).2 < D.th v (p j).1 := by
      show ((p j).2 + (q j).2) / 2 < D.th v (p j).1 ↔ _
      rcases hp j with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · have := (hth j).1 a
        rw [e0] at this
        exact ⟨fun _ => a, fun _ => by linarith⟩
      · have h1 : ¬ (p j).2 < D.th v (p j).1 := lt_asymm a
        have h2 := mt (hth j).2 h1
        rw [e0] at h2
        exact ⟨fun h => absurd h (by linarith), fun h => absurd h h1⟩
    unfold ds
    exact if_congr e1 rfl rfl
  have hm0 : q 0 = ng (p m) := hP.sym hQ (i₀ := m) (j₀ := 0) hm (Q := 0) (by omega)
  have hsm : s m = ng (s 0) := by
    refine Prod.ext ?_ ?_
    · show (p m).1 = (p 0).1
      rw [← hqp, hm]
    · show ((p m).2 + (q m).2) / 2 = -(((p 0).2 + (q 0).2) / 2)
      rw [hm, hm0]; simp only [ng]; ring
  obtain ⟨l, i, hl⟩ := exists_wx hv₁ hv₂ hS hsm
  refine ⟨fun j => s (j + l), i, hS.shift l, by show s (0 + l) = _; rw [zero_add]; exact hl, ?_⟩
  rw [dsp_shift hS.per]
  exact Finset.sum_congr rfl fun j _ => hds j

/-- **a closed sequence gives a generalized diagonal** -/
theorem exists_diag_of_seq (hQ : D.tab.IsPolygonalDomain) (hg : Gn v) (hv : ‖v‖ = 1)
    {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) {T : ℝ}
    (hT : D.dsp v p P = (2 * |v.re| * T, 2 * |v.im| * T)) :
    ∃ i j L, i < j ∧ L ≤ T ∧ D.tab.IsDiagonal (D.cr i) (D.cr j) (D.dir v i) L := by
  have hS := D.isTranslationSurface
  obtain ⟨s, i, hs, h0, hd⟩ := exists_middle_seq hv₁ hv₂ h
  obtain ⟨c, h2, h3, L₀, hL₀⟩ := exists_wcurve hv₁ hv₂ hv hs h0
  have h4 := h2.isLeast hS.wellFormed hL₀
  obtain ⟨j, hj⟩ := exists_half_time hv₁ hv₂ h2 h3 h4
  have hM : D.MC v i j _ c := ⟨hg, hv, h2, h3, h4, hj⟩
  have h5 : D.surf.primLength (c 0) ≤ T :=
    h4.2 (per_of_seq hv₁ hv₂ hs h0 h2 h3 ⟨L₀, hL₀⟩ (hd.trans hT))
  rcases lt_trichotomy i j with h9 | h9 | h9
  · exact ⟨i, j, _, h9, h5, isDiagonal_fold hQ hv₁ hv₂ hv h2 h3 h4 hj⟩
  · exact absurd h9 hM.ne
  · have hM' := hM.swap
    exact ⟨j, i, _, h9, h5, isDiagonal_fold hQ hv₁ hv₂ hv hM'.curve hM'.zero hM'.least hM'.half⟩

end

end Dims
end PolySystem
end RationalBilliards
