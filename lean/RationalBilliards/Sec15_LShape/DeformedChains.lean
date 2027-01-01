/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.TrajectoriesPersist
import RationalBilliards.Sec15_LShape.ChainToDiagonal

/-!
# Lemma 15.4: closed chains of the deformed table

`exists_genDiag`: a closed chain of rectangles with the class `C` along a line in the direction
`ζ = hol C x`, for sizes `x = (w, p, h, k)`, gives a nonaxial generalized diagonal of the table with
these proportions, in the direction of `ζ` (up to sign changes, in the normalized table), whose
length is at most the length of `ζ` in the normalized table.
-/

open Set Filter Topology Relation

namespace RationalBilliards
namespace Sq

open PolySystem PolySystem.Dims

/-- (D) admissible sizes of an L -/
structure Pos4 (x : Fin 4 → ℝ) : Prop where
  h1 : 0 < x 1
  h01 : x 1 < x 0
  h2 : 0 < x 2
  h3 : 0 < x 3

/-- (D) the parameters of the table with the sizes `x` -/
noncomputable def pz (x : Fin 4 → ℝ) : ℝ × ℝ := (x 1 / x 0, x 2 / (x 2 + x 3))

/-- (D) the horizontal scale of the normalized table -/
noncomputable def m₁ (x : Fin 4 → ℝ) : ℝ := Table.lScale (pz x).1 (pz x).2 / x 0
/-- (D) the vertical scale of the normalized table -/
noncomputable def m₂ (x : Fin 4 → ℝ) : ℝ := Table.lScale (pz x).1 (pz x).2 / (x 2 + x 3)

/-- (D) the length of the vector `ζ` in the normalized table -/
noncomputable def len (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) : ℝ := √((m₁ x * ζ.1) ^ 2 + (m₂ x * ζ.2) ^ 2)

variable {x : Fin 4 → ℝ}

lemma Pos4.pz_mem (hx : Pos4 x) : pz x ∈ lParams := by
  have h0 := hx.h1.trans hx.h01
  have h23 := add_pos hx.h2 hx.h3
  refine ⟨⟨div_pos hx.h1 h0, (div_lt_one h0).2 hx.h01⟩, div_pos hx.h2 h23, (div_lt_one h23).2 ?_⟩
  linarith [hx.h3]

lemma Pos4.m_pos (hx : Pos4 x) : 0 < m₁ x ∧ 0 < m₂ x :=
  ⟨div_pos (lScale_pos' hx.pz_mem) (hx.h1.trans hx.h01),
    div_pos (lScale_pos' hx.pz_mem) (add_pos hx.h2 hx.h3)⟩

/-- the rectangles of the normalized table -/
lemma Pos4.dims (hx : Pos4 x) (κ : Fin 3) : (lE (pz x)).wd κ = m₁ x * (hol (Wv κ) x).1 ∧
    (lE (pz x)).hg κ = m₂ x * (hol (Hv κ) x).2 := by
  have h0 := (hx.h1.trans hx.h01).ne'
  have h23 := (add_pos hx.h2 hx.h3).ne'
  have e1 : (lE (pz x)).a₀ = Table.lScale (pz x).1 (pz x).2 * (pz x).1 := by
    rw [lE_eq hx.pz_mem]; rfl
  have e2 : (lE (pz x)).a₁ = Table.lScale (pz x).1 (pz x).2 * (1 - (pz x).1) := by
    rw [lE_eq hx.pz_mem]; rfl
  have e3 : (lE (pz x)).b₀ = Table.lScale (pz x).1 (pz x).2 * (pz x).2 := by
    rw [lE_eq hx.pz_mem]; rfl
  have e4 : (lE (pz x)).b₁ = Table.lScale (pz x).1 (pz x).2 * (1 - (pz x).2) := by
    rw [lE_eq hx.pz_mem]; rfl
  have g1 : (pz x).1 = x 1 / x 0 := rfl
  have g2 : (pz x).2 = x 2 / (x 2 + x 3) := rfl
  have k1 : (lE (pz x)).a₀ = m₁ x * x 1 := by rw [e1]; unfold m₁; rw [g1]; field_simp
  have k2 : (lE (pz x)).a₁ = m₁ x * (x 0 - x 1) := by rw [e2]; unfold m₁; rw [g1]; field_simp
  have k3 : (lE (pz x)).b₀ = m₂ x * x 2 := by rw [e3]; unfold m₂; rw [g2]; field_simp
  have k4 : (lE (pz x)).b₁ = m₂ x * x 3 := by
    rw [e4]; unfold m₂; rw [g2]; field_simp; ring
  constructor <;> fin_cases κ
  · change (lE (pz x)).a₀ = _; rw [k1]; simp [hol, Wv]
  · change (lE (pz x)).a₁ = _; rw [k2]; simp [hol, Wv]; left; ring
  · change (lE (pz x)).a₀ = _; rw [k1]; simp [hol, Wv]
  · change (lE (pz x)).b₀ = _; rw [k3]; simp [hol, Hv]
  · change (lE (pz x)).b₀ = _; rw [k3]; simp [hol, Hv]
  · change (lE (pz x)).b₁ = _; rw [k4]; simp [hol, Hv]

/-- (D) the unit vector of `ζ` in the normalized table -/
noncomputable def dirv (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) : ℂ :=
    ⟨m₁ x * ζ.1 / len x ζ, m₂ x * ζ.2 / len x ζ⟩

section Chain

variable (hx : Pos4 x) {ζ : ℝ × ℝ} (h1 : 0 < ζ.1) (h2 : 0 < ζ.2)
include hx h1 h2

lemma len_pos : 0 < len x ζ := by
  obtain ⟨g1, g2⟩ := hx.m_pos
  exact Real.sqrt_pos.2 (add_pos (pow_pos (mul_pos g1 h1) 2) (pow_pos (mul_pos g2 h2) 2))

lemma dirv_pos : 0 < (dirv x ζ).re ∧ 0 < (dirv x ζ).im := by
  obtain ⟨g1, g2⟩ := hx.m_pos
  have h := len_pos hx h1 h2
  exact ⟨div_pos (mul_pos g1 h1) h, div_pos (mul_pos g2 h2) h⟩

lemma norm_dirv : ‖dirv x ζ‖ = 1 := by
  have h := len_pos hx h1 h2
  have e : Complex.normSq (dirv x ζ) = 1 := by
    rw [Complex.normSq_apply]
    change m₁ x * ζ.1 / len x ζ * (m₁ x * ζ.1 / len x ζ) +
      m₂ x * ζ.2 / len x ζ * (m₂ x * ζ.2 / len x ζ) = 1
    have h3 : len x ζ ^ 2 = (m₁ x * ζ.1) ^ 2 + (m₂ x * ζ.2) ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    linear_combination -h3
  rw [Complex.norm_def, e, Real.sqrt_one]

/-- (D) the leg of the exchange at the rectangle `κ` with the displacement `c` -/
noncomputable def leg (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) (Y : ℝ) (q : Fin 3 × (Fin 4 → ℤ)) :
    Fin 3 × ℝ := (q.1, m₁ x * m₂ x / len x ζ * (2 * off x ζ Y q.2 - tr x ζ q.1))

lemma th_eq (κ : Fin 3) :
    (lE (pz x)).th (dirv x ζ) κ = m₁ x * m₂ x / len x ζ * tr x ζ κ := by
  obtain ⟨g1, g2⟩ := dirv_pos hx h1 h2
  unfold th tr
  rw [abs_of_pos g1, abs_of_pos g2, (hx.dims κ).1, (hx.dims κ).2]
  change m₁ x * ζ.1 / len x ζ * _ - m₂ x * ζ.2 / len x ζ * _ = _
  ring

omit h1 h2 hx in
lemma hol_WH (κ : Fin 3) : (hol (Hv κ) x).1 = 0 ∧ (hol (Wv κ) x).2 = 0 := by
  fin_cases κ <;> simp [hol, Hv, Wv]

/-- a step of the chain is a step of the exchange -/
lemma nxt_of_RN {Y : ℝ} {q q' : Fin 3 × (Fin 4 → ℤ)} (h : RN x ζ Y q q') :
    (lE (pz x)).Nxt (dirv x ζ) (leg x ζ Y q) (leg x ζ Y q') ∧
      ((lE (pz x)).ds (dirv x ζ) (leg x ζ Y q)) =
        (2 * (m₁ x * ((hol q'.2 x).1 - (hol q.2 x).1)) + ((lE (pz x)).wd q'.1 - (lE (pz x)).wd q.1),
          2 * (m₂ x * ((hol q'.2 x).2 - (hol q.2 x).2)) +
            ((lE (pz x)).hg q'.1 - (lE (pz x)).hg q.1)) := by
  obtain ⟨g1, g2⟩ := dirv_pos hx h1 h2
  obtain ⟨m1, m2⟩ := hx.m_pos
  have hl := len_pos hx h1 h2
  have hm : 0 < m₁ x * m₂ x / len x ζ := div_pos (mul_pos m1 m2) hl
  obtain ⟨κ, c⟩ := q
  obtain ⟨w1, w2⟩ := hol_WH (x := x) κ
  rcases h with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;> dsimp only at h3 ⊢
  · have hlt : (leg x ζ Y (κ, c)).2 < (lE (pz x)).th (dirv x ζ) κ := by
      rw [th_eq hx h1 h2]
      exact mul_lt_mul_of_pos_left (by dsimp only; linarith) hm
    refine ⟨Or.inl ⟨hlt, rfl, ?_⟩, ?_⟩
    · rw [abs_of_pos g2]
      change m₁ x * m₂ x / len x ζ * (2 * off x ζ Y (c + Wv κ) - tr x ζ (r κ)) =
        m₁ x * m₂ x / len x ζ * (2 * off x ζ Y c - tr x ζ κ) + m₂ x * ζ.2 / len x ζ *
          ((lE (pz x)).wd κ + (lE (pz x)).wd (r κ))
      rw [(hx.dims κ).1, (hx.dims (r κ)).1]
      unfold off tr dt
      rw [hol_add, Prod.snd_add, Prod.fst_add, w2, H_r]
      ring
    · unfold ds
      change (if (leg x ζ Y (κ, c)).2 < (lE (pz x)).th (dirv x ζ) κ then
        ((lE (pz x)).wd κ + (lE (pz x)).wd (r κ), (0 : ℝ)) else
        ((0 : ℝ), (lE (pz x)).hg κ + (lE (pz x)).hg (u κ))) = _
      rw [ite_eq_left hlt, hol_add, Prod.snd_add, Prod.fst_add, w2, (lE (pz x)).hg_r]
      ext <;> dsimp only
      · have := (hx.dims κ).1; linear_combination 2 * this
      · ring
  · have hlt : (lE (pz x)).th (dirv x ζ) κ < (leg x ζ Y (κ, c)).2 := by
      rw [th_eq hx h1 h2]
      exact mul_lt_mul_of_pos_left (by dsimp only; linarith) hm
    refine ⟨Or.inr ⟨hlt, rfl, ?_⟩, ?_⟩
    · rw [abs_of_pos g1]
      change m₁ x * m₂ x / len x ζ * (2 * off x ζ Y (c + Hv κ) - tr x ζ (u κ)) =
        m₁ x * m₂ x / len x ζ * (2 * off x ζ Y c - tr x ζ κ) - m₁ x * ζ.1 / len x ζ *
          ((lE (pz x)).hg κ + (lE (pz x)).hg (u κ))
      rw [(hx.dims κ).2, (hx.dims (u κ)).2]
      unfold off tr dt
      rw [hol_add, Prod.snd_add, Prod.fst_add, w1, W_u]
      ring
    · unfold ds
      change (if (leg x ζ Y (κ, c)).2 < (lE (pz x)).th (dirv x ζ) κ then
        ((lE (pz x)).wd κ + (lE (pz x)).wd (r κ), (0 : ℝ)) else
        ((0 : ℝ), (lE (pz x)).hg κ + (lE (pz x)).hg (u κ))) = _
      rw [ite_eq_right (lt_asymm hlt), hol_add, Prod.snd_add, Prod.fst_add, w1, (lE (pz x)).wd_u]
      ext <;> dsimp only
      · ring
      · have := (hx.dims κ).2; linear_combination 2 * this

/-- a chain and its displacement -/
lemma ch_of_RN {Y : ℝ} {q₀ q : Fin 3 × (Fin 4 → ℤ)} (h : ReflTransGen (RN x ζ Y) q₀ q) :
    ∃ n, (n = 0 → q = q₀) ∧ (lE (pz x)).Ch (dirv x ζ) n (leg x ζ Y q₀) (leg x ζ Y q) ∧
      ∀ s : ℕ → Fin 3 × ℝ, (∀ j, (lE (pz x)).Nxt (dirv x ζ) (s j) (s (j + 1))) →
        s 0 = leg x ζ Y q₀ → s n = leg x ζ Y q ∧ (lE (pz x)).dsp (dirv x ζ) s n =
          (2 * (m₁ x * ((hol q.2 x).1 - (hol q₀.2 x).1)) +
              ((lE (pz x)).wd q.1 - (lE (pz x)).wd q₀.1),
            2 * (m₂ x * ((hol q.2 x).2 - (hol q₀.2 x).2)) +
              ((lE (pz x)).hg q.1 - (lE (pz x)).hg q₀.1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => rfl, rfl, fun s _ h0 => ⟨h0, by simp [dsp]; rfl⟩⟩
  | tail _ hs ih =>
    obtain ⟨n, -, h3, h4⟩ := ih
    obtain ⟨h5, h6⟩ := nxt_of_RN hx h1 h2 hs
    refine ⟨n + 1, fun h => absurd h (Nat.succ_ne_zero n), ⟨_, h3, h5⟩, fun s hs h0 => ?_⟩
    obtain ⟨h7, h8⟩ := h4 s hs h0
    have h9 := hs n
    rw [h7] at h9
    refine ⟨h9.det h5, ?_⟩
    have : (lE (pz x)).dsp (dirv x ζ) s (n + 1) = (lE (pz x)).dsp (dirv x ζ) s n +
      (lE (pz x)).ds (dirv x ζ) (s n) := Finset.sum_range_succ _ _
    rw [this, h7, h6, h8]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

end Chain

/-- **a closed chain of rectangles gives a generalized diagonal** -/
theorem exists_genDiag (hx : Pos4 x) {C : Fin 4 → ℤ} (h1 : 0 < (hol C x).1) (h2 : 0 < (hol C x).2)
    {κ : Fin 3} {Y : ℝ} (h : ReflTransGen (RN x (hol C x) Y) (κ, 0) (κ, C))
    (hY : -((hol C x).2 * (hol (Wv κ) x).1) < Y ∧ Y < (hol C x).1 * (hol (Hv κ) x).2) {L : ℝ}
    (hL : len x (hol C x) < L) :
    ∃ d ∈ genDiag (pz x) (Iio L), 0 < |d.2.re| ∧ 0 < |d.2.im| ∧
      |d.2.re| * (m₂ x * (hol C x).2) = |d.2.im| * (m₁ x * (hol C x).1) := by
  set ζ := hol C x
  obtain ⟨g1, g2⟩ := dirv_pos hx h1 h2
  obtain ⟨m1, m2⟩ := hx.m_pos
  have hl := len_pos hx h1 h2
  have hm : 0 < m₁ x * m₂ x / len x ζ := div_pos (mul_pos m1 m2) hl
  have hgn : Gn (dirv x ζ) := ⟨g1.ne', g2.ne'⟩
  obtain ⟨n, h3, h4, h5⟩ := ch_of_RN hx h1 h2 h
  have hn : 0 < n := Nat.pos_of_ne_zero fun h6 => by
    have h7 : C = 0 := congrArg Prod.snd (h3 h6)
    have : ζ.1 = 0 := by change (hol C x).1 = 0; rw [h7, hol_zero]
    exact h1.ne' this
  have hbd : |(leg x ζ Y (κ, 0)).2| < (lE (pz x)).bd (dirv x ζ) κ := by
    have e : (lE (pz x)).bd (dirv x ζ) κ = m₁ x * m₂ x / len x ζ *
        (ζ.1 * (hol (Hv κ) x).2 + ζ.2 * (hol (Wv κ) x).1) := by
      unfold bd
      rw [abs_of_pos g1, abs_of_pos g2, (hx.dims κ).1, (hx.dims κ).2]
      change m₁ x * ζ.1 / len x ζ * _ + m₂ x * ζ.2 / len x ζ * _ = _
      ring
    rw [e]
    change |m₁ x * m₂ x / len x ζ * (2 * off x ζ Y 0 - tr x ζ κ)| < _
    rw [abs_mul, abs_of_pos hm]
    refine mul_lt_mul_of_pos_left ?_ hm
    unfold off tr dt
    rw [hol_zero, abs_lt]
    dsimp only
    constructor <;> linarith [hY.1, hY.2]
  have hclose : leg x ζ Y (κ, C) = leg x ζ Y (κ, 0) := by
    have : off x ζ Y C = off x ζ Y 0 := by
      unfold off dt; rw [hol_zero]; change Y - (ζ.1 * ζ.2 - ζ.2 * ζ.1) = _; ring
    unfold leg; dsimp only; rw [this]
  rw [hclose] at h4
  obtain ⟨p, hp, hp0⟩ := h4.exists_seq hn hbd
  obtain ⟨-, h6⟩ := h5 p hp.nxt hp0
  have hT : (lE (pz x)).dsp (dirv x ζ) p n =
      (2 * |(dirv x ζ).re| * len x ζ, 2 * |(dirv x ζ).im| * len x ζ) := by
    rw [h6, hol_zero, abs_of_pos g1, abs_of_pos g2]
    change _ = (2 * (m₁ x * ζ.1 / len x ζ) * len x ζ, 2 * (m₂ x * ζ.2 / len x ζ) * len x ζ)
    ext <;> dsimp only <;> field_simp <;> ring
  have hz := hx.pz_mem
  obtain ⟨i, j, L', hij, hL', hd⟩ := exists_diag_of_seq hgn.1 hgn.2
    (by rw [lE_tab hz]; exact lQ_hQ hz) hgn (norm_dirv hx h1 h2) hp hT
  rw [lE_tab hz, lE_cr hz] at hd
  obtain ⟨k1, k2, k3⟩ := dir_gn (D := lE (pz x)) hgn i
  refine ⟨((i, j), (lE (pz x)).dir (dirv x ζ) i), ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩,
    isGeneric_of_gn hz k1.1 k1.2, L', hL'.trans_lt hL, hd⟩, abs_pos.2 k1.1, abs_pos.2 k1.2, ?_⟩
  dsimp only
  rw [k2, k3, abs_of_pos g1, abs_of_pos g2]
  change m₁ x * ζ.1 / len x ζ * _ = m₂ x * ζ.2 / len x ζ * _
  ring

end Sq
end RationalBilliards
