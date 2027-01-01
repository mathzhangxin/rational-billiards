/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.RectPeriodic

/-!
# Billiards in a rectangle: one periodic family for each class

Fix coprime `(m, n)` and let `V = (a m, b n) / L₀`.  Every state of class `(m, n)` in the open
rectangle is the folded image `foldState P V` of a point `P` off the grid, and it is periodic
if and only if `F(P) = n x / a - m y / b` is not an integer.  The main result of this file,
`Rect.sameFam_all`, says that all these periodic states belong to one family.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

namespace RationalBilliards

namespace Rect

variable {a b : ℝ} {m n : ℕ}

/-- The unit vector `(a m, b n) / L₀`. -/
noncomputable def Vvec (a b : ℝ) (m n : ℕ) : ℂ := ⟨a * m / len0 a b m n, b * n / len0 a b m n⟩

/-- The transverse coordinate `F(x, y) = n x / a - m y / b`. -/
noncomputable def Ffun (a b : ℝ) (m n : ℕ) (P : ℂ) : ℝ := n * P.re / a - m * P.im / b

private lemma line_re (H w : ℂ) (τ : ℝ) : (H + τ • w).re = H.re + τ * w.re := by simp

private lemma line_im (H w : ℂ) (τ : ℝ) : (H + τ • w).im = H.im + τ * w.im := by simp

lemma Vvec_re_nonneg (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) :
    0 ≤ (Vvec a b m n).re := by
  have := len0_pos ha hb hmn
  show 0 ≤ a * m / len0 a b m n
  positivity

lemma Vvec_im_nonneg (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) :
    0 ≤ (Vvec a b m n).im := by
  have := len0_pos ha hb hmn
  show 0 ≤ b * n / len0 a b m n
  positivity

lemma hasClass_Vvec (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) :
    HasClass a b m n (Vvec a b m n) :=
  ⟨abs_of_nonneg (Vvec_re_nonneg ha hb hmn), abs_of_nonneg (Vvec_im_nonneg ha hb hmn)⟩

lemma Ffun_Vvec (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) :
    Ffun a b m n (Vvec a b m n) = 0 := by
  have := len0_pos ha hb hmn
  simp only [Ffun, Vvec]
  field_simp
  ring

lemma Ffun_line (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) (P : ℂ) (t : ℝ) :
    Ffun a b m n (P + t • Vvec a b m n) = Ffun a b m n P := by
  have h := Ffun_Vvec ha hb hmn
  simp only [Ffun] at h ⊢
  rw [line_re, line_im]
  have e : n * (P.re + t * (Vvec a b m n).re) / a - m * (P.im + t * (Vvec a b m n).im) / b =
      (n * P.re / a - m * P.im / b) +
        t * (n * (Vvec a b m n).re / a - m * (Vvec a b m n).im / b) := by ring
  rw [e, h, mul_zero, add_zero]

/-- Two points with the same transverse coordinate are on a line parallel to `V`. -/
lemma exists_time_of_Ffun_eq (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P Z : ℂ}
    (h : Ffun a b m n Z = Ffun a b m n P) : ∃ t : ℝ, Z = P + t • Vvec a b m n := by
  have hL := len0_pos ha hb hmn
  have hLsq := len0_sq a b m n
  set L := len0 a b m n with hLdef
  -- `n (Z.re - P.re) / a = m (Z.im - P.im) / b`
  have key : b * n * (Z.re - P.re) = a * m * (Z.im - P.im) := by
    simp only [Ffun] at h
    field_simp at h
    linarith
  refine ⟨((Z.re - P.re) * (a * m) + (Z.im - P.im) * (b * n)) / L, ?_⟩
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
  have hX1 : ((Z.re - P.re) * (a * m) + (Z.im - P.im) * (b * n)) * (a * m) =
      (Z.re - P.re) * L ^ 2 := by
    rw [hLsq]
    linear_combination (-(b * n)) * key
  have hX2 : ((Z.re - P.re) * (a * m) + (Z.im - P.im) * (b * n)) * (b * n) =
      (Z.im - P.im) * L ^ 2 := by
    rw [hLsq]
    linear_combination (a * m) * key
  apply Complex.ext
  · rw [line_re]
    show Z.re = P.re + ((Z.re - P.re) * (a * m) + (Z.im - P.im) * (b * n)) / L * (a * m / L)
    rw [div_mul_div_comm, hX1, ← sq, mul_div_assoc, div_self hL2, mul_one]
    ring
  · rw [line_im]
    show Z.im = P.im + ((Z.re - P.re) * (a * m) + (Z.im - P.im) * (b * n)) / L * (b * n / L)
    rw [div_mul_div_comm, hX2, ← sq, mul_div_assoc, div_self hL2, mul_one]
    ring

/-- Bézout for coprime natural numbers, in the form used here. -/
lemma exists_int_combination (hmn : Nat.Coprime m n) (c : ℤ) :
    ∃ i j : ℤ, (n : ℤ) * i - (m : ℤ) * j = c := by
  have h : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hmn
  obtain ⟨u, v, huv⟩ := h
  exact ⟨c * v, -(c * u), by linear_combination c * huv⟩

/-- The straight line `P + τ V`, `τ > 0`, meets the corner lattice if and only if `F(P)` is an
integer. -/
lemma corner_iff (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) (P : ℂ) :
    (∃ τ : ℝ, 0 < τ ∧ LatticeCorner a b (P + τ • Vvec a b m n)) ↔
      ∃ c : ℤ, Ffun a b m n P = c := by
  have hL := len0_pos ha hb hmn
  constructor
  · rintro ⟨τ, -, ⟨k, hk⟩, l, hl⟩
    refine ⟨n * k - m * l, ?_⟩
    rw [← Ffun_line ha hb hmn P τ]
    simp only [Ffun, hk, hl]
    push_cast
    field_simp
  · rintro ⟨c, hc⟩
    obtain ⟨i, j, hij⟩ := exists_int_combination hmn c
    have hZ : Ffun a b m n (⟨a * i, b * j⟩ : ℂ) = Ffun a b m n P := by
      rw [hc, ← hij]
      simp only [Ffun]
      push_cast
      field_simp
    obtain ⟨t₀, ht₀⟩ := exists_time_of_Ffun_eq ha hb hmn hZ
    obtain ⟨N, hN⟩ := exists_nat_gt (-t₀ / (2 * len0 a b m n))
    have hpos : 0 < t₀ + 2 * len0 a b m n * N := by
      rw [div_lt_iff₀ (by positivity)] at hN
      linarith
    refine ⟨t₀ + 2 * len0 a b m n * N, hpos, ⟨i + 2 * m * N, ?_⟩, j + 2 * n * N, ?_⟩
    · rw [add_smul, ← add_assoc, ← ht₀, line_re]
      show a * i + 2 * len0 a b m n * N * (a * m / len0 a b m n) = _
      push_cast
      field_simp
    · rw [add_smul, ← add_assoc, ← ht₀, line_im]
      show b * j + 2 * len0 a b m n * N * (b * n / len0 a b m n) = _
      push_cast
      field_simp

/-! ### Folded states of class `(m, n)` -/

/-- In coordinates, the straight line of a folded state is the image of the original straight
line under `x ↦ ± x + 2 a k`, `y ↦ ± y + 2 b l`. -/
lemma foldState_coord (ha : 0 < a) (hb : 0 < b) {P : ℂ} (hoff : OffGrid a b P) (V : ℂ) :
    ∃ (σ₁ σ₂ : ℝ) (k₁ k₂ : ℤ), (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
      (foldState a b P V).vel = ⟨σ₁ * V.re, σ₂ * V.im⟩ ∧
      ∀ τ : ℝ,
        ((foldState a b P V).pos + τ • (foldState a b P V).vel).re =
          σ₁ * (P + τ • V).re + 2 * a * k₁ ∧
        ((foldState a b P V).pos + τ • (foldState a b P V).vel).im =
          σ₂ * (P + τ • V).im + 2 * b * k₂ := by
  obtain ⟨σ₁, k₁, hσ₁, hf₁, hs₁⟩ := fold_spec ha P.re
  obtain ⟨σ₂, k₂, hσ₂, hf₂, hs₂⟩ := fold_spec hb P.im
  obtain ⟨p1, p2⟩ := fold_mem_Ioo ha hoff.1
  obtain ⟨p3, p4⟩ := fold_mem_Ioo hb hoff.2
  have e1 := hs₁ p1 p2
  have e2 := hs₂ p3 p4
  refine ⟨σ₁, σ₂, k₁, k₂, hσ₁, hσ₂, ?_, fun τ => ⟨?_, ?_⟩⟩
  · simp only [foldState, e1, e2]
  · simp only [foldState, foldPos, line_re, e1, hf₁]
    ring
  · simp only [foldState, foldPos, line_im, e2, hf₂]
    ring

private lemma affine_grid {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℤ) (X : ℝ) :
    (∃ l : ℤ, σ * X + 2 * a * k = a * l) ↔ ∃ l : ℤ, X = a * l := by
  rcases hσ with rfl | rfl
  · constructor
    · rintro ⟨l, hl⟩
      exact ⟨l - 2 * k, by push_cast; linarith⟩
    · rintro ⟨l, hl⟩
      exact ⟨l + 2 * k, by push_cast; linarith⟩
  · constructor
    · rintro ⟨l, hl⟩
      exact ⟨2 * k - l, by push_cast; linarith⟩
    · rintro ⟨l, hl⟩
      exact ⟨2 * k - l, by push_cast; linarith⟩

/-- The straight line of a folded state meets the corner lattice at the same times as the
original straight line. -/
lemma foldState_line (ha : 0 < a) (hb : 0 < b) {P : ℂ} (hoff : OffGrid a b P) (V : ℂ) (τ : ℝ) :
    LatticeCorner a b ((foldState a b P V).pos + τ • (foldState a b P V).vel) ↔
      LatticeCorner a b (P + τ • V) := by
  obtain ⟨σ₁, σ₂, k₁, k₂, hσ₁, hσ₂, -, hline⟩ := foldState_coord ha hb hoff V
  simp only [LatticeCorner, (hline τ).1, (hline τ).2, affine_grid (a := a) hσ₁, affine_grid (a := b) hσ₂]

/-- Folding the straight line of a folded state gives the folded original straight line. -/
lemma foldState_foldState (ha : 0 < a) (hb : 0 < b) {P : ℂ} (hoff : OffGrid a b P) (V : ℂ)
    (τ : ℝ) :
    foldState a b ((foldState a b P V).pos + τ • (foldState a b P V).vel)
      (foldState a b P V).vel = foldState a b (P + τ • V) V := by
  obtain ⟨σ₁, σ₂, k₁, k₂, hσ₁, hσ₂, hvel, hline⟩ := foldState_coord ha hb hoff V
  obtain ⟨f1, s1⟩ := fold_affine ha.ne' hσ₁ k₁ (P + τ • V).re
  obtain ⟨f2, s2⟩ := fold_affine hb.ne' hσ₂ k₂ (P + τ • V).im
  have hσ₁' : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂' : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have h1 : (foldState a b ((foldState a b P V).pos + τ • (foldState a b P V).vel)
      (foldState a b P V).vel) = ⟨(), ⟨fold a (σ₁ * (P + τ • V).re + 2 * a * k₁),
        fold b (σ₂ * (P + τ • V).im + 2 * b * k₂)⟩,
        ⟨sgn a (σ₁ * (P + τ • V).re + 2 * a * k₁) * (σ₁ * V.re),
          sgn b (σ₂ * (P + τ • V).im + 2 * b * k₂) * (σ₂ * V.im)⟩⟩ := by
    conv_lhs => rw [foldState, foldPos, (hline τ).1, (hline τ).2, hvel]
  rw [h1, f1, f2, s1, s2]
  simp only [foldState, foldPos]
  congr 2
  · linear_combination (sgn a (P + τ • V).re * V.re) * hσ₁'
  · linear_combination (sgn b (P + τ • V).im * V.im) * hσ₂'

lemma foldPos_mem_Q (ha : 0 < a) (hb : 0 < b) {P : ℂ} (hoff : OffGrid a b P) :
    foldPos a b P ∈ Q a b :=
  mem_Q.2 ⟨fold_mem_Ioo ha hoff.1, fold_mem_Ioo hb hoff.2⟩

lemma hasClass_foldState (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P : ℂ}
    (hoff : OffGrid a b P) : HasClass a b m n (foldState a b P (Vvec a b m n)).vel := by
  obtain ⟨σ₁, σ₂, -, -, hσ₁, hσ₂, hvel, -⟩ := foldState_coord ha hb hoff (Vvec a b m n)
  have hc := hasClass_Vvec ha hb hmn
  rw [hvel]
  constructor
  · show |σ₁ * (Vvec a b m n).re| = _
    rw [abs_mul, hc.1]
    rcases hσ₁ with rfl | rfl <;> simp
  · show |σ₂ * (Vvec a b m n).im| = _
    rw [abs_mul, hc.2]
    rcases hσ₂ with rfl | rfl <;> simp

/-- The points whose folded state is periodic. -/
def Dom (a b : ℝ) (m n : ℕ) (P : ℂ) : Prop := OffGrid a b P ∧ ∀ c : ℤ, Ffun a b m n P ≠ c

/-- The folded state of a point of `Dom` is periodic. -/
theorem foldState_periodic (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P : ℂ}
    (hP : Dom a b m n P) : foldState a b P (Vvec a b m n) ∈ (sys a b).periodicStates := by
  obtain ⟨hoff, hF⟩ := hP
  have hcl := hasClass_foldState ha hb hmn hoff
  have hQ := foldPos_mem_Q ha hb hoff
  have hc : ∀ τ : ℝ, 0 < τ → ¬ LatticeCorner a b ((foldState a b P (Vvec a b m n)).pos +
      τ • (foldState a b P (Vvec a b m n)).vel) := by
    intro τ hτ hcor
    obtain ⟨c, hc⟩ := (corner_iff ha hb hmn P).1 ⟨τ, hτ, (foldState_line ha hb hoff _ τ).1 hcor⟩
    exact hF c hc
  obtain ⟨N, hN, -⟩ := periodic_of_cornerFree ha hb hmn (st := foldState a b P (Vvec a b m n))
    hQ hcl hc
  exact ⟨hQ, by simp [Table.billiard], hcl.norm_eq_one ha hb hmn, N, hN⟩

/-- Conversely, if the folded state of a point off the grid is periodic, the point is in
`Dom`. -/
theorem dom_of_periodic (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P : ℂ}
    (hoff : OffGrid a b P)
    (h : foldState a b P (Vvec a b m n) ∈ (sys a b).periodicStates) : Dom a b m n P := by
  refine ⟨hoff, fun c hc => ?_⟩
  obtain ⟨-, -, -, -, hcf, -⟩ := periodic_spec ha hb h
  obtain ⟨τ, hτ, hcor⟩ := (corner_iff ha hb hmn P).2 ⟨c, hc⟩
  exact hcf τ hτ ((foldState_line ha hb hoff _ τ).2 hcor)

/-- Every state of class `(m, n)` in the open rectangle is a folded state. -/
lemma exists_lift (ha : 0 < a) (hb : 0 < b) {st : State Unit} (hpos : st.pos ∈ Q a b)
    (hcl : HasClass a b m n st.vel) :
    ∃ P : ℂ, OffGrid a b P ∧ foldState a b P (Vvec a b m n) = st := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Q.1 hpos
  have key : ∀ {c x w v : ℝ}, 0 < c → 0 < x → x < c → |w| = v →
      ∃ y : ℝ, (∀ k : ℤ, y ≠ c * k) ∧ fold c y = x ∧ sgn c y * v = w := by
    intro c x w v hc hx0 hxc hw
    have hxoff : ∀ k : ℤ, x ≠ c * k := by
      intro k hk
      have hk0 : (0 : ℝ) < k := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have hk1 : (k : ℝ) < 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h0 : (0 : ℤ) < k := by exact_mod_cast hk0
      have h1' : k < 1 := by exact_mod_cast hk1
      omega
    rcases le_total 0 w with hw0 | hw0
    · refine ⟨x, hxoff, fold_of_mem hc hx0.le hxc.le, ?_⟩
      rw [sgn_of_mem hc hx0 hxc, one_mul, ← hw, abs_of_nonneg hw0]
    · refine ⟨-x, fun k hk => hxoff (-k) (by push_cast; linarith), ?_, ?_⟩
      · rw [fold_neg, fold_of_mem hc hx0.le hxc.le]
      · rw [sgn_neg, sgn_of_mem hc hx0 hxc, ← hw, abs_of_nonpos hw0]
        ring
  obtain ⟨y1, o1, f1, s1⟩ := key ha h1 h2 hcl.1
  obtain ⟨y2, o2, f2, s2⟩ := key hb h3 h4 hcl.2
  refine ⟨⟨y1, y2⟩, ⟨o1, o2⟩, ?_⟩
  have e1 : (Vvec a b m n).re = a * m / len0 a b m n := rfl
  have e2 : (Vvec a b m n).im = b * n / len0 a b m n := rfl
  simp only [foldState, foldPos, f1, f2, e1, e2, s1, s2]

/-! ### All periodic states of one class are in one family -/

/-- **Moving along the straight line.**  Two points of `Dom` on a line parallel to `V` have
folded states in the same family. -/
theorem sameFam_line (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P : ℂ}
    (hP : Dom a b m n P) (t : ℝ) (hoff' : OffGrid a b (P + t • Vvec a b m n)) :
    (sys a b).SameFam (foldState a b P (Vvec a b m n))
      (foldState a b (P + t • Vvec a b m n) (Vvec a b m n)) := by
  have hL := len0_pos ha hb hmn
  have hst := foldState_periodic ha hb hmn hP
  have hP' : Dom a b m n (P + t • Vvec a b m n) :=
    ⟨hoff', fun c => by rw [Ffun_line ha hb hmn]; exact hP.2 c⟩
  have hst' := foldState_periodic ha hb hmn hP'
  obtain ⟨st, hstdef⟩ : ∃ st, st = foldState a b P (Vvec a b m n) := ⟨_, rfl⟩
  rw [← hstdef] at hst ⊢
  have hv : st.vel ≠ 0 := fun h0 => by
    have := hst.2.2.1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hg : Good a b st := good_of_mem hv hst.1
  have hall := orbit_isSome_of_periodic hst.2.2.2.choose_spec
  obtain ⟨j, hj⟩ := exists_nat_gt (((sys a b).hitTime st + |t|) / (2 * len0 a b m n))
  rw [div_lt_iff₀ (by positivity)] at hj
  obtain ⟨t', ht'def⟩ : ∃ t', t' = t + 2 * len0 a b m n * j := ⟨_, rfl⟩
  have hT0 := hitTime_nonneg (a := a) (b := b) st
  have ht'1 : (sys a b).hitTime st < t' := by
    have := neg_abs_le t
    rw [ht'def]
    linarith
  have ht'0 : 0 < t' := lt_of_le_of_lt hT0 ht'1
  have hfold : foldState a b (st.pos + t' • st.vel) st.vel =
      foldState a b (P + t • Vvec a b m n) (Vvec a b m n) := by
    rw [hstdef, foldState_foldState ha hb hP.1]
    have e : P + t' • Vvec a b m n =
        (P + t • Vvec a b m n) + (2 * len0 a b m n * j) • Vvec a b m n := by
      rw [ht'def, add_smul, add_assoc]
    rw [e]
    refine foldState_add_lattice ha hb _ _ ⟨m * j, ?_⟩ ⟨n * j, ?_⟩
    · show 2 * len0 a b m n * j * (a * m / len0 a b m n) - 0 * _ = _
      push_cast
      field_simp
      ring
    · show 2 * len0 a b m n * j * (b * n / len0 a b m n) + 0 * _ = _
      push_cast
      field_simp
      ring
  have hoffT : OffGrid a b (st.pos + t' • st.vel) := by
    apply offGrid_of_foldPos_mem ha hb
    have e : foldPos a b (st.pos + t' • st.vel) = foldPos a b (P + t • Vvec a b m n) :=
      congrArg State.pos hfold
    rw [e]
    exact foldPos_mem_Q ha hb hoff'
  have hn0 : cellM a b (st.pos + t' • st.vel) ≠ 0 := by
    intro h0
    have := lt_hitTime_of_mem ha hb hg ((cellM_eq_zero ha hb hoffT).1 h0)
    linarith
  obtain ⟨x, s', hx, hs0, hsT, hts⟩ := exists_leg ha hb _ st hg hall t' ht'0 hoffT rfl
  have hleg : foldState a b (st.pos + t' • st.vel) st.vel = x.fwd s' := by
    rw [hts]
    exact leg_eq ha hb hg hx hs0 hsT
  have hx' : x.fwd s' = foldState a b (P + t • Vvec a b m n) (Vvec a b m n) :=
    hleg.symm.trans hfold
  rw [← hx'] at hst' ⊢
  exact PolySystem.sameFam_of_sameTrajectory hst hst'
    ⟨_, Nat.pos_of_ne_zero hn0, x, hx, rfl, rfl, s', hs0, hsT, rfl⟩

/-- On an open cell of the grid the folding map is affine. -/
lemma fold_cell (ha : 0 < a) (k₀ : ℤ) : ∃ (σ c : ℝ), ∀ y : ℝ, a * k₀ < y → y < a * (k₀ + 1) →
    fold a y = σ * y + c ∧ sgn a y = σ := by
  rcases Int.even_or_odd' k₀ with ⟨j, rfl | rfl⟩
  · refine ⟨1, -(2 * a * j), fun y h1 h2 => ?_⟩
    push_cast at h1 h2
    have m1 : 0 < y - 2 * a * j := by linarith
    have m2 : y - 2 * a * j < a := by linarith
    have e : y = (y - 2 * a * j) + 2 * a * (j : ℤ) := by ring
    constructor
    · calc fold a y = fold a ((y - 2 * a * j) + 2 * a * (j : ℤ)) := by rw [← e]
        _ = y - 2 * a * j := by rw [fold_add ha.ne', fold_of_mem ha m1.le m2.le]
        _ = 1 * y + -(2 * a * j) := by ring
    · calc sgn a y = sgn a ((y - 2 * a * j) + 2 * a * (j : ℤ)) := by rw [← e]
        _ = 1 := by rw [sgn_add ha.ne', sgn_of_mem ha m1 m2]
  · refine ⟨-1, 2 * a * (j + 1), fun y h1 h2 => ?_⟩
    push_cast at h1 h2
    have m1 : 0 < 2 * a * (j + 1) - y := by linarith
    have m2 : 2 * a * (j + 1) - y < a := by linarith
    have e : y = -(2 * a * (j + 1) - y) + 2 * a * ((j + 1 : ℤ) : ℝ) := by push_cast; ring
    constructor
    · calc fold a y = fold a (-(2 * a * (j + 1) - y) + 2 * a * ((j + 1 : ℤ) : ℝ)) := by rw [← e]
        _ = 2 * a * (j + 1) - y := by rw [fold_add ha.ne', fold_neg, fold_of_mem ha m1.le m2.le]
        _ = -1 * y + 2 * a * (j + 1) := by ring
    · calc sgn a y = sgn a (-(2 * a * (j + 1) - y) + 2 * a * ((j + 1 : ℤ) : ℝ)) := by rw [← e]
        _ = -1 := by rw [sgn_add ha.ne', sgn_neg, sgn_of_mem ha m1 m2]

private lemma off_of_cell (ha : 0 < a) {x : ℝ} {i : ℤ} (h1 : a * i < x) (h2 : x < a * (i + 1)) :
    ∀ k : ℤ, x ≠ a * k := by
  intro k hk
  rw [hk] at h1 h2
  have h3 : (i : ℝ) < k := lt_of_mul_lt_mul_left h1 ha.le
  have h4 : (k : ℝ) < i + 1 := lt_of_mul_lt_mul_left h2 ha.le
  have h5 : i < k := by exact_mod_cast h3
  have h6 : k < i + 1 := by exact_mod_cast h4
  omega

private lemma between {lo hi u v θ : ℝ} (hu : lo < u ∧ u < hi) (hv : lo < v ∧ v < hi)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : lo < u + θ * (v - u) ∧ u + θ * (v - u) < hi := by
  have e : u + θ * (v - u) = (1 - θ) * u + θ * v := by ring
  have h1' : 0 ≤ 1 - θ := by linarith
  rw [e]
  constructor
  · have hμ : 0 < min (u - lo) (v - lo) := lt_min (by linarith) (by linarith)
    have a1 := mul_le_mul_of_nonneg_left (min_le_left (u - lo) (v - lo)) h1'
    have a2 := mul_le_mul_of_nonneg_left (min_le_right (u - lo) (v - lo)) h0
    nlinarith
  · have hμ : 0 < min (hi - u) (hi - v) := lt_min (by linarith) (by linarith)
    have a1 := mul_le_mul_of_nonneg_left (min_le_left (hi - u) (hi - v)) h1'
    have a2 := mul_le_mul_of_nonneg_left (min_le_right (hi - u) (hi - v)) h0
    nlinarith

/-- **Moving across the band.**  Two points of `Dom` in the same open cell, with transverse
coordinates in the same unit interval, have folded states in the same family. -/
theorem sameFam_cell (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P P' : ℂ} {i j k : ℤ}
    (c1 : a * i < P.re ∧ P.re < a * (i + 1)) (c2 : b * j < P.im ∧ P.im < b * (j + 1))
    (c1' : a * i < P'.re ∧ P'.re < a * (i + 1)) (c2' : b * j < P'.im ∧ P'.im < b * (j + 1))
    (hk : (k : ℝ) < Ffun a b m n P ∧ Ffun a b m n P < k + 1)
    (hk' : (k : ℝ) < Ffun a b m n P' ∧ Ffun a b m n P' < k + 1) :
    (sys a b).SameFam (foldState a b P (Vvec a b m n)) (foldState a b P' (Vvec a b m n)) := by
  obtain ⟨σ₁, d₁, h₁⟩ := fold_cell ha i
  obtain ⟨σ₂, d₂, h₂⟩ := fold_cell hb j
  -- the folded state of a point of the cell with transverse coordinate in `(k, k + 1)`
  have hcell : ∀ Y : ℂ, (a * i < Y.re ∧ Y.re < a * (i + 1)) → (b * j < Y.im ∧ Y.im < b * (j + 1)) →
      ((k : ℝ) < Ffun a b m n Y ∧ Ffun a b m n Y < k + 1) →
      Dom a b m n Y ∧ foldState a b Y (Vvec a b m n) =
        ⟨(), ⟨σ₁ * Y.re + d₁, σ₂ * Y.im + d₂⟩,
          ⟨σ₁ * (Vvec a b m n).re, σ₂ * (Vvec a b m n).im⟩⟩ := by
    intro Y y1 y2 y3
    refine ⟨⟨⟨off_of_cell ha y1.1 y1.2, off_of_cell hb y2.1 y2.2⟩, fun c hc => ?_⟩, ?_⟩
    · rw [hc] at y3
      have h5 : k < c := by exact_mod_cast y3.1
      have h6 : c < k + 1 := by exact_mod_cast y3.2
      omega
    · simp only [foldState, foldPos, (h₁ Y.re y1.1 y1.2).1, (h₁ Y.re y1.1 y1.2).2,
        (h₂ Y.im y2.1 y2.2).1, (h₂ Y.im y2.1 y2.2).2]
  obtain ⟨hD, hS⟩ := hcell P c1 c2 hk
  obtain ⟨hD', hS'⟩ := hcell P' c1' c2' hk'
  have hst := foldState_periodic ha hb hmn hD
  have hst' := foldState_periodic ha hb hmn hD'
  -- the points of the segment
  have hseg : ∀ y ∈ segment ℝ (foldState a b P (Vvec a b m n)).pos
      (foldState a b P' (Vvec a b m n)).pos,
      (⟨(), y, (foldState a b P (Vvec a b m n)).vel⟩ : State Unit) ∈ (sys a b).periodicStates := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
    have hF : Ffun a b m n (P + θ • (P' - P)) =
        Ffun a b m n P + θ * (Ffun a b m n P' - Ffun a b m n P) := by
      simp only [Ffun, line_re, line_im, Complex.sub_re, Complex.sub_im]
      ring
    obtain ⟨hDY, hSY⟩ := hcell (P + θ • (P' - P))
      (by rw [line_re, Complex.sub_re]; exact between c1 c1' hθ0 hθ1)
      (by rw [line_im, Complex.sub_im]; exact between c2 c2' hθ0 hθ1)
      (by rw [hF]; exact between hk hk' hθ0 hθ1)
    have hper := foldState_periodic ha hb hmn hDY
    rw [hSY] at hper
    rw [hS, hS']
    convert hper using 2
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
      ring
    · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
      ring
  refine PolySystem.sameFam_of_transverse hst hst' ⟨rfl, by rw [hS, hS'], fun y hy => ?_, hseg⟩
  exact (hseg y hy).1

lemma foldState_neg (P V : ℂ) : foldState a b (-P) V = (foldState a b P V).rev := by
  simp only [foldState, foldPos, State.rev, Complex.neg_re, Complex.neg_im, fold_neg, sgn_neg]
  congr 1
  apply Complex.ext <;> simp

lemma Ffun_neg (P : ℂ) : Ffun a b m n (-P) = -Ffun a b m n P := by
  simp only [Ffun, Complex.neg_re, Complex.neg_im]
  ring

lemma Dom.neg {P : ℂ} (hP : Dom a b m n P) : Dom a b m n (-P) := by
  refine ⟨⟨fun k hk => hP.1.1 (-k) ?_, fun k hk => hP.1.2 (-k) ?_⟩, fun c hc => hP.2 (-c) ?_⟩
  · rw [Complex.neg_re] at hk
    push_cast
    linarith
  · rw [Complex.neg_im] at hk
    push_cast
    linarith
  · rw [Ffun_neg] at hc
    push_cast
    linarith

/-- **Reversal.** -/
theorem sameFam_neg (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P : ℂ}
    (hP : Dom a b m n P) :
    (sys a b).SameFam (foldState a b P (Vvec a b m n)) (foldState a b (-P) (Vvec a b m n)) :=
  PolySystem.sameFam_of_reversal (foldState_periodic ha hb hmn hP)
    (foldState_periodic ha hb hmn hP.neg) (foldState_neg P _)

/-- A point of a prescribed cell with a prescribed transverse coordinate. -/
lemma exists_cell_point (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {c : ℝ} {k i j : ℤ}
    (hk : (k : ℝ) < c ∧ c < k + 1) (hij : (n : ℤ) * i - (m : ℤ) * j = k + m) :
    ∃ Z : ℂ, (a * i < Z.re ∧ Z.re < a * (i + 1)) ∧ (b * j < Z.im ∧ Z.im < b * (j + 1)) ∧
      Ffun a b m n Z = c := by
  have hmn1 : (1 : ℝ) ≤ (m : ℝ) + n := by
    have : 1 ≤ m + n := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : n = 1 := by simpa using hmn
        omega
      · omega
    exact_mod_cast this
  have hmn0 : (0 : ℝ) < (m : ℝ) + n := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (c - k) / ((m : ℝ) + n) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (by linarith) hmn0
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hmn0]; linarith
  have hθe : ((m : ℝ) + n) * θ = c - k := by rw [hθ]; field_simp
  have hijR : (n : ℝ) * i - (m : ℝ) * j = k + m := by exact_mod_cast hij
  refine ⟨⟨a * (i + θ), b * (j + 1 - θ)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · show a * i < a * (i + θ)
    nlinarith
  · show a * (i + θ) < a * (i + 1)
    nlinarith
  · show b * j < b * (j + 1 - θ)
    nlinarith
  · show b * (j + 1 - θ) < b * (j + 1)
    nlinarith
  · show n * (a * (i + θ)) / a - m * (b * (j + 1 - θ)) / b = c
    field_simp
    linarith

private lemma floor_neg_of_off' {u : ℝ} (hu : ∀ k : ℤ, u ≠ k) : ⌊-u⌋ = -⌊u⌋ - 1 := by
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h4 : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne h1 fun h => hu ⌊u⌋ h.symm
  push_cast
  constructor <;> linarith

private lemma floor_bounds {u : ℝ} (hu : ∀ k : ℤ, u ≠ k) : (⌊u⌋ : ℝ) < u ∧ u < ⌊u⌋ + 1 :=
  ⟨lt_of_le_of_ne (Int.floor_le u) fun h => hu ⌊u⌋ h.symm, Int.lt_floor_add_one u⟩

/-- Two points of `Dom` whose transverse coordinates have the same integer part have folded
states in the same family. -/
theorem sameFam_of_floor_eq (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P P' : ℂ}
    (hP : Dom a b m n P) (hP' : Dom a b m n P')
    (hfl : ⌊Ffun a b m n P⌋ = ⌊Ffun a b m n P'⌋) :
    (sys a b).SameFam (foldState a b P (Vvec a b m n)) (foldState a b P' (Vvec a b m n)) := by
  obtain ⟨k, hkdef⟩ : ∃ k, k = ⌊Ffun a b m n P⌋ := ⟨_, rfl⟩
  have hk := floor_bounds hP.2
  have hk' := floor_bounds hP'.2
  rw [← hfl] at hk'
  rw [← hkdef] at hk hk'
  obtain ⟨i, j, hij⟩ := exists_int_combination hmn (k + m)
  obtain ⟨Z, z1, z2, zF⟩ := exists_cell_point ha hb hmn hk hij
  obtain ⟨Z', z1', z2', zF'⟩ := exists_cell_point ha hb hmn hk' hij
  obtain ⟨t, ht⟩ := exists_time_of_Ffun_eq ha hb hmn zF
  obtain ⟨t', ht'⟩ := exists_time_of_Ffun_eq ha hb hmn zF'
  have hZoff : OffGrid a b Z := ⟨off_of_cell ha z1.1 z1.2, off_of_cell hb z2.1 z2.2⟩
  have hZ'off : OffGrid a b Z' := ⟨off_of_cell ha z1'.1 z1'.2, off_of_cell hb z2'.1 z2'.2⟩
  have s1 := sameFam_line ha hb hmn hP t (ht ▸ hZoff)
  have s2 := sameFam_line ha hb hmn hP' t' (ht' ▸ hZ'off)
  rw [← ht] at s1
  rw [← ht'] at s2
  have s3 := sameFam_cell ha hb hmn z1 z2 z1' z2' (zF ▸ hk) (zF' ▸ hk')
  exact (s1.trans s3).trans s2.symm

/-- Translating a point of `Dom` by the lattice `2 a ℤ × 2 b ℤ` changes the transverse
coordinate by any prescribed even integer and does not change the folded state. -/
lemma exists_shift (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P : ℂ}
    (hP : Dom a b m n P) (e : ℤ) : ∃ P'' : ℂ, Dom a b m n P'' ∧
      foldState a b P'' (Vvec a b m n) = foldState a b P (Vvec a b m n) ∧
      Ffun a b m n P'' = Ffun a b m n P + 2 * e := by
  obtain ⟨i, j, hij⟩ := exists_int_combination hmn e
  have hijR : (n : ℝ) * i - (m : ℝ) * j = e := by exact_mod_cast hij
  have hF : Ffun a b m n (P + ⟨2 * a * i, 2 * b * j⟩) = Ffun a b m n P + 2 * e := by
    simp only [Ffun, Complex.add_re, Complex.add_im]
    rw [← hijR]
    field_simp
    ring
  refine ⟨P + ⟨2 * a * i, 2 * b * j⟩, ⟨⟨fun k hk => hP.1.1 (k - 2 * i) ?_,
    fun k hk => hP.1.2 (k - 2 * j) ?_⟩, fun c hc => hP.2 (c - 2 * e) ?_⟩,
    foldState_add_lattice ha hb _ _ ⟨i, rfl⟩ ⟨j, rfl⟩, hF⟩
  · rw [Complex.add_re] at hk
    push_cast
    linarith
  · rw [Complex.add_im] at hk
    push_cast
    linarith
  · rw [hF] at hc
    push_cast
    linarith

/-- **All periodic states of class `(m, n)` are in one family.** -/
theorem sameFam_all (ha : 0 < a) (hb : 0 < b) (hmn : Nat.Coprime m n) {P P' : ℂ}
    (hP : Dom a b m n P) (hP' : Dom a b m n P') :
    (sys a b).SameFam (foldState a b P (Vvec a b m n)) (foldState a b P' (Vvec a b m n)) := by
  -- it is enough to reach the integer part of `F(P')` by even shifts
  have key : ∀ {P₁ : ℂ}, Dom a b m n P₁ → ∀ e : ℤ,
      ⌊Ffun a b m n P'⌋ = ⌊Ffun a b m n P₁⌋ + 2 * e →
      (sys a b).SameFam (foldState a b P₁ (Vvec a b m n)) (foldState a b P' (Vvec a b m n)) := by
    intro P₁ hP₁ e he
    obtain ⟨P'', hD, hS, hF⟩ := exists_shift ha hb hmn hP₁ e
    rw [← hS]
    refine sameFam_of_floor_eq ha hb hmn hD hP' ?_
    rw [hF, he]
    have : (2 : ℝ) * e = ((2 * e : ℤ) : ℝ) := by push_cast; ring
    rw [this, Int.floor_add_intCast]
  rcases Int.emod_two_eq_zero_or_one (⌊Ffun a b m n P'⌋ - ⌊Ffun a b m n P⌋) with h | h
  · exact key hP ((⌊Ffun a b m n P'⌋ - ⌊Ffun a b m n P⌋) / 2) (by omega)
  · refine (sameFam_neg ha hb hmn hP).trans
      (key hP.neg ((⌊Ffun a b m n P'⌋ + ⌊Ffun a b m n P⌋ + 1) / 2) ?_)
    rw [Ffun_neg, floor_neg_of_off' hP.2]
    omega

end Rect

end RationalBilliards
