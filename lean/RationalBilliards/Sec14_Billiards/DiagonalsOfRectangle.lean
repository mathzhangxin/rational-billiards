/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.GeneralizedDiagonals
import RationalBilliards.Sec14_Billiards.RectangleConstant

/-!
# The generalized diagonals of a rectangle

For the rectangle with sides `a`, `b`: in each of the four corners there is one generalized diagonal
in the direction of each pair of coprime natural numbers `m, n ≥ 1`; its length is `|(a m, b n)|`.
Every diagonal is counted from both of its ends, and none is its own reverse.  This is the analogue
for diagonals of Example 14.4 of the paper (tex 5603–5614, `N_Q(R) ~ 3/(8πab) R²`).

* `Rect.diagonalStarts_rect`: the diagonals of the rectangle, with orientation;
* `Rect.selfReverse_rect`: none is its own reverse;
* **`Rect.diagonalCount_eq`**: `D_Q(R) = 2 #{(m, n) coprime, m, n ≥ 1, |(a m, b n)| ≤ R}`;
* **`Rect.diagonal_asymptotic`**: `D_Q(R) / R² → 3 / (π a b)`.

The proof is direct, by folding the plane; the unfolding surface is not used.  No `sorry`, no axiom.
-/

open Set Filter Topology Real

namespace RationalBilliards

namespace Rect

open PolySystem Sat18Cnt

variable {a b : ℝ}

/-- (D) the sign of the velocities that point into the rectangle at the lower (`false`) or upper
(`true`) end of a side -/
def sg' (i : Bool) : ℝ := if i then -1 else 1

lemma sg'_sq (i : Bool) : sg' i * sg' i = 1 := by cases i <;> simp [sg']

/-- (D) the four corners -/
def cp (a b : ℝ) (i : Bool × Bool) : ℂ := ⟨if i.1 then a else 0, if i.2 then b else 0⟩

lemma mem_ends_rect {p : ℂ} : p ∈ ends (Table.rect a b) ↔ ∃ i, p = cp a b i := by
  simp only [ends, Table.rect, Finset.mem_insert, Finset.mem_singleton, mem_ofPred_eq, cp,
    Prod.exists, Bool.exists_bool, exists_eq_or_imp, exists_eq_left, Bool.false_eq_true,
    ↓reduceIte]
  tauto

lemma cp_corner (i : Bool × Bool) : Corner a b (cp a b i) := by
  obtain ⟨i, j⟩ := i
  cases i <;> cases j <;> simp [Corner, cp]

/-- one coordinate of a trajectory from a corner to a corner -/
lemma coord (ha : 0 < a) (i : Bool) {v ℓ : ℝ} (hℓ : 0 < ℓ) (hv : 0 < sg' i * v) {k : ℤ}
    (h : (if i then a else 0) + ℓ * v = a * k) : ∃ m : ℕ, 0 < m ∧ ℓ * v = sg' i * (a * m) := by
  cases i
  · simp only [sg', Bool.false_eq_true, ↓reduceIte, one_mul, zero_add] at h hv ⊢
    have h1 : 0 < (k : ℝ) := by
      have : 0 < a * k := by rw [← h]; exact mul_pos hℓ hv
      exact (mul_pos_iff_of_pos_left ha).1 this
    have h2 : 0 < k := by exact_mod_cast h1
    lift k to ℕ using h2.le
    exact ⟨k, by exact_mod_cast h2, by rw [h]; push_cast; ring⟩
  · simp only [sg', ↓reduceIte] at h hv ⊢
    have h1 : (k : ℝ) < 1 := by
      have h2 := mul_pos hℓ hv
      by_contra hk
      rw [not_lt] at hk
      nlinarith
    have h2' : k < 1 := by exact_mod_cast h1
    have h2 : 0 < 1 - k := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2.le
    refine ⟨m, by omega, ?_⟩
    have h3 : (1 : ℝ) - k = m := by exact_mod_cast hm
    rw [← h3]; linarith

lemma eq_of_coprime {m n m' n' : ℕ} (h : Nat.Coprime m n) (h' : Nat.Coprime m' n') (hm : 0 < m)
    (hm' : 0 < m') (he : m * n' = m' * n) : m = m' ∧ n = n' := by
  have h1 : m ∣ m' := h.dvd_of_dvd_mul_right (he ▸ dvd_mul_right m n')
  have h2 : m' ∣ m := h'.dvd_of_dvd_mul_right (he ▸ dvd_mul_right m' n)
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hm he).symm⟩

/-- (D) the direction of the diagonal `(m, n)` at the corner `i` -/
noncomputable def dirOf (a b : ℝ) (i : Bool × Bool) (m n : ℕ) : ℂ :=
  ⟨sg' i.1 * (a * m) / len0 a b m n, sg' i.2 * (b * n) / len0 a b m n⟩

lemma dirOf_inj (ha : 0 < a) (hb : 0 < b) {i : Bool × Bool} {m n m' n' : ℕ} (hm : 0 < m)
    (hm' : 0 < m') (h : Nat.Coprime m n) (h' : Nat.Coprime m' n')
    (he : dirOf a b i m n = dirOf a b i m' n') : m = m' ∧ n = n' := by
  have hL := len0_pos ha hb h
  have hL' := len0_pos ha hb h'
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp only [dirOf] at h1 h2
  have s1 := sg'_sq i.1
  have s2 := sg'_sq i.2
  rw [div_eq_div_iff hL.ne' hL'.ne'] at h1 h2
  have e1 : (m : ℝ) * len0 a b m' n' = m' * len0 a b m n := by
    refine mul_left_cancel₀ ha.ne' ?_
    linear_combination sg' i.1 * h1 - (a * m * len0 a b m' n' - a * m' * len0 a b m n) * s1
  have e2 : (n : ℝ) * len0 a b m' n' = n' * len0 a b m n := by
    refine mul_left_cancel₀ hb.ne' ?_
    linear_combination sg' i.2 * h2 - (b * n * len0 a b m' n' - b * n' * len0 a b m n) * s2
  refine eq_of_coprime h h' hm hm' ?_
  have e3 : (m : ℝ) * n' = m' * n := by
    refine mul_right_cancel₀ (mul_pos hL hL').ne' ?_
    linear_combination n' * len0 a b m n * e1 - m' * len0 a b m n * e2
  exact_mod_cast e3

lemma norm_dirOf (ha : 0 < a) (hb : 0 < b) (i : Bool × Bool) {m n : ℕ} (h : Nat.Coprime m n) :
    ‖dirOf a b i m n‖ = 1 := by
  have hL := len0_pos ha hb h
  have h1 : ‖dirOf a b i m n‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [dirOf]
    have h2 := len0_sq a b m n
    have h3 : len0 a b m n ^ 2 ≠ 0 := (pow_pos hL 2).ne'
    field_simp
    linear_combination (a * m) ^ 2 * sg'_sq i.1 + (b * n) ^ 2 * sg'_sq i.2 - h2
  nlinarith [norm_nonneg (dirOf a b i m n)]

lemma sum_segLength (ha : 0 < a) (hb : 0 < b) {st : State Unit} (h : Good a b st)
    (hn : ‖st.vel‖ = 1) : ∀ (k : ℕ) (x : State Unit), (sys a b).orbit st k = some x →
      ∑ l ∈ Finset.range (k + 1), (sys a b).segLength ((sys a b).orbit st l) =
        time a b st k + (sys a b).hitTime x := by
  have hseg : ∀ (k : ℕ) (x : State Unit), (sys a b).orbit st k = some x →
      (sys a b).segLength ((sys a b).orbit st k) = (sys a b).hitTime x := fun k x hx => by
    rw [hx]
    show (sys a b).hitTime x * ‖x.vel‖ = _
    rw [(orbit_spec ha hb h k x hx).2.1, hn, mul_one]
  intro k
  induction k with
  | zero => intro x hx; rw [Finset.sum_range_one, hseg 0 x hx, time_zero, zero_add]
  | succ k ih =>
    intro x hx
    obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 hx
    rw [Finset.sum_range_succ, ih y hy, hseg _ x hx, time_succ_of hy]

lemma good_of_isConn {c x : State Unit} {k : ℕ} {ℓ : ℝ} (h : (sys a b).IsConn c k x ℓ) :
    Good a b c := by
  refine ⟨norm_ne_zero_iff.1 (by rw [h.norm]; exact one_ne_zero), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT h.enter] with t ht using mem_Q_of_lt_hitTime ht.1 ht.2

/-- a good state at a corner has a velocity that points into the rectangle -/
lemma sg'_pos {i : Bool × Bool} {w : ℂ} (h : Good a b ⟨(), cp a b i, w⟩) :
    0 < sg' i.1 * w.re ∧ 0 < sg' i.2 * w.im := by
  have : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  obtain ⟨τ, h1, h2⟩ := (h.2.and self_mem_nhdsWithin).exists
  have h2 : (0 : ℝ) < τ := h2
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_Q.1 h1
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, cp] at a1 a2 a3 a4
  obtain ⟨i, j⟩ := i
  constructor
  · cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, sg', one_mul] at a1 ⊢
      exact (mul_pos_iff_of_pos_left h2).1 a1
    · simp only [↓reduceIte, sg'] at a2 ⊢
      nlinarith
  · cases j
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, sg', one_mul] at a3 ⊢
      exact (mul_pos_iff_of_pos_left h2).1 a3
    · simp only [↓reduceIte, sg'] at a4 ⊢
      nlinarith

lemma lattice_of (i : Bool × Bool) {w : ℂ} {τ : ℝ} {m n : ℤ} (h1 : τ * w.re = sg' i.1 * (a * m))
    (h2 : τ * w.im = sg' i.2 * (b * n)) : LatticeCorner a b (cp a b i + τ • w) := by
  obtain ⟨i, j⟩ := i
  constructor
  · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, h1, cp]
    cases i
    · exact ⟨m, by simp [sg']⟩
    · exact ⟨1 - m, by simp [sg']; ring⟩
  · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, h2, cp]
    cases j
    · exact ⟨n, by simp [sg']⟩
    · exact ⟨1 - n, by simp [sg']; ring⟩

/-- **a diagonal of the rectangle has the direction of a coprime pair**, and its length is the
length of `(a m, b n)` -/
theorem exists_pair (ha : 0 < a) (hb : 0 < b) {i : Bool × Bool} {w : ℂ} {x : State Unit} {k : ℕ}
    {ℓ : ℝ} (h : (sys a b).IsConn ⟨(), cp a b i, w⟩ k x ℓ) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ ℓ = len0 a b m n ∧ w = dirOf a b i m n := by
  have hG := good_of_isConn h
  have hℓ : ℓ = time a b ⟨(), cp a b i, w⟩ k + (sys a b).hitTime x :=
    h.len.trans (sum_segLength ha hb hG h.norm k x h.orbit)
  have hspec := orbit_spec ha hb hG k x h.orbit
  have hx0 := hspec.1.hitTime_pos ha hb
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith [time_nonneg (a := a) (b := b) ⟨(), cp a b i, w⟩ k]
  have hcor : Corner a b ((sys a b).hitPoint x) := by
    obtain ⟨j, hj⟩ := mem_ends_rect.1 (Table.mem_obstacles_billiard.1 h.stop)
    rw [hj]; exact cp_corner j
  have hlat : LatticeCorner a b (cp a b i + ℓ • w) := by
    refine latticeCorner_of_foldPos ha hb ?_
    have h1 := congrArg State.pos (hspec.2.2.2 ((sys a b).hitTime x))
    change foldPos a b ((sys a b).hitPoint x) = foldPos a b (cp a b i + _ • w) at h1
    rw [← hℓ, foldPos_of_mem_closure ha hb (hcor.mem_closure ha hb)] at h1
    rw [← h1]; exact hcor
  obtain ⟨s1, s2⟩ := sg'_pos hG
  obtain ⟨⟨k₁, hk₁⟩, k₂, hk₂⟩ := hlat
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, cp] at hk₁ hk₂
  obtain ⟨m, hm, hmw⟩ := coord ha i.1 hℓ0 s1 hk₁
  obtain ⟨n, hn, hnw⟩ := coord hb i.2 hℓ0 s2 hk₂
  have hcop : Nat.Coprime m n := by
    by_contra hne
    set d := Nat.gcd m n with hd
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hm
    have hd1 : 1 < d := lt_of_le_of_ne hd0 (Ne.symm hne)
    obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m n
    obtain ⟨n', hn'⟩ := Nat.gcd_dvd_right m n
    rw [← hd] at hm' hn'
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    have hd1' : (1 : ℝ) < d := by exact_mod_cast hd1
    refine no_corner_before ha hb hG k x h.orbit (ℓ / d) (div_pos hℓ0 hdr) ?_
      (lattice_of i (m := m') (n := n') ?_ ?_)
    · rw [← hℓ]; exact div_lt_self hℓ0 hd1'
    · show ℓ / d * w.re = _
      rw [div_mul_eq_mul_div, hmw, div_eq_iff hdr.ne', show (m : ℝ) = d * m' by exact_mod_cast hm']
      push_cast; ring
    · show ℓ / d * w.im = _
      rw [div_mul_eq_mul_div, hnw, div_eq_iff hdr.ne', show (n : ℝ) = d * n' by exact_mod_cast hn']
      push_cast; ring
  have hℓ2 : ℓ = len0 a b m n := by
    have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h2 := Complex.sq_norm w
      rw [show ‖w‖ = 1 from h.norm, Complex.normSq_apply] at h2
      linarith
    have h3 : ℓ ^ 2 = (a * m) ^ 2 + (b * n) ^ 2 := by
      have e1 : (ℓ * w.re) ^ 2 = (sg' i.1 * (a * m)) ^ 2 := by rw [hmw]
      have e2 : (ℓ * w.im) ^ 2 = (sg' i.2 * (b * n)) ^ 2 := by rw [hnw]
      linear_combination -ℓ ^ 2 * h1 + e1 + e2 + (a * m) ^ 2 * sg'_sq i.1 +
        (b * n) ^ 2 * sg'_sq i.2
    rw [len0, ← h3, Real.sqrt_sq hℓ0.le]
  refine ⟨m, n, hm, hn, hcop, hℓ2, Complex.ext ?_ ?_⟩
  · simp only [dirOf]
    rw [← hℓ2, eq_div_iff hℓ0.ne', ← hmw, mul_comm]
  · simp only [dirOf]
    rw [← hℓ2, eq_div_iff hℓ0.ne', ← hnw, mul_comm]

/-- **in each corner there is a diagonal in the direction of each coprime pair** -/
theorem exists_isConn (ha : 0 < a) (hb : 0 < b) (i : Bool × Bool) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (h : Nat.Coprime m n) :
    ∃ k x, (sys a b).IsConn ⟨(), cp a b i, dirOf a b i m n⟩ k x (len0 a b m n) := by
  classical
  have hL := len0_pos ha hb h
  have hW := sys_wellFormed ha hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ℓ := len0 a b m n with hℓ
  set w := dirOf a b i m n with hw
  have hwn : ‖w‖ = 1 := norm_dirOf ha hb i h
  have hmw : ∀ t : ℝ, t * ℓ * w.re = sg' i.1 * (a * (t * m)) := fun t => by
    show t * ℓ * (sg' i.1 * (a * m) / ℓ) = _
    field_simp
  have hnw : ∀ t : ℝ, t * ℓ * w.im = sg' i.2 * (b * (t * n)) := fun t => by
    show t * ℓ * (sg' i.2 * (b * n) / ℓ) = _
    field_simp
  have hG : Good a b ⟨(), cp a b i, w⟩ := by
    refine ⟨norm_ne_zero_iff.1 (by rw [show ‖_‖ = 1 from hwn]; exact one_ne_zero), ?_⟩
    have h1 : 0 < a * m / ℓ := by positivity
    have h2 : 0 < b * n / ℓ := by positivity
    have e1 : w.re = sg' i.1 * (a * m / ℓ) := by rw [hw, dirOf]; ring
    have e2 : w.im = sg' i.2 * (b * n / ℓ) := by rw [hw, dirOf]; ring
    obtain ⟨i, j⟩ := i
    simp only at e1 e2
    refine eventually_mem_Q ?_ ?_ ?_ ?_
    · cases i
      · exact Or.inr ⟨by simp [cp], by rw [show State.vel _ = w from rfl, e1]; simpa [sg'] using h1⟩
      · exact Or.inl (by simpa [cp] using ha)
    · cases i
      · exact Or.inl (by simpa [cp] using ha)
      · exact Or.inr ⟨by simp [cp], by rw [show State.vel _ = w from rfl, e1]; simpa [sg'] using h1⟩
    · cases j
      · exact Or.inr ⟨by simp [cp], by rw [show State.vel _ = w from rfl, e2]; simpa [sg'] using h2⟩
      · exact Or.inl (by simpa [cp] using hb)
    · cases j
      · exact Or.inl (by simpa [cp] using hb)
      · exact Or.inr ⟨by simp [cp], by rw [show State.vel _ = w from rfl, e2]; simpa [sg'] using h2⟩
  have hlat : LatticeCorner a b (cp a b i + ℓ • w) := by
    have h1 := hmw 1
    have h2 := hnw 1
    rw [one_mul, one_mul] at h1 h2
    exact lattice_of i (m := m) (n := n) (by rw [h1]; push_cast; ring)
      (by rw [h2]; push_cast; ring)
  -- the trajectory stops
  have hstop : ∃ k, (sys a b).orbit ⟨(), cp a b i, w⟩ k = none := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k, ∃ x, (sys a b).orbit ⟨(), cp a b i, w⟩ k = some x := fun k =>
      Option.ne_none_iff_exists'.1 (hcon k)
    set θ : ℝ := 1 / (m + n + 1) with hθ
    have hθ0 : 0 < θ := by positivity
    have hθm : θ * m < 1 := by rw [hθ, div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    have hθn : θ * n < 1 := by rw [hθ, div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    have key : ∀ {c : ℝ} (j : Bool) (q : ℕ), 0 < c → 0 < q → θ * q < 1 → ∀ k : ℤ,
        (if j then c else 0) + sg' j * (c * ((1 + θ) * q)) ≠ c * k := by
      intro c j q hc hq hθq k he
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have h1 : (if j then (1 : ℝ) else 0) + sg' j * ((1 + θ) * q) = k := by
        refine mul_left_cancel₀ hc.ne' ?_
        rw [← he]; cases j <;> simp [sg']; ring
      have h2 : 0 < θ * q := mul_pos hθ0 hq'
      cases j
      · simp only [sg', Bool.false_eq_true, ↓reduceIte] at h1
        have h3 : (0 : ℝ) < ((k - q : ℤ) : ℝ) := by push_cast; linarith
        have h4 : ((k - q : ℤ) : ℝ) < 1 := by push_cast; linarith
        have h3' : 0 < k - q := by exact_mod_cast h3
        have h4' : k - q < 1 := by exact_mod_cast h4
        omega
      · simp only [sg', ↓reduceIte] at h1
        have h3 : (0 : ℝ) < ((1 - k - q : ℤ) : ℝ) := by push_cast; linarith
        have h4 : ((1 - k - q : ℤ) : ℝ) < 1 := by push_cast; linarith
        have h3' : 0 < 1 - k - q := by exact_mod_cast h3
        have h4' : 1 - k - q < 1 := by exact_mod_cast h4
        omega
    have hoff : OffGrid a b (cp a b i + ((1 + θ) * ℓ) • w) := by
      constructor
      · intro k
        simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hmw, cp]
        exact key i.1 m ha hm hθm k
      · intro k
        simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, hnw, cp]
        exact key i.2 n hb hn hθn k
    obtain ⟨x, s, hx, -, h2, h3⟩ := exists_leg ha hb _ _ hG hall ((1 + θ) * ℓ) (by positivity)
      hoff rfl
    refine no_corner_before ha hb hG _ x hx ℓ hL ?_ hlat
    have : ℓ < (1 + θ) * ℓ := by nlinarith
    linarith
  have hk0 := Nat.find_spec hstop
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hstop = k + 1 := by
    cases hj : Nat.find hstop with
    | zero => rw [hj] at hk0; cases hk0
    | succ k => exact ⟨k, rfl⟩
  rw [hk] at hk0
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
    (Nat.find_min hstop (by rw [hk]; exact k.lt_succ_self))
  have hsx : (sys a b).step x = none := by
    change ((sys a b).orbit _ k).bind (sys a b).step = none at hk0
    rw [hx] at hk0; exact hk0
  have hcor : Corner a b ((sys a b).hitPoint x) := by
    rcases step_good ha hb (orbit_spec ha hb hG k x hx).1 with ⟨_, h1, -⟩ | ⟨-, h1⟩
    · rw [hsx] at h1; cases h1
    · exact h1
  have hend : (sys a b).hitPoint x ∈ ends (Table.rect a b) := by
    refine mem_ends_rect.2 ?_
    obtain ⟨h1, h2⟩ := hcor
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨(false, false), Complex.ext (by simpa [cp] using h1) (by simpa [cp] using h2)⟩
    · exact ⟨(false, true), Complex.ext (by simpa [cp] using h1) (by simpa [cp] using h2)⟩
    · exact ⟨(true, false), Complex.ext (by simpa [cp] using h1) (by simpa [cp] using h2)⟩
    · exact ⟨(true, true), Complex.ext (by simpa [cp] using h1) (by simpa [cp] using h2)⟩
  have hconn : (sys a b).IsConn ⟨(), cp a b i, w⟩ k x _ :=
    ⟨hwn, Table.mem_obstacles_billiard.2 (mem_ends_rect.2 ⟨i, rfl⟩), hG.hitTime_pos ha hb, hx,
      Table.mem_obstacles_billiard.2 hend, rfl⟩
  obtain ⟨m₁, n₁, h1, -, h3, h4, h5⟩ := exists_pair ha hb hconn
  obtain ⟨rfl, rfl⟩ := dirOf_inj ha hb hm h1 h h3 h5
  rw [h4] at hconn
  exact ⟨k, x, hconn⟩

/-- (D) the coprime pairs `m, n ≥ 1` with `|(a m, b n)| ≤ R` -/
def pairs (a b R : ℝ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ len0 a b p.1 p.2 ≤ R}

/-- **the diagonals of the rectangle with orientation** -/
theorem diagonalStarts_rect (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    (Table.rect a b).diagonalStarts R =
      (fun t : (Bool × Bool) × ℕ × ℕ => (cp a b t.1, dirOf a b t.1 t.2.1 t.2.2)) ''
        (univ ×ˢ pairs a b R) := by
  have hQ := Table.rect_isPolygonalDomain a b ha hb
  ext ⟨P, w⟩
  constructor
  · rintro ⟨P', w', ℓ, h, hR⟩
    obtain ⟨i, hi⟩ := mem_ends_rect.1 h.start
    obtain ⟨k, x, h1, -, -⟩ := (Table.isGenDiagonal_iff hQ).1 h
    simp only at hi h1
    rw [hi] at h1
    obtain ⟨m, n, a1, a2, a3, a4, a5⟩ := exists_pair ha hb h1
    exact ⟨(i, m, n), ⟨mem_univ _, a1, a2, a3, a4 ▸ hR⟩, Prod.ext hi.symm a5.symm⟩
  · rintro ⟨⟨i, m, n⟩, ⟨-, a1, a2, a3, a4⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain ⟨k, x, h1⟩ := exists_isConn ha hb i a1 a2 a3
    exact ⟨_, _, _, (Table.isGenDiagonal_iff hQ).2 ⟨k, x, h1, rfl, rfl⟩, a4⟩

/-- the four corners give the same number of diagonals -/
theorem ncard_starts_rect (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    ((Table.rect a b).diagonalStarts R).ncard = 4 * (pairs a b R).ncard := by
  rw [diagonalStarts_rect ha hb, InjOn.ncard_image, ncard_prod, ncard_univ]
  · simp
  · rintro ⟨i, m, n⟩ ⟨-, a1, -, a3, -⟩ ⟨i', m', n'⟩ ⟨-, b1, -, b3, -⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    have hi : i = i' := by
      obtain ⟨i, j⟩ := i
      obtain ⟨i', j'⟩ := i'
      have e1 := congrArg Complex.re h1
      have e2 := congrArg Complex.im h1
      simp only [cp] at e1 e2
      refine Prod.ext ?_ ?_
      · cases i <;> cases i' <;> simp [ha.ne, ha.ne'] at e1 ⊢
      · cases j <;> cases j' <;> simp [hb.ne, hb.ne'] at e2 ⊢
    subst hi
    obtain ⟨rfl, rfl⟩ := dirOf_inj ha hb a1 b1 a3 b3 h2
    rfl

/-- no diagonal of the rectangle is its own reverse -/
theorem selfReverse_rect (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    (Table.rect a b).selfReverse R = ∅ := by
  have hQ := Table.rect_isPolygonalDomain a b ha hb
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨P, w⟩ ⟨ℓ, h, hR⟩
  refine (h.not_generic hQ).2 fun g hg hv => ?_
  have hmem : (P, w) ∈ (Table.rect a b).diagonalStarts R := ⟨P, w, ℓ, h, hR⟩
  rw [diagonalStarts_rect ha hb] at hmem
  obtain ⟨⟨i, m, n⟩, ⟨-, a1, a2, a3, -⟩, h1⟩ := hmem
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h1
  have hL := len0_pos ha hb a3
  have hsg : ∀ i, sg' i ≠ 0 := fun i => by cases i <;> simp [sg']
  have a1' : (m : ℝ) ≠ 0 := by exact_mod_cast a1.ne'
  have a2' : (n : ℝ) ≠ 0 := by exact_mod_cast a2.ne'
  have hre : (dirOf a b i m n).re ≠ 0 :=
    div_ne_zero (mul_ne_zero (hsg _) (mul_ne_zero ha.ne' a1')) hL.ne'
  have him : (dirOf a b i m n).im ≠ 0 :=
    div_ne_zero (mul_ne_zero (hsg _) (mul_ne_zero hb.ne' a2')) hL.ne'
  have hg' : g ∈ range el := by rw [← reflGroup_rect ha hb]; exact hg
  obtain ⟨⟨p, q⟩, rfl⟩ := hg'
  simp only [el_apply] at hv ⊢
  set w := dirOf a b i m n
  cases p <;> cases q <;> simp [Complex.ext_iff] at hv ⊢ <;> exfalso <;>
    rcases hv with hv | hv <;>
      first
      | exact hre (by linarith)
      | exact him (by linarith)

/-- **the number of generalized diagonals of the rectangle**: twice the number of coprime pairs -/
theorem diagonalCount_eq (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    ((Table.rect a b).diagonalCount R).toNat = 2 * (pairs a b R).ncard := by
  have h1 := Table.two_mul_diagonalCount (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb) R
  rw [selfReverse_rect ha hb, ncard_empty, ncard_starts_rect ha hb] at h1
  omega

/-- the pairs and the count of the periodic families -/
lemma ncard_pairs_near (ha : 0 < a) (hb : 0 < b) {R : ℝ} (hR : 0 ≤ R) :
    |((pairs a b R).ncard : ℝ) - (Table.rect a b).N (2 * R)| ≤ 2 := by
  have hfin : (natSet a b (2 * R)).Finite := finite_natSet ha hb (by linarith)
  have h1 : pairs a b R ⊆ natSet a b (2 * R) := by
    rintro p ⟨-, -, h3, h4⟩; exact ⟨h3, by linarith⟩
  have h2 : natSet a b (2 * R) ⊆ pairs a b R ∪ {(0, 1), (1, 0)} := by
    rintro ⟨m, n⟩ ⟨h3, h4⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · right; left; have : n = 1 := by simpa using h3
      rw [this]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · right; right; have : m = 1 := by simpa using h3
      rw [this]; rfl
    · exact Or.inl ⟨hm, hn, h3, by linarith⟩
  have h3 := ncard_le_ncard h1 hfin
  have h4 := (ncard_le_ncard h2 ((hfin.subset h1).union (toFinite _))).trans (ncard_union_le _ _)
  have h5 : ({(0, 1), (1, 0)} : Set (ℕ × ℕ)).ncard ≤ 2 := (ncard_pair (by simp)).le
  rw [show (Table.rect a b).N (2 * R) = (natSet a b (2 * R)).ncard from N_eq_ncard ha hb _]
  have h6 : ((pairs a b R).ncard : ℝ) ≤ (natSet a b (2 * R)).ncard := by exact_mod_cast h3
  have h7 : ((natSet a b (2 * R)).ncard : ℝ) ≤ (pairs a b R).ncard + 2 := by
    exact_mod_cast h4.trans (Nat.add_le_add_left h5 _)
  rw [abs_le]; constructor <;> linarith

/-- **the generalized diagonals of a rectangle**: `D_Q(R) / R² → 3 / (π a b)` -/
theorem diagonal_asymptotic (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R : ℝ => (((Table.rect a b).diagonalCount R).toNat : ℝ) / R ^ 2) atTop
      (𝓝 (3 / (π * a * b))) := by
  have h1 := (rect_asymptotic ha hb).comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have h2 := h1.const_mul 8
  have h3 : Tendsto (fun R : ℝ => 4 / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hπ := Real.pi_pos
  rw [show 8 * (3 / (8 * π * a * b)) = 3 / (π * a * b) by field_simp] at h2
  refine tendsto_of_tendsto_of_dist h2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ h3)
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hR2 : 0 < R ^ 2 := by positivity
  have h4 := ncard_pairs_near ha hb hR.le
  rw [Real.dist_eq, le_div_iff₀ hR2, diagonalCount_eq ha hb]
  simp only [Function.comp_apply, id]
  rw [← abs_of_pos hR2, ← abs_mul, abs_of_pos hR2]
  have h5 : (8 * (((Table.rect a b).N (2 * R) : ℝ) / (2 * R) ^ 2) -
      ((2 * (pairs a b R).ncard : ℕ) : ℝ) / R ^ 2) * R ^ 2 =
      -(2 * (((pairs a b R).ncard : ℝ) - (Table.rect a b).N (2 * R))) := by
    push_cast; field_simp; ring
  rw [h5, abs_neg, abs_mul, abs_two]
  linarith

end Rect

end RationalBilliards
