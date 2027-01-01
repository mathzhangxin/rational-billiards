/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.RectOrbit

/-!
# Billiards in a rectangle: the periodic trajectories

A unit vector `w` has class `(m, n)` (a pair of coprime natural numbers) if
`(|w.re|, |w.im|) = (a m, b n) / L₀`, where `L₀ = √((a m)² + (b n)²)`.

* `Rect.periodic_of_cornerFree`: a state of class `(m, n)` in the open rectangle whose straight
  line misses the corner lattice is periodic, and returns after the time `2 L₀`;
* `Rect.periodic_spec`: every periodic state has a class `(m, n)`; its straight line misses the
  corner lattice; its primitive length is `2 L₀ = √((2 a m)² + (2 b n)²)`.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

namespace RationalBilliards

namespace Rect

variable {a b : ℝ}

/-- `L₀ = √((a m)² + (b n)²)`: half the length of the periodic trajectories of class `(m, n)`. -/
noncomputable def len0 (a b : ℝ) (m n : ℕ) : ℝ := Real.sqrt ((a * m) ^ 2 + (b * n) ^ 2)

lemma len0_pos (ha : 0 < a) (hb : 0 < b) {m n : ℕ} (h : Nat.Coprime m n) : 0 < len0 a b m n := by
  apply Real.sqrt_pos.2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn : n = 1 := by simpa using h
    subst hn
    simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one]
    positivity
  · have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity

lemma len0_sq (a b : ℝ) (m n : ℕ) : len0 a b m n ^ 2 = (a * m) ^ 2 + (b * n) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The unit vector `w` has class `(m, n)`. -/
def HasClass (a b : ℝ) (m n : ℕ) (w : ℂ) : Prop :=
  |w.re| = a * m / len0 a b m n ∧ |w.im| = b * n / len0 a b m n

lemma HasClass.norm_eq_one (ha : 0 < a) (hb : 0 < b) {m n : ℕ} (hmn : Nat.Coprime m n) {w : ℂ}
    (h : HasClass a b m n w) : ‖w‖ = 1 := by
  have hL := len0_pos ha hb hmn
  have h1 : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← abs_mul_abs_self w.re, ← abs_mul_abs_self w.im,
      h.1, h.2]
    field_simp
    rw [len0_sq]
    ring
  have h2 : (‖w‖ - 1) * (‖w‖ + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith [norm_nonneg w]

/-- The period vector `2 L₀ w` of a vector of class `(m, n)` is in the lattice `2 a ℤ × 2 b ℤ`. -/
lemma HasClass.period (ha : 0 < a) (hb : 0 < b) {m n : ℕ} (hmn : Nat.Coprime m n) {w : ℂ}
    (h : HasClass a b m n w) :
    (∃ i : ℤ, 2 * len0 a b m n * w.re = 2 * a * i) ∧
      ∃ j : ℤ, 2 * len0 a b m n * w.im = 2 * b * j := by
  have hL := len0_pos ha hb hmn
  constructor
  · rcases abs_eq (by positivity) |>.1 h.1 with h1 | h1
    · exact ⟨m, by rw [h1]; push_cast; field_simp⟩
    · exact ⟨-m, by rw [h1]; push_cast; field_simp⟩
  · rcases abs_eq (by positivity) |>.1 h.2 with h1 | h1
    · exact ⟨n, by rw [h1]; push_cast; field_simp⟩
    · exact ⟨-n, by rw [h1]; push_cast; field_simp⟩

/-- The folded state is invariant under translations of the lattice `2 a ℤ × 2 b ℤ`. -/
lemma foldState_add_lattice (ha : 0 < a) (hb : 0 < b) (P V : ℂ) {d : ℂ}
    (hd1 : ∃ i : ℤ, d.re = 2 * a * i) (hd2 : ∃ j : ℤ, d.im = 2 * b * j) :
    foldState a b (P + d) V = foldState a b P V := by
  obtain ⟨i, hi⟩ := hd1
  obtain ⟨j, hj⟩ := hd2
  simp only [foldState, foldPos, Complex.add_re, Complex.add_im, hi, hj, fold_add ha.ne',
    fold_add hb.ne', sgn_add ha.ne', sgn_add hb.ne']

lemma offGrid_of_foldPos_mem (ha : 0 < a) (hb : 0 < b) {P : ℂ} (h : foldPos a b P ∈ Q a b) :
    OffGrid a b P := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Q.1 h
  constructor
  · intro k hk
    have : fold a P.re = 0 ∨ fold a P.re = a := by rw [hk]; exact fold_grid ha k
    have e : (foldPos a b P).re = fold a P.re := rfl
    rw [e] at h1 h2
    rcases this with h0 | h0 <;> linarith
  · intro k hk
    have : fold b P.im = 0 ∨ fold b P.im = b := by rw [hk]; exact fold_grid hb k
    have e : (foldPos a b P).im = fold b P.im := rfl
    rw [e] at h3 h4
    rcases this with h0 | h0 <;> linarith

lemma time_one (st : State Unit) : time a b st 1 = (sys a b).hitTime st := by
  rw [time_succ_of (x := st) rfl, time_zero, zero_add]

/-- **Periodic trajectories exist.**  A state of class `(m, n)` in the open rectangle whose
straight line misses the corner lattice is periodic; one of its periods has length `2 L₀`. -/
theorem periodic_of_cornerFree (ha : 0 < a) (hb : 0 < b) {m n : ℕ} (hmn : Nat.Coprime m n)
    {st : State Unit} (hpos : st.pos ∈ Q a b) (hcl : HasClass a b m n st.vel)
    (hc : ∀ τ : ℝ, 0 < τ → ¬ LatticeCorner a b (st.pos + τ • st.vel)) :
    ∃ N, (sys a b).IsPeriodicWith st N ∧
      time a b st (N + 1) = time a b st 1 + 2 * len0 a b m n := by
  have hL := len0_pos ha hb hmn
  have hnorm := hcl.norm_eq_one ha hb hmn
  have hv : st.vel ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hg : Good a b st := good_of_mem hv hpos
  have hall := orbit_isSome ha hb hg hc
  obtain ⟨x₁, hx₁⟩ := hall 1
  have hg₁ := (orbit_spec ha hb hg 1 x₁ hx₁).1
  have hT₁ := hg₁.hitTime_pos ha hb
  obtain ⟨hp1, hp2⟩ := hcl.period ha hb hmn
  set Lp := 2 * len0 a b m n with hLp
  have hLp0 : 0 < Lp := by positivity
  set s := (sys a b).hitTime x₁ / 2 with hs
  have hs0 : 0 < s := half_pos hT₁
  have hsT : s < (sys a b).hitTime x₁ := half_lt_self hT₁
  set t := time a b st 1 + Lp + s with ht
  have ht0 : 0 < t := by
    have := time_nonneg (a := a) (b := b) st 1
    positivity
  have hPt : st.pos + t • st.vel = (st.pos + (time a b st 1 + s) • st.vel) + Lp • st.vel := by
    rw [ht, add_assoc (st.pos), ← add_smul]
    congr 2
    ring
  have hfold : foldState a b (st.pos + t • st.vel) st.vel = x₁.fwd s := by
    rw [hPt, foldState_add_lattice ha hb _ _ (by simpa using hp1) (by simpa using hp2)]
    exact leg_eq ha hb hg hx₁ hs0 hsT
  have hoff : OffGrid a b (st.pos + t • st.vel) := by
    apply offGrid_of_foldPos_mem ha hb
    have := congrArg State.pos hfold
    have e : foldPos a b (st.pos + t • st.vel) = x₁.pos + s • x₁.vel := this
    rw [e]
    exact mem_Q_of_lt_hitTime hs0 hsT
  obtain ⟨x, s', hx, hs'0, hs'T, hts⟩ := exists_leg ha hb _ st hg hall t ht0 hoff rfl
  set n' := cellM a b (st.pos + t • st.vel) with hn'
  have hfold' : foldState a b (st.pos + t • st.vel) st.vel = x.fwd s' := by
    rw [hts]
    exact leg_eq ha hb hg hx hs'0 hs'T
  have hn0 : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | h0
    · exfalso
      rw [h0] at hx hts
      obtain rfl : st = x := Option.some.inj hx
      rw [time_zero, zero_add] at hts
      rw [← time_one] at hs'T
      linarith
    · exact h0
  have hxx : x₁ = x := PolySystem.fwd_inj_of_boundary (S := sys a b)
    (orbit_pos_not_mem ha hb hg Nat.one_pos hx₁) (orbit_pos_not_mem ha hb hg hn0 hx) hs0 hsT
    hs'0 hs'T (hfold.symm.trans hfold')
  subst hxx
  have hss : s = s' := by
    have h1 := congrArg State.pos (hfold.symm.trans hfold')
    have h2 : x₁.pos + s • x₁.vel = x₁.pos + s' • x₁.vel := h1
    have h3 : (s - s') • x₁.vel = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h2
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 hg₁.1
  have htime : time a b st n' = time a b st 1 + Lp := by linarith
  have hn1 : n' ≠ 1 := fun h1 => by rw [h1] at htime; linarith
  refine ⟨n' - 1, ⟨by omega, by rw [hx₁]; rfl, ?_⟩, ?_⟩
  · rw [show n' - 1 + 1 = n' by omega, hx, hx₁]
  · rw [show n' - 1 + 1 = n' by omega, htime]

/-! ### Periodic states -/

lemma orbit_isSome_of_periodic {st : State Unit} {N : ℕ}
    (h : (sys a b).IsPeriodicWith st N) : ∀ k, ∃ x, (sys a b).orbit st k = some x := by
  have hsmall : ∀ k, k ≤ N + 1 → ∃ x, (sys a b).orbit st k = some x := by
    intro k hk
    by_contra hcon
    have hnone : (sys a b).orbit st k = none := by
      cases hh : (sys a b).orbit st k with
      | none => rfl
      | some x => exact absurd ⟨x, hh⟩ hcon
    have hN1 : (sys a b).orbit st (N + 1) = none := by
      rw [show N + 1 = k + (N + 1 - k) by omega, PolySystem.orbit_add, hnone]
      rfl
    have h1 := h.2.1
    rw [← h.2.2, hN1] at h1
    exact absurd h1 (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ N + 1
    · exact hsmall k hk
    · have hN := h.1
      obtain ⟨x, hx⟩ := ih (k - N) (by omega)
      refine ⟨x, ?_⟩
      have e : k = 1 + (k - N - 1) + N := by omega
      rw [e, PolySystem.orbit_add_period _ h, ← hx]
      congr 1
      omega

lemma time_add_period {st : State Unit} {N : ℕ} (h : (sys a b).IsPeriodicWith st N) (i : ℕ) :
    time a b st (1 + i + N) =
      time a b st (1 + i) + (time a b st (1 + N) - time a b st 1) := by
  induction i with
  | zero => rw [add_zero]; ring
  | succ i ih =>
    have e1 : time a b st (1 + (i + 1) + N) =
        time a b st (1 + i + N) + hitT a b ((sys a b).orbit st (1 + i + N)) := by
      rw [show 1 + (i + 1) + N = (1 + i + N) + 1 by omega, time_succ]
    have e2 : time a b st (1 + (i + 1)) =
        time a b st (1 + i) + hitT a b ((sys a b).orbit st (1 + i)) := by
      rw [show 1 + (i + 1) = (1 + i) + 1 by omega, time_succ]
    rw [e1, e2, ih, PolySystem.orbit_add_period _ h]
    ring

lemma time_mul_period {st : State Unit} {N : ℕ} (h : (sys a b).IsPeriodicWith st N) (j : ℕ) :
    time a b st (1 + j * N) =
      time a b st 1 + j * (time a b st (1 + N) - time a b st 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 1 + (j + 1) * N = 1 + j * N + N by ring, time_add_period h, ih]
    push_cast
    ring

lemma time_lt_succ (ha : 0 < a) (hb : 0 < b) {st : State Unit} (hg : Good a b st) {k : ℕ}
    {x : State Unit} (hx : (sys a b).orbit st k = some x) :
    time a b st k < time a b st (k + 1) := by
  rw [time_succ_of hx]
  linarith [(orbit_spec ha hb hg k x hx).1.hitTime_pos ha hb]

lemma sum_hitT (st : State Unit) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, hitT a b ((sys a b).orbit st k) =
      time a b st (N + 1) - time a b st 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, time_succ st (N + 1)]
    ring

/-- If two points of the line `x + ℝ v` have the same folded image, with the same folded
velocity, they differ by an element of `2 a ℤ`. -/
private lemma shift_mem_lattice (ha : 0 < a) {x d v : ℝ} (hf : fold a x = fold a (x + d))
    (hs : sgn a x * v = sgn a (x + d) * v) (h0 : 0 < fold a x) (h1 : fold a x < a)
    (hd : v = 0 → d = 0) : ∃ i : ℤ, d = 2 * a * i := by
  by_cases hv : v = 0
  · exact ⟨0, by rw [hd hv]; simp⟩
  obtain ⟨σ, k, hσ, hfx, hsx⟩ := fold_spec ha x
  obtain ⟨σ', k', hσ', hfx', hsx'⟩ := fold_spec ha (x + d)
  have e1 : sgn a x = σ := hsx h0 h1
  have e2 : sgn a (x + d) = σ' := hsx' (hf ▸ h0) (hf ▸ h1)
  rw [e1, e2] at hs
  have hσσ : σ = σ' := mul_right_cancel₀ hv hs
  subst hσσ
  have key : σ * d = 2 * a * ((k - k' : ℤ) : ℝ) := by
    push_cast
    linarith
  rcases hσ with rfl | rfl
  · exact ⟨k - k', by linarith⟩
  · exact ⟨-(k - k'), by push_cast at key ⊢; linarith⟩

/-- **The periodic trajectories.**  Every periodic state has a class `(m, n)`, a pair of coprime
natural numbers; its straight line misses the corner lattice; and its primitive length is
`2 L₀ = √((2 a m)² + (2 b n)²)`. -/
theorem periodic_spec (ha : 0 < a) (hb : 0 < b) {st : State Unit}
    (hst : st ∈ (sys a b).periodicStates) :
    ∃ m n : ℕ, Nat.Coprime m n ∧ HasClass a b m n st.vel ∧
      (∀ τ : ℝ, 0 < τ → ¬ LatticeCorner a b (st.pos + τ • st.vel)) ∧
      (sys a b).primLength st = 2 * len0 a b m n := by
  obtain ⟨hpos, -, hnorm, hper⟩ := hst
  have hpos' : st.pos ∈ Q a b := hpos
  have hv : st.vel ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hg : Good a b st := good_of_mem hv hpos'
  classical
  have hperiod : (sys a b).period st = Nat.find hper := by
    unfold PolySystem.period
    simp only [hper, ↓reduceDIte]
  have hN₀ : (sys a b).IsPeriodicWith st ((sys a b).period st) := by
    rw [hperiod]; exact Nat.find_spec hper
  have hmin : ∀ N, (sys a b).IsPeriodicWith st N → (sys a b).period st ≤ N := fun N hN => by
    rw [hperiod]; exact Nat.find_min' hper hN
  obtain ⟨N₀, hN₀def⟩ : ∃ N₀, N₀ = (sys a b).period st := ⟨_, rfl⟩
  rw [← hN₀def] at hN₀ hmin
  have hall := orbit_isSome_of_periodic hN₀
  obtain ⟨x₁, hx₁⟩ := hall 1
  have hxN : (sys a b).orbit st (1 + N₀) = some x₁ := by rw [add_comm, hN₀.2.2, hx₁]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = time a b st (1 + N₀) - time a b st 1 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by
    have h1 := time_lt_succ ha hb hg hx₁
    have h2 := time_mono (a := a) (b := b) st (show 1 + 1 ≤ 1 + N₀ by have := hN₀.1; omega)
    linarith
  -- the straight line misses the corner lattice
  have hcf : ∀ τ : ℝ, 0 < τ → ¬ LatticeCorner a b (st.pos + τ • st.vel) := by
    intro τ hτ
    obtain ⟨j, hj⟩ := exists_nat_gt (τ / Δ)
    obtain ⟨x, hx⟩ := hall (1 + j * N₀)
    refine no_corner_before ha hb hg _ x hx τ hτ ?_
    have h1 := time_mul_period hN₀ j
    rw [← hΔ] at h1
    have h2 : τ < j * Δ := by rwa [div_lt_iff₀ hΔ0] at hj
    have h3 := hitTime_nonneg (a := a) (b := b) x
    have h4 := time_nonneg (a := a) (b := b) st 1
    linarith
  -- the return vector is in the lattice
  have hg₁ := (orbit_spec ha hb hg 1 x₁ hx₁).1
  have hT₁ := hg₁.hitTime_pos ha hb
  obtain ⟨s, hsdef⟩ : ∃ s, s = (sys a b).hitTime x₁ / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; exact half_pos hT₁
  have hsT : s < (sys a b).hitTime x₁ := by rw [hsdef]; exact half_lt_self hT₁
  have e1 := leg_eq ha hb hg hx₁ hs0 hsT
  have e2 := leg_eq ha hb hg hxN hs0 hsT
  obtain ⟨P, hPdef⟩ : ∃ P, P = st.pos + (time a b st 1 + s) • st.vel := ⟨_, rfl⟩
  have hP' : st.pos + (time a b st (1 + N₀) + s) • st.vel = P + Δ • st.vel := by
    rw [hPdef, hΔ, add_assoc, ← add_smul]
    congr 2
    ring
  rw [← hPdef] at e1
  rw [hP'] at e2
  have hfs : foldState a b P st.vel = foldState a b (P + Δ • st.vel) st.vel := e1.trans e2.symm
  have hQ : foldPos a b P ∈ Q a b := by
    have e : foldPos a b P = x₁.pos + s • x₁.vel := congrArg State.pos e1
    rw [e]
    exact mem_Q_of_lt_hitTime hs0 hsT
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := mem_Q.1 hQ
  have c1 : fold a P.re = fold a (P.re + Δ * st.vel.re) := by
    have := congrArg (fun z : State Unit => z.pos.re) hfs
    simpa [foldState, foldPos] using this
  have c2 : fold b P.im = fold b (P.im + Δ * st.vel.im) := by
    have := congrArg (fun z : State Unit => z.pos.im) hfs
    simpa [foldState, foldPos] using this
  have v1 : sgn a P.re * st.vel.re = sgn a (P.re + Δ * st.vel.re) * st.vel.re := by
    have := congrArg (fun z : State Unit => z.vel.re) hfs
    simpa [foldState, foldPos] using this
  have v2 : sgn b P.im * st.vel.im = sgn b (P.im + Δ * st.vel.im) * st.vel.im := by
    have := congrArg (fun z : State Unit => z.vel.im) hfs
    simpa [foldState, foldPos] using this
  obtain ⟨i, hi⟩ := shift_mem_lattice ha c1 v1 q1 q2 (fun h0 => by rw [h0, mul_zero])
  obtain ⟨j, hj⟩ := shift_mem_lattice hb c2 v2 q3 q4 (fun h0 => by rw [h0, mul_zero])
  -- the class
  have hI : ((i.natAbs : ℕ) : ℝ) = |(i : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hJ : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hre : Δ * |st.vel.re| = 2 * a * (i.natAbs : ℝ) := by
    have h1 : |Δ * st.vel.re| = Δ * |st.vel.re| := by rw [abs_mul, abs_of_pos hΔ0]
    rw [hI, ← h1, hi, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos ha]
  have him : Δ * |st.vel.im| = 2 * b * (j.natAbs : ℝ) := by
    have h1 : |Δ * st.vel.im| = Δ * |st.vel.im| := by rw [abs_mul, abs_of_pos hΔ0]
    rw [hJ, ← h1, hj, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hb]
  have hn2 : st.vel.re ^ 2 + st.vel.im ^ 2 = 1 := by
    have := Complex.sq_norm st.vel
    rw [hnorm, Complex.normSq_apply] at this
    linarith
  have hΔsq : Δ ^ 2 = (2 * a * (i.natAbs : ℝ)) ^ 2 + (2 * b * (j.natAbs : ℝ)) ^ 2 := by
    rw [← hre, ← him, mul_pow, mul_pow, sq_abs, sq_abs, ← mul_add, hn2, mul_one]
  obtain ⟨d, hddef⟩ : ∃ d, d = Nat.gcd i.natAbs j.natAbs := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      rw [hddef, Nat.gcd_eq_zero_iff] at h0
      rw [h0.1, h0.2] at hΔsq
      simp at hΔsq
      exact hΔ0.ne' hΔsq
    · exact h0
  have hdI : i.natAbs = d * (i.natAbs / d) := by
    rw [hddef, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hdJ : j.natAbs = d * (j.natAbs / d) := by
    rw [hddef, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hcop : Nat.Coprime (i.natAbs / d) (j.natAbs / d) := by
    rw [hddef]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hddef]; exact hd0)
  obtain ⟨m, hm⟩ : ∃ m, m = i.natAbs / d := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = j.natAbs / d := ⟨_, rfl⟩
  rw [← hm] at hdI hcop
  rw [← hn] at hdJ hcop
  have hL := len0_pos ha hb hcop
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hΔeq : Δ = 2 * d * len0 a b m n := by
    rw [← sq_eq_sq₀ hΔ0.le (by positivity), hΔsq, hdI, hdJ, mul_pow _ (len0 a b m n), len0_sq]
    push_cast
    ring
  have hclass : HasClass a b m n st.vel := by
    constructor
    · rw [eq_div_iff hL.ne']
      have : 2 * d * len0 a b m n * |st.vel.re| = 2 * a * ((d * m : ℕ) : ℝ) := by
        rw [← hΔeq, ← hdI, hre]
      push_cast at this
      have h2d : (0 : ℝ) < 2 * d := by positivity
      apply mul_left_cancel₀ h2d.ne'
      linarith
    · rw [eq_div_iff hL.ne']
      have : 2 * d * len0 a b m n * |st.vel.im| = 2 * b * ((d * n : ℕ) : ℝ) := by
        rw [← hΔeq, ← hdJ, him]
      push_cast at this
      have h2d : (0 : ℝ) < 2 * d := by positivity
      apply mul_left_cancel₀ h2d.ne'
      linarith
  -- the primitive length
  have hprim : (sys a b).primLength st = Δ := by
    have hseg : ∀ k, (sys a b).segLength ((sys a b).orbit st k) =
        hitT a b ((sys a b).orbit st k) := by
      intro k
      obtain ⟨x, hx⟩ := hall k
      rw [hx]
      show (sys a b).hitTime x * ‖x.vel‖ = (sys a b).hitTime x
      rw [(orbit_spec ha hb hg k x hx).2.1, hnorm, mul_one]
    unfold PolySystem.primLength
    rw [← hN₀def, Finset.sum_congr rfl fun k _ => hseg k, sum_hitT, hΔ, add_comm N₀ 1]
  obtain ⟨N, hN, hNt⟩ := periodic_of_cornerFree ha hb hcop hpos' hclass hcf
  have hle : N₀ ≤ N := hmin N hN
  have htm := time_mono (a := a) (b := b) st (show 1 + N₀ ≤ N + 1 by omega)
  have hd1 : (d : ℝ) ≤ 1 := by
    have : 2 * d * len0 a b m n ≤ 2 * len0 a b m n := by rw [← hΔeq, hΔ]; linarith
    by_contra hcon
    push Not at hcon
    nlinarith
  have hd1' : d = 1 := by
    have : d ≤ 1 := by exact_mod_cast hd1
    omega
  refine ⟨m, n, hcop, hclass, hcf, ?_⟩
  rw [hprim, hΔeq, hd1']
  push_cast
  ring

end Rect

end RationalBilliards
