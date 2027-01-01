/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.MiddleCircleVertices
import RationalBilliards.Sec15_LShape.DiagonalsPersist

/-!
# Every generalized diagonal is half of a middle circle

"Conversely, lift a diagonal and continue through the second endpoint by half-turn and reversal.
This closes a regular geodesic" (tex 5682–5684): `Dims.exists_wcurve_of_diagonal`: every
generalized diagonal between two convex corners off the axes is half of a periodic trajectory.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem
namespace Dims

variable {D : Dims} {v : ℂ}

/-! ### Closing a finite exchange sequence -/

/-- (D) `n` steps of the exchange -/
def Ch (D : Dims) (v : ℂ) : ℕ → Fin 3 × ℝ → Fin 3 × ℝ → Prop
  | 0, p, q => p = q
  | n + 1, p, q => ∃ z, Ch D v n p z ∧ D.Nxt v z q

namespace Ch

lemma one {p q : Fin 3 × ℝ} (h : D.Nxt v p q) : D.Ch v 1 p q := ⟨p, rfl, h⟩

lemma trans {m n : ℕ} {p q s : Fin 3 × ℝ} (h : D.Ch v m p q) (h' : D.Ch v n q s) :
    D.Ch v (m + n) p s := by
  induction n generalizing s with
  | zero => obtain rfl : q = s := h'; exact h
  | succ n ih => obtain ⟨z, h1, h2⟩ := h'; exact ⟨z, ih h1, h2⟩

lemma bound {n : ℕ} {p q : Fin 3 × ℝ} (h : D.Ch v n p q) (hp : |p.2| < D.bd v p.1) :
    |q.2| < D.bd v q.1 := by
  induction n generalizing q with
  | zero => obtain rfl : p = q := h; exact hp
  | succ n ih => obtain ⟨z, h1, h2⟩ := h; exact (h2.bound (ih h1)).1

lemma ng {n : ℕ} {p q : Fin 3 × ℝ} (h : D.Ch v n p q) (hp : |p.2| < D.bd v p.1) :
    D.Ch v n (ng q) (ng p) := by
  induction n generalizing q with
  | zero => obtain rfl : p = q := h; exact rfl
  | succ n ih =>
    obtain ⟨z, h1, h2⟩ := h
    have := (one (h2.ng (h1.bound hp))).trans (ih h1)
    rwa [add_comm] at this

open Classical in
/-- a closed chain gives a periodic sequence -/
lemma exists_seq {P : ℕ} (hP : 0 < P) {x : Fin 3 × ℝ} (h : D.Ch v P x x)
    (hx : |x.2| < D.bd v x.1) : ∃ p, D.Seq v p P ∧ p 0 = x := by
  let f : Fin 3 × ℝ → Fin 3 × ℝ := fun p => if h : ∃ q, D.Nxt v p q then h.choose else p
  have hf : ∀ {p q}, D.Nxt v p q → f p = q := fun {p q} h => by
    have h1 : ∃ q, D.Nxt v p q := ⟨q, h⟩
    have h2 : f p = h1.choose := dite_eq_left_of_eq_true (eq_true h1)
    rw [h2]; exact h1.choose_spec.det h
  have h1 : ∀ n y, D.Ch v n x y → f^[n] x = y ∧ ∀ j < n, D.Nxt v (f^[j] x) (f^[j + 1] x) := by
    intro n
    induction n with
    | zero => intro y h; exact ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      rintro y ⟨z, h2, h3⟩
      obtain ⟨h4, h5⟩ := ih z h2
      have h6 : f^[n + 1] x = y := by
        rw [Function.iterate_succ_apply', h4]; exact hf h3
      refine ⟨h6, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h7 | rfl
      · exact h5 j h7
      · rw [h6, h4]; exact h3
  obtain ⟨h2, h3⟩ := h1 P x h
  have hper : ∀ j, f^[j + P] x = f^[j] x := fun j => by
    rw [Function.iterate_add_apply, h2]
  have hn : ∀ j, D.Nxt v (f^[j] x) (f^[j + 1] x) := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.lt_or_ge j P with h4 | h4
      · exact h3 j h4
      · have h5 := ih (j - P) (by omega)
        rw [← hper (j - P), ← hper (j - P + 1), show j - P + P = j by omega,
          show j - P + 1 + P = j + 1 by omega] at h5
        exact h5
  refine ⟨fun j => f^[j] x, ⟨hP, hn, fun j => ?_, hper⟩, rfl⟩
  induction j with
  | zero => exact hx
  | succ j ih => exact ((hn j).bound ih).1

end Ch

/-- (D) the leg through the regular vertex `i` -/
noncomputable def wl (D : Dims) (v : ℂ) (i : Fin 5) : Fin 3 × ℝ := (kk i, D.wx v i)

section

variable (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0)
include hv₁ hv₂

lemma wl_bound (i : Fin 5) : |(D.wl v i).2| < D.bd v (D.wl v i).1 := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have b1 := mul_pos a1 (D.hg_pos (kk i))
  have b2 := mul_pos a2 (D.wd_pos (kk i))
  show |D.wx v i| < D.bd v (kk i)
  rw [abs_lt]
  rcases D.w_cases i with ⟨h3, h4⟩ | ⟨-, h3, h4, h5⟩ | ⟨-, h3, h4, h5⟩
  · unfold wx bd; rw [h3, h4]; constructor <;> linarith
  · rw [h3] at b1 b2; unfold wx bd; rw [h3, h4, h5]; constructor <;> linarith
  · rw [h3] at b1 b2; unfold wx bd; rw [h3, h4, h5]; constructor <;> linarith

lemma wl_inj {i j : Fin 5} (h : D.wl v i = D.wl v j) : i = j := by
  have a1 := mul_pos (abs_pos.2 hv₁) (D.hg_pos 1)
  have a2 := mul_pos (abs_pos.2 hv₂) (D.wd_pos 2)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  revert h1 h2
  fin_cases i <;> fin_cases j <;> simp [wl, wx, kk, w₁, w₂] <;>
    (first | exact ⟨hv₁, (D.hg_pos 1).ne'⟩ | exact ⟨hv₂, (D.wd_pos 2).ne'⟩ | skip)

/-- the leg through a regular vertex is its own mirror or follows it -/
lemma wl_ng (i : Fin 5) : ∃ b, D.Ch v b (ng (D.wl v i)) (D.wl v i) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have b1 := mul_pos a1 (D.hg_pos 1)
  have b2 := mul_pos a2 (D.wd_pos 1)
  have b3 := mul_pos a1 (D.hg_pos 2)
  have b4 := mul_pos a2 (D.wd_pos 2)
  rcases D.w_cases i with ⟨h3, h4⟩ | ⟨-, h3, h4, h5⟩ | ⟨-, h3, h4, h5⟩
  · refine ⟨0, Prod.ext rfl ?_⟩
    simp [ng, wl, wx, h3, h4]
  · refine ⟨1, Ch.one (Or.inr ⟨?_, ?_, ?_⟩)⟩ <;> simp only [ng, wl, wx, h3, h4, h5]
    · unfold th; linarith
    · rfl
    · show _ = _ - |v.re| * (D.hg 1 + D.hg 1); ring
  · refine ⟨1, Ch.one (Or.inl ⟨?_, ?_, ?_⟩)⟩ <;> simp only [ng, wl, wx, h3, h4, h5]
    · unfold th; linarith
    · rfl
    · show _ = _ + |v.im| * (D.wd 2 + D.wd 2); ring

/-- **a chain between two regular vertices, continued by its mirror image, closes** -/
lemma exists_seq_of_ch {i j : Fin 5} (hij : i ≠ j) {n : ℕ}
    (h : D.Ch v n (D.wl v i) (ng (D.wl v j))) : ∃ p P, D.Seq v p P ∧ p 0 = D.wl v i := by
  obtain ⟨b, hb⟩ := wl_ng (D := D) hv₁ hv₂ j
  obtain ⟨a, ha⟩ := wl_ng (D := D) hv₁ hv₂ i
  have h1 := h.ng (wl_bound hv₁ hv₂ i)
  rw [ng_ng] at h1
  have h2 := ((h.trans hb).trans h1).trans ha
  rcases Nat.eq_zero_or_pos (n + b + n + a) with h3 | h3
  · obtain ⟨rfl, rfl, rfl⟩ : n = 0 ∧ b = 0 ∧ a = 0 := by omega
    have h4 : D.wl v i = ng (D.wl v j) := h
    have h5 : ng (D.wl v j) = D.wl v j := hb
    exact absurd (wl_inj hv₁ hv₂ (h4.trans h5)) hij
  · obtain ⟨p, h4, h5⟩ := h2.exists_seq h3 (wl_bound hv₁ hv₂ i)
    exact ⟨p, _, h4, h5⟩

/-- **a sequence through a regular vertex gives a periodic trajectory from it** -/
lemma exists_wcurve (hv : ‖v‖ = 1) {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) {i : Fin 5}
    (h0 : p 0 = D.wl v i) : ∃ c, D.surf.IsCurve c ∧ c 0 = D.wst v i ∧ ∃ L, IsPer c L := by
  have hS := D.isTranslationSurface
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have hk : (p 0).1 = kk i := congrArg Prod.fst h0
  have hx : (p 0).2 = D.wx v i := congrArg Prod.snd h0
  have b1 := D.wd_pos (kk i)
  have b2 := D.hg_pos (kk i)
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := D.w_bound i
  -- a point just after the regular vertex
  obtain ⟨s, hs1, hs2⟩ := ((ev_of_lt (div_pos b1 (mul_pos two_pos a1))).and
    (ev_of_lt (div_pos b2 (mul_pos two_pos a2)))).exists
  have k1 := (lt_div_iff₀ (mul_pos two_pos a1)).1 hs1.2
  have k2 := (lt_div_iff₀ (mul_pos two_pos a2)).1 hs2.2
  have k3 := mul_pos (mul_pos two_pos a1) hs1.1
  have k4 := mul_pos (mul_pos two_pos a2) hs1.1
  have g1 : |D.w₁ i + 2 * |v.re| * s| < D.wd (kk i) := by rw [abs_lt]; constructor <;> linarith
  have g2 : |D.w₂ i + 2 * |v.im| * s| < D.hg (kk i) := by rw [abs_lt]; constructor <;> linarith
  have hB := h.mem hv₁ hv₂ hv (y₁ := D.w₁ i + 2 * |v.re| * s) (y₂ := D.w₂ i + 2 * |v.im| * s)
    (by rw [hk]; exact g1) (by rw [hk]; exact g2) (by rw [hx]; unfold wx; ring)
  rw [hk, ← ct_fwd] at hB
  have hB : (D.wst v i).fwd s ∈ D.surf.periodicStates := hB
  by_cases hin : (D.wst v i).pos ∈ D.surf.piece (D.wst v i).piece
  · -- the centre of a rectangle
    have g3 := (D.mem_piece v (kk i) (D.w₁ i) (D.w₂ i)).1 hin
    have hA := h.mem hv₁ hv₂ hv (y₁ := D.w₁ i) (y₂ := D.w₂ i) (by rw [hk]; exact g3.1)
      (by rw [hk]; exact g3.2) (by rw [hx]; rfl)
    rw [hk] at hA
    obtain ⟨c, h1, h2, h3⟩ := exists_curve hS.wellFormed hS.regular hA
    exact ⟨c, h1, h2, h3⟩
  · obtain ⟨β, n, hc, hβ, s', hs0, hs', he⟩ := exists_cycle_of_periodic hS hB
    obtain ⟨e, hent⟩ := hc.entry
    have hvw : (D.wst v i).vel ≠ 0 := fun h => hv₁ (by
      have : v = 0 := h
      rw [this]; rfl)
    have hs3 : s < D.surf.hitTime (D.wst v i) := by
      -- the state is inside for a little longer
      have g4 : D.w₁ i + 2 * |v.re| * s < D.wd (kk i) := (abs_lt.1 g1).2
      have g5 : D.w₂ i + 2 * |v.im| * s < D.hg (kk i) := (abs_lt.1 g2).2
      obtain ⟨δ, hd1, hd2⟩ := ((ev_of_lt (div_pos (sub_pos.2 g4) (mul_pos two_pos a1))).and
        (ev_of_lt (div_pos (sub_pos.2 g5) (mul_pos two_pos a2)))).exists
      have d1 := (lt_div_iff₀ (mul_pos two_pos a1)).1 hd1.2
      have d2 := (lt_div_iff₀ (mul_pos two_pos a2)).1 hd2.2
      refine lt_of_lt_of_le (lt_add_of_pos_right s hd1.1) (le_hitTime hS.wellFormed _ hvw
        fun r hr hr' => ?_)
      show ((D.wst v i).fwd r).pos ∈ D.surf.piece ((D.wst v i).fwd r).piece
      unfold wst
      rw [ct_fwd, mem_piece]
      have e1 := mul_le_mul_of_nonneg_left hr' (mul_pos two_pos a1).le
      have e2 := mul_le_mul_of_nonneg_left hr' (mul_pos two_pos a2).le
      have e3 := mul_pos (mul_pos two_pos a1) hr
      have e4 := mul_pos (mul_pos two_pos a2) hr
      constructor <;> rw [abs_lt] <;> constructor <;> linarith
    have hbw : β = D.wst v i :=
      (fwd_inj_of_boundary hin (hent.not_mem hS.wellFormed) hs1.1 hs3 hs0 hs' he).symm
    obtain ⟨c, h1, h2, L, hL⟩ := exists_curve hS.wellFormed hS.regular hB
    have h3 : D.surf.OnCycle β (c 0) := by
      rw [h2, he]; exact ⟨β, mem_cyc_self _ β, s', hs0, hs', rfl⟩
    obtain ⟨t, ht, h4⟩ := (curve_onCycle hS hc h1 h3).2 β (mem_cyc_self _ β) 0 le_rfl
      (hs0.trans hs')
    rw [State.fwd_zero, hbw] at h4
    exact ⟨_, h1.shift ht, by rw [add_zero]; exact h4, L, hL.shift ht⟩

/-! ### Legs of a finite trajectory -/

omit hv₁ hv₂ in
/-- (D) the state is on the leg `p`, on its entering side or inside -/
def On (D : Dims) (v : ℂ) (A : State (Fin 3)) (p : Fin 3 × ℝ) : Prop :=
  ∃ y₁ y₂, A = D.ct v p.1 y₁ y₂ ∧ -D.wd p.1 ≤ y₁ ∧ y₁ < D.wd p.1 ∧ -D.hg p.1 ≤ y₂ ∧
    y₂ < D.hg p.1 ∧ |v.re| * y₂ - |v.im| * y₁ = p.2

/-- a step of the flow is a step of the exchange -/
lemma On.step {A A' : State (Fin 3)} {p : Fin 3 × ℝ} (h : D.On v A p) (hp : |p.2| < D.bd v p.1)
    (hs : D.surf.step A = some A') : ∃ p', D.Nxt v p p' ∧ D.On v A' p' := by
  obtain ⟨y₁, y₂, rfl, h1, h2, h3, h4, h5⟩ := h
  have key : ∀ p', D.Nxt v p p' → D.On v A' p' := fun p' hn => by
    have h6 := step_en hv₁ hv₂ h1 h2 h3 h4 (p' := p') (by rw [h5]; exact hn)
    rw [hs] at h6
    obtain ⟨z₁, z₂, g1, g2, g3, g4, g5, g6, -⟩ := en_spec hv₁ hv₂ (hn.bound hp).1
    rw [Option.some.inj h6]
    exact ⟨z₁, z₂, g1, g2, g3, g4, g5, g6⟩
  rcases lt_trichotomy p.2 (D.th v p.1) with h6 | h6 | h6
  · exact ⟨(r p.1, p.2 + |v.im| * (D.wd p.1 + D.wd (r p.1))), Or.inl ⟨h6, rfl, rfl⟩,
      key _ (Or.inl ⟨h6, rfl, rfl⟩)⟩
  · rw [step_corner hv₁ hv₂ h1 h2 h3 (by rw [h5, h6]; rfl)] at hs
    exact absurd hs (by simp)
  · exact ⟨(u p.1, p.2 - |v.re| * (D.hg p.1 + D.hg (u p.1))), Or.inr ⟨h6, rfl, rfl⟩,
      key _ (Or.inr ⟨h6, rfl, rfl⟩)⟩

lemma on_wst (i : Fin 5) : D.On v (D.wst v i) (D.wl v i) := by
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := D.w_bound i
  exact ⟨_, _, rfl, w1, by show D.w₁ i < D.wd (kk i); linarith [D.wd_pos (kk i)], w3,
    by show D.w₂ i < D.hg (kk i); linarith [D.hg_pos (kk i)], rfl⟩

/-- **the chain of a finite trajectory between two regular vertices** -/
lemma exists_ch {c : ℝ → State (Fin 3)} {T : ℝ} (h : D.surf.TCurve c T) {i j : Fin 5}
    (hi : c 0 = D.wst v i) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ s, 0 < s → s < ε → c (T - s) = (D.ct v (kk j) (-D.w₁ j) (-D.w₂ j)).fwd (-s) ∧
      D.surf.Pt (c (T - s))) : ∃ n, D.Ch v n (D.wl v i) (ng (D.wl v j)) := by
  obtain ⟨n, h1, -, h3⟩ := h.last D.isTranslationSurface.wellFormed hε he
  have key : ∀ l ≤ n, ∃ p, D.Ch v l (D.wl v i) p ∧ D.On v (c (D.surf.times c l)) p := fun l => by
    induction l with
    | zero => intro _; exact ⟨_, rfl, by show D.On v (c 0) _; rw [hi]; exact on_wst hv₁ hv₂ i⟩
    | succ l ih =>
      intro hl
      obtain ⟨p, h4, h5⟩ := ih (by omega)
      have h6 := (h1 (l + 1) hl).1
      have h7 : (D.surf.orbit (c 0) l).bind D.surf.step = _ := h6
      rw [(h1 l (by omega)).1, Option.bind_some] at h7
      obtain ⟨p', h8, h9⟩ := h5.step hv₁ hv₂ (h4.bound (wl_bound hv₁ hv₂ i)) h7
      exact ⟨p', ⟨p, h4, h8⟩, h9⟩
  obtain ⟨p, h4, y₁, y₂, h5, -, -, -, -, h6⟩ := key n le_rfl
  refine ⟨n, ?_⟩
  rw [h5, ct_fwd] at h3
  obtain ⟨g1, g2, g3⟩ := D.ct_inj h3
  have g4 : p = ng (D.wl v j) := by
    refine Prod.ext g1 ?_
    show p.2 = -(|v.re| * D.w₂ j - |v.im| * D.w₁ j)
    rw [← h6]; linear_combination |v.re| * g3 - |v.im| * g2
  rwa [← g4]

end

/-! ### Lifting a diagonal -/

/-- just inside a corner -/
lemma corner_sub (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (i : Fin 5) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
    D.Sub (kk i) ((D.cr i).re + (D.dir v i).re * s) ((D.cr i).im + (D.dir v i).im * s) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  filter_upwards [ev_of_lt (div_pos b1 a1), ev_of_lt (div_pos b2 a1), ev_of_lt (div_pos b3 a2),
    ev_of_lt (div_pos b4 a2)] with s h1 h2 h3 h4
  have g1 := (lt_div_iff₀ a1).1 h1.2
  have g2 := (lt_div_iff₀ a1).1 h2.2
  have g3 := (lt_div_iff₀ a2).1 h3.2
  have g4 := (lt_div_iff₀ a2).1 h4.2
  have g5 := mul_pos h1.1 a1
  have g6 := mul_pos h1.1 a2
  have s0 : sg 0 = 1 := sg_zero
  have s1 : sg (-D.wd 2) = -1 := sg_of_neg (by linarith [D.wd_pos 2])
  have s2 : sg (-D.hg 1) = -1 := sg_of_neg (by linarith [D.hg_pos 1])
  obtain ⟨c0, c1, c2, c3, c4⟩ := D.cr_val
  fin_cases i
  · show D.Sub 0 ((D.cr 0).re + 1 * sg 0 * |v.re| * s) ((D.cr 0).im + 1 * sg 0 * |v.im| * s)
    rw [c0, s0]
    refine Or.inl ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith
  · show D.Sub 1 ((D.cr 1).re + -1 * sg 0 * |v.re| * s) ((D.cr 1).im + 1 * sg 0 * |v.im| * s)
    rw [c1, s0]
    refine Or.inr (Or.inl ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩) <;> dsimp only <;> linarith
  · show D.Sub 1 ((D.cr 2).re + -1 * sg 0 * |v.re| * s)
      ((D.cr 2).im + 1 * sg (-D.hg 1) * |v.im| * s)
    rw [c2, s0, s2]
    refine Or.inr (Or.inl ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩) <;> dsimp only <;> linarith
  · show D.Sub 2 ((D.cr 3).re + 1 * sg (-D.wd 2) * |v.re| * s)
      ((D.cr 3).im + -1 * sg 0 * |v.im| * s)
    rw [c3, s0, s1]
    refine Or.inr (Or.inr ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩) <;> dsimp only <;> linarith
  · show D.Sub 2 ((D.cr 4).re + 1 * sg 0 * |v.re| * s) ((D.cr 4).im + -1 * sg 0 * |v.im| * s)
    rw [c4, s0]
    refine Or.inr (Or.inr ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩) <;> dsimp only <;> linarith

/-- a direction into the table at a corner -/
lemma dir_of_in {w : ℂ} (hv₁ : w.re ≠ 0) (hv₂ : w.im ≠ 0) {i : Fin 5}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), D.cr i + s • w ∈ D.tab.carrier) : D.dir w i = w := by
  have a1 := abs_pos.2 hv₁
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  have a2 := abs_pos.2 hv₂
  obtain ⟨s, hs, ⟨h1, h2⟩, h3, h4⟩ := (h.and (((ev_of_lt (div_pos b1 a1)).and
    (ev_of_lt (div_pos b2 a1))).and ((ev_of_lt (div_pos b3 a2)).and
      (ev_of_lt (div_pos b4 a2))))).exists
  have g1 := (lt_div_iff₀ a1).1 h1.2
  have g2 := (lt_div_iff₀ a1).1 h2.2
  have g3 := (lt_div_iff₀ a2).1 h3.2
  have g4 := (lt_div_iff₀ a2).1 h4.2
  have s0 : sg 0 = 1 := sg_zero
  have s1 : sg (-D.wd 2) = -1 := sg_of_neg (by linarith [D.wd_pos 2])
  have s2 : sg (-D.hg 1) = -1 := sg_of_neg (by linarith [D.hg_pos 1])
  have hpos : ∀ {x y : ℝ}, |x| * s < y → -y < s * x ∧ s * x < y := fun {x y} h => by
    rw [← abs_lt, abs_mul, abs_of_pos h1.1, mul_comm]
    linarith [mul_comm s |x|]
  have n1 := hpos (x := w.re) (y := D.a₀) (by linarith)
  have n2 := hpos (x := w.re) (y := D.a₁) (by linarith)
  have n3 := hpos (x := w.im) (y := D.b₀) (by linarith)
  have n4 := hpos (x := w.im) (y := D.b₁) (by linarith)
  have p1 : ∀ {x : ℝ}, 0 < s * x → |x| = x := fun h => abs_of_pos (pos_of_mul_pos_right h h1.1.le)
  have p2 : ∀ {x : ℝ}, s * x < 0 → |x| = -x := fun h => abs_of_neg (by
    by_contra h'
    exact absurd h (not_lt.2 (mul_nonneg h1.1.le (not_lt.1 h'))))
  have hs' : (⟨(D.cr i).re + s * w.re, (D.cr i).im + s * w.im⟩ : ℂ) ∈ D.tab.carrier := by
    convert hs using 1
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  rw [D.mem_tab] at hs'
  obtain ⟨c0, c1, c2, c3, c4⟩ := D.cr_val
  fin_cases i
  · replace hs' : _ ∨ _ := hs'
    simp only [show D.cr ((fun i => i) ⟨0, by omega⟩) = D.cr 0 from rfl, c0] at hs'
    have q1 : 0 < s * w.re := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    have q2 : 0 < s * w.im := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    refine Complex.ext ?_ ?_
    · show 1 * sg 0 * |w.re| = _; rw [s0, p1 q1]; ring
    · show 1 * sg 0 * |w.im| = _; rw [s0, p1 q2]; ring
  · simp only [show D.cr ((fun i => i) ⟨1, by omega⟩) = D.cr 1 from rfl, c1] at hs'
    have q1 : s * w.re < 0 := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    have q2 : 0 < s * w.im := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    refine Complex.ext ?_ ?_
    · show -1 * sg 0 * |w.re| = _; rw [s0, p2 q1]; ring
    · show 1 * sg 0 * |w.im| = _; rw [s0, p1 q2]; ring
  · simp only [show D.cr ((fun i => i) ⟨2, by omega⟩) = D.cr 2 from rfl, c2] at hs'
    have q1 : s * w.re < 0 := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    have q2 : s * w.im < 0 := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    refine Complex.ext ?_ ?_
    · show -1 * sg 0 * |w.re| = _; rw [s0, p2 q1]; ring
    · show 1 * sg (-D.hg 1) * |w.im| = _; rw [s2, p2 q2]; ring
  · simp only [show D.cr ((fun i => i) ⟨3, by omega⟩) = D.cr 3 from rfl, c3] at hs'
    have q1 : s * w.re < 0 := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    have q2 : s * w.im < 0 := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    refine Complex.ext ?_ ?_
    · show 1 * sg (-D.wd 2) * |w.re| = _; rw [s1, p2 q1]; ring
    · show -1 * sg 0 * |w.im| = _; rw [s0, p2 q2]; ring
  · simp only [show D.cr ((fun i => i) ⟨4, by omega⟩) = D.cr 4 from rfl, c4] at hs'
    have q1 : 0 < s * w.re := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    have q2 : s * w.im < 0 := by rcases hs' with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> linarith
    refine Complex.ext ?_ ?_
    · show 1 * sg 0 * |w.re| = _; rw [s0, p1 q1]; ring
    · show -1 * sg 0 * |w.im| = _; rw [s0, p2 q2]; ring

lemma sg_key {e y a c s : ℝ} (he : e = 1 ∨ e = -1) (ha : 0 < a) :
    sg (e * sg y * a) * (c + e * |y| + e * sg y * a * s - c) = y + a * s ∧
      sg (-(e * sg y * a)) * (c + e * |y| + e * sg y * a * s - c) = -(y + a * s) := by
  have m := sg_mul y
  rcases he with rfl | rfl <;> rcases sg_cases y with ⟨hy, -⟩ | ⟨hy, -⟩ <;> rw [hy] at m ⊢
  · rw [sg_of_pos (show (0 : ℝ) < 1 * 1 * a by linarith),
      sg_of_neg (show -((1 : ℝ) * 1 * a) < 0 by linarith)]
    constructor
    · linear_combination m
    · linear_combination -m
  · rw [sg_of_neg (show (1 : ℝ) * -1 * a < 0 by linarith),
      sg_of_pos (show 0 < -((1 : ℝ) * -1 * a) by linarith)]
    constructor
    · linear_combination m
    · linear_combination -m
  · rw [sg_of_neg (show (-1 : ℝ) * 1 * a < 0 by linarith),
      sg_of_pos (show 0 < -((-1 : ℝ) * 1 * a) by linarith)]
    constructor
    · linear_combination m
    · linear_combination -m
  · rw [sg_of_pos (show (0 : ℝ) < -1 * -1 * a by linarith),
      sg_of_neg (show -((-1 : ℝ) * -1 * a) < 0 by linarith)]
    constructor
    · linear_combination m
    · linear_combination -m

/-- the lift of a corner -/
lemma unf_cr (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (i : Fin 5) :
    D.unf v ⟨(), D.cr i, D.dir v i⟩ = D.wst v i := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  have hk : D.ko (D.cr i).re (D.cr i).im (D.dir v i).re (D.dir v i).im = kk i := by
    have s1 : sg (-D.wd 2) = -1 := sg_of_neg (by linarith [D.wd_pos 2])
    obtain ⟨c0, c1, c2, c3, c4⟩ := D.cr_val
    have k1 : ∀ {x y u₁ u₂ : ℝ}, D.a₀ < x → D.ko x y u₁ u₂ = 1 := fun h => by
      unfold ko; rw [ite_eq_left (Or.inl h)]
    have k2 : ∀ {x y u₁ u₂ : ℝ}, ¬ (D.a₀ < x ∨ (x = D.a₀ ∧ 0 < u₁)) → D.b₀ < y →
        D.ko x y u₁ u₂ = 2 := fun h h' => by
      unfold ko; rw [ite_eq_right h, ite_eq_left (Or.inl h')]
    have k0 : ∀ {x y u₁ u₂ : ℝ}, x < D.a₀ → y < D.b₀ → D.ko x y u₁ u₂ = 0 := fun h h' => by
      unfold ko
      rw [ite_eq_right (by rintro (g | ⟨g, -⟩) <;> linarith),
        ite_eq_right (by rintro (g | ⟨g, -⟩) <;> linarith)]
    fin_cases i
    · refine k0 ?_ ?_
      · show (D.cr 0).re < _; rw [c0]; exact b1
      · show (D.cr 0).im < _; rw [c0]; exact b3
    · refine k1 ?_
      show _ < (D.cr 1).re; rw [c1]; dsimp only; linarith
    · refine k1 ?_
      show _ < (D.cr 2).re; rw [c2]; dsimp only; linarith
    · refine k2 ?_ ?_
      · show ¬ (D.a₀ < (D.cr 3).re ∨ ((D.cr 3).re = D.a₀ ∧ 0 < 1 * sg (-D.wd 2) * |v.re|))
        rw [c3, s1]
        rintro (h | ⟨-, h⟩)
        · exact absurd h (lt_irrefl _)
        · linarith
      · show _ < (D.cr 3).im; rw [c3]; dsimp only; linarith
    · refine k2 ?_ ?_
      · show ¬ (D.a₀ < (D.cr 4).re ∨ ((D.cr 4).re = D.a₀ ∧ _))
        rw [c4]
        rintro (h | ⟨h, -⟩) <;> dsimp only at h <;> linarith
      · show _ < (D.cr 4).im; rw [c4]; dsimp only; linarith
  have p1 := (sg_key (s := 0) (y := D.w₁ i) (c := D.c₁ (kk i)) (e_pm (kk i)).1 a1).1
  have p3 := (sg_key (s := 0) (y := D.w₂ i) (c := D.c₂ (kk i)) (e_pm (kk i)).2 a2).1
  rw [mul_zero, mul_zero, add_zero, add_zero] at p1 p3
  unfold unf
  dsimp only
  rw [hk]
  unfold wst
  congr 1

/-- the lift just inside a corner, in both directions -/
lemma unf_corner (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0) (i : Fin 5) {s : ℝ}
    (hs : D.Sub (kk i) ((D.cr i).re + (D.dir v i).re * s) ((D.cr i).im + (D.dir v i).im * s)) :
    (D.unf v ⟨(), ⟨(D.cr i).re + (D.dir v i).re * s, (D.cr i).im + (D.dir v i).im * s⟩, D.dir v i⟩ =
      D.ct v (kk i) (D.w₁ i + |v.re| * s) (D.w₂ i + |v.im| * s)) ∧
    (D.unf v ⟨(), ⟨(D.cr i).re + (D.dir v i).re * s, (D.cr i).im + (D.dir v i).im * s⟩,
      -D.dir v i⟩ = D.ct v (kk i) (-(D.w₁ i + |v.re| * s)) (-(D.w₂ i + |v.im| * s))) ∧
    D.surf.Pt (D.ct v (kk i) (D.w₁ i + |v.re| * s) (D.w₂ i + |v.im| * s)) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have h1 := unf_of_sub (v := v) (μ₁ := (D.dir v i).re) (μ₂ := (D.dir v i).im) hs
  have h2 := unf_of_sub (v := v) (μ₁ := (-D.dir v i).re) (μ₂ := (-D.dir v i).im) hs
  obtain ⟨p1, p2⟩ := sg_key (s := s) (y := D.w₁ i) (c := D.c₁ (kk i)) (e_pm (kk i)).1 a1
  obtain ⟨p3, p4⟩ := sg_key (s := s) (y := D.w₂ i) (c := D.c₂ (kk i)) (e_pm (kk i)).2 a2
  have q1 : D.unf v ⟨(), ⟨(D.cr i).re + (D.dir v i).re * s, (D.cr i).im + (D.dir v i).im * s⟩,
      D.dir v i⟩ = D.ct v (kk i) (D.w₁ i + |v.re| * s) (D.w₂ i + |v.im| * s) := by
    refine h1.1.trans ?_
    congr 1
  refine ⟨q1, ?_, by rw [← q1]; exact h1.2⟩
  refine h2.1.trans ?_
  congr 1

/-- two diagonals that start alike end alike -/
lemma isDiagonal_det {P w : ℂ} {j j' : Fin 5} {ℓ ℓ' : ℝ} (h : D.tab.IsDiagonal P (D.cr j) w ℓ)
    (h' : D.tab.IsDiagonal P (D.cr j') w ℓ') : D.cr j = D.cr j' ∧ ℓ = ℓ' := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  have hstop : ∀ {x : State Unit} {j : Fin 5}, D.tab.billiard.hitPoint x = D.cr j →
      D.tab.billiard.step x = none := fun {x j} hx => by
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨-, e, he, hh⟩ := regularHit_of_step_eq_some hy
    rw [hx] at hh
    have h1 := D.wall_cases (b := ⟨(), D.cr j, w⟩) he hh
    have h2 : D.OnV (D.cr j).re (D.cr j).im ∨ D.OnH (D.cr j).re (D.cr j).im :=
      h1.imp (fun h => h.1) fun h => h.1
    obtain ⟨c0, c1, c2, c3, c4⟩ := D.cr_val
    have hj : D.cr j = ⟨0, 0⟩ ∨ D.cr j = ⟨D.a₀ + D.a₁, 0⟩ ∨ D.cr j = ⟨D.a₀ + D.a₁, D.b₀⟩ ∨
        D.cr j = ⟨D.a₀, D.b₀ + D.b₁⟩ ∨ D.cr j = ⟨0, D.b₀ + D.b₁⟩ := by
      fin_cases j
      exacts [Or.inl c0, Or.inr (Or.inl c1), Or.inr (Or.inr (Or.inl c2)),
        Or.inr (Or.inr (Or.inr (Or.inl c3))), Or.inr (Or.inr (Or.inr (Or.inr c4)))]
    unfold OnV OnH at h2
    rcases hj with hj | hj | hj | hj | hj <;> rw [hj] at h2 <;> dsimp only at h2 <;>
      rcases h2 with (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;>
      linarith
  obtain ⟨-, -, k, x, h1, h2, h3⟩ := h
  obtain ⟨-, -, k', x', h1', h2', h3'⟩ := h'
  have hle : ∀ {k k' : ℕ} {x x' : State Unit} {j : Fin 5},
      D.tab.billiard.orbit ⟨(), P, w⟩ k = some x → D.tab.billiard.hitPoint x = D.cr j →
      D.tab.billiard.orbit ⟨(), P, w⟩ k' = some x' → k' ≤ k := fun {k k' x x' j} g1 g2 g3 => by
    by_contra hlt
    have g4 := orbit_isSome (S := D.tab.billiard) (st := ⟨(), P, w⟩) (k := k') (by rw [g3]; rfl)
      (k + 1) (by omega)
    have g5 : D.tab.billiard.orbit ⟨(), P, w⟩ (k + 1) =
      (D.tab.billiard.orbit ⟨(), P, w⟩ k).bind D.tab.billiard.step := rfl
    rw [g5, g1, Option.bind_some, hstop g2] at g4
    exact absurd g4 (by simp)
  obtain rfl : k = k' := le_antisymm (hle h1' h2' h1) (hle h1 h2 h1')
  rw [h1] at h1'
  obtain rfl := Option.some.inj h1'
  exact ⟨h2.symm.trans h2', h3.trans h3'.symm⟩

lemma cr_inj {i j : Fin 5} (h : D.cr i = D.cr j) : i = j := by
  have b1 := D.ha₀; have b2 := D.ha₁; have b3 := D.hb₀; have b4 := D.hb₁
  obtain ⟨c0, c1, c2, c3, c4⟩ := D.cr_val
  by_contra hne
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  have e : ∀ i : Fin 5, ((D.cr i).re, (D.cr i).im) = (![0, D.a₀ + D.a₁, D.a₀ + D.a₁, D.a₀, 0] i,
      ![0, 0, D.b₀, D.b₀ + D.b₁, D.b₀ + D.b₁] i) := fun i => by
    fin_cases i
    exacts [by show ((D.cr 0).re, (D.cr 0).im) = _; rw [c0]; rfl,
      by show ((D.cr 1).re, (D.cr 1).im) = _; rw [c1]; rfl,
      by show ((D.cr 2).re, (D.cr 2).im) = _; rw [c2]; rfl,
      by show ((D.cr 3).re, (D.cr 3).im) = _; rw [c3]; rfl,
      by show ((D.cr 4).re, (D.cr 4).im) = _; rw [c4]; rfl]
  have e1 := e i
  have e2 := e j
  rw [h1, h2, e2] at e1
  obtain ⟨e3, e4⟩ := Prod.mk.inj e1
  revert hne e3 e4
  clear e1 e2 e h1 h2 h
  fin_cases i <;> fin_cases j <;> simp <;> intros <;> linarith

/-- **every generalized diagonal between two convex corners is half of a periodic trajectory of the
unfolded L that starts at the regular vertex over its first corner** -/
theorem exists_wcurve_of_diagonal (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
    {i j : Fin 5} (hij : i ≠ j) {w : ℂ} (hv₁ : w.re ≠ 0) (hv₂ : w.im ≠ 0) {ℓ : ℝ}
    (h : D.tab.IsDiagonal (D.cr i) (D.cr j) w ℓ) :
    ∃ c, D.surf.IsCurve c ∧ c 0 = D.wst w i ∧ IsLeast {L | IsPer c L} ℓ ∧
      c (ℓ / 2) = D.wst w j ∧ D.dir w i = w := by
  classical
  have hW := hQ.billiard_wellFormed
  have hR := Table.billiard_regular hQ hL
  have hS := D.isTranslationSurface
  have hh := h
  obtain ⟨hw, hin, k, x, h1, h2, h3⟩ := h
  have hdir := dir_of_in hv₁ hv₂ hin
  have hw0 : w ≠ 0 := fun h => hv₁ (by rw [h]; rfl)
  -- the boundary states of the diagonal
  have hsome := orbit_isSome (S := D.tab.billiard) (st := ⟨(), D.cr i, w⟩) (k := k)
    (by rw [h1]; rfl)
  let a : ℕ → State Unit := fun l => (D.tab.billiard.orbit ⟨(), D.cr i, w⟩ l).getD x
  have ha : ∀ l ≤ k, D.tab.billiard.orbit ⟨(), D.cr i, w⟩ l = some (a l) := fun l hl => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hsome l hl)
    simp only [a, hy, Option.getD_some]
  have hak : a k = x := by have := ha k le_rfl; rw [h1] at this; exact (Option.some.inj this).symm
  have habs : ∀ l ≤ k, |(a l).vel.re| = |w.re| ∧ |(a l).vel.im| = |w.im| := fun l => by
    induction l with
    | zero =>
      intro hl
      have := Option.some.inj (ha 0 hl)
      rw [← this]; exact ⟨rfl, rfl⟩
    | succ l ih =>
      intro hl
      have h4 := ha (l + 1) hl
      have h5 : (D.tab.billiard.orbit ⟨(), D.cr i, w⟩ l).bind D.tab.billiard.step = _ := h4
      rw [ha l (by omega), Option.bind_some] at h5
      obtain ⟨hav, e, he, hp⟩ := regularHit_of_step_eq_some h5
      have h6 := PolySystem.step_eq hW (a l) hav he hp
      rw [h5] at h6
      have h7 := Option.some.inj h6
      have h8 : a (l + 1) = D.tab.billiard.crossed
        ((a l).fwd (D.tab.billiard.hitTime (a l))) e := h7
      rcases D.wall_cases (b := (a l).fwd (D.tab.billiard.hitTime (a l))) he hp with
        ⟨-, h9⟩ | ⟨-, h9⟩ <;> rw [h8, h9]
      · exact ⟨by rw [← (ih (by omega)).1]; exact abs_neg _, (ih (by omega)).2⟩
      · exact ⟨(ih (by omega)).1, by rw [← (ih (by omega)).2]; exact abs_neg _⟩
  have hnorm : ∀ {z : ℂ}, |z.re| = |w.re| → |z.im| = |w.im| → ‖z‖ = 1 := fun {z} g1 g2 => by
    rw [← hw, Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
      ← abs_mul_abs_self z.re, ← abs_mul_abs_self z.im, g1, g2, abs_mul_abs_self, abs_mul_abs_self]
  have hH : 0 < D.tab.billiard.hitTime (⟨(), D.cr i, w⟩ : State Unit) := by
    obtain ⟨ε, g1, g2⟩ := exists_of_ev hin
    exact lt_of_lt_of_le (half_pos g1) (le_hitTime hW _ hw0 fun s hs hs' =>
      g2 s hs (by linarith))
  obtain ⟨C, hC, hC0, hCv, ε, e0, he⟩ := exists_tcurve hW hR hw hH ha
    (fun m hm => absurd hm (Finset.notMem_empty _))
  have hsum : ∑ l ∈ Finset.range (k + 1), D.tab.billiard.hitTime (a l) = ℓ := by
    rw [h3]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    rw [ha l (by omega)]
    show _ = _ * ‖_‖
    rw [hnorm (habs l (by omega)).1 (habs l (by omega)).2, mul_one]
  rw [hsum] at hC hCv he
  have hℓ := hC.pos
  -- the last direction
  obtain ⟨w', hw'⟩ : ∃ w', w' = (a k).vel := ⟨_, rfl⟩
  have hab' := habs k le_rfl
  rw [← hw'] at hab'
  have hlast : (a k).fwd (D.tab.billiard.hitTime (a k)) = ⟨(), D.cr j, w'⟩ := by
    refine State.ext rfl ?_ hw'.symm
    rw [← h2, ← hak]; rfl
  rw [hlast] at he
  have hv₁' : (-w').re ≠ 0 := by
    rw [Complex.neg_re]; exact neg_ne_zero.2 (abs_pos.1 (by rw [hab'.1]; exact abs_pos.2 hv₁))
  have hv₂' : (-w').im ≠ 0 := by
    rw [Complex.neg_im]; exact neg_ne_zero.2 (abs_pos.1 (by rw [hab'.2]; exact abs_pos.2 hv₂))
  have hdir' : D.dir w j = -w' := by
    have g1 := dir_of_in (D := D) hv₁' hv₂' (i := j) (by
      filter_upwards [ev_of_lt e0] with s hs
      have g2 := he s hs.1 hs.2
      rw [g2.1] at g2
      have g3 : D.cr j + (-s) • w' ∈ D.tab.carrier := g2.2.1
      rwa [smul_neg, ← neg_smul])
    rw [← g1]
    unfold dir
    rw [Complex.neg_re, Complex.neg_im, abs_neg, abs_neg, hab'.1, hab'.2]
  have hw'' : w' = -D.dir w j := by rw [hdir', neg_neg]
  have hpt : ∀ (z u : ℂ) (s : ℝ), z + s • u = ⟨z.re + u.re * s, z.im + u.im * s⟩ := fun z u s => by
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; ring
  -- the lifted trajectory
  have hc0 : D.unf w (C (2 * 0)) = D.wst w i := by
    rw [mul_zero, hC0]
    conv_lhs => rw [← hdir]
    conv_lhs => arg 2; rw [hdir]
    have := unf_cr (D := D) hv₁ hv₂ i
    rwa [hdir] at this ⊢
  obtain ⟨ε₁, k1, k2⟩ := hC.start
  obtain ⟨ε₂, k3, k4⟩ := exists_of_ev (corner_sub (D := D) hv₁ hv₂ i)
  obtain ⟨ε₃, k5, k6⟩ := exists_of_ev (corner_sub (D := D) hv₁ hv₂ j)
  have hT : D.surf.TCurve (fun s => D.unf w (C (2 * s))) (ℓ / 2) := by
    refine ⟨half_pos hℓ, fun t _ _ => hw, ⟨min ε₁ ε₂ / 2, half_pos (lt_min k1 k3),
      fun s hs hs' => ?_⟩, fun t ht htl => ?_⟩
    · have m1 := min_le_left ε₁ ε₂
      have m2 := min_le_right ε₁ ε₂
      have g1 := (k2 (2 * s) (by linarith) (by linarith)).1
      have g2 := unf_corner hv₁ hv₂ i (k4 (2 * s) (by linarith) (by linarith))
      have g3 : C (2 * s) = ⟨(), ⟨(D.cr i).re + (D.dir w i).re * (2 * s),
          (D.cr i).im + (D.dir w i).im * (2 * s)⟩, D.dir w i⟩ := by
        rw [g1, hC0, hdir]
        exact State.ext rfl (hpt _ _ _) rfl
      rw [hc0, g3, g2.1]
      refine ⟨?_, g2.2.2⟩
      unfold wst
      rw [ct_fwd]; congr 1 <;> ring
    · obtain ⟨l, hl, g1⟩ := hCv (2 * t) (by linarith) (by linarith)
      exact unf_pt hv₁ hv₂ ht (hC.loc (2 * t) (by linarith) (by linarith))
        (by rw [g1]; exact habs l hl)
  obtain ⟨n, hn⟩ := exists_ch hv₁ hv₂ hT (i := i) (j := j) hc0 (ε := min ε ε₃ / 2)
    (half_pos (lt_min e0 k5)) fun s hs hs' => by
      have m1 := min_le_left ε ε₃
      have m2 := min_le_right ε ε₃
      have g1 := (he (2 * s) (by linarith) (by linarith)).1
      have g2 := unf_corner hv₁ hv₂ j (k6 (2 * s) (by linarith) (by linarith))
      have g3 : C (2 * (ℓ / 2 - s)) = ⟨(), ⟨(D.cr j).re + (D.dir w j).re * (2 * s),
          (D.cr j).im + (D.dir w j).im * (2 * s)⟩, -D.dir w j⟩ := by
        rw [show 2 * (ℓ / 2 - s) = ℓ - 2 * s by ring, g1, hw'']
        refine State.ext rfl ?_ rfl
        show D.cr j + (-(2 * s)) • -D.dir w j = _
        rw [neg_smul, smul_neg, neg_neg]
        exact hpt _ _ _
      rw [g3, g2.2.1]
      refine ⟨by rw [ct_fwd]; congr 1 <;> ring, (D.pt_ct _ _ _ _).2 ?_⟩
      rw [abs_neg, abs_neg]
      exact (D.pt_ct _ _ _ _).1 g2.2.2
  obtain ⟨p, P, hp, hp0⟩ := exists_seq_of_ch hv₁ hv₂ hij hn
  obtain ⟨c, h4, h5, L, h6⟩ := exists_wcurve hv₁ hv₂ hw hp hp0
  have h7 := h4.isLeast hS.wellFormed h6
  obtain ⟨j', h8⟩ := exists_half_time hv₁ hv₂ h4 h5 h7
  have h9 := isDiagonal_fold hQ hv₁ hv₂ hw h4 h5 h7 h8
  rw [hdir] at h9
  obtain ⟨h10, h11⟩ := isDiagonal_det hh h9
  obtain rfl := cr_inj h10
  rw [← h11] at h7 h8
  exact ⟨c, h4, h5, h7, h8, hdir⟩

end Dims
end PolySystem
end RationalBilliards
