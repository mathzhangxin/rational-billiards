/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.HalfTurn
import Mathlib.Analysis.CStarAlgebra.Classes
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# The middle circle of a cylinder: the exchange sequences

"Its two fixed points cut the middle circle into halves" (tex 5680–5682). A trajectory of the
unfolded L is given by its exchange sequence (`Sec15_LShape/HalfTurn.lean`). A cylinder has exactly
one
trajectory that is symmetric (`Seq.unique`), and it passes through a regular vertex
(`Dims.exists_middle`).
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem
namespace Dims

variable {D : Dims} {v : ℂ}

/-- (D) the image of a leg under the half-turn -/
def ng (p : Fin 3 × ℝ) : Fin 3 × ℝ := (p.1, -p.2)

lemma ng_ng (p : Fin 3 × ℝ) : ng (ng p) = p := Prod.ext rfl (neg_neg _)

lemma ru_ne (k : Fin 3) : r k ≠ u k := by revert k; decide

lemma Nxt.det {p a b : Fin 3 × ℝ} (h : D.Nxt v p a) (h' : D.Nxt v p b) : a = b := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · exact Prod.ext (h2.trans g2.symm) (h3.trans g3.symm)
  · exact absurd h1 (lt_asymm g1)
  · exact absurd h1 (lt_asymm g1)
  · exact Prod.ext (h2.trans g2.symm) (h3.trans g3.symm)

lemma Nxt.ng {p p' : Fin 3 × ℝ} (h : D.Nxt v p p') (hp : |p.2| < D.bd v p.1) :
    D.Nxt v (ng p') (ng p) := by
  rw [abs_lt] at hp
  unfold bd at hp
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · show -p'.2 < D.th v p'.1
      unfold th; rw [h2, h3, D.hg_r]; nlinarith [hp.1]
    · show p.1 = r p'.1
      rw [h2, r_r]
    · show -p.2 = -p'.2 + |v.im| * (D.wd p'.1 + D.wd (r p'.1))
      rw [h2, h3, r_r]; ring
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · show D.th v p'.1 < -p'.2
      unfold th; rw [h2, h3, D.wd_u]; nlinarith [hp.2]
    · show p.1 = u p'.1
      rw [h2, u_u]
    · show -p.2 = -p'.2 - |v.re| * (D.hg p'.1 + D.hg (u p'.1))
      rw [h2, h3, u_u]; ring

/-- (D) an exchange sequence of period `P` -/
structure Seq (D : Dims) (v : ℂ) (p : ℕ → Fin 3 × ℝ) (P : ℕ) : Prop where
  pos : 0 < P
  nxt : ∀ j, D.Nxt v (p j) (p (j + 1))
  bd : ∀ j, |(p j).2| < D.bd v (p j).1
  per : ∀ j, p (j + P) = p j

namespace Seq

variable {p q : ℕ → Fin 3 × ℝ} {P : ℕ}

lemma mul (h : D.Seq v p P) (Q : ℕ) (j : ℕ) : p (j + Q * P) = p j := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Nat.succ_mul, ← add_assoc, h.per, ih]

lemma toMul (h : D.Seq v p P) {Q : ℕ} (hQ : 0 < Q) : D.Seq v p (Q * P) :=
  ⟨Nat.mul_pos hQ h.pos, h.nxt, h.bd, h.mul Q⟩

lemma shift (h : D.Seq v p P) (l : ℕ) : D.Seq v (fun j => p (j + l)) P :=
  ⟨h.pos, fun j => by have := h.nxt (j + l); rwa [show j + l + 1 = j + 1 + l by ring] at this,
    fun j => h.bd _, fun j => by
      show p (j + P + l) = p (j + l)
      rw [show j + P + l = j + l + P by ring, h.per]⟩

/-- one coincidence with the reversed sequence gives all -/
lemma sym (h : D.Seq v p P) (h' : D.Seq v q P) {i₀ j₀ : ℕ} (h0 : q i₀ = ng (p j₀)) {Q i j : ℕ}
    (hij : i + j = i₀ + j₀ + Q * P) : q i = ng (p j) := by
  have h1 : ∀ t N, t ≤ j₀ + N * P → q (i₀ + t) = ng (p (j₀ + N * P - t)) := fun t N => by
    induction t with
    | zero => intro _; rw [Nat.sub_zero, h.mul, add_zero, h0]
    | succ t ih =>
      intro ht
      have h2 := ih (by omega)
      have h3 := h.nxt (j₀ + N * P - (t + 1))
      rw [show j₀ + N * P - (t + 1) + 1 = j₀ + N * P - t by omega] at h3
      have h4 := h3.ng (h.bd _)
      rw [← h2] at h4
      exact (h'.nxt (i₀ + t)).det h4
  have hP := h.pos
  have h5 : i₀ ≤ i₀ * P := Nat.le_mul_of_pos_right _ hP
  have h6 : (Q + i₀) * P = Q * P + i₀ * P := add_mul _ _ _
  have h2 := h1 (i + i₀ * P - i₀) (Q + i₀) (by omega)
  rw [show i₀ + (i + i₀ * P - i₀) = i + i₀ * P by omega, h'.mul,
    show j₀ + (Q + i₀) * P - (i + i₀ * P - i₀) = j by omega] at h2
  exact h2

/-- the same rectangles: the coordinates differ by a constant -/
lemma const (h : D.Seq v p P) (h' : D.Seq v q P) (hpq : ∀ j, (q j).1 = (p j).1) (j : ℕ) :
    (q j).2 - (p j).2 = (q 0).2 - (p 0).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := hpq (j + 1)
    have e0 := hpq j
    rcases h.nxt j with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> rcases h'.nxt j with ⟨-, g2, g3⟩ | ⟨-, g2, g3⟩
    · rw [h3, g3, e0, ← ih]; ring
    · rw [h2, g2, e0] at e; exact absurd e.symm (ru_ne _)
    · rw [h2, g2, e0] at e; exact absurd e (ru_ne _)
    · rw [h3, g3, e0, ← ih]; ring

/-- **a cylinder has one symmetric trajectory** -/
lemma unique (h : D.Seq v p P) (h' : D.Seq v q P) (hpq : ∀ j, (q j).1 = (p j).1)
    {a b a' b' : ℕ} (hs : p a = ng (p b)) (hs' : q a' = ng (q b')) : ∀ j, q j = p j := by
  have hP := h.pos
  set m := a + b with hm
  set m' := a' + b' with hm'
  set E := m' + m * P - m with hE
  have hmP : m ≤ m * P := Nat.le_mul_of_pos_right _ hP
  -- `i` is the mirror of `j` in `p`, and `j + E` that of `i` in `q`
  have h1 : ∀ j, ∃ i, p j = ng (p i) ∧ q (j + E) = ng (q i) := fun j => by
    have hj : j ≤ j * P := Nat.le_mul_of_pos_right _ hP
    refine ⟨m + j * P - j, h.sym h hs (Q := j) (by omega), h'.sym h' hs' (Q := m + j) ?_⟩
    rw [add_mul]; omega
  have h2 : ∀ j, (p (j + E)).1 = (p j).1 := fun j => by
    obtain ⟨i, h3, h4⟩ := h1 j
    rw [← hpq, h4, h3]; exact hpq i
  have h3 := h.const (h.shift E) h2
  have h4 : ∀ t, (p (0 + t * E)).2 - (p 0).2 = t * ((p (0 + E)).2 - (p 0).2) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have h5 := h3 (0 + t * E)
      rw [Nat.succ_mul, ← add_assoc]
      push_cast
      linear_combination h5 + ih
  have h5 : (p (0 + E)).2 - (p 0).2 = 0 := by
    have h6 := h4 P
    rw [mul_comm P E, h.mul, sub_self] at h6
    exact (mul_eq_zero.1 h6.symm).resolve_left (by exact_mod_cast hP.ne')
  have h6 : (q 0).2 - (p 0).2 = 0 := by
    obtain ⟨i, h7, h8⟩ := h1 0
    have c1 := h.const h' hpq (0 + E)
    have c2 := h.const h' hpq i
    have c3 := congrArg Prod.snd h7
    have c4 := congrArg Prod.snd h8
    simp only [ng] at c3 c4
    linarith
  exact fun j => Prod.ext (hpq j) (by have := h.const h' hpq j; linarith)

end Seq

/-! ### The regular vertices -/

/-- (D) the rectangle of the regular vertex over the corner `i` -/
def kk : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]
/-- (D) its first centred coordinate, on the side where the trajectory comes in -/
noncomputable def w₁ (D : Dims) : Fin 5 → ℝ := ![0, 0, 0, -D.wd 2, 0]
/-- (D) its second centred coordinate -/
noncomputable def w₂ (D : Dims) : Fin 5 → ℝ := ![0, 0, -D.hg 1, 0, 0]

/-- (D) the state at the regular vertex over the corner `i` -/
noncomputable def wst (D : Dims) (v : ℂ) (i : Fin 5) : State (Fin 3) :=
  D.ct v (kk i) (D.w₁ i) (D.w₂ i)

/-- (D) its transverse coordinate -/
noncomputable def wx (D : Dims) (v : ℂ) (i : Fin 5) : ℝ := |v.re| * D.w₂ i - |v.im| * D.w₁ i

lemma w_cases (i : Fin 5) : (D.w₁ i = 0 ∧ D.w₂ i = 0) ∨
    (i = 2 ∧ kk i = 1 ∧ D.w₁ i = 0 ∧ D.w₂ i = -D.hg 1) ∨
    (i = 3 ∧ kk i = 2 ∧ D.w₁ i = -D.wd 2 ∧ D.w₂ i = 0) := by
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩

lemma w_bound (i : Fin 5) : (-D.wd (kk i) ≤ D.w₁ i ∧ D.w₁ i ≤ 0) ∧
    -D.hg (kk i) ≤ D.w₂ i ∧ D.w₂ i ≤ 0 := by
  have h1 := D.wd_pos (kk i)
  have h2 := D.hg_pos (kk i)
  rcases D.w_cases i with ⟨h3, h4⟩ | ⟨-, h3, h4, h5⟩ | ⟨-, h3, h4, h5⟩
  · rw [h3, h4]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [h3] at h1 h2 ⊢; rw [h4, h5]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [h3] at h1 h2 ⊢; rw [h4, h5]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma wst_inj {i j : Fin 5} (h : D.wst v i = D.wst v j) : i = j := by
  obtain ⟨h1, h2, h3⟩ := D.ct_inj h
  have a := D.wd_pos 2
  have b := D.hg_pos 1
  revert h1 h2 h3
  fin_cases i <;> fin_cases j <;> simp [kk, w₁, w₂] <;> linarith

section

variable (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0)
include hv₁ hv₂

/-- a leg through a regular vertex is a mirror of itself or of the leg before -/
lemma coin {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) {i : Fin 5} {l : ℕ}
    (hl : p l = (kk i, D.wx v i)) : ∃ a b, p a = ng (p b) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have hb := h.bd l
  have h0 : p (l + P - 1 + 1) = p l := by
    rw [Nat.sub_add_cancel (by have := h.pos; omega), h.per]
  have key : D.Nxt v (ng (p l)) (p l) → ∃ a b, p a = ng (p b) := fun h1 => by
    have h2 := (h.nxt (l + P - 1)).ng (h.bd _)
    rw [h0] at h2
    exact ⟨l, l + P - 1, h1.det h2⟩
  have b1 := mul_pos a1 (D.hg_pos 1)
  have b2 := mul_pos a2 (D.wd_pos 1)
  have b3 := mul_pos a1 (D.hg_pos 2)
  have b4 := mul_pos a2 (D.wd_pos 2)
  rcases D.w_cases i with ⟨h3, h4⟩ | ⟨-, h3, h4, h5⟩ | ⟨-, h3, h4, h5⟩
  · refine ⟨l, l, Prod.ext rfl ?_⟩
    rw [hl]; simp [ng, wx, h3, h4]
  · refine key (Or.inr ⟨?_, ?_, ?_⟩) <;> rw [hl] <;> simp only [ng, wx, h3, h4, h5]
    · unfold th; linarith
    · rfl
    · show _ = _ - |v.re| * (D.hg 1 + D.hg 1); ring
  · refine key (Or.inl ⟨?_, ?_, ?_⟩) <;> rw [hl] <;> simp only [ng, wx, h3, h4, h5]
    · unfold th; linarith
    · rfl
    · show _ = _ + |v.im| * (D.wd 2 + D.wd 2); ring

/-- a symmetric sequence runs through a regular vertex -/
lemma exists_wx {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) {m : ℕ} (hm : p m = ng (p 0)) :
    ∃ l i, p l = (kk i, D.wx v i) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have hs : ∀ i j, i + j = m → p i = ng (p j) := fun i j hij =>
    h.sym h hm (Q := 0) (by omega)
  rcases Nat.even_or_odd' m with ⟨l, hl | hl⟩
  · have h1 := congrArg Prod.snd (hs l l (by omega))
    simp only [ng] at h1
    have h2 : (p l).2 = 0 := by linarith
    obtain ⟨k, hk⟩ : ∃ k, k = (p l).1 := ⟨_, rfl⟩
    refine ⟨l, ![0, 1, 4] k, Prod.ext ?_ ?_⟩
    · rw [← hk]; fin_cases k <;> rfl
    · rw [h2]; fin_cases k <;> simp [wx, w₁, w₂]
  · have h1 := hs (l + 1) l (by omega)
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [ng] at h2 h3
    have hk : ∀ k : Fin 3, k = r k → k = 2 := by decide
    have hk' : ∀ k : Fin 3, k = u k → k = 1 := by decide
    rcases h.nxt l with ⟨-, g2, g3⟩ | ⟨-, g2, g3⟩
    · have g4 := hk _ (h2.symm.trans g2)
      refine ⟨l + 1, 3, Prod.ext (h2.trans g4) ?_⟩
      rw [g4] at g3
      have : r 2 = 2 := rfl
      rw [this] at g3
      show _ = |v.re| * 0 - |v.im| * -D.wd 2
      linarith
    · have g4 := hk' _ (h2.symm.trans g2)
      refine ⟨l + 1, 2, Prod.ext (h2.trans g4) ?_⟩
      rw [g4] at g3
      have : u 1 = 1 := rfl
      rw [this] at g3
      show _ = |v.re| * -D.hg 1 - |v.im| * 0
      linarith

variable (hv : ‖v‖ = 1)
include hv

/-- an interior state on a leg of a sequence is periodic -/
lemma Seq.mem {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) {y₁ y₂ : ℝ} (h1 : |y₁| < D.wd (p 0).1)
    (h2 : |y₂| < D.hg (p 0).1) (h3 : |v.re| * y₂ - |v.im| * y₁ = (p 0).2) :
    D.ct v (p 0).1 y₁ y₂ ∈ D.surf.periodicStates :=
  mem_periodic hv₁ hv₂ hv h.nxt (h.bd 0) h.pos h.per h1 h2 h3

/-- states on two sequences through the same rectangles are in one family -/
lemma Seq.sameFam {p q : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) (h' : D.Seq v q P)
    (hpq : ∀ j, (q j).1 = (p j).1) {y₁ y₂ z₁ z₂ : ℝ} (h1 : |y₁| < D.wd (p 0).1)
    (h2 : |y₂| < D.hg (p 0).1) (h3 : |v.re| * y₂ - |v.im| * y₁ = (p 0).2)
    (g1 : |z₁| < D.wd (p 0).1) (g2 : |z₂| < D.hg (p 0).1)
    (g3 : |v.re| * z₂ - |v.im| * z₁ = (q 0).2) :
    D.surf.SameFam (D.ct v (p 0).1 y₁ y₂) (D.ct v (p 0).1 z₁ z₂) := by
  have key : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → D.ct v (p 0).1 ((1 - θ) * y₁ + θ * z₁)
      ((1 - θ) * y₂ + θ * z₂) ∈ D.surf.periodicStates := by
    intro θ h0 h0'
    have hcv : ∀ {a b c : ℝ}, a < c → b < c → (1 - θ) * a + θ * b < c := fun {a b c} ha hb => by
      rcases h0.eq_or_lt with rfl | h0
      · simpa using ha
      · nlinarith [mul_nonneg (sub_nonneg.2 h0') (sub_pos.2 ha).le, mul_pos h0 (sub_pos.2 hb)]
    have hcv' : ∀ {a b c : ℝ}, |a| < c → |b| < c → |(1 - θ) * a + θ * b| < c :=
      fun {a b c} ha hb => by
        rw [abs_lt] at ha hb ⊢
        have := hcv (a := -a) (b := -b) (c := c) (by linarith [ha.1]) (by linarith [hb.1])
        exact ⟨by linarith, hcv ha.2 hb.2⟩
    have h5 : D.Seq v (fun j => ((p j).1, (1 - θ) * (p j).2 + θ * (q j).2)) P := by
      refine ⟨h.pos, fun j => ?_, fun j => hcv' (h.bd j) (by rw [← hpq]; exact h'.bd j),
        fun j => by rw [h.per, h'.per]⟩
      have e0 := hpq j
      have e1 := hpq (j + 1)
      rcases h.nxt j with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases h'.nxt j with ⟨a', b', c'⟩ | ⟨a', b', c'⟩
      · rw [e0] at a' c'
        refine Or.inl ⟨hcv a a', b, ?_⟩
        show (1 - θ) * (p (j + 1)).2 + θ * (q (j + 1)).2 = _
        rw [c, c']; ring
      · rw [b, b', e0] at e1; exact absurd e1.symm (ru_ne _)
      · rw [b, b', e0] at e1; exact absurd e1 (ru_ne _)
      · rw [e0] at a' c'
        refine Or.inr ⟨?_, b, ?_⟩
        · have := hcv (neg_lt_neg a) (neg_lt_neg a')
          dsimp only; linarith
        · show (1 - θ) * (p (j + 1)).2 + θ * (q (j + 1)).2 = _
          rw [c, c']; ring
    exact h5.mem hv₁ hv₂ hv (hcv' h1 g1) (hcv' h2 g2) (by rw [← h3, ← g3]; ring)
  have hA := h.mem hv₁ hv₂ hv h1 h2 h3
  have hB : D.ct v (p 0).1 z₁ z₂ ∈ D.surf.periodicStates := by
    have := key 1 zero_le_one le_rfl
    simpa using this
  refine sameFam_of_transverse hA hB ?_
  have hseg : ∀ y ∈ segment ℝ (D.ct v (p 0).1 y₁ y₂).pos (D.ct v (p 0).1 z₁ z₂).pos,
      (⟨(p 0).1, y, v⟩ : State (Fin 3)) ∈ D.surf.periodicStates := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have h5 := key b hb (by linarith)
    convert h5 using 1
    refine State.ext rfl (Complex.ext ?_ ?_) rfl
    · simp only [ct, Complex.add_re, Complex.smul_re, smul_eq_mul]
      rw [show a = 1 - b by linarith]; ring
    · simp only [ct, Complex.add_im, Complex.smul_im, smul_eq_mul]
      rw [show a = 1 - b by linarith]; ring
  exact ⟨rfl, rfl, fun y hy => (hseg y hy).1, hseg⟩

/-- states on two legs of one sequence are in one family -/
lemma Seq.sameFam_leg {p : ℕ → Fin 3 × ℝ} {P : ℕ} (h : D.Seq v p P) (l : ℕ) {y₁ y₂ z₁ z₂ : ℝ}
    (h1 : |y₁| < D.wd (p 0).1) (h2 : |y₂| < D.hg (p 0).1)
    (h3 : |v.re| * y₂ - |v.im| * y₁ = (p 0).2) (g1 : |z₁| < D.wd (p l).1)
    (g2 : |z₂| < D.hg (p l).1) (g3 : |v.re| * z₂ - |v.im| * z₁ = (p l).2) :
    D.surf.SameFam (D.ct v (p 0).1 y₁ y₂) (D.ct v (p l).1 z₁ z₂) := by
  have hA := h.mem hv₁ hv₂ hv h1 h2 h3
  have hB : D.ct v (p l).1 z₁ z₂ ∈ D.surf.periodicStates := by
    have := (h.shift l).mem hv₁ hv₂ hv (y₁ := z₁) (y₂ := z₂)
    simp only [zero_add] at this
    exact this g1 g2 g3
  have h1' := abs_lt.1 h1
  have h2' := abs_lt.1 h2
  have hP := h.pos
  have h6 := (orbit_en hv₁ hv₂ h.nxt (h.bd 0) h1'.1.le h1'.2 h2'.1.le h2'.2 h3 (l + P - 1)).2
  rw [Nat.sub_add_cancel (by omega), h.per] at h6
  obtain ⟨-, s, hs0, hs, h7⟩ := eq_en_fwd (D := D) (v := v) hv₁ hv₂ g1 g2
  rw [g3] at hs h7
  refine sameFam_of_sameTrajectory hA hB ⟨l + P, by omega, _, h6, ?_⟩
  rw [h7]
  exact ⟨rfl, rfl, s, hs0, hs, rfl⟩

/-- **every cylinder off the axes has a trajectory through a regular vertex** -/
theorem exists_middle {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (hAv : A.vel = v) :
    ∃ (p : ℕ → Fin 3 × ℝ) (P : ℕ) (i : Fin 5), D.Seq v p P ∧ p 0 = (kk i, D.wx v i) ∧
      ∀ z₁ z₂, |z₁| < D.wd (kk i) → |z₂| < D.hg (kk i) →
        |v.re| * z₂ - |v.im| * z₁ = D.wx v i → D.surf.SameFam A (D.ct v (kk i) z₁ z₂) := by
  obtain ⟨p, n, y₁, y₂, hn, hper, hp, hb, h1, h2, h3, h4⟩ := exists_exchange hv₁ hv₂ hA hAv
  obtain ⟨q, hqper, hq, hqb, hqp, -, m, hm⟩ := exists_reversed hn hper hp hb
  have hP : D.Seq v p n := ⟨hn, hp, hb, hper⟩
  have hQ : D.Seq v q n := ⟨hn, hq, hqb, hqper⟩
  let s : ℕ → Fin 3 × ℝ := fun j => ((p j).1, ((p j).2 + (q j).2) / 2)
  have hS : D.Seq v s n := by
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
  have hm0 : q 0 = ng (p m) := hP.sym hQ (i₀ := m) (j₀ := 0) hm (Q := 0) (by omega)
  have hsm : s m = ng (s 0) := by
    refine Prod.ext ?_ ?_
    · show (p m).1 = (p 0).1
      rw [← hqp, hm]
    · show ((p m).2 + (q m).2) / 2 = -(((p 0).2 + (q 0).2) / 2)
      rw [hm, hm0]; simp only [ng]; ring
  obtain ⟨l, i, hl⟩ := exists_wx hv₁ hv₂ hS hsm
  refine ⟨fun j => s (j + l), n, i, hS.shift l, by show s (0 + l) = _; rw [zero_add]; exact hl,
    fun z₁ z₂ g1 g2 g3 => ?_⟩
  -- a point of the first leg of the middle sequence
  have hbd := bd_pos (D := D) hv₁ hv₂ (p 0).1
  have b1 := D.wd_pos (p 0).1
  have b2 := D.hg_pos (p 0).1
  let τ : ℝ := (s 0).2 / D.bd v (p 0).1
  have hτ : |τ| < 1 := by
    rw [abs_div, abs_of_pos hbd, div_lt_one hbd]; exact hS.bd 0
  have hx₁ : |-(τ * D.wd (p 0).1)| < D.wd (p 0).1 := by
    rw [abs_neg, abs_mul, abs_of_pos b1]
    exact mul_lt_of_lt_one_left b1 hτ
  have hx₂ : |τ * D.hg (p 0).1| < D.hg (p 0).1 := by
    rw [abs_mul, abs_of_pos b2]
    exact mul_lt_of_lt_one_left b2 hτ
  have hx : |v.re| * (τ * D.hg (p 0).1) - |v.im| * -(τ * D.wd (p 0).1) = (s 0).2 := by
    have e1 : τ * D.bd v (p 0).1 = (s 0).2 := div_mul_cancel₀ _ hbd.ne'
    rw [← e1]; unfold bd; ring
  have e1 := hP.sameFam hv₁ hv₂ hv hS (fun _ => rfl) h2 h3 h4 hx₁ hx₂ hx
  have e2 := hS.sameFam_leg hv₁ hv₂ hv l hx₁ hx₂ hx (z₁ := z₁) (z₂ := z₂)
  rw [hl] at e2
  rw [h1]
  exact e1.trans (e2 g1 g2 g3)

end

end Dims
end PolySystem
end RationalBilliards
