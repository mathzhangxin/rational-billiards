/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.FlowInCoordinates
import RationalBilliards.Sec15_LShape.ReversedLegs

/-!
# The half-turn preserves every cylinder off the axes

"The half-turn of the unfolding fixes the zero and the five regular vertices.  Its quotient is a
sphere, by the Riemann–Hurwitz formula, so it acts by `-1` on homology.  It preserves each
cylinder" (tex 5673–5680).  Here for the surface `X = D.surf` made of three rectangles glued to an
L: the half-turn turns each rectangle about its centre.

The argument in Lean is combinatorial.  In a direction off the axes the legs of a closed trajectory
in a rectangle are ordered by their distance from a corner, the map to the next leg exchanges two
blocks in each rectangle, and reversing the order conjugates it to its inverse
(`Exchange.Rules.dual_step`).  So the trajectory turned by the half-turn and run backwards crosses
the same sides in the same order; two closed trajectories with the same sequence of sides are
joined by a band, because a rectangle is convex (`half_sameFam`).
-/

open Set

namespace RationalBilliards
namespace PolySystem
namespace Dims

variable {D : Dims} {v : ℂ}

/-- (D) the transverse coordinate of a trajectory at which the next side changes -/
noncomputable def th (D : Dims) (v : ℂ) (k : Fin 3) : ℝ := |v.re| * D.hg k - |v.im| * D.wd k

/-- (D) the bound of the transverse coordinate -/
noncomputable def bd (D : Dims) (v : ℂ) (k : Fin 3) : ℝ := |v.re| * D.hg k + |v.im| * D.wd k

/-- (D) the boundary state of the rectangle `k` with transverse coordinate `x`, pointing in -/
noncomputable def en (D : Dims) (v : ℂ) (k : Fin 3) (x : ℝ) : State (Fin 3) :=
  if -D.th v k < x then D.ct v k (-D.wd k) ((x - |v.im| * D.wd k) / |v.re|)
  else D.ct v k (-(x + |v.re| * D.hg k) / |v.im|) (-D.hg k)

/-- (D) one step of the exchange: the rectangle and the transverse coordinate of the next leg -/
def Nxt (D : Dims) (v : ℂ) (p p' : Fin 3 × ℝ) : Prop :=
  (p.2 < D.th v p.1 ∧ p'.1 = r p.1 ∧ p'.2 = p.2 + |v.im| * (D.wd p.1 + D.wd (r p.1))) ∨
  (D.th v p.1 < p.2 ∧ p'.1 = u p.1 ∧ p'.2 = p.2 - |v.re| * (D.hg p.1 + D.hg (u p.1)))

section

variable (hv₁ : v.re ≠ 0) (hv₂ : v.im ≠ 0)
include hv₁ hv₂

lemma bd_pos (k : Fin 3) : 0 < D.bd v k :=
  add_pos (mul_pos (abs_pos.2 hv₁) (D.hg_pos k)) (mul_pos (abs_pos.2 hv₂) (D.wd_pos k))

/-- the state `en` lies on the lower left boundary and has the coordinate `x` -/
lemma en_spec {k : Fin 3} {x : ℝ} (h : |x| < D.bd v k) :
    ∃ y₁ y₂, D.en v k x = D.ct v k y₁ y₂ ∧ -D.wd k ≤ y₁ ∧ y₁ < D.wd k ∧ -D.hg k ≤ y₂ ∧
      y₂ < D.hg k ∧ |v.re| * y₂ - |v.im| * y₁ = x ∧ (y₁ = -D.wd k ∨ y₂ = -D.hg k) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have b1 := D.wd_pos k
  have b2 := D.hg_pos k
  rw [abs_lt] at h
  unfold bd at h
  unfold en
  split
  · rename_i h1
    unfold th at h1
    refine ⟨_, _, rfl, le_rfl, by linarith, ?_, ?_, by field_simp; ring, Or.inl rfl⟩
    · rw [le_div_iff₀ a1]; linarith
    · rw [div_lt_iff₀ a1]; linarith
  · rename_i h1
    unfold th at h1
    refine ⟨_, _, rfl, ?_, ?_, le_rfl, by linarith, by field_simp; ring, Or.inr rfl⟩
    · rw [le_div_iff₀ a2]; linarith
    · rw [div_lt_iff₀ a2]; linarith

/-- the next boundary state -/
lemma step_en {k : Fin 3} {y₁ y₂ : ℝ} {p' : Fin 3 × ℝ} (h1 : -D.wd k ≤ y₁) (h1' : y₁ < D.wd k)
    (h2 : -D.hg k ≤ y₂) (h2' : y₂ < D.hg k)
    (h : D.Nxt v (k, |v.re| * y₂ - |v.im| * y₁) p') :
    D.surf.step (D.ct v k y₁ y₂) = some (D.en v p'.1 p'.2) := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have b1 := mul_lt_mul_of_pos_left h1' a2
  have b2 := mul_le_mul_of_nonneg_left h2 a1.le
  have b3 := mul_le_mul_of_nonneg_left h1 a2.le
  have b4 := mul_lt_mul_of_pos_left h2' a1
  obtain ⟨k', x'⟩ := p'
  rcases h with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> dsimp only at h3 h4 h5 ⊢ <;> subst h4
  · rw [step_H hv₁ hv₂ h1 h1' h2 h3]
    unfold th at h3
    unfold en
    rw [ite_eq_left (by unfold th; rw [h5, D.hg_r]; linarith)]
    congr 2
    rw [h5]; field_simp; ring
  · rw [step_V hv₁ hv₂ h1 h2 h2' h3]
    unfold th at h3
    unfold en
    rw [ite_eq_right (by unfold th; rw [h5, D.wd_u]; linarith)]
    congr 2
    rw [h5]; field_simp; ring

omit hv₁ hv₂ in
/-- the bounds pass to the next leg, and tell through which side it comes in -/
lemma Nxt.bound {p p' : Fin 3 × ℝ} (h : D.Nxt v p p') (hp : |p.2| < D.bd v p.1) :
    |p'.2| < D.bd v p'.1 ∧ (p.2 < D.th v p.1 → -D.th v p'.1 < p'.2) ∧
      (D.th v p.1 < p.2 → p'.2 < -D.th v p'.1) := by
  rw [abs_lt] at hp
  have c1 : 0 ≤ |v.re| := abs_nonneg _
  have c2 : 0 ≤ |v.im| := abs_nonneg _
  rcases h with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
  · have e1 := D.hg_r p.1
    have e2 := mul_nonneg c1 (D.hg_pos p.1).le
    have e3 := mul_nonneg c2 (D.wd_pos (r p.1)).le
    unfold bd th at *
    rw [h4, h5, abs_lt, e1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith,
      fun h6 => absurd h3 (lt_asymm h6)⟩
  · have e1 := D.wd_u p.1
    have e2 := mul_nonneg c2 (D.wd_pos p.1).le
    have e3 := mul_nonneg c1 (D.hg_pos (u p.1)).le
    unfold bd th at *
    rw [h4, h5, abs_lt, e1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, fun h6 => absurd h3 (lt_asymm h6),
      fun _ => by nlinarith⟩

/-- the orbit of a state is given by the exchange -/
lemma orbit_en {p : ℕ → Fin 3 × ℝ} (hp : ∀ j, D.Nxt v (p j) (p (j + 1)))
    (hb : |(p 0).2| < D.bd v (p 0).1) {y₁ y₂ : ℝ}
    (h1 : -D.wd (p 0).1 ≤ y₁) (h1' : y₁ < D.wd (p 0).1) (h2 : -D.hg (p 0).1 ≤ y₂)
    (h2' : y₂ < D.hg (p 0).1) (h : |v.re| * y₂ - |v.im| * y₁ = (p 0).2) (j : ℕ) :
    |(p j).2| < D.bd v (p j).1 ∧
      D.surf.orbit (D.ct v (p 0).1 y₁ y₂) (j + 1) = some (D.en v (p (j + 1)).1 (p (j + 1)).2) := by
  induction j with
  | zero =>
    refine ⟨hb, ?_⟩
    show D.surf.step _ = _
    exact step_en hv₁ hv₂ h1 h1' h2 h2' (by rw [h]; exact hp 0)
  | succ j ih =>
    have h3 := ((hp j).bound ih.1).1
    refine ⟨h3, ?_⟩
    show (D.surf.orbit _ (j + 1)).bind D.surf.step = _
    rw [ih.2, Option.bind_some]
    obtain ⟨z₁, z₂, h4, h5, h6, h7, h8, h9, -⟩ := en_spec hv₁ hv₂ h3
    rw [h4]
    exact step_en hv₁ hv₂ h5 h6 h7 h8 (by rw [h9]; exact hp (j + 1))

/-- a periodic exchange gives periodic states -/
lemma mem_periodic (hv : ‖v‖ = 1) {p : ℕ → Fin 3 × ℝ} (hp : ∀ j, D.Nxt v (p j) (p (j + 1)))
    (hb : |(p 0).2| < D.bd v (p 0).1) {n : ℕ} (hn : 0 < n) (hper : ∀ j, p (j + n) = p j)
    {y₁ y₂ : ℝ} (h1 : |y₁| < D.wd (p 0).1) (h2 : |y₂| < D.hg (p 0).1)
    (h : |v.re| * y₂ - |v.im| * y₁ = (p 0).2) :
    D.ct v (p 0).1 y₁ y₂ ∈ D.surf.periodicStates := by
  have h3 := (D.pt_ct v (p 0).1 y₁ y₂).2 ⟨h1, h2⟩
  rw [abs_lt] at h1 h2
  have h4 := fun j => (orbit_en hv₁ hv₂ hp hb h1.1.le h1.2 h2.1.le h2.2 h j).2
  refine ⟨h3.1, h3.2, hv, n, hn, ?_, ?_⟩
  · rw [show 1 = 0 + 1 from rfl, h4]; rfl
  · rw [h4 n, show 1 = 0 + 1 from rfl, h4 0, show n + 1 = 0 + 1 + n by ring, hper]

/-- an interior state lies on the leg of its transverse coordinate -/
lemma eq_en_fwd {k : Fin 3} {y₁ y₂ : ℝ} (h1 : |y₁| < D.wd k) (h2 : |y₂| < D.hg k) :
    |(|v.re| * y₂ - |v.im| * y₁)| < D.bd v k ∧
    ∃ s, 0 < s ∧ s < D.surf.hitTime (D.en v k (|v.re| * y₂ - |v.im| * y₁)) ∧
      D.ct v k y₁ y₂ = (D.en v k (|v.re| * y₂ - |v.im| * y₁)).fwd s := by
  have a1 := abs_pos.2 hv₁
  have a2 := abs_pos.2 hv₂
  have b1 := D.wd_pos k
  have b2 := D.hg_pos k
  have h1o := h1
  have h2o := h2
  rw [abs_lt] at h1 h2
  have hb : |(|v.re| * y₂ - |v.im| * y₁)| < D.bd v k := by
    have c1 := mul_lt_mul_of_pos_left h1.1 a2
    have c2 := mul_lt_mul_of_pos_left h1.2 a2
    have c3 := mul_lt_mul_of_pos_left h2.1 a1
    have c4 := mul_lt_mul_of_pos_left h2.2 a1
    unfold bd
    rw [abs_lt]; constructor <;> linarith
  refine ⟨hb, ?_⟩
  obtain ⟨z₁, z₂, h3, h4, h5, h6, h7, h8, h9⟩ := en_spec hv₁ hv₂ hb
  rw [h3]
  -- the time from the boundary
  obtain ⟨s, hs, e1, e2⟩ : ∃ s, 0 < s ∧ z₁ + 2 * |v.re| * s = y₁ ∧ z₂ + 2 * |v.im| * s = y₂ := by
    rcases h9 with h9 | h9
    · refine ⟨(y₁ - z₁) / (2 * |v.re|), div_pos (by linarith) (by positivity),
        by field_simp; ring, ?_⟩
      field_simp
      linarith
    · refine ⟨(y₂ - z₂) / (2 * |v.im|), div_pos (by linarith) (by positivity), ?_,
        by field_simp; ring⟩
      field_simp
      linarith
  have hv0 : (D.ct v k z₁ z₂).vel ≠ 0 := fun h => hv₁ (by
    have h : v = 0 := h
    rw [h]; rfl)
  have hW := D.isTranslationSurface.wellFormed
  have h10 : D.ct v k y₁ y₂ = (D.ct v k z₁ z₂).fwd s := by rw [ct_fwd, e1, e2]
  refine ⟨s, hs, lt_of_le_of_ne ?_ ?_, h10⟩
  · refine le_hitTime hW _ hv0 fun t ht ht' => ?_
    have h11 := (D.mem_piece v k (z₁ + 2 * |v.re| * t) (z₂ + 2 * |v.im| * t)).2 (by
      have f1 : 0 < 2 * |v.re| * t := by positivity
      have f2 : 0 < 2 * |v.im| * t := by positivity
      have f3 : 2 * |v.re| * t ≤ 2 * |v.re| * s := by gcongr
      have f4 : 2 * |v.im| * t ≤ 2 * |v.im| * s := by gcongr
      rw [abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    rw [← ct_fwd] at h11
    exact h11
  · intro h11
    have h12 := (D.mem_piece v k y₁ y₂).2 ⟨h1o, h2o⟩
    rw [h10, h11] at h12
    exact hitPoint_not_mem hW _ hv0 h12

/-- the exchange data of a periodic state -/
lemma exists_exchange {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (hAv : A.vel = v) :
    ∃ (p : ℕ → Fin 3 × ℝ) (n : ℕ) (y₁ y₂ : ℝ), 0 < n ∧ (∀ j, p (j + n) = p j) ∧
      (∀ j, D.Nxt v (p j) (p (j + 1))) ∧ (∀ j, |(p j).2| < D.bd v (p j).1) ∧
      A = D.ct v (p 0).1 y₁ y₂ ∧ |y₁| < D.wd (p 0).1 ∧ |y₂| < D.hg (p 0).1 ∧
      |v.re| * y₂ - |v.im| * y₁ = (p 0).2 := by
  classical
  obtain ⟨β, n, hc, hβ, s, hs0, hs, hAβ⟩ := exists_cycle_of_periodic D.isTranslationSurface hA
  rw [hAv] at hβ
  obtain ⟨y₁, y₂, h1⟩ := D.exists_ct A
  rw [hAv] at h1
  have h2 := (D.mem_piece v A.piece y₁ y₂).1 (by rw [← h1]; exact hA.1)
  obtain ⟨hb, s', hs'0, hs', h3⟩ := eq_en_fwd (D := D) hv₁ hv₂ h2.1 h2.2
  have hW := D.isTranslationSurface.wellFormed
  -- the exchange map
  let f : Fin 3 × ℝ → Fin 3 × ℝ := fun p =>
    if p.2 < D.th v p.1 then (r p.1, p.2 + |v.im| * (D.wd p.1 + D.wd (r p.1)))
    else (u p.1, p.2 - |v.re| * (D.hg p.1 + D.hg (u p.1)))
  have hf : ∀ {p : Fin 3 × ℝ}, p.2 ≠ D.th v p.1 → D.Nxt v p (f p) := fun {p} hp => by
    simp only [f]
    split
    · exact Or.inl ⟨by assumption, rfl, rfl⟩
    · exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 (by assumption)) hp.symm, rfl, rfl⟩
  let p : ℕ → Fin 3 × ℝ := fun j => f^[j] (A.piece, |v.re| * y₂ - |v.im| * y₁)
  have hps : ∀ j, p (j + 1) = f (p j) := fun j => Function.iterate_succ_apply' f j _
  -- `β` is the boundary state of the leg
  have hent := hc.isEntry_of_orbit D.isTranslationSurface 0 β rfl
  obtain ⟨e, he⟩ := hent
  have hβ' : β = D.en v (p 0).1 (p 0).2 := by
    obtain ⟨z₁, z₂, h4, h5, h6, h7, h8, h9, h10⟩ := en_spec hv₁ hv₂ hb
    refine fwd_inj_of_boundary (he.not_mem hW) ?_ hs0 hs hs'0 hs'
      (hAβ.symm.trans (h1.trans h3))
    show (D.en v A.piece (|v.re| * y₂ - |v.im| * y₁)).pos ∉
      D.surf.piece (D.en v A.piece (|v.re| * y₂ - |v.im| * y₁)).piece
    rw [h4]
    intro h11
    have h12 := (D.mem_piece v _ z₁ z₂).1 h11
    rw [abs_lt, abs_lt] at h12
    rcases h10 with h10 | h10
    · linarith [h12.1.1]
    · linarith [h12.2.1]
  have key : ∀ j, |(p j).2| < D.bd v (p j).1 ∧
      D.surf.orbit β j = some (D.en v (p j).1 (p j).2) ∧ D.Nxt v (p j) (p (j + 1)) := fun j => by
    have hne : ∀ j, |(p j).2| < D.bd v (p j).1 →
        D.surf.orbit β j = some (D.en v (p j).1 (p j).2) → (p j).2 ≠ D.th v (p j).1 :=
      fun j hj hj' h4 => by
        obtain ⟨z₁, z₂, h5, h6, h7, h8, h9, h10, -⟩ := en_spec hv₁ hv₂ hj
        obtain ⟨γ, hγ⟩ := hc.exists_orbit (j + 1)
        have h11 : D.surf.orbit β (j + 1) = (D.surf.orbit β j).bind D.surf.step := rfl
        rw [h11, hj', Option.bind_some, h5,
          step_corner hv₁ hv₂ h6 h7 h8 (by rw [h10, h4]; rfl)] at hγ
        exact absurd hγ (by simp)
    induction j with
    | zero =>
      have h4 : D.surf.orbit β 0 = some (D.en v (p 0).1 (p 0).2) := by rw [← hβ']; rfl
      exact ⟨hb, h4, by rw [hps]; exact hf (hne 0 hb h4)⟩
    | succ j ih =>
      have h4 := (ih.2.2.bound ih.1).1
      have h5 : D.surf.orbit β (j + 1) = some (D.en v (p (j + 1)).1 (p (j + 1)).2) := by
        show (D.surf.orbit β j).bind D.surf.step = _
        rw [ih.2.1, Option.bind_some]
        obtain ⟨z₁, z₂, h5, h6, h7, h8, h9, h10, -⟩ := en_spec hv₁ hv₂ ih.1
        rw [h5]
        exact step_en hv₁ hv₂ h6 h7 h8 h9 (by rw [h10]; exact ih.2.2)
      exact ⟨h4, h5, by rw [hps (j + 1)]; exact hf (hne _ h4 h5)⟩
  have hn : p n = p 0 := by
    have h4 := (key n).2.1
    rw [hc.orbit, hβ'] at h4
    have h5 := Option.some.inj h4
    obtain ⟨z₁, z₂, h6, -, -, -, -, h10, -⟩ := en_spec hv₁ hv₂ (key 0).1
    obtain ⟨w₁, w₂, h6', -, -, -, -, h10', -⟩ := en_spec hv₁ hv₂ (key n).1
    rw [h6, h6'] at h5
    have h7 : (p 0).1 = (p n).1 := congrArg State.piece h5
    rw [h7] at h5
    obtain ⟨-, h8, h9⟩ := D.ct_inj h5
    refine Prod.ext h7.symm ?_
    rw [← h10, ← h10', h8, h9]
  refine ⟨p, n, y₁, y₂, hc.pos, fun j => ?_, fun j => (key j).2.2, fun j => (key j).1, h1, h2.1,
    h2.2, rfl⟩
  show f^[j + n] _ = f^[j] _
  rw [Function.iterate_add_apply]
  exact congrArg _ hn

omit hv₁ hv₂ in
/-- **the trajectory turned by the half-turn crosses the same sides** -/
lemma exists_reversed {p : ℕ → Fin 3 × ℝ} {n : ℕ} (hn : 0 < n) (hper : ∀ j, p (j + n) = p j)
    (hp : ∀ j, D.Nxt v (p j) (p (j + 1))) (hb : ∀ j, |(p j).2| < D.bd v (p j).1) :
    ∃ q : ℕ → Fin 3 × ℝ, (∀ j, q (j + n) = q j) ∧ (∀ j, D.Nxt v (q j) (q (j + 1))) ∧
      (∀ j, |(q j).2| < D.bd v (q j).1) ∧ (∀ j, (q j).1 = (p j).1) ∧
      (∀ j, (p j).2 < D.th v (p j).1 ↔ (q j).2 < D.th v (q j).1) ∧
      ∃ m, q m = ((p 0).1, -(p 0).2) := by
  classical
  let L := {x : Fin 3 × ℝ // ∃ j, p j = x}
  have hmod : ∀ j, p j = p (j % n) := fun j => by
    conv_lhs => rw [← Nat.mod_add_div j n]
    generalize j / n = q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hfin : Finite L := by
    refine Finite.of_surjective (fun i : Fin n => (⟨p i, i, rfl⟩ : L)) ?_
    rintro ⟨_, j, rfl⟩
    exact ⟨⟨j % n, Nat.mod_lt _ hn⟩, Subtype.ext (hmod j).symm⟩
  have : Fintype L := Fintype.ofFinite L
  have hfun : ∀ {i j : ℕ}, p i = p j → p (i + 1) = p (j + 1) := fun {i j} h => by
    have h1 := hp i
    have h2 := hp j
    rw [h] at h1
    rcases h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases h2 with ⟨a', b', c'⟩ | ⟨a', b', c'⟩
    · exact Prod.ext (b.trans b'.symm) (c.trans c'.symm)
    · exact absurd a (lt_asymm a')
    · exact absurd a (lt_asymm a')
    · exact Prod.ext (b.trans b'.symm) (c.trans c'.symm)
  let E₀ : L → L := fun x => ⟨p (x.2.choose + 1), _, rfl⟩
  have hE₀ : ∀ j, E₀ ⟨p j, j, rfl⟩ = ⟨p (j + 1), _, rfl⟩ := fun j => by
    refine Subtype.ext (hfun ?_)
    exact (⟨j, rfl⟩ : ∃ i, p i = p j).choose_spec
  have hsurj : Function.Surjective E₀ := by
    rintro ⟨_, j, rfl⟩
    refine ⟨⟨p (j + n - 1), _, rfl⟩, ?_⟩
    rw [hE₀]
    refine Subtype.ext ?_
    show p (j + n - 1 + 1) = p j
    rw [Nat.sub_add_cancel (by omega), hper]
  let E : L ≃ L := Equiv.ofBijective E₀ ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have hE : ∀ j, E ⟨p j, j, rfl⟩ = ⟨p (j + 1), _, rfl⟩ := hE₀
  have hEn : ∀ x : L, D.Nxt v x.1 (E x).1 := by
    rintro ⟨_, j, rfl⟩
    rw [hE]
    exact hp j
  have hLb : ∀ x : L, |x.1.2| < D.bd v x.1.1 := by
    rintro ⟨_, j, rfl⟩
    exact hb j
  let k : L → Fin 3 := fun x => x.1.1
  let ξ : L → ℝ := fun x => x.1.2
  let H : L → Prop := fun x => x.1.2 < D.th v x.1.1
  have hH1 : ∀ x, H x → k (E x) = r (k x) ∧ ξ (E x) = ξ x + |v.im| * (D.wd (k x) + D.wd (r (k x)))
      :=
    fun x hx => by
      rcases hEn x with h | h
      · exact h.2
      · exact absurd hx (lt_asymm h.1)
  have hH2 : ∀ x, ¬ H x →
      k (E x) = u (k x) ∧ ξ (E x) = ξ x - |v.re| * (D.hg (k x) + D.hg (u (k x))) := fun x hx => by
    rcases hEn x with h | h
    · exact absurd h.1 hx
    · exact h.2
  have hH3 : ∀ x, ¬ H x → D.th v (k x) < ξ x := fun x hx => by
    rcases hEn x with h | h
    · exact absurd h.1 hx
    · exact h.1
  have hinj : ∀ x y, k x = k y → ξ x = ξ y → x = y := fun x y h1 h2 => Subtype.ext (Prod.ext h1 h2)
  have hin : ∀ x y, H x → ¬ H y → k (E x) = k (E y) → ξ (E y) < ξ (E x) := fun x y hx hy h => by
    have h1 := ((hEn x).bound (hLb x)).2.1 hx
    have h2 := ((hEn y).bound (hLb y)).2.2 (hH3 y hy)
    have h3 : (E x).1.1 = (E y).1.1 := h
    rw [h3] at h1
    exact h2.trans h1
  have R1 : Exchange.Rules k ξ E H r :=
    { inj := hinj
      piece := fun x hx => (hH1 x hx).1
      invol := r_r
      lower := fun x y hx hy h => lt_trans (show ξ x < D.th v (k x) from hx) (by
        rw [h]; exact hH3 y hy)
      upper := hin
      mono := fun x y hx hy h h' => by
        rw [(hH1 x hx).2, (hH1 y hy).2, h]
        linarith }
  have R2 : Exchange.Rules k (fun x => -ξ x) E (fun x => ¬ H x) u :=
    { inj := fun x y h h' => hinj x y h (neg_injective h')
      piece := fun x hx => (hH2 x hx).1
      invol := u_u
      lower := fun x y hx hy h => neg_lt_neg (lt_trans (show ξ y < D.th v (k y) from not_not.1 hy)
        (by rw [← h]; exact hH3 x hx))
      upper := fun x y hx hy h => neg_lt_neg (hin y x (not_not.1 hy) hx h.symm)
      mono := fun x y hx hy h h' => by
        show -ξ (E x) < -ξ (E y)
        rw [(hH2 x hx).2, (hH2 y hy).2, h]
        have : -ξ x < -ξ y := h'
        linarith }
  have hflow := Exchange.flow (k := k) (E := E) (H := H) r_r u_u (fun x hx => (hH1 x hx).1)
    fun x hx => (hH2 x hx).1
  have hc1 : ∀ i, Exchange.cnt k H (r i) = Exchange.cnt k H i := fun i => by
    have h1 := hflow 1
    have h2 : r 1 = 0 := rfl
    have h3 : u 1 = 1 := rfl
    rw [h2, h3] at h1
    fin_cases i
    · show Exchange.cnt k H 1 = Exchange.cnt k H 0; omega
    · show Exchange.cnt k H 0 = Exchange.cnt k H 1; omega
    · rfl
  have hc2 : ∀ i, Exchange.cnt k (fun x => ¬ H x) (u i) = Exchange.cnt k (fun x => ¬ H x) i :=
    fun i => by
      have h1 := hflow 2
      have h2 : r 2 = 2 := rfl
      have h3 : u 2 = 0 := rfl
      rw [h2, h3] at h1
      fin_cases i
      · show Exchange.cnt k (fun x => ¬ H x) 2 = Exchange.cnt k (fun x => ¬ H x) 0; omega
      · rfl
      · show Exchange.cnt k (fun x => ¬ H x) 0 = Exchange.cnt k (fun x => ¬ H x) 2; omega
  let P : ℕ → L := fun j => ⟨p j, j, rfl⟩
  have hP : ∀ j, P (j + 1) = E (P j) := fun j => (hE j).symm
  obtain ⟨q₀, hq₀⟩ := Exchange.exists_dual hinj (P 0)
  let q : ℕ → L := fun j => (E.symm)^[j] q₀
  have hq : ∀ j, q (j + 1) = E.symm (q j) := fun j => Function.iterate_succ_apply' _ j _
  have hstep : ∀ {x x' : L}, Exchange.Dual k ξ x x' →
      (H x ↔ H (E.symm x')) ∧ Exchange.Dual k ξ (E x) (E.symm x') := fun {x x'} h => by
    by_cases hx : H x
    · have := R1.dual_step hc1 hx h
      exact ⟨⟨fun _ => this.1, fun _ => hx⟩, this.2⟩
    · have := R2.dual_step hc2 hx h.neg
      refine ⟨⟨fun h => absurd h hx, fun h => absurd h this.1⟩, ?_⟩
      simpa using this.2.neg
  have hdual : ∀ j, Exchange.Dual k ξ (P j) (q j) := fun j => by
    induction j with
    | zero => exact hq₀
    | succ j ih => rw [hP, hq]; exact (hstep ih).2
  have hEit : ∀ m i, E.symm^[m] (P (i + m)) = P i := fun m i => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, ← add_assoc, hP, E.symm_apply_apply, ih]
  refine ⟨fun j => ((q j).1.1, -(q j).1.2), fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, P i = q j := by
      obtain ⟨i, hi⟩ := (q j).2; exact ⟨i, Subtype.ext hi⟩
    have h1 : q (j + n) = q j := by
      show E.symm^[j + n] q₀ = _
      rw [add_comm, Function.iterate_add_apply]
      show E.symm^[n] (q j) = q j
      have h2 : P (i + n) = P i := Subtype.ext (hper i)
      rw [← hi]
      conv_lhs => rw [← h2]
      exact hEit n i
    show ((q (j + n)).1.1, -(q (j + n)).1.2) = _
    rw [h1]
  · -- one step
    have h1 := (hstep (hdual j)).1
    rw [← hq] at h1
    have h2 : E (q (j + 1)) = q j := by rw [hq, E.apply_symm_apply]
    have h3 := (hEn (q (j + 1))).bound (hLb _)
    have h4 := (hdual (j + 1)).piece
    rw [h2] at h3
    by_cases hx : H (q (j + 1))
    · have h5 := hH1 _ hx
      rw [h2] at h5
      have h6 : k (q (j + 1)) = r (k (q j)) := by rw [h5.1, r_r]
      refine Or.inl ⟨by have := h3.2.1 hx; dsimp only; linarith, h6, ?_⟩
      show -ξ (q (j + 1)) = -ξ (q j) + _
      rw [h5.2]
      show _ = _ + |v.im| * (D.wd (k (q j)) + D.wd (r (k (q j))))
      rw [h6, r_r]; ring
    · have h5 := hH2 _ hx
      rw [h2] at h5
      have h6 : k (q (j + 1)) = u (k (q j)) := by rw [h5.1, u_u]
      refine Or.inr ⟨by have := h3.2.2 (hH3 _ hx); dsimp only; linarith, h6, ?_⟩
      show -ξ (q (j + 1)) = -ξ (q j) - _
      rw [h5.2]
      show _ = _ - |v.re| * (D.hg (k (q j)) + D.hg (u (k (q j))))
      rw [h6, u_u]; ring
  · show |-(q j).1.2| < _
    rw [abs_neg]; exact hLb _
  · exact (hdual j).piece
  · -- the same side
    have h1 := (hstep (hdual j)).1
    rw [← hq] at h1
    have h2 : E (q (j + 1)) = q j := by rw [hq, E.apply_symm_apply]
    have h3 := (hEn (q (j + 1))).bound (hLb _)
    rw [h2] at h3
    show H (P j) ↔ -(q j).1.2 < _
    rw [h1]
    constructor
    · intro hx
      have := h3.2.1 hx
      dsimp only; linarith
    · intro hx
      by_contra hn
      have := h3.2.2 (hH3 _ hn)
      dsimp only at hx; linarith
  · obtain ⟨i, hi⟩ : ∃ i, P i = q₀ := by
      obtain ⟨i, hi⟩ := q₀.2; exact ⟨i, Subtype.ext hi⟩
    refine ⟨i, ?_⟩
    have h1 : q i = P 0 := by
      show E.symm^[i] q₀ = _
      rw [← hi]
      conv_lhs => rw [← zero_add i]
      rw [zero_add]
      have := hEit i 0
      rwa [zero_add] at this
    dsimp only
    rw [h1]

end

/-- (D) the state turned by the half-turn of the rectangles and run backwards -/
noncomputable def half (D : Dims) (A : State (Fin 3)) : State (Fin 3) :=
  ⟨A.piece, ⟨D.wd A.piece, D.hg A.piece⟩ - A.pos, A.vel⟩

lemma half_ct (v : ℂ) (k : Fin 3) (y₁ y₂ : ℝ) :
    D.half (D.ct v k y₁ y₂) = D.ct v k (-y₁) (-y₂) := by
  refine State.ext rfl (Complex.ext ?_ ?_) rfl
  · show D.wd k - (D.wd k + sg v.re * y₁) / 2 = (D.wd k + sg v.re * -y₁) / 2
    ring
  · show D.hg k - (D.hg k + sg v.im * y₂) / 2 = (D.hg k + sg v.im * -y₂) / 2
    ring

/-- **the half-turn preserves every cylinder off the axes** (tex 5673–5680) -/
theorem half_sameFam {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (hv₁ : A.vel.re ≠ 0)
    (hv₂ : A.vel.im ≠ 0) : D.surf.SameFam A (D.half A) := by
  obtain ⟨p, n, y₁, y₂, hn, hper, hp, hb, h1, h2, h3, h4⟩ := exists_exchange hv₁ hv₂ hA rfl
  obtain ⟨q, hqper, hq, hqb, hqp, hqH, m, hm⟩ := exists_reversed hn hper hp hb
  obtain ⟨v, hv⟩ : ∃ v, v = A.vel := ⟨_, rfl⟩
  rw [← hv] at hv₁ hv₂ hp hb hq hqb hqH h1 h4
  have hv1 : ‖v‖ = 1 := by rw [hv]; exact hA.2.2.1
  obtain ⟨k, hk⟩ : ∃ k, k = (p 0).1 := ⟨_, rfl⟩
  have hk' : (q 0).1 = k := by rw [hqp, hk]
  have hB0 := hqb 0
  rw [hk'] at hB0
  have hbd := bd_pos (D := D) hv₁ hv₂ k
  have b1 := D.wd_pos k
  have b2 := D.hg_pos k
  rw [← hk] at h1 h2 h3
  -- a point of the rectangle on the turned trajectory
  let τ : ℝ := (q 0).2 / D.bd v k
  have hτ : |τ| < 1 := by
    rw [abs_div, abs_of_pos hbd, div_lt_one hbd]; exact hB0
  let z₁ : ℝ := -(τ * D.wd k)
  let z₂ : ℝ := τ * D.hg k
  have hz₁ : |z₁| < D.wd k := by
    rw [abs_neg, abs_mul, abs_of_pos b1]
    exact mul_lt_of_lt_one_left b1 hτ
  have hz₂ : |z₂| < D.hg k := by
    rw [abs_mul, abs_of_pos b2]
    exact mul_lt_of_lt_one_left b2 hτ
  have hz : |v.re| * z₂ - |v.im| * z₁ = (q 0).2 := by
    have e1 : τ * D.bd v k = (q 0).2 := div_mul_cancel₀ _ hbd.ne'
    simp only [z₁, z₂]
    rw [← e1]; unfold bd; ring
  -- the states between are periodic
  have key : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      D.ct v k ((1 - θ) * y₁ + θ * z₁) ((1 - θ) * y₂ + θ * z₂) ∈ D.surf.periodicStates := by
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
    have h5 : ∀ j, D.Nxt v ((p j).1, (1 - θ) * (p j).2 + θ * (q j).2)
        ((p (j + 1)).1, (1 - θ) * (p (j + 1)).2 + θ * (q (j + 1)).2) := fun j => by
      have h6 := hq j
      have h7 := hqH j
      rw [hqp j] at h7
      rcases hp j with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · rcases h6 with ⟨a', b', c'⟩ | ⟨a', b', c'⟩
        · rw [hqp j] at a' c'
          refine Or.inl ⟨hcv a a', b, ?_⟩
          show (1 - θ) * (p (j + 1)).2 + θ * (q (j + 1)).2 = _
          rw [c, c']; ring
        · rw [hqp j] at a'
          exact absurd (h7.1 a) (lt_asymm a')
      · rcases h6 with ⟨a', b', c'⟩ | ⟨a', b', c'⟩
        · rw [hqp j] at a'
          exact absurd (h7.2 a') (lt_asymm a)
        · rw [hqp j] at a' c'
          refine Or.inr ⟨?_, b, ?_⟩
          · have := hcv (neg_lt_neg a) (neg_lt_neg a')
            dsimp only; linarith
          · show (1 - θ) * (p (j + 1)).2 + θ * (q (j + 1)).2 = _
            rw [c, c']; ring
    have h6 := mem_periodic hv₁ hv₂ hv1 (p := fun j => ((p j).1, (1 - θ) * (p j).2 + θ * (q j).2))
      h5 (hcv' (hb 0) (by rw [← hk, ← hk']; exact hqb 0)) hn
      (fun j => by rw [hper, hqper])
      (y₁ := (1 - θ) * y₁ + θ * z₁) (y₂ := (1 - θ) * y₂ + θ * z₂)
      (by dsimp only; rw [← hk]; exact hcv' h2 hz₁) (by dsimp only; rw [← hk]; exact hcv' h3 hz₂)
      (by dsimp only; rw [← h4, ← hz]; ring)
    dsimp only at h6
    rwa [← hk] at h6
  have hB : D.ct v k z₁ z₂ ∈ D.surf.periodicStates := by
    have := key 1 zero_le_one le_rfl
    simpa using this
  have hAB : D.surf.SameFam A (D.ct v k z₁ z₂) := by
    refine sameFam_of_transverse hA hB ?_
    have hseg : ∀ y ∈ segment ℝ A.pos (D.ct v k z₁ z₂).pos,
        (⟨A.piece, y, A.vel⟩ : State (Fin 3)) ∈ D.surf.periodicStates := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have h5 := key b hb (by linarith)
      convert h5 using 1
      rw [h1]
      refine State.ext rfl (Complex.ext ?_ ?_) rfl
      · simp only [ct, Complex.add_re, Complex.smul_re, smul_eq_mul]
        rw [show a = 1 - b by linarith]; ring
      · simp only [ct, Complex.add_im, Complex.smul_im, smul_eq_mul]
        rw [show a = 1 - b by linarith]; ring
    refine ⟨by rw [h1]; rfl, hv, fun y hy => (hseg y hy).1, hseg⟩
  refine hAB.trans ?_
  -- the turned state is on the trajectory of the last one
  have hz₁' := abs_lt.1 hz₁
  have hz₂' := abs_lt.1 hz₂
  have h5 := fun j => orbit_en hv₁ hv₂ hq (hqb 0) (y₁ := z₁) (y₂ := z₂)
    (by rw [hk']; exact hz₁'.1.le) (by rw [hk']; exact hz₁'.2) (by rw [hk']; exact hz₂'.1.le)
    (by rw [hk']; exact hz₂'.2) hz j
  rw [hk'] at h5
  have hmn : q (m + n - 1 + 1) = (k, -(p 0).2) := by
    rw [Nat.sub_add_cancel (by omega), hqper, hm, hk]
  have h6 := (h5 (m + n - 1)).2
  rw [hmn] at h6
  obtain ⟨-, s, hs0, hs, h7⟩ := eq_en_fwd (D := D) (v := v) (k := k) hv₁ hv₂ (y₁ := -y₁)
    (y₂ := -y₂) (by rwa [abs_neg]) (by rwa [abs_neg])
  have h8 : |v.re| * -y₂ - |v.im| * -y₁ = -(p 0).2 := by rw [← h4]; ring
  rw [h8] at hs h7
  have h9 : D.half A = D.ct v k (-y₁) (-y₂) := by rw [h1, half_ct]
  have h10 : D.half A ∈ D.surf.periodicStates := by
    rw [h9]
    have h11 := mem_periodic hv₁ hv₂ hv1 (p := fun j => q (j + (m + n))) (n := n)
      (fun j => by
        show D.Nxt v (q (j + (m + n))) (q (j + 1 + (m + n)))
        rw [show j + 1 + (m + n) = j + (m + n) + 1 by ring]; exact hq _)
      (hqb _) hn (fun j => by
        show q (j + n + (m + n)) = q (j + (m + n))
        rw [show j + n + (m + n) = j + (m + n) + n by ring, hqper])
      (y₁ := -y₁) (y₂ := -y₂)
    have h12 : q (0 + (m + n)) = (k, -(p 0).2) := by rw [zero_add, hqper, hm, hk]
    rw [h12] at h11
    exact h11 (by rwa [abs_neg]) (by rwa [abs_neg]) h8
  refine sameFam_of_sameTrajectory hB h10 ⟨m + n - 1 + 1, by omega, _, h6, ?_⟩
  rw [h9, h7]
  exact ⟨rfl, rfl, s, hs0, hs, rfl⟩

end Dims
end PolySystem
end RationalBilliards
