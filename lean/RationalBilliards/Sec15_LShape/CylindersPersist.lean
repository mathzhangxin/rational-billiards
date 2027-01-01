/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.LoopsOfDirection
import RationalBilliards.Sec15_LShape.DeformedChains

/-!
# Lemma 15.4: cylinders persist, and a pair of loops with positive determinant opens

The sizes of the table move along a line `(w, p, h, k) + t u`. A cylinder of the model persists for
small `t`, and a pair of saddle loops `U`, `V` of a direction with one cylinder opens a new
cylinder in the direction of the period of `U + V` when the determinant of the derivative is
positive (`Pr.opens`, tex 5711–5761).
-/

open Set Filter Topology Relation Equiv

namespace RationalBilliards
namespace Sq

/-! ### Displacements in the model -/

lemma IsAB.shift {α : Type} {R U A B : Perm α} {a b : ℕ} (h : IsAB R U a b A B) :
    ∀ {pos : α → ℝ × ℝ} {d₁ d₂ : ℝ × ℝ}, (∀ z, pos (R z) = pos z + d₁) →
      (∀ z, pos (U z) = pos z + d₂) →
      (∀ z, pos (A z) = pos z + ((a : ℝ) • d₁ + (b : ℝ) • d₂)) ∧
        ∀ z, pos (B z) = pos z + ((a : ℝ) • d₁ + (b : ℝ) • d₂) := by
  induction h with
  | one R U =>
    intro pos d₁ d₂ h1 h2
    constructor <;> intro z
    · rw [Perm.mul_apply, h1, h2, Nat.cast_one, one_smul, one_smul]; abel
    · rw [Perm.mul_apply, h2, h1, Nat.cast_one, one_smul, one_smul]; abel
  | big _ hc ih =>
    intro pos d₁ d₂ h1 h2
    obtain ⟨h3, h4⟩ := ih (d₁ := d₁) (d₂ := d₁ + d₂) h1 fun z => by
      rw [Perm.mul_apply, h2, h1, add_assoc]
    rw [hc]
    constructor <;> intro z
    · rw [h3, Nat.cast_add, add_smul, smul_add]; congr 1; abel
    · rw [h4, Nat.cast_add, add_smul, smul_add]; congr 1; abel
  | small _ hc ih =>
    intro pos d₁ d₂ h1 h2
    obtain ⟨h3, h4⟩ := ih (d₁ := d₁ + d₂) (d₂ := d₂) (fun z => by
      rw [Perm.mul_apply, h1, h2, add_assoc]; congr 1; abel) h2
    rw [hc]
    constructor <;> intro z
    · rw [h3, Nat.cast_add, add_smul, smul_add]; congr 1; abel
    · rw [h4, Nat.cast_add, add_smul, smul_add]; congr 1; abel

section L

variable {w p h k : ℕ} (v : Valid w p h k)

/-- (D) the position of the lower left corner of a square, from its displacement -/
noncomputable def ppos (z : LSq w p h k × (Fin 4 → ℤ)) : ℝ × ℝ :=
  hol z.2 (size4 w p h k) + (((loc h p z.1.1).1 : ℝ), ((loc h p z.1.1).2 : ℝ))

include v in
lemma ppos_AB {A B : Perm (LSq w p h k × (Fin 4 → ℤ))} {a b : ℕ}
    (hAB : IsAB (Rt v) (Ut v) a b A B) :
    (∀ z, ppos (A z) = ppos z + ((a : ℝ), (b : ℝ))) ∧
      ∀ z, ppos (B z) = ppos z + ((a : ℝ), (b : ℝ)) := by
  have h1 := hAB.shift (pos := ppos) (d₁ := (1, 0)) (d₂ := (0, 1)) (fun z => by
    change hol (z.2 + psr z.1) _ + (((loc h p (rL v z.1).1).1 : ℝ),
        ((loc h p (rL v z.1).1).2 : ℝ)) = _
    rw [hol_add, hol_psr v]; unfold ppos
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring) (fun z => by
    change hol (z.2 + psu z.1) _ + (((loc h p (uL v z.1).1).1 : ℝ),
        ((loc h p (uL v z.1).1).2 : ℝ)) = _
    rw [hol_add, hol_psu v]; unfold ppos
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
  have e : (a : ℝ) • ((1 : ℝ), (0 : ℝ)) + (b : ℝ) • ((0 : ℝ), (1 : ℝ)) = ((a : ℝ), (b : ℝ)) := by
    ext <;> simp
  rwa [e] at h1

include v in
lemma ppos_pow {A B : Perm (LSq w p h k × (Fin 4 → ℤ))} {a b : ℕ}
    (hAB : IsAB (Rt v) (Ut v) a b A B) (n : ℕ) (z) :
    ppos ((A ^ n) z) = ppos z + ((n * a : ℝ), (n * b : ℝ)) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, (ppos_AB v hAB).1, ih]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

/-- the zeros are the corners of the rectangles -/
lemma loc_zero {z : LSq w p h k} (hz : Sing (rL v) (uL v) z) : loc h p z.1 = (0, 0) := by
  have := v.hp; have := v.hh
  rcases (sing_L v z).1 hz with h1 | h1 | h1 <;> rw [h1] <;> unfold loc <;> simp <;> omega

lemma sing_of_loc {z : LSq w p h k} (hz : loc h p z.1 = (0, 0)) : Sing (rL v) (uL v) z := by
  rw [sing_L v]
  obtain ⟨⟨x, y⟩, hz'⟩ := z
  have := v.hp; have := v.hpw; have := v.hh; have := v.hk
  simp only [InL] at hz'
  obtain ⟨h1, h2⟩ := Prod.mk.inj hz
  dsimp only at h1 h2
  simp only [Prod.mk.injEq]
  split_ifs at h1 h2 <;> omega

variable {v} in
/-- the period of a core in the model -/
lemma Cy.hol {A B : Perm (LSq w p h k × (Fin 4 → ℤ))} {a b : ℕ}
    (hAB : IsAB (Rt v) (Ut v) a b A B) {C : Fin 4 → ℤ} {N : ℕ} (H : Cy A C N) :
    Sq.hol C (size4 w p h k) = ((N * a : ℝ), (N * b : ℝ)) := by
  obtain ⟨-, s, hs⟩ := H
  have h1 := ppos_pow v hAB N (s, 0)
  rw [hs] at h1
  unfold ppos at h1
  rw [hol_zero] at h1
  dsimp only at h1
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  ext
  · dsimp only [Prod.fst_add] at h2; change (Sq.hol C _).1 = _; linarith
  · dsimp only [Prod.snd_add] at h3; change (Sq.hol C _).2 = _; linarith

variable {v} in
/-- the periods of a pair of loops in the model -/
lemma Pr.hol {A B : Perm (LSq w p h k × (Fin 4 → ℤ))} {a b : ℕ}
    (hAB : IsAB (Rt v) (Ut v) a b A B) {X Y : Fin 4 → ℤ} {m n : ℕ}
    (H : Pr A B (Sing (rL v) (uL v)) X Y m n) :
    Sq.hol X (size4 w p h k) = ((m * a : ℝ), (m * b : ℝ)) ∧
      Sq.hol Y (size4 w p h k) = ((n * a : ℝ), (n * b : ℝ)) := by
  obtain ⟨hm, hn, s, s₁, hs, hs₁, h1, -, h2⟩ := H
  have l1 := loc_zero v hs
  have l2 := loc_zero v hs₁
  have h3 := ppos_pow v hAB m (s, 0)
  rw [h1] at h3
  have h4 := (ppos_AB v hAB).2 ((A ^ (m + n - 1)) (s, 0))
  rw [h2, ppos_pow v hAB] at h4
  unfold ppos at h3 h4
  rw [hol_zero] at h3 h4
  dsimp only at h3 h4
  rw [l1] at h3 h4
  rw [l2] at h3
  have h5 : ((m + n - 1 : ℕ) : ℝ) = m + n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h5, hol_add] at h4
  obtain ⟨g1, g2⟩ := Prod.mk.inj h3
  obtain ⟨g3, g4⟩ := Prod.mk.inj h4
  simp only [Prod.fst_add, Prod.snd_add, Nat.cast_zero, add_zero, zero_add] at g1 g2 g3 g4
  exact ⟨Prod.ext g1 g2, Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)⟩

end L

/-! ### The deformation -/

/-- (D) the sizes at the time `t` -/
def xt (w p h k : ℕ) (u : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ := fun i => size4 w p h k i + t * u i

lemma tendsto_xt (w p h k : ℕ) (u : Fin 4 → ℝ) :
    Tendsto (xt w p h k u) (𝓝[>] 0) (𝓝 (size4 w p h k)) := by
  have h1 : Continuous (xt w p h k u) := by unfold xt; fun_prop
  have h2 : xt w p h k u 0 = size4 w p h k := by funext i; simp [xt]
  have h3 := h1.tendsto 0
  rw [h2] at h3
  exact h3.mono_left nhdsWithin_le_nhds

lemma Valid.pos4 {w p h k : ℕ} (v : Valid w p h k) : Pos4 (size4 w p h k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < (p : ℝ); exact_mod_cast v.hp
  · change (p : ℝ) < (w : ℝ); exact_mod_cast v.hpw
  · change (0 : ℝ) < (h : ℝ); exact_mod_cast v.hh
  · change (0 : ℝ) < (k : ℝ); exact_mod_cast v.hk

lemma isOpen_pos4 : IsOpen {x : Fin 4 → ℝ | Pos4 x} := by
  have : {x : Fin 4 → ℝ | Pos4 x} =
      {x | 0 < x 1} ∩ ({x | x 1 < x 0} ∩ ({x | 0 < x 2} ∩ {x | 0 < x 3})) := by
    ext x; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [this]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))))

lemma eventually_pos4 {w p h k : ℕ} (v : Valid w p h k) (u : Fin 4 → ℝ) :
    ∀ᶠ t in 𝓝[>] 0, Pos4 (xt w p h k u t) :=
  (tendsto_xt w p h k u).eventually (isOpen_pos4.mem_nhds v.pos4)

/-- (D) a nonaxial generalized diagonal of the table of the sizes `x`, of length below `L`, in the
direction of `ζ` -/
def Dg (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) (L : ℝ) : Prop :=
  ∃ d ∈ genDiag (pz x) (Iio L), 0 < |d.2.re| ∧ 0 < |d.2.im| ∧
    |d.2.re| * (m₂ x * ζ.2) = |d.2.im| * (m₁ x * ζ.1)

variable {w p h k : ℕ} {v : Valid w p h k} {A B : Perm (LSq w p h k × (Fin 4 → ℤ))} {a b : ℕ}

/-- **all old cylinders persist** -/
theorem Cy.persists (hAB : IsAB (Rt v) (Ut v) a b A B) {C : Fin 4 → ℤ} {N : ℕ} (H : Cy A C N)
    (u : Fin 4 → ℝ) : ∀ᶠ t in 𝓝[>] 0, ∀ L, len (xt w p h k u t) (Sq.hol C (xt w p h k u t)) < L →
      Dg (xt w p h k u t) (Sq.hol C (xt w p h k u t)) L := by
  obtain ⟨ha, hb⟩ := hAB.pos
  have hC := H.hol hAB
  obtain ⟨hN, s, hs⟩ := H
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set l := loc h p s.1 with hl
  have hx := tendsto_xt w p h k u
  have hζ := tendsto_hol hx C
  rw [hC] at hζ
  have F : Fam w p h k a b N (dt (a, b) (l.1, l.2)) (1 / 2) (xt w p h k u)
      (fun t => Sq.hol C (xt w p h k u t)) (fun _ => N * (dt (a, b) (l.1, l.2) + 1 / 2)) :=
    ⟨hN', by norm_num, by norm_num, hx, hζ, tendsto_const_nhds⟩
  have hI : Inv h p a b (dt (a, b) (l.1, l.2)) (size4 w p h k) (s, (0 : Fin 4 → ℤ)) 0 := by
    unfold Inv; dsimp only; rw [hol_zero, ← hl]; unfold dt; push_cast; ring
  have h1 := (F.chain v hAB hI N).2
  have h2 : ∀ᶠ t in 𝓝[>] 0, ∀ i ∈ Finset.range N, loc h p ((A ^ (i + 1)) (s, 0)).1.1 = (0, 0) →
      0 < off (xt w p h k u t) (Sq.hol C (xt w p h k u t)) (N * (dt (a, b) (l.1, l.2) + 1 / 2))
        ((A ^ (i + 1)) (s, 0)).2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases h3 : loc h p ((A ^ (i + 1)) (s, 0)).1.1 = (0, 0)
    · have h4 := F.off_lim (F.chain v hAB hI (i + 1)).1
      rw [h3] at h4
      filter_upwards [h4.eventually (lt_mem_nhds (a := 0) (by
        push_cast; rw [mul_zero, mul_zero, sub_zero, add_zero, zero_add]; positivity))] with t ht _
      exact ht
    · exact Eventually.of_forall fun t h4 => absurd h4 h3
  obtain ⟨g1, g2, -, -⟩ := loc_lt v s
  have g1' : (l.1 : ℝ) + 1 ≤ wn w p (rect h p s.1) := by exact_mod_cast g1
  have g2' : (l.2 : ℝ) + 1 ≤ hn h k (rect h p s.1) := by exact_mod_cast g2
  have k1 := (continuous_fst.tendsto _).comp hζ
  have k2 := (continuous_snd.tendsto _).comp hζ
  have k3 := (continuous_fst.tendsto _).comp (tendsto_hol hx (Wv (rect h p s.1)))
  have k4 := (continuous_snd.tendsto _).comp (tendsto_hol hx (Hv (rect h p s.1)))
  rw [hol_W v] at k3
  rw [hol_H] at k4
  have k5 := Filter.Tendsto.eventually_lt_const
    (u := N * (dt (a, b) (l.1, l.2) + 1 / 2)) (by
      unfold dt; dsimp only
      have := l.1.cast_nonneg (α := ℝ); have := l.2.cast_nonneg (α := ℝ)
      have e : 0 < N * (a * (l.2 : ℝ) - b * l.1 + 1 / 2 + b * wn w p (rect h p s.1)) :=
        mul_pos hN' (by
          have e1 := mul_le_mul_of_nonneg_left g1' hb'.le
          have e2 := mul_nonneg ha'.le this
          linarith)
      change -(N * b * wn w p (rect h p s.1)) < N * (a * (l.2 : ℝ) - b * l.1 + 1 / 2)
      linarith) (k2.mul k3).neg
  have k6 := (k1.mul k4).eventually (lt_mem_nhds
    (a := N * (dt (a, b) (l.1, l.2) + 1 / 2)) (by
      unfold dt; dsimp only
      have := l.1.cast_nonneg (α := ℝ); have := l.2.cast_nonneg (α := ℝ)
      have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have e : 0 < N * (a * (hn h k (rect h p s.1) : ℝ) - (a * l.2 - b * l.1 + 1 / 2)) :=
        mul_pos hN' (by
          have e1 := mul_le_mul_of_nonneg_left g2' ha'.le
          have e2 := mul_nonneg hb'.le (l.1.cast_nonneg (α := ℝ))
          linarith)
      change N * (a * (l.2 : ℝ) - b * l.1 + 1 / 2) < N * a * hn h k (rect h p s.1)
      linarith))
  filter_upwards [h1, h2, eventually_pos4 v u, k1.eventually (lt_mem_nhds (a := 0) (by positivity)),
    k2.eventually (lt_mem_nhds (a := 0) (by positivity)), k5, k6] with t e1 e2 e3 e4 e5 e6 e7 L hL
  have e8 := e1 fun i hi => e2 i (Finset.mem_range.2 hi)
  rw [hs] at e8
  exact exists_genDiag e3 e4 e5 e8 ⟨e6, e7⟩ hL

/-- **the birth of a cylinder**: a pair of loops with positive determinant opens -/
theorem Pr.opens (hAB : IsAB (Rt v) (Ut v) a b A B) {X Y : Fin 4 → ℤ} {m n : ℕ}
    (H : Pr A B (Sing (rL v) (uL v)) X Y m n) (u : Fin 4 → ℝ) :
    ∀ᶠ t in 𝓝[>] 0, 0 < detF X Y (size4 w p h k) u t → ∀ L,
      len (xt w p h k u t) (Sq.hol (X + Y) (xt w p h k u t)) < L →
        Dg (xt w p h k u t) (Sq.hol (X + Y) (xt w p h k u t)) L := by
  obtain ⟨ha, hb⟩ := hAB.pos
  obtain ⟨hX, hY⟩ := H.hol hAB
  obtain ⟨hm, hn', s, s₁, hs, hs₁, h1, h2, h3⟩ := H
  have hN' : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have l1 := loc_zero v hs
  have hx := tendsto_xt w p h k u
  have hζ := tendsto_hol hx (X + Y)
  rw [hol_add, hX, hY] at hζ
  have hζ' : Tendsto (fun t => Sq.hol (X + Y) (xt w p h k u t)) (𝓝[>] 0)
      (𝓝 (((m + n : ℕ) : ℝ) * a, ((m + n : ℕ) : ℝ) * b)) := by
    convert hζ using 2
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have hdet : ∀ t, detF X Y (size4 w p h k) u t =
      dt (Sq.hol X (xt w p h k u t)) (Sq.hol Y (xt w p h k u t)) := fun _ => rfl
  -- the line in the middle of the strip
  set Yt : ℝ → ℝ := fun t => -(detF X Y (size4 w p h k) u t) / 2 with hYt
  have hYlim : Tendsto Yt (𝓝[>] 0) (𝓝 0) := by
    have k1 := tendsto_hol hx X
    have k2 := tendsto_hol hx Y
    rw [hX] at k1
    rw [hY] at k2
    have k3 := ((((continuous_fst.tendsto _).comp k1).mul ((continuous_snd.tendsto _).comp k2)).sub
      (((continuous_snd.tendsto _).comp k1).mul ((continuous_fst.tendsto _).comp
          k2))).neg.div_const 2
    convert k3 using 2
    · rfl
    · ring
  have F : Fam w p h k a b ((m + n : ℕ) : ℝ) 0 0 (xt w p h k u)
      (fun t => Sq.hol (X + Y) (xt w p h k u t)) Yt :=
    ⟨hN', le_rfl, one_pos, hx, hζ', by rw [add_zero, mul_zero]; exact hYlim⟩
  have hI : Inv h p a b 0 (size4 w p h k) (s, (0 : Fin 4 → ℤ)) 0 := by
    unfold Inv; dsimp only; rw [hol_zero, l1]; unfold dt; push_cast; ring
  obtain ⟨c1, c2⟩ := F.chain v hAB hI (m + n - 1)
  have c3 := F.edge_below v hAB c1
  rw [h3] at c3
  have offX : ∀ t, off (xt w p h k u t) (Sq.hol (X + Y) (xt w p h k u t)) (Yt t) X =
      detF X Y (size4 w p h k) u t / 2 := fun t => by
    rw [hdet, hYt]; dsimp only; rw [hdet, hol_add]
    unfold off dt; simp only [Prod.fst_add, Prod.snd_add]; ring
  have offE : ∀ t, off (xt w p h k u t) (Sq.hol (X + Y) (xt w p h k u t)) (Yt t) (X + Y) =
      -(detF X Y (size4 w p h k) u t) / 2 := fun t => by
    rw [hYt]; unfold off dt; ring
  obtain ⟨g1, g2, -, -⟩ := loc_lt v s
  have g1' : (0 : ℝ) < wn w p (rect h p s.1) :=
      by exact_mod_cast (by omega : 0 < wn w p (rect h p s.1))
  have g2' : (0 : ℝ) < hn h k (rect h p s.1) :=
      by exact_mod_cast (by omega : 0 < hn h k (rect h p s.1))
  have k1 := (continuous_fst.tendsto _).comp hζ'
  have k2 := (continuous_snd.tendsto _).comp hζ'
  have k3 := (continuous_fst.tendsto _).comp (tendsto_hol hx (Wv (rect h p s.1)))
  have k4 := (continuous_snd.tendsto _).comp (tendsto_hol hx (Hv (rect h p s.1)))
  rw [hol_W v] at k3
  rw [hol_H] at k4
  have k5 := (k2.mul k3).neg.eventually_lt hYlim (by
    rw [neg_lt_zero]; positivity)
  have k6 := hYlim.eventually_lt (k1.mul k4) (by positivity)
  filter_upwards [c2, c3, eventually_pos4 v u, k1.eventually (lt_mem_nhds (a := 0) (by positivity)),
    k2.eventually (lt_mem_nhds (a :=
        0) (by positivity)), k5, k6] with t e1 e2 e3 e4 e5 e6 e7 hd L hL
  have e8 := e1 fun i hi hloc => by
    by_cases him : i + 1 = m
    · rw [him, h1]; dsimp only; rw [offX]; linarith
    · exact absurd (sing_of_loc v hloc) (h2 (i + 1) (by omega) (by omega) him)
  have e9 := e2 fun _ => by rw [offE]; linarith
  exact exists_genDiag e3 e4 e5 (e8.trans e9) ⟨e6, e7⟩ hL

end Sq
end RationalBilliards
