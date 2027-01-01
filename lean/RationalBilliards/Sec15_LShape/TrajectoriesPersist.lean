/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.LoopDisplacements
import RationalBilliards.Sec15_LShape.DeformationDeterminants

/-!
# Lemma 15.4: the trajectories beside a lattice line persist under the deformation

From a square to the next lattice point in the direction `(a, b)` a line through the lower left
corner passes through squares and through no lattice point in between (`IsAB.path`); in the
deformed table the chain of edges persists, passing above their ends (`Fam.chain`). Proof of Lemma
15.4. Paper: tex 5720–5731, 5757–5761.
-/

open Equiv Relation Filter Topology

namespace RationalBilliards
namespace Sq

/-! ### The path in the squares -/

section Steps

variable {α : Type}

/-- (D) one step of a line in the direction `(a, b)`: it is at the height `y` over the lower left
corner of the square, `y = det((a, b), ·)`, and leaves through the right or through the upper side
-/
inductive St (R U : Perm α) (a b : ℕ) : α × ℤ → α × ℤ → Prop
  | right {j : α} {y : ℤ} (h1 : -(b : ℤ) < y) (h2 : y < a) (h : y < a - b) :
      St R U a b (j, y) (R j, y + b)
  | up {j : α} {y : ℤ} (h1 : -(b : ℤ) < y) (h2 : y < a) (h : (a : ℤ) - b < y) :
      St R U a b (j, y) (U j, y - a)

/-- **the line from a lattice point to the next one**, up to the last square, and the two ways to
pass the lattice point -/
theorem IsAB.path {R U A B : Perm α} {a b : ℕ} (h : IsAB R U a b A B) (j : α) :
    ∃ Q, ReflTransGen (St R U a b) (j, 0) (Q, (a : ℤ) - b) ∧ A j = R (U Q) ∧ B j = U (R Q) := by
  induction h with
  | one => exact ⟨j, by simpa using ReflTransGen.refl, rfl, rfl⟩
  | @big R U A B a b c h hc ih =>
    obtain ⟨ha, hb⟩ := h.pos
    subst hc
    obtain ⟨Q, h1, h2, h3⟩ := ih
    refine ⟨R Q, ?_, h2, h3⟩
    have key : ∀ p q, St R (U * R) a b p q → ReflTransGen (St R U (a + b) b) p q := by
      rintro _ _ (⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩)
      · exact .single (.right g1 (by push_cast; omega) (by push_cast; omega))
      · rename_i j y
        refine .trans (.single (.right g1 (by push_cast; omega) (by push_cast; omega))) ?_
        have := St.up (R := R) (U := U) (a := a + b) (b := b) (j := R j) (y := y + b) (by omega)
          (by push_cast; omega) (by push_cast; omega)
        rw [show y - (a : ℤ) = y + b - ((a + b : ℕ) : ℤ) by push_cast; ring]
        exact .single this
    refine .trans (ReflTransGen.lift' id key _ _ h1) ?_
    have := St.right (R := R) (U := U) (a := a + b) (b := b) (j := Q) (y := (a : ℤ) - b) (by omega)
      (by push_cast; omega) (by push_cast; omega)
    rw [show (((a + b : ℕ) : ℤ)) - b = (a : ℤ) - b + b by push_cast; ring]
    exact .single this
  | @small R U A B a b c h hc ih =>
    obtain ⟨ha, hb⟩ := h.pos
    subst hc
    obtain ⟨Q, h1, h2, h3⟩ := ih
    refine ⟨U Q, ?_, h2, h3⟩
    have key : ∀ p q, St (R * U) U a b p q → ReflTransGen (St R U a (a + b)) p q := by
      rintro _ _ (⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩)
      · rename_i j y
        refine .trans (.single (.up (by push_cast; omega) g2 (by push_cast; omega))) ?_
        have := St.right (R := R) (U := U) (a := a) (b := a + b) (j := U j) (y := y - a)
          (by push_cast; omega) (by omega) (by push_cast; omega)
        rw [show y + (b : ℤ) = y - a + ((a + b : ℕ) : ℤ) by push_cast; ring]
        exact .single this
      · exact .single (.up (by push_cast; omega) g2 (by push_cast; omega))
    refine .trans (ReflTransGen.lift' id key _ _ h1) ?_
    have := St.up (R := R) (U := U) (a := a) (b := a + b) (j := Q) (y := (a : ℤ) - b)
      (by push_cast; omega) (by omega) (by push_cast; omega)
    rw [show ((a : ℤ)) - ((a + b : ℕ) : ℤ) = (a : ℤ) - b - a by push_cast; ring]
    exact .single this

end Steps

/-! ### The three rectangles of the L-shaped surface -/

section Rect

variable {w p h k : ℕ}

/-- (D) the rectangle of a square: `0` in the corner, `1` to its right, `2` above it -/
def rect (h p : ℕ) (z : ℕ × ℕ) : Fin 3 := if z.2 < h then (if z.1 < p then 0 else 1) else 2

/-- (D) the width of a rectangle as a class in the basis of the core curves -/
def Wv : Fin 3 → Fin 4 → ℤ := ![![0, 1, 0, 0], ![1, -1, 0, 0], ![0, 1, 0, 0]]
/-- (D) the height of a rectangle -/
def Hv : Fin 3 → Fin 4 → ℤ := ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, -1, 1]]

/-- (D) the square is in the last column of its rectangle -/
def LastC (w p h : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 + 1 = if z.2 < h then (if z.1 < p then p else w) else p
/-- (D) the square is in the last row of its rectangle -/
def LastR (h k : ℕ) (z : ℕ × ℕ) : Prop := z.2 + 1 = if z.2 < h then h else h + k

instance (z) : Decidable (LastC w p h z) := by unfold LastC; infer_instance
instance (z) : Decidable (LastR h k z) := by unfold LastR; infer_instance

/-- (D) the displacement of a step to the right -/
def psr (z : LSq w p h k) : Fin 4 → ℤ := if LastC w p h z.1 then Wv (rect h p z.1) else 0
/-- (D) the displacement of a step up -/
def psu (z : LSq w p h k) : Fin 4 → ℤ := if LastR h k z.1 then Hv (rect h p z.1) else 0

/-- (D) the place of the square in its rectangle -/
def loc (h p : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  (if z.2 < h ∧ p ≤ z.1 then z.1 - p else z.1, if z.2 < h then z.2 else z.2 - h)

open PolySystem.Dims in
lemma W_u : ∀ κ, Wv (u κ) = Wv κ := by decide
open PolySystem.Dims in
lemma H_r : ∀ κ, Hv (r κ) = Hv κ := by decide

variable (v : Valid w p h k)
include v

lemma rect_r (z : LSq w p h k) : rect h p (rL v z).1 =
    if LastC w p h z.1 then PolySystem.Dims.r (rect h p z.1) else rect h p z.1 := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hp; have := v.hpw
  rw [rL_val]
  simp only [InL] at hz
  unfold rect LastC
  dsimp only
  by_cases hy : y < h
  · simp only [hy, ite_true]
    by_cases hx : x < p
    · by_cases hx' : x + 1 = p
      · have e1 : p < w := v.hpw
        simp [hx, hx', e1]; rfl
      · have e1 : x + 1 < w := by omega
        have e2 : x + 1 < p := by omega
        simp [hx, hx', e1, e2]
    · by_cases hx' : x + 1 = w
      · simp [hx, hx', v.hp]; rfl
      · have e1 : x + 1 < w := by omega
        have e2 : ¬ x + 1 < p := by omega
        simp [hx, hx', e1, e2]
  · simp only [hy, ite_false]
    split_ifs <;> rfl

lemma rect_u (z : LSq w p h k) : rect h p (uL v z).1 =
    if LastR h k z.1 then PolySystem.Dims.u (rect h p z.1) else rect h p z.1 := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hh; have := v.hk; have := v.hpw
  rw [uL_val]
  simp only [InL] at hz
  unfold rect LastR
  dsimp only
  by_cases hx : x < p
  · simp only [hx, ite_true]
    by_cases hy : y < h
    · by_cases hy' : y + 1 = h
      · have e1 : h < h + k := by omega
        simp [hy, hy', e1]; rfl
      · have e1 : y + 1 < h + k := by omega
        have e2 : y + 1 < h := by omega
        simp [hy, hy', e1, e2]
    · by_cases hy' : y + 1 = h + k
      · simp [hy, hy', v.hh]; rfl
      · have e1 : y + 1 < h + k := by omega
        have e2 : ¬ y + 1 < h := by omega
        simp [hy, hy', e1, e2]
  · have hy : y < h := by omega
    simp only [hx, ite_false]
    by_cases hy' : y + 1 = h
    · simp [hy, hy', v.hh]; rfl
    · have e2 : y + 1 < h := by omega
      simp [hy, hy', e2]

lemma lastR_r (z : LSq w p h k) : LastR h k (rL v z).1 ↔ LastR h k z.1 := by rw [rL_val]; rfl

lemma lastC_u (z : LSq w p h k) : LastC w p h (uL v z).1 ↔ LastC w p h z.1 := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hh; have := v.hk; have := v.hpw
  rw [uL_val]
  simp only [InL] at hz
  unfold LastC
  dsimp only
  by_cases hx : x < p
  · simp only [hx, ite_true, ite_self]
  · have hy : y < h := by omega
    simp only [hx, ite_false, hy, ite_true]
    split_ifs <;> rfl

/-- **the two ways around a corner have the same class** -/
lemma coc_L : Coc (rL v) (uL v) psr psu := by
  intro z
  unfold psr psu
  rw [ite_congr (propext (lastR_r v z)) (fun _ => rfl) (fun _ => rfl),
    ite_congr (propext (lastC_u v z)) (fun _ => rfl) (fun _ => rfl), rect_r v, rect_u v]
  by_cases h1 : LastC w p h z.1 <;> by_cases h2 : LastR h k z.1 <;> simp only [h1, h2, ite_true,
    ite_false, W_u, H_r, add_zero, zero_add]
  abel

omit v in
/-- the width of a rectangle in squares -/
def wn (w p : ℕ) : Fin 3 → ℕ := ![p, w - p, p]
omit v in
/-- the height of a rectangle in squares -/
def hn (h k : ℕ) : Fin 3 → ℕ := ![h, h, k]

lemma loc_lt (z : LSq w p h k) : (loc h p z.1).1 + 1 ≤ wn w p (rect h p z.1) ∧
    (loc h p z.1).2 + 1 ≤ hn h k (rect h p z.1) ∧
    (LastC w p h z.1 ↔ (loc h p z.1).1 + 1 = wn w p (rect h p z.1)) ∧
    (LastR h k z.1 ↔ (loc h p z.1).2 + 1 = hn h k (rect h p z.1)) := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hh; have := v.hk; have := v.hpw
  simp only [InL] at hz
  unfold loc rect LastC LastR
  dsimp only
  by_cases hy : y < h <;> by_cases hx : x < p
  · have e : ¬ p ≤ x := by omega
    simp only [hy, hx, e, ite_true, and_false, ite_false]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wn, hn, Matrix.cons_val_zero] <;> omega
  · have e : p ≤ x := by omega
    simp only [hy, hx, e, ite_true, and_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wn, hn, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      omega
  · simp only [hy, ite_false, false_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wn, hn, Matrix.cons_val] <;> omega
  · omega

lemma loc_r (z : LSq w p h k) : loc h p (rL v z).1 =
    (if LastC w p h z.1 then 0 else (loc h p z.1).1 + 1, (loc h p z.1).2) := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hp; have := v.hpw
  rw [rL_val]
  simp only [InL] at hz
  unfold loc LastC
  dsimp only
  refine Prod.ext ?_ rfl
  dsimp only
  by_cases hy : y < h <;> by_cases hx : x < p <;> simp only [hy, hx, ite_true, ite_false,
    true_and, false_and] <;> split_ifs <;> omega

lemma loc_u (z : LSq w p h k) : loc h p (uL v z).1 =
    ((loc h p z.1).1, if LastR h k z.1 then 0 else (loc h p z.1).2 + 1) := by
  obtain ⟨⟨x, y⟩, hz⟩ := z
  have := v.hh; have := v.hk; have := v.hpw
  rw [uL_val]
  simp only [InL] at hz
  unfold loc LastR
  dsimp only
  refine Prod.ext ?_ ?_ <;> dsimp only <;>
  by_cases hy : y < h <;> by_cases hx : x < p <;> simp only [hy, hx, ite_true, ite_false,
    true_and, false_and] <;> split_ifs <;> omega

lemma hol_W (κ : Fin 3) : hol (Wv κ) (size4 w p h k) = ((wn w p κ : ℝ), 0) := by
  have e : ((w - p : ℕ) : ℝ) = w - p := Nat.cast_sub v.hpw.le
  fin_cases κ <;> simp [hol, Wv, size4, wn, e]; ring

omit v in
lemma hol_H (κ : Fin 3) : hol (Hv κ) (size4 w p h k) = (0, (hn h k κ : ℝ)) := by
  fin_cases κ <;> simp [hol, Hv, size4, hn]

omit v in
lemma hol_zero (x : Fin 4 → ℝ) : hol 0 x = (0, 0) := by simp [hol]

omit v in
lemma hol_add (C C' : Fin 4 → ℤ) (x : Fin 4 → ℝ) : hol (C + C') x = hol C x + hol C' x := by
  unfold hol
  ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

/-- the place in the rectangle and the displacement make up the step to the right -/
lemma hol_psr (z : LSq w p h k) : hol (psr z) (size4 w p h k) =
    (1 + ((loc h p z.1).1 : ℝ) - ((loc h p (rL v z).1).1 : ℝ),
      ((loc h p z.1).2 : ℝ) - ((loc h p (rL v z).1).2 : ℝ)) := by
  obtain ⟨-, -, h3, -⟩ := loc_lt v z
  rw [loc_r v]
  unfold psr
  by_cases h1 : LastC w p h z.1
  · simp only [h1, ite_true]
    rw [hol_W v, ← h3.1 h1]
    ext <;> push_cast <;> ring
  · simp only [h1, ite_false]
    rw [hol_zero]
    ext <;> push_cast <;> ring

lemma hol_psu (z : LSq w p h k) : hol (psu z) (size4 w p h k) =
    (((loc h p z.1).1 : ℝ) - ((loc h p (uL v z).1).1 : ℝ),
      1 + ((loc h p z.1).2 : ℝ) - ((loc h p (uL v z).1).2 : ℝ)) := by
  obtain ⟨-, -, -, h3⟩ := loc_lt v z
  rw [loc_u v]
  unfold psu
  by_cases h1 : LastR h k z.1
  · simp only [h1, ite_true]
    rw [hol_H, ← h3.1 h1]
    ext <;> push_cast <;> ring
  · simp only [h1, ite_false]
    rw [hol_zero]
    ext <;> push_cast <;> ring

/-- (D) the step to the right with its class -/
def Rt : Perm (LSq w p h k × (Fin 4 → ℤ)) := lift (rL v) psr
/-- (D) the step up with its class -/
def Ut : Perm (LSq w p h k × (Fin 4 → ℤ)) := lift (uL v) psu

end Rect

/-! ### The exchange of the three rectangles in the deformed table -/

section Real

/-- (D) `det(ζ, q)` -/
def dt (ζ q : ℝ × ℝ) : ℝ := ζ.1 * q.2 - ζ.2 * q.1

/-- (D) the height of the line over the lower left corner of the rectangle at the displacement `c`,
for the sizes `x` and the direction `ζ` -/
def off (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) (Y : ℝ) (c : Fin 4 → ℤ) : ℝ := Y - dt ζ (hol c x)

/-- (D) the height over the lower left corner of a line through the upper right corner -/
def tr (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) (κ : Fin 3) : ℝ :=
    ζ.1 * (hol (Hv κ) x).2 - ζ.2 * (hol (Wv κ) x).1

/-- (D) one step of the line through the rectangles -/
def RN (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) (Y : ℝ) (q q' : Fin 3 × (Fin 4 → ℤ)) : Prop :=
  (off x ζ Y q.2 < tr x ζ q.1 ∧ q' = (PolySystem.Dims.r q.1, q.2 + Wv q.1)) ∨
  (tr x ζ q.1 < off x ζ Y q.2 ∧ q' = (PolySystem.Dims.u q.1, q.2 + Hv q.1))

/-- (D) sizes, a direction and a line that depend on `t > 0` and tend to those of the integer model:
direction `N (a, b)`, height `N (c₀ + ε)`, `0 ≤ ε < 1` -/
structure Fam (w p h k a b : ℕ) (N c₀ ε : ℝ) (x : ℝ → Fin 4 → ℝ) (ζ : ℝ → ℝ × ℝ) (Y : ℝ → ℝ) :
    Prop where
  N_pos : 0 < N
  ε₀ : 0 ≤ ε
  ε₁ : ε < 1
  hx : Tendsto x (𝓝[>] 0) (𝓝 (size4 w p h k))
  hζ : Tendsto ζ (𝓝[>] 0) (𝓝 (N * a, N * b))
  hY : Tendsto Y (𝓝[>] 0) (𝓝 (N * (c₀ + ε)))

variable {w p h k a b : ℕ} {N c₀ ε : ℝ} {x : ℝ → Fin 4 → ℝ} {ζ : ℝ → ℝ × ℝ} {Y : ℝ → ℝ}

lemma tendsto_hol (hx : Tendsto x (𝓝[>] 0) (𝓝 (size4 w p h k))) (c : Fin 4 → ℤ) :
    Tendsto (fun t => hol c (x t)) (𝓝[>] 0) (𝓝 (hol c (size4 w p h k))) := by
  have h1 : Continuous fun x : Fin 4 → ℝ => hol c x := by unfold hol; fun_prop
  exact (h1.tendsto _).comp hx

lemma Fam.tendsto_off (F : Fam w p h k a b N c₀ ε x ζ Y) (c : Fin 4 → ℤ) :
    Tendsto (fun t => off (x t) (ζ t) (Y t) c) (𝓝[>] 0)
      (𝓝 (N * (c₀ + ε - dt (a, b) (hol c (size4 w p h k))))) := by
  have h1 := tendsto_hol F.hx c
  have h2 := F.hY.sub ((((continuous_fst.tendsto _).comp F.hζ).mul
    ((continuous_snd.tendsto _).comp h1)).sub (((continuous_snd.tendsto _).comp F.hζ).mul
    ((continuous_fst.tendsto _).comp h1)))
  convert h2 using 2
  · rfl
  · unfold dt; ring

lemma Fam.tendsto_tr (F : Fam w p h k a b N c₀ ε x ζ Y) (v : Valid w p h k) (κ : Fin 3) :
    Tendsto (fun t => tr (x t) (ζ t) κ) (𝓝[>] 0) (𝓝 (N * (a * hn h k κ - b * wn w p κ))) := by
  have h1 := tendsto_hol F.hx (Wv κ)
  have h2 := tendsto_hol F.hx (Hv κ)
  rw [hol_W v] at h1
  rw [hol_H] at h2
  have h3 := (((continuous_fst.tendsto _).comp F.hζ).mul
    ((continuous_snd.tendsto _).comp h2)).sub (((continuous_snd.tendsto _).comp F.hζ).mul
    ((continuous_fst.tendsto _).comp h1))
  convert h3 using 2
  · rfl
  · ring

variable (v : Valid w p h k)

/-- (D) the height `y` in the model is that of the line, and the square lies at the displacement -/
def Inv (h p a b : ℕ) (c₀ : ℝ) (x₀ : Fin 4 → ℝ) (z : LSq w p h k × (Fin 4 → ℤ)) (y : ℤ) : Prop :=
  (y : ℝ) + dt (a, b) ((loc h p z.1.1).1, (loc h p z.1.1).2) = c₀ - dt (a, b) (hol z.2 x₀)

/-- (D) the rectangle and the displacement of a square -/
def Rs (h p : ℕ) (z : LSq w p h k × (Fin 4 → ℤ)) : Fin 3 × (Fin 4 → ℤ) := (rect h p z.1.1, z.2)

lemma Inv.right {z : LSq w p h k × (Fin 4 → ℤ)} {y : ℤ}
    (H : Inv h p a b c₀ (size4 w p h k) z y) : Inv h p a b c₀ (size4 w p h k) (Rt v z) (y + b) := by
  unfold Inv at *
  change _ + dt _ ((loc h p (rL v z.1).1).1,
      (loc h p (rL v z.1).1).2) = c₀ - dt _ (hol (z.2 + psr z.1) _)
  rw [hol_add, hol_psr v]
  unfold dt at *
  dsimp only [Prod.fst_add, Prod.snd_add] at *
  push_cast at *
  linear_combination H

lemma Inv.up {z : LSq w p h k × (Fin 4 → ℤ)} {y : ℤ}
    (H : Inv h p a b c₀ (size4 w p h k) z y) : Inv h p a b c₀ (size4 w p h k) (Ut v z) (y - a) := by
  unfold Inv at *
  change _ + dt _ ((loc h p (uL v z.1).1).1,
      (loc h p (uL v z.1).1).2) = c₀ - dt _ (hol (z.2 + psu z.1) _)
  rw [hol_add, hol_psu v]
  unfold dt at *
  dsimp only [Prod.fst_add, Prod.snd_add] at *
  push_cast at *
  linear_combination H

/-- the limit of the height over the corner of the rectangle -/
lemma Fam.off_lim (F : Fam w p h k a b N c₀ ε x ζ Y) {z : LSq w p h k × (Fin 4 → ℤ)} {y : ℤ}
    (H : Inv h p a b c₀ (size4 w p h k) z y) :
    Tendsto (fun t => off (x t) (ζ t) (Y t) z.2) (𝓝[>] 0)
      (𝓝 (N * (y + ε + (a * (loc h p z.1.1).2 - b * (loc h p z.1.1).1)))) := by
  have h1 := F.tendsto_off z.2
  unfold Inv at H
  convert h1 using 2
  unfold dt at *
  dsimp only at *
  linear_combination N * H

/-- **a step to the right**: possible if the line is below the upper right corner of the square, or
through it but not through the corner of the rectangle -/
lemma Fam.right (F : Fam w p h k a b N c₀ ε x ζ Y) (ha : 0 < a) {z : LSq w p h k × (Fin 4 → ℤ)}
    {y : ℤ} (H : Inv h p a b c₀ (size4 w p h k) z y)
    (hy : y < a - b ∨ y = a - b ∧ ¬ LastR h k z.1.1) :
    ∀ᶠ t in 𝓝[>] 0, ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p z) (Rs h p (Rt v z)) := by
  obtain ⟨g1, g2, g3, g4⟩ := loc_lt v z.1
  by_cases h1 : LastC w p h z.1.1
  · have h2 : N * (y + ε + (a * (loc h p z.1.1).2 - b * (loc h p z.1.1).1)) <
        N * (a * hn h k (rect h p z.1.1) - b * wn w p (rect h p z.1.1)) := by
      refine mul_lt_mul_of_pos_left ?_ F.N_pos
      rw [← g3.1 h1]
      have e1 := F.ε₁
      have a0 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      push_cast
      rcases hy with hy | ⟨hy, hy'⟩
      · have e2 : (y : ℝ) + 1 ≤ a - b := by exact_mod_cast hy
        have e3 : ((loc h p z.1.1).2 : ℝ) + 1 ≤ hn h k (rect h p z.1.1) := by exact_mod_cast g2
        nlinarith
      · have e2 : (y : ℝ) = a - b := by exact_mod_cast hy
        rw [g4] at hy'
        have e3 : ((loc h p z.1.1).2 : ℝ) + 2 ≤ hn h k (rect h p z.1.1) := by
          exact_mod_cast (by omega : (loc h p z.1.1).2 + 2 ≤ hn h k (rect h p z.1.1))
        nlinarith
    filter_upwards [(F.off_lim H).eventually_lt (F.tendsto_tr v _) h2] with t ht
    refine .single (Or.inl ⟨ht, ?_⟩)
    change (rect h p (rL v z.1).1, z.2 + psr z.1) = _
    rw [rect_r v]; unfold psr; simp only [h1, ite_true]; rfl
  · refine Eventually.of_forall fun t => ?_
    have : Rs h p (Rt v z) = Rs h p z := by
      change (rect h p (rL v z.1).1, z.2 + psr z.1) = _
      rw [rect_r v]; unfold psr; simp only [h1, ite_false, add_zero]; rfl
    rw [this]

/-- **a step up** -/
lemma Fam.up (F : Fam w p h k a b N c₀ ε x ζ Y) (hb : 0 < b) {z : LSq w p h k × (Fin 4 → ℤ)}
    {y : ℤ} (H : Inv h p a b c₀ (size4 w p h k) z y)
    (hy : (a : ℤ) - b < y ∨ y = a - b ∧ ¬ LastC w p h z.1.1) :
    ∀ᶠ t in 𝓝[>] 0, ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p z) (Rs h p (Ut v z)) := by
  obtain ⟨g1, g2, g3, g4⟩ := loc_lt v z.1
  by_cases h1 : LastR h k z.1.1
  · have h2 : N * (a * hn h k (rect h p z.1.1) - b * wn w p (rect h p z.1.1)) <
        N * (y + ε + (a * (loc h p z.1.1).2 - b * (loc h p z.1.1).1)) := by
      refine mul_lt_mul_of_pos_left ?_ F.N_pos
      rw [← g4.1 h1]
      have e1 := F.ε₀
      have a0 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      push_cast
      rcases hy with hy | ⟨hy, hy'⟩
      · have e2 : (a : ℝ) - b + 1 ≤ y := by exact_mod_cast hy
        have e3 : ((loc h p z.1.1).1 : ℝ) + 1 ≤ wn w p (rect h p z.1.1) := by exact_mod_cast g1
        nlinarith
      · have e2 : (y : ℝ) = a - b := by exact_mod_cast hy
        rw [g3] at hy'
        have e3 : ((loc h p z.1.1).1 : ℝ) + 2 ≤ wn w p (rect h p z.1.1) := by
          exact_mod_cast (by omega : (loc h p z.1.1).1 + 2 ≤ wn w p (rect h p z.1.1))
        nlinarith
    filter_upwards [(F.tendsto_tr v _).eventually_lt (F.off_lim H) h2] with t ht
    refine .single (Or.inr ⟨ht, ?_⟩)
    change (rect h p (uL v z.1).1, z.2 + psu z.1) = _
    rw [rect_u v]; unfold psu; simp only [h1, ite_true]; rfl
  · refine Eventually.of_forall fun t => ?_
    have : Rs h p (Ut v z) = Rs h p z := by
      change (rect h p (uL v z.1).1, z.2 + psu z.1) = _
      rw [rect_u v]; unfold psu; simp only [h1, ite_false, add_zero]; rfl
    rw [this]

/-- the open part of an edge -/
lemma Fam.path (F : Fam w p h k a b N c₀ ε x ζ Y) (ha : 0 < a) (hb : 0 < b)
    {q q' : (LSq w p h k × (Fin 4 → ℤ)) × ℤ} (hq : ReflTransGen (St (Rt v) (Ut v) a b) q q')
    (H : Inv h p a b c₀ (size4 w p h k) q.1 q.2) :
    Inv h p a b c₀ (size4 w p h k) q'.1 q'.2 ∧
      ∀ᶠ t in 𝓝[>] 0, ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p q.1) (Rs h p q'.1) := by
  induction hq with
  | refl => exact ⟨H, Eventually.of_forall fun _ => .refl⟩
  | tail _ hs ih =>
    obtain ⟨h1, h2⟩ := ih
    rcases hs with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · refine ⟨h1.right v, ?_⟩
      filter_upwards [h2, F.right v ha h1 (Or.inl g3)] with t e1 e2 using e1.trans e2
    · refine ⟨h1.up v, ?_⟩
      filter_upwards [h2, F.up v hb h1 (Or.inl g3)] with t e1 e2 using e1.trans e2

/-- the class around the corner of a rectangle -/
lemma off_corner (x : Fin 4 → ℝ) (ζ : ℝ × ℝ) (Y : ℝ) (c : Fin 4 → ℤ) (κ : Fin 3) :
    off x ζ Y (c + (Hv κ + Wv κ)) = off x ζ Y c - tr x ζ κ := by
  unfold off tr dt
  rw [hol_add, hol_add]
  have h1 : (hol (Hv κ) x).1 = 0 := by fin_cases κ <;> simp [hol, Hv]
  have h2 : (hol (Wv κ) x).2 = 0 := by fin_cases κ <;> simp [hol, Wv]
  simp only [Prod.fst_add, Prod.snd_add, h1, h2]
  ring

/-- **one edge, passing above its end**: if the end is a corner of the rectangles, the line has to
be above it -/
theorem Fam.edge_above (F : Fam w p h k a b N c₀ ε x ζ Y) {A B : Perm (LSq w p h k × (Fin 4 → ℤ))}
    (hAB : IsAB (Rt v) (Ut v) a b A B) {z : LSq w p h k × (Fin 4 → ℤ)}
    (H : Inv h p a b c₀ (size4 w p h k) z 0) :
    Inv h p a b c₀ (size4 w p h k) (A z) 0 ∧ ∀ᶠ t in 𝓝[>] 0,
      (loc h p (A z).1.1 = (0, 0) → 0 < off (x t) (ζ t) (Y t) (A z).2) →
        ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p z) (Rs h p (A z)) := by
  obtain ⟨ha, hb⟩ := hAB.pos
  obtain ⟨Q, h1, h2, -⟩ := hAB.path z
  obtain ⟨h3, h4⟩ := F.path v ha hb h1 H
  dsimp only at h3 h4
  have h5 := h3.up v
  have h6 := h5.right v
  rw [h2]
  refine ⟨by convert h6 using 1; ring, ?_⟩
  have h7 := F.right v ha h5 (Or.inl (by omega))
  by_cases hs : LastC w p h Q.1.1 ∧ LastR h k Q.1.1
  · filter_upwards [h4, h7] with t e1 e2 e3
    refine e1.trans (.trans (.single (Or.inr ⟨?_, ?_⟩)) e2)
    · have e4 := e3 (by
        change loc h p (rL v (uL v Q.1)).1 = _
        have := (lastC_u v Q.1).2 hs.1
        rw [loc_r v, loc_u v]; simp only [this, hs.2, ite_true])
      have e5 : (Rt v (Ut v Q)).2 = Q.2 + (Hv (rect h p Q.1.1) + Wv (rect h p Q.1.1)) := by
        change Q.2 + psu Q.1 + psr (uL v Q.1) = _
        have := (lastC_u v Q.1).2 hs.1
        unfold psu psr
        simp only [this, hs.2, ite_true, rect_u v, W_u, add_assoc]
      rw [e5, off_corner] at e4
      exact sub_pos.1 e4
    · change (rect h p (uL v Q.1).1, Q.2 + psu Q.1) = _
      rw [rect_u v]; unfold psu; simp only [hs.2, ite_true]; rfl
  · have h8 : ∀ᶠ t in 𝓝[>] 0, ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p Q) (Rs h p (Ut v Q)) := by
      by_cases h9 : LastC w p h Q.1.1
      · refine Eventually.of_forall fun t => ?_
        have h10 : ¬ LastR h k Q.1.1 := fun h => hs ⟨h9, h⟩
        have : Rs h p (Ut v Q) = Rs h p Q := by
          change (rect h p (uL v Q.1).1, Q.2 + psu Q.1) = _
          rw [rect_u v]; unfold psu; simp only [h10, ite_false, add_zero]; rfl
        rw [this]
      · exact F.up v hb h3 (Or.inr ⟨rfl, h9⟩)
    filter_upwards [h4, h7, h8] with t e1 e2 e3 _ using (e1.trans e3).trans e2

/-- **one edge, passing below its end** -/
theorem Fam.edge_below (F : Fam w p h k a b N c₀ ε x ζ Y) {A B : Perm (LSq w p h k × (Fin 4 → ℤ))}
    (hAB : IsAB (Rt v) (Ut v) a b A B) {z : LSq w p h k × (Fin 4 → ℤ)}
    (H : Inv h p a b c₀ (size4 w p h k) z 0) :
    ∀ᶠ t in 𝓝[>] 0, (loc h p (B z).1.1 = (0, 0) → off (x t) (ζ t) (Y t) (B z).2 < 0) →
        ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p z) (Rs h p (B z)) := by
  obtain ⟨ha, hb⟩ := hAB.pos
  obtain ⟨Q, h1, -, h2⟩ := hAB.path z
  obtain ⟨h3, h4⟩ := F.path v ha hb h1 H
  dsimp only at h3 h4
  have h5 := h3.right v
  rw [h2]
  have h7 := F.up v hb h5 (Or.inl (by omega))
  by_cases hs : LastC w p h Q.1.1 ∧ LastR h k Q.1.1
  · filter_upwards [h4, h7] with t e1 e2 e3
    refine e1.trans (.trans (.single (Or.inl ⟨?_, ?_⟩)) e2)
    · have e4 := e3 (by
        change loc h p (uL v (rL v Q.1)).1 = _
        have := (lastR_r v Q.1).2 hs.2
        rw [loc_u v, loc_r v]; simp only [this, hs.1, ite_true])
      have e5 : (Ut v (Rt v Q)).2 = Q.2 + (Hv (rect h p Q.1.1) + Wv (rect h p Q.1.1)) := by
        change Q.2 + psr Q.1 + psu (rL v Q.1) = _
        have := (lastR_r v Q.1).2 hs.2
        unfold psu psr
        simp only [this, hs.1, ite_true, rect_r v, H_r]
        rw [add_assoc, add_comm (Wv _)]
      rw [e5, off_corner] at e4
      exact sub_neg.1 e4
    · change (rect h p (rL v Q.1).1, Q.2 + psr Q.1) = _
      rw [rect_r v]; unfold psr; simp only [hs.1, ite_true]; rfl
  · have h8 : ∀ᶠ t in 𝓝[>] 0, ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p Q) (Rs h p (Rt v Q)) := by
      by_cases h9 : LastR h k Q.1.1
      · refine Eventually.of_forall fun t => ?_
        have h10 : ¬ LastC w p h Q.1.1 := fun h => hs ⟨h, h9⟩
        have : Rs h p (Rt v Q) = Rs h p Q := by
          change (rect h p (rL v Q.1).1, Q.2 + psr Q.1) = _
          rw [rect_r v]; unfold psr; simp only [h10, ite_false, add_zero]; rfl
        rw [this]
      · exact F.right v ha h3 (Or.inr ⟨rfl, h9⟩)
    filter_upwards [h4, h7, h8] with t e1 e2 e3 _ using (e1.trans e3).trans e2

/-- **a chain of edges, passing above their ends** -/
theorem Fam.chain (F : Fam w p h k a b N c₀ ε x ζ Y) {A B : Perm (LSq w p h k × (Fin 4 → ℤ))}
    (hAB : IsAB (Rt v) (Ut v) a b A B) {z : LSq w p h k × (Fin 4 → ℤ)}
    (H : Inv h p a b c₀ (size4 w p h k) z 0) (n : ℕ) :
    Inv h p a b c₀ (size4 w p h k) ((A ^ n) z) 0 ∧ ∀ᶠ t in 𝓝[>] 0,
      (∀ i < n, loc h p ((A ^ (i + 1)) z).1.1 = (0, 0) →
        0 < off (x t) (ζ t) (Y t) ((A ^ (i + 1)) z).2) →
        ReflTransGen (RN (x t) (ζ t) (Y t)) (Rs h p z) (Rs h p ((A ^ n) z)) := by
  induction n with
  | zero => exact ⟨H, Eventually.of_forall fun _ _ => .refl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := F.edge_above v hAB ih.1
    rw [← Perm.mul_apply, ← pow_succ'] at h1 h2
    refine ⟨h1, ?_⟩
    filter_upwards [ih.2, h2] with t e1 e2 e3
    exact (e1 fun i hi => e3 i (by omega)).trans (e2 (e3 n (by omega)))

end Real

end Sq
end RationalBilliards
