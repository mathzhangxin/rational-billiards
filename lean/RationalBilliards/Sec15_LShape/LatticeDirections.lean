/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.CylindersPersist

/-!
# Lemma 15.4: every direction of the square-tiled model

`exists_res`: let the word `l` send the primitive direction `(a, b)` or `(-a, b)`, `a, b > 0`, to
the
horizontal, and let `Y` be the integer L-shaped surface after this word, with its cylinder data
(`Lens`: the circumferences of its cylinders and the pair sums of its loops).  Then the lifted
steps `A`, `B` along the direction `(a, b)` in the L-shaped surface have a core for every cylinder
and a pair of loops for every pair of the list, with the lengths of the list, and the classes of all
these cores and pairs are pairwise independent (`Res`).  A direction in the second quadrant is seen
in the mirror image, which is the same surface (`mirL`).
-/

open Equiv Function

namespace RationalBilliards
namespace Sq

/-! ### Words -/

lemma shear_ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) :
    shear (ofFin h) = ofFin h.shear := by
  letI := Fintype.ofFinite ι
  exact (mk_eq_ofFin (A := ⟨_, _, _, _⟩) h.shear (conj_equivFin r u).shear).symm

lemma turn_ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) :
    turn (ofFin h) = ofFin h.turn := by
  letI := Fintype.ofFinite ι
  exact (mk_eq_ofFin (A := ⟨_, _, _, _⟩) h.turn (conj_equivFin r u).turn).symm

/-- the surface after a word -/
lemma act_ofFin {ι : Type} [Finite ι] {r u : Perm ι} (h : IsH2 r u) (l : List Bool) :
    ∃ h' : IsH2 (actP l (r, u)).1 (actP l (r, u)).2, act l (ofFin h) = ofFin h' := by
  induction l with
  | nil => exact ⟨h, rfl⟩
  | cons b l ih =>
    obtain ⟨h', e⟩ := ih
    cases b
    · exact ⟨h'.turn, by rw [act, e, turn_ofFin]; rfl⟩
    · exact ⟨h'.shear, by rw [act, e, shear_ofFin]; rfl⟩

lemma Conj.act {ι ι' : Type} {r u : Perm ι} {r' u' : Perm ι'} {e : ι ≃ ι'} (h : Conj r u r' u' e)
    (l : List Bool) : Conj (actP l (r, u)).1 (actP l (r, u)).2 (actP l (r', u')).1
      (actP l (r', u')).2 e := by
  induction l with
  | nil => exact h
  | cons b l ih => cases b; exacts [ih.turn, ih.shear]

section L

variable {w p h k : ℕ} (v : Valid w p h k)

/-- (D) the mirror image: the reflection of the columns that keeps the first `p` of them -/
def mirL : Perm (LSq w p h k) where
  toFun z := ⟨(if z.1.1 < p then p - 1 - z.1.1 else p + w - 1 - z.1.1, z.1.2), by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz ⊢
    split_ifs <;> omega⟩
  invFun z := ⟨(if z.1.1 < p then p - 1 - z.1.1 else p + w - 1 - z.1.1, z.1.2), by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz ⊢
    split_ifs <;> omega⟩
  left_inv z := by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz
    refine Subtype.ext (Prod.ext ?_ rfl)
    dsimp only
    split_ifs <;> omega
  right_inv z := by
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have := v.hp; have := v.hpw
    simp only [InL] at hz
    refine Subtype.ext (Prod.ext ?_ rfl)
    dsimp only
    split_ifs <;> omega

lemma conj_mirL : Conj (rL v) (uL v) (rL v)⁻¹ (uL v) (mirL v) := by
  have := v.hp; have := v.hpw; have := v.hh; have := v.hk
  constructor <;> rintro ⟨⟨x, y⟩, hz⟩ <;> simp only [InL] at hz <;> apply Subtype.ext
  · rw [rL_inv]
    change (if ((rL v) _).1.1 < p then _ else _, _) = _
    rw [rL_val]
    change _ = (if (if x < p then p - 1 - x else p + w - 1 - x) = 0 then
      (if y < h then w else p) - 1 else (if x < p then p - 1 - x else p + w - 1 - x) - 1, y)
    refine Prod.ext ?_ rfl
    dsimp only
    by_cases hy : y < h <;> by_cases hx : x < p <;> simp only [hy, hx, ite_true, ite_false]
    · by_cases hx' : x + 1 < p
      · have e1 : x + 1 < w := by omega
        have e2 : ¬ p - 1 - x = 0 := by omega
        simp only [e1, e2, hx', ite_true, ite_false]; omega
      · have e1 : x + 1 < w := by omega
        have e2 : p - 1 - x = 0 := by omega
        simp only [e1, e2, hx', ite_true, ite_false]; omega
    · have e2 : ¬ p + w - 1 - x = 0 := by omega
      by_cases hx' : x + 1 < w
      · have e3 : ¬ x + 1 < p := by omega
        simp only [e2, hx', e3, ite_true, ite_false]; omega
      · simp only [e2, hx', v.hp, ite_true, ite_false]; omega
    · by_cases hx' : x + 1 < p
      · have e2 : ¬ p - 1 - x = 0 := by omega
        simp only [e2, hx', ite_true, ite_false]; omega
      · have e2 : p - 1 - x = 0 := by omega
        simp only [e2, hx', v.hp, ite_true, ite_false]; omega
    · omega
  · rw [uL_val]
    change (if ((uL v) _).1.1 < p then _ else _, ((uL v) _).1.2) = _
    rw [uL_val]
    refine Prod.ext rfl ?_
    change (if y + 1 < (if x < p then h + k else h) then y + 1 else 0) =
      if y + 1 < (if (if x < p then p - 1 - x else p + w - 1 - x) < p then h + k else h) then y + 1
        else 0
    by_cases hx : x < p
    · have e : p - 1 - x < p := by omega
      simp only [hx, e, ite_true]
    · have e : ¬ p + w - 1 - x < p := by omega
      simp only [hx, e, ite_false]

include v in
lemma finite_L : Finite (LSq w p h k) := @Finite.of_fintype _ (fintypeL v)

lemma model_eq [Finite (LSq w p h k)] : model w p h k = ofFin (isH2_L v) := by
  rw [model, dite_eq_left v]
  unfold surfL ofFin
  congr 1
  exact Subsingleton.elim _ _

/-- (D) the cores and the pairs of loops of a direction, with the lengths of the list `l` -/
def Res (a b : ℕ) {Y : Surf} (l : Lens Y) : Prop :=
  ∃ A B, IsAB (Rt v) (Ut v) a b A B ∧ ∃ (K : Fin l.nw ⊕ Fin l.np → Fin 4 → ℤ)
    (M : Fin l.nw ⊕ Fin l.np → ℕ) (U V : Fin l.np → Fin 4 → ℤ),
    (∀ i, l.wd i = M (.inl i) ∧ Cy A (K (.inl i)) (M (.inl i))) ∧
    (∀ j, l.ps j = M (.inr j) ∧ ∃ m n, M (.inr j) = m + n ∧ K (.inr j) = U j + V j ∧
      Pr A B (Sing (rL v) (uL v)) (U j) (V j) m n) ∧
    (∀ x y, x ≠ y → ∀ α β : ℤ, α • K x + β • K y = 0 → α = 0 ∧ β = 0) ∧
    ∀ j, ∀ α β : ℤ, α • U j + β • V j = 0 → α = 0 ∧ β = 0

/-- pairwise independence of sums of three independent classes -/
lemma indep_aux {L : Fin 3 → Fin 4 → ℤ} (hL : ∀ α : Fin 3 → ℤ, ∑ i, α i • L i = 0 → α = 0)
    {c d : Fin 3 → ℤ} (hcd : ∀ α β : ℤ, (∀ i, α * c i + β * d i = 0) → α = 0 ∧ β = 0) (α β : ℤ)
    (h1 : α • ∑ i, c i • L i + β • ∑ i, d i • L i = 0) : α = 0 ∧ β = 0 := by
  refine hcd α β fun i => ?_
  have := hL (fun i => α * c i + β * d i) (by
    rw [← h1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul, mul_smul])
  exact congrFun this i

/-- **every direction of the model** -/
theorem exists_res {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {lw : List Bool}
    (hd : (dirs lw).1 = ((a : ℤ), (b : ℤ)) ∨ (dirs lw).1 = (-(a : ℤ), (b : ℤ))) {Y : Surf}
    {l : Lens Y} (hl : IsLens l) (hY : Y = act lw (model w p h k)) : Res v a b l := by
  haveI := finite_L v
  rw [model_eq v] at hY
  obtain ⟨h', hY'⟩ := act_ofFin (isH2_L v) lw
  rw [hY'] at hY
  -- the rows, in the first or in the second quadrant
  obtain ⟨ρ, ω, e, κ, r', u', E', hE', H, hAB⟩ : ∃ (ρ ω : Perm (LSq w p h k))
      (e κ : LSq w p h k → Fin 4 → ℤ) (r' u' : Perm (LSq w p h k)) (E' : LSq w p h k ≃ LSq w p h k),
      Conj (actP lw (rL v, uL v)).1 (actP lw (rL v, uL v)).2 r' u' E' ∧
      Rows (Rt v) (Ut v) r' u' ρ ω e κ ∧
      (IsAB (Rt v) (Ut v) a b (lift ρ e) (lift (ω * ρ * ω⁻¹) e) ∨
        IsAB (Rt v) (Ut v) a b (lift (ω * ρ * ω⁻¹) e) (lift ρ e)) := by
    rcases hd with hd | hd
    · obtain ⟨ρ, ω, e, κ, h1, h2⟩ := rows_pos (coc_L v) ha hb hd
      exact ⟨ρ, ω, e, κ, _, _, Equiv.refl _, ⟨fun _ => rfl, fun _ => rfl⟩, h1, Or.inl h2⟩
    · obtain ⟨ρ, ω, e, κ, h1, h2⟩ := rows_neg (coc_L v) ha hb hd
      exact ⟨ρ, ω, e, κ, _, _, mirL v, (conj_mirL v).act lw, h1, Or.inr h2⟩
  obtain ⟨E₂, hE₂⟩ := H.conj
  -- the base
  have base : ∀ {α β : Perm (LSq w p h k)}, IsAB (Rt v) (Ut v) a b (lift α e) (lift β e) →
      IsAB (rL v) (uL v) a b α β := fun h1 => by
    obtain ⟨α', β', e', g1, g2, g3⟩ := h1.of_lift rfl rfl (coc_L v)
    rw [(lift_inj g1).1, (lift_inj g2).1]; exact g3
  rcases hl with ⟨a₁, b₁, c₁, t, h₁, ha₁, hb₁, hc₁, ht, hh, e₀, rfl⟩ |
    ⟨P, W, t₁, t₂, h₁, h₂, hP, hW, ht₁, ht₂, hh₁, hh₂, e₀, rfl⟩
  · subst e₀
    obtain ⟨E₁, hE₁⟩ := (ofFin_eq_iff _ _).1 hY
    have hE := (hE₁.trans hE').trans hE₂
    set E := (E₁.trans E').trans E₂
    have hL := fun α => loops_indep₁ (v := v) ha₁ hb₁ hc₁ ht hh hE H.coc H (α := α)
    set L := lps hh ha₁ E e with hLdef
    -- the classes as sums of loops
    let c : Fin 1 ⊕ Fin 3 → Fin 3 → ℤ :=
      Sum.elim (fun _ => ![1, 1, 1]) ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]
    have hc : ∀ x y, x ≠ y → ∀ α β : ℤ, (∀ i, α * c x i + β * c y i = 0) → α = 0 ∧ β = 0 := by
      intro x y hxy α β h1
      have h2 := h1 0
      have h3 := h1 1
      have h4 := h1 2
      revert h2 h3 h4 hxy
      rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
        simp [c] <;> intros <;> omega
    let M : Fin 1 ⊕ Fin 3 → ℕ := Sum.elim (fun _ => a₁ + b₁ + c₁) ![a₁ + b₁, b₁ + c₁, c₁ + a₁]
    have ind : ∀ i j : Fin 3, i ≠ j → ∀ α β : ℤ, α • L i + β • L j = 0 → α = 0 ∧ β = 0 := by
      intro i j hij α β h1
      refine indep_aux hL (c := Pi.single i 1) (d := Pi.single j 1) (fun α β h2 => ?_) α β ?_
      · have h3 := h2 i
        have h4 := h2 j
        simp [hij, hij.symm] at h3 h4
        exact ⟨h3, h4⟩
      · simpa [Pi.single_apply, ite_smul] using h1
    have k0 : ∑ i, c (.inl 0) i • L i = L 0 + L 1 + L 2 := by
      rw [Fin.sum_univ_three]; simp [c]
    have k1 : ∑ i, c (.inr 0) i • L i = L 0 + L 1 := by rw [Fin.sum_univ_three]; simp [c]
    have k2 : ∑ i, c (.inr 1) i • L i = L 1 + L 2 := by rw [Fin.sum_univ_three]; simp [c]
    have k3 : ∑ i, c (.inr 2) i • L i = L 2 + L 0 := by
      rw [Fin.sum_univ_three]; simp [c, add_comm]
    rcases hAB with hAB | hAB
    · obtain ⟨g0, g1, g2, g3⟩ := row_one_pos (v := v) (e := e) ha₁ hb₁ hc₁ ht hh hE (base hAB)
      refine ⟨_, _, hAB, fun x => ∑ i, c x i • L i, M, ![L 0, L 1, L 2], ![L 1, L 2, L 0],
        fun i => ?_, fun j => ?_, fun x y hxy α β h1 => indep_aux hL (hc x y hxy) α β h1,
        fun j => ?_⟩
      · change Fin 1 at i
        fin_cases i
        refine ⟨rfl, ?_⟩
        change Cy _ (∑ i, c (.inl 0) i • L i) _
        rw [k0]
        rw [Fin.sum_univ_three] at g0
        exact g0
      · change Fin 3 at j
        fin_cases j
        · exact ⟨rfl, _, _, rfl, k1, g1⟩
        · exact ⟨rfl, _, _, rfl, k2, g2⟩
        · exact ⟨rfl, _, _, rfl, k3, g3⟩
      · change Fin 3 at j
        fin_cases j
        · exact ind 0 1 (by decide)
        · exact ind 1 2 (by decide)
        · exact ind 2 0 (by decide)
    · obtain ⟨g0, g1, g2, g3⟩ := row_one_neg (v := v) (e := e) ha₁ hb₁ hc₁ ht hh hE H.coc (base hAB)
      refine ⟨_, _, hAB, fun x => ∑ i, c x i • L i, M, ![L 1, L 2, L 0], ![L 0, L 1, L 2],
        fun i => ?_, fun j => ?_, fun x y hxy α β h1 => indep_aux hL (hc x y hxy) α β h1,
        fun j => ?_⟩
      · change Fin 1 at i
        fin_cases i
        refine ⟨rfl, ?_⟩
        change Cy _ (∑ i, c (.inl 0) i • L i) _
        rw [k0]
        rw [Fin.sum_univ_three] at g0
        exact g0
      · change Fin 3 at j
        fin_cases j
        · exact ⟨rfl, _, _, Nat.add_comm _ _, k1.trans (add_comm _ _), g1⟩
        · exact ⟨rfl, _, _, Nat.add_comm _ _, k2.trans (add_comm _ _), g2⟩
        · exact ⟨rfl, _, _, Nat.add_comm _ _, k3.trans (add_comm _ _), g3⟩
      · change Fin 3 at j
        fin_cases j
        · exact ind 1 0 (by decide)
        · exact ind 2 1 (by decide)
        · exact ind 0 2 (by decide)
  · subst e₀
    obtain ⟨E₁, hE₁⟩ := (ofFin_eq_iff _ _).1 hY
    have hE := (hE₁.trans hE').trans hE₂
    set E := (E₁.trans E').trans E₂
    have hL := fun α β => loops_indep₂ (v := v) hP hW ht₁ ht₂ hh₁ hh₂ hE H.coc H (α := α) (β := β)
    obtain ⟨g0, g1⟩ := row_two (e := e) hP hW ht₁ ht₂ hh₁ hh₂ hE
    set L := lp2 hP hh₁ hh₂ E e with hLdef
    have key : ∀ A B, IsAB (Rt v) (Ut v) a b A B → Cy A (L 0) P → Cy A (L 1 + L 2) W →
        Res v a b (lens2 hP hW ht₁ ht₂ hh₁ hh₂) := fun A B hAB k0 k1 => by
      refine ⟨A, B, hAB, Sum.elim ![L 0, L 1 + L 2] Fin.elim0, Sum.elim ![P, W] Fin.elim0,
        Fin.elim0, Fin.elim0, fun i => ?_, fun j => j.elim0, fun x y hxy α β h1 => ?_,
        fun j => j.elim0⟩
      · change Fin 2 at i
        fin_cases i
        exacts [⟨rfl, k0⟩, ⟨rfl, k1⟩]
      · rcases x with x | x
        · rcases y with y | y
          · change Fin 2 at x y
            fin_cases x <;> fin_cases y
            · exact absurd rfl hxy
            · exact hL α β h1
            · exact (hL β α (by rw [add_comm]; exact h1)).symm
            · exact absurd rfl hxy
          · exact y.elim0
        · exact x.elim0
    rcases hAB with hAB | hAB
    · exact key _ _ hAB g0 g1
    · exact key _ _ hAB (g0.conj H.coc) (g1.conj H.coc)

end L

end Sq
end RationalBilliards
