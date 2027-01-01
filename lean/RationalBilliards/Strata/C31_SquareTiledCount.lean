/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C30_SquareTiled
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Construction of a stratum, 31: the number of the square-tiled surfaces

* `exists_coord_set`, `exists_flow_set`: the flows on a connected graph with `k` vertices and `s`
  edges are determined by `s - k + 1` of their values;
* `balance`: the lengths of the horizontal segments are a flow on the graph of the special rows (the
  length of a row is the length of the row above the previous one);
* **`Ori.exists_code`**: for `s` marked corners there are at most `C n ^ (s + 1)` isomorphism classes
  of square-tiled surfaces with at most `n` squares: `s - k + 1` lengths, and for each of the `k`
  special rows one number less than `n` for the height of the cylinder below it and the twist.

For a stratum `s = ∑ (κ_i + 1)` and `s + 1 = 2 g + m - 1` is the complex dimension.

No `sorry`, no axiom.
-/

open Set Function

namespace RationalBilliards
namespace Sat20

/-! ### Flows -/

section Flow

variable {E : Type} [Fintype E] [DecidableEq E]

/-- a space of functions is determined by as many values as its dimension -/
lemma exists_coord_set (V : Submodule ℚ (E → ℚ)) : ∃ N : Finset E, N.card ≤ Module.finrank ℚ V ∧
    ∀ f ∈ V, (∀ e ∈ N, f e = 0) → f = 0 := by
  classical
  let Q : Finset E → Prop := fun N => ∀ f ∈ V, (∀ e ∈ N, f e = 0) → f = 0
  have hQ : Q Finset.univ := fun f _ h => funext fun e => h e (Finset.mem_univ e)
  obtain ⟨N, hN, hmin⟩ := (Finset.univ.filter Q).exists_min_image Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩⟩
  have hNQ : Q N := (Finset.mem_filter.1 hN).2
  refine ⟨N, ?_, hNQ⟩
  have h1 : ∀ e : N, ∃ f ∈ V, (∀ e' ∈ N.erase e, f e' = 0) ∧ f ≠ 0 := by
    intro e
    by_contra hcon
    push Not at hcon
    have h2 := hmin (N.erase e) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
    have h3 := Finset.card_erase_lt_of_mem e.2
    omega
  choose v hv hv0 hvn using h1
  have h2 : ∀ e : N, v e e ≠ 0 := fun e h0 => hvn e (hNQ _ (hv e) fun e' he' => by
    by_cases h : e' = e
    · rw [h]; exact h0
    · exact hv0 e e' (Finset.mem_erase.2 ⟨h, he'⟩))
  have h3 : LinearIndependent ℚ fun e : N => (⟨v e, hv e⟩ : V) := by
    refine Fintype.linearIndependent_iff.2 fun g hg e => ?_
    have h4 := congrFun (congrArg Subtype.val hg) (e : E)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h4
    rw [Finset.sum_eq_single e] at h4
    · exact (mul_eq_zero.1 h4).resolve_right (h2 e)
    · intro e' _ he'
      rw [hv0 e' e (Finset.mem_erase.2 ⟨fun h => he' (Subtype.ext h.symm), e.2⟩), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 := h3.fintype_card_le_finrank
  rwa [Fintype.card_coe] at h4

/-- (D) the flows of the graph with the edges `a e → b e` -/
def Bal (a b : E → E) : Submodule ℚ (E → ℚ) where
  carrier := {f | ∀ R, ∑ e with a e = R, f e = ∑ e with b e = R, f e}
  add_mem' := fun {f g} hf hg R => by
    simp only [Pi.add_apply, Finset.sum_add_distrib]; rw [hf R, hg R]
  zero_mem' := fun R => by simp
  smul_mem' := fun c f hf R => by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [hf R]

/-- **the flows of a connected graph** are determined by `s - k + 1` values -/
lemma exists_flow_set [Nonempty E] (a b : E → E)
    (hc : ∀ φ : E → ℚ, (∀ e, φ (a e) = φ (b e)) → ∀ e e', φ (a e) = φ (a e')) :
    ∃ N : Finset E, N.card + (Finset.univ.image a).card ≤ Fintype.card E + 1 ∧
      ∀ f ∈ Bal a b, (∀ e ∈ N, f e = 0) → f = 0 := by
  classical
  obtain ⟨N, hN, h⟩ := exists_coord_set (Bal a b)
  refine ⟨N, ?_, h⟩
  let K := Finset.univ.image a
  let M : Matrix K E ℚ := fun R e => (if a e = R then 1 else 0) - (if b e = R then 1 else 0)
  have h1 : Bal a b ≤ LinearMap.ker M.mulVecLin := fun f hf => by
    rw [LinearMap.mem_ker]
    funext R
    rw [Matrix.mulVecLin_apply]
    simp only [Matrix.mulVec, dotProduct, M, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [← Finset.sum_filter, ← Finset.sum_filter, hf R, sub_self]
  have h2 : Module.finrank ℚ (Bal a b) + M.rank ≤ Fintype.card E := by
    have h3 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi] at h3
    have h4 := Submodule.finrank_mono h1
    have h5 : M.rank = Module.finrank ℚ (LinearMap.range M.mulVecLin) :=
      (Matrix.finrank_range_mulVecLin M).symm
    omega
  have h3 : K.card ≤ M.rank + 1 := by
    rw [← Matrix.rank_transpose]
    have h4 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [Module.finrank_pi, Fintype.card_coe] at h4
    have h5 : M.transpose.rank = Module.finrank ℚ (LinearMap.range M.transpose.mulVecLin) :=
      (Matrix.finrank_range_mulVecLin _).symm
    have h6 : Module.finrank ℚ (LinearMap.ker M.transpose.mulVecLin) ≤ 1 := by
      have h7 : LinearMap.ker M.transpose.mulVecLin ≤ Submodule.span ℚ {fun _ : K => (1 : ℚ)} := by
        intro φ hφ
        rw [LinearMap.mem_ker] at hφ
        let ψ : E → ℚ := fun e => if he : e ∈ K then φ ⟨e, he⟩ else 0
        have ha : ∀ e, a e ∈ K := fun e => Finset.mem_image_of_mem a (Finset.mem_univ e)
        obtain ⟨e₀⟩ := ‹Nonempty E›
        have h8 : ∀ e, ψ (a e) = ψ (b e) := fun e => by
          have h9 := congrFun hφ e
          rw [Matrix.mulVecLin_apply] at h9
          have h9 : ∑ R : K, ((if a e = (R : E) then (1 : ℚ) else 0) -
              (if b e = (R : E) then 1 else 0)) * φ R = 0 := h9
          simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib] at h9
          have h10 : ∀ x : E, ∑ R : K, (if x = (R : E) then φ R else 0) = ψ x := fun x => by
            by_cases hx : x ∈ K
            · rw [Finset.sum_eq_single (⟨x, hx⟩ : K)]
              · simp [ψ, hx]
              · intro R _ hR
                rw [ite_eq_right]
                exact fun h => hR (Subtype.ext h.symm)
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero]
              · simp [ψ, hx]
              · intro R _
                rw [ite_eq_right]
                exact fun h => hx (h ▸ R.2)
          rw [h10, h10] at h9
          linarith
        have h9 := hc ψ h8
        refine Submodule.mem_span_singleton.2 ⟨ψ (a e₀), funext fun ⟨R, hR⟩ => ?_⟩
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hR
        have h10 : ψ (a e) = φ ⟨a e, hR⟩ := by simp only [ψ, hR, ↓reduceDIte]
        rw [← h10, h9 e e₀]; simp
      exact (Submodule.finrank_mono h7).trans ((finrank_span_le_card _).trans (by simp))
    omega
  have h4 : (Finset.univ.image a).card = K.card := rfl
  omega

end Flow

/-! ### The graph of the special rows -/

namespace Ori

variable {E : Type} [Nonempty E] (O : Ori E)

/-- in a finite permutation the points of a cycle are reached by powers of the inverse -/
lemma exists_back_pow {I : Type*} [Fintype I] {f : Equiv.Perm I} {x y : I} (h : f.SameCycle x y) :
    ∃ i : ℕ, y = (f⁻¹ ^ i) x := by
  obtain ⟨k, hk⟩ := h
  have h0 : (0 : ℤ) < orderOf f := by exact_mod_cast orderOf_pos f
  refine ⟨((-k) % orderOf f).toNat, ?_⟩
  rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne'), inv_zpow, ← zpow_neg,
    zpow_neg, zpow_mod_orderOf, zpow_neg, inv_inv]

/-- (D) the label of a special row -/
noncomputable def cl (z : O.I) : E := Classical.epsilon fun e => O.r.SameCycle z (O.c e)

lemma cl_congr {z z' : O.I} (h : O.r.SameCycle z z') : O.cl z = O.cl z' := by
  unfold cl
  congr 1
  funext e
  exact propext ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma same_nx {z : O.I} (h : O.Sp z) : O.r.SameCycle z (O.c (O.nx z)) :=
  ⟨O.dst z, by rw [zpow_natCast]; exact (O.c_nx h).symm⟩

lemma cl_spec {z : O.I} (h : O.Sp z) : O.r.SameCycle z (O.c (O.cl z)) :=
  Classical.epsilon_spec (p := fun e => O.r.SameCycle z (O.c e)) ⟨_, O.same_nx h⟩

lemma same_of_cl {z z' : O.I} (h : O.Sp z) (h' : O.Sp z') (e : O.cl z = O.cl z') :
    O.r.SameCycle z z' := (O.cl_spec h).trans (e ▸ (O.cl_spec h').symm)

lemma same_rinv_pow (z : O.I) (j : ℕ) : O.r.SameCycle ((O.r⁻¹ ^ j) z) z :=
  ⟨j, by rw [zpow_natCast, ← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel]; rfl⟩

/-- (D) the special row through `e` -/
noncomputable def ra (e : E) : E := O.cl (O.c e)

/-- (D) the first special row above `e`, after one step up -/
noncomputable def rb (e : E) : E := O.cl (O.top (O.u (O.c e)))

lemma cl_nx {z : O.I} (h : O.Sp z) : O.cl z = O.ra (O.nx z) := O.cl_congr (O.same_nx h)

/-- the first return to the special rows -/
lemma top_u_back {z : O.I} (h : O.Sp z) :
    O.top (O.u z) = (O.r⁻¹ ^ O.dst z) (O.top (O.u (O.c (O.nx z)))) := by
  conv_lhs => rw [O.eq_back h]
  rw [O.u_back (O.dst_lt h), O.top_rinv_pow]

lemma cl_top_u {z : O.I} (h : O.Sp z) : O.cl (O.top (O.u z)) = O.rb (O.nx z) := by
  rw [O.top_u_back h]; exact O.cl_congr (O.same_rinv_pow _ _)

/-- the first return is injective -/
lemma top_u_inj {z z' : O.I} (h : O.Sp z) (h' : O.Sp z') (e : O.top (O.u z) = O.top (O.u z')) :
    z = z' := by
  have key : ∀ {z z' : O.I}, O.Sp z → O.Sp z' → O.top (O.u z) = O.top (O.u z') →
      ¬ O.hgt (O.u z) < O.hgt (O.u z') := by
    intro z z' h h' e hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [top, top, hk, add_assoc, pow_add, Equiv.Perm.mul_apply] at e
    have h1 := (O.u ^ _).injective e
    rw [pow_succ', Equiv.Perm.mul_apply] at h1
    have h2 := O.u.injective h1
    exact O.not_sp_of_lt (z := O.u z') (h := k) (by omega) (h2 ▸ h)
  have h1 : O.hgt (O.u z) = O.hgt (O.u z') :=
    le_antisymm (not_lt.1 (key h' h e.symm)) (not_lt.1 (key h h' e))
  rw [top, top, h1] at e
  exact O.u.injective ((O.u ^ _).injective e)

/-- **the graph of the special rows is connected** -/
lemma connected (φ : E → ℚ) (h : ∀ e, φ (O.ra e) = φ (O.rb e)) (e e' : E) :
    φ (O.ra e) = φ (O.ra e') := by
  have h1 := O.trans {z | φ (O.cl (O.top z)) = φ (O.ra e')}
    ⟨O.c e', by rw [mem_ofPred_eq, O.top_of_sp (O.sp_c e')]; rfl⟩ fun z hz => ⟨?_, ?_⟩
  · have h2 : O.c e ∈ {z | φ (O.cl (O.top z)) = φ (O.ra e')} := h1 ▸ mem_univ _
    rwa [mem_ofPred_eq, O.top_of_sp (O.sp_c e)] at h2
  · rw [mem_ofPred_eq, O.top_r, ← hz]
    exact congrArg φ (O.cl_congr (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
  · by_cases hs : O.Sp z
    · rw [mem_ofPred_eq, O.cl_top_u hs, ← h, ← hz, O.top_of_sp hs, O.cl_nx hs]
    · rw [mem_ofPred_eq, O.top_u hs]; exact hz

/-! ### Counting squares -/

section Count

variable [Fintype E] [DecidableEq E]

open Classical in
/-- the squares of the special rows by the next corner -/
lemma card_sp (P : E → Prop) [DecidablePred P] :
    (Finset.univ.filter fun z : O.I => O.Sp z ∧ P (O.nx z)).card = ∑ e with P e, O.len e := by
  rw [Finset.card_eq_sum_card_fiberwise (f := O.nx) (t := Finset.univ.filter P) fun z hz => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hz ⊢; exact hz.2]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 : (Finset.univ.filter fun z : O.I => O.Sp z ∧ P (O.nx z)).filter (fun z => O.nx z = e) =
      (Finset.range (O.len e)).image fun j => (O.r⁻¹ ^ j) (O.c e) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, -⟩, rfl⟩; exact ⟨O.dst z, O.dst_lt h1, (O.eq_back h1).symm⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨h1, -, h3⟩ := O.back_coord hj
      exact ⟨⟨h1, by rw [h3]; exact (Finset.mem_filter.1 he).2⟩, h3⟩
  rw [h1, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have h2 := (O.back_coord (Finset.mem_range.1 hi)).2.1
  have h3 := (O.back_coord (Finset.mem_range.1 hj)).2.1
  have h4 : (O.r⁻¹ ^ i) (O.c e) = (O.r⁻¹ ^ j) (O.c e) := hij
  rw [h4] at h2; omega

/-- the length of a segment is at most the number of squares -/
lemma len_le (e : E) : O.len e ≤ Fintype.card O.I := by
  classical
  have h1 := O.card_sp fun e' => e' = e
  rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ e, ite_eq_left (Finset.mem_univ e)] at h1
  rw [← h1]; exact Finset.card_le_univ _

/-- **the lengths are a flow** -/
theorem balance (R : E) : ∑ e with O.ra e = R, O.len e = ∑ e with O.rb e = R, O.len e := by
  classical
  rw [← O.card_sp fun e => O.ra e = R, ← O.card_sp fun e => O.rb e = R]
  symm
  let S : Finset O.I := Finset.univ.filter O.Sp
  have hS : ∀ z, z ∈ S ↔ O.Sp z := fun z => by simp [S]
  have hsurj : ∀ y ∈ S, ∃ z ∈ S, O.top (O.u z) = y := by
    intro y hy
    obtain ⟨z, hz, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := S)
      (fun z _ => O.top (O.u z)) (fun z _ => (hS _).2 (O.sp_top _))
      (fun z z' hz hz' h => O.top_u_inj ((hS z).1 hz) ((hS z').1 hz') h) le_rfl y hy
    exact ⟨z, hz, h.symm⟩
  refine Finset.card_bij (fun z _ => O.top (O.u z)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    fun y hy => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨O.sp_top _, by rw [← O.cl_nx (O.sp_top _), O.cl_top_u hz.1]; exact hz.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
    exact O.top_u_inj hz.1 hz'.1 h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨z, hz, rfl⟩ := hsurj y ((hS y).2 hy.1)
    have hz' := (hS z).1 hz
    refine ⟨z, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hz', by rw [← O.cl_top_u hz', O.cl_nx (O.sp_top _)]; exact hy.2⟩

/-- every special row is the first one above some corner -/
lemma exists_rep (e : E) : ∃ e₀, O.rb e₀ = O.ra e := by
  by_contra hcon
  push Not at hcon
  have h1 := O.balance (O.ra e)
  have h2 : (Finset.univ.filter fun e₀ => O.rb e₀ = O.ra e) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e₀ _ => hcon e₀
  rw [h2, Finset.sum_empty] at h1
  have h3 := (Finset.sum_eq_zero_iff.1 h1) e (Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩)
  exact (O.len_pos e).ne' h3

/-- the corners of one row of bottoms are reached by `bef` -/
lemma exists_bef {e e' : E} (h : O.rb e = O.rb e') : ∃ i : ℕ, (O.bef^[i]) e = e' := by
  have h1 := O.same_of_cl (O.sp_top _) (O.sp_top _) h
  obtain ⟨j, hj⟩ := exists_back_pow h1
  have key : ∀ j e, O.top (O.u (O.c e')) = (O.r⁻¹ ^ j) (O.top (O.u (O.c e))) →
      ∃ i : ℕ, (O.bef^[i]) e = e' := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro e hj
    by_cases hlt : j < O.len e
    · rw [← O.top_rinv_pow, ← O.u_back hlt] at hj
      have h2 := O.top_u_inj (O.sp_c _) (O.back_coord hlt).1 hj
      refine ⟨0, ?_⟩
      by_cases h0 : j = 0
      · subst h0; exact O.inj h2.symm
      · exact absurd ⟨e', h2⟩ (O.len_min (Nat.pos_of_ne_zero h0) hlt)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
      have hp := O.len_pos e
      obtain ⟨i, hi⟩ := ih k (by omega) (O.bef e) (by
        rw [hj, O.u_bef, O.top_rinv_pow, ← Equiv.Perm.mul_apply, ← pow_add, hk, add_comm])
      exact ⟨i + 1, by rw [iterate_succ_apply]; exact hi⟩
  exact key j e hj

lemma hgt_pow {z : O.I} {k : ℕ} (hk : k ≤ O.hgt z) : O.hgt ((O.u ^ k) z) = O.hgt z - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := O.hgt_u (O.not_sp_of_lt hk)
    rw [ih (by omega)] at h1
    rw [pow_succ', Equiv.Perm.mul_apply]; omega

/-- **the area of the cylinder below a special row** -/
lemma cyl_le (e : E) : (O.hgt (O.u (O.c e)) + 1) * ∑ e' with O.ra e' = O.rb e, O.len e' ≤
    Fintype.card O.I := by
  classical
  rw [← O.card_sp fun e' => O.ra e' = O.rb e]
  set W := Finset.univ.filter fun z : O.I => O.Sp z ∧ O.ra (O.nx z) = O.rb e with hW
  set H := O.hgt (O.u (O.c e)) with hH
  have h0 : ∀ w ∈ W, ∃ q, O.hgt q = H ∧ (O.u ^ H) q = w := by
    intro w hw
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨i, hi⟩ := exists_back_pow
      (O.same_of_cl (O.sp_top (O.u (O.c e))) h1 (by rw [O.cl_nx h1, h2]; rfl))
    refine ⟨(O.r⁻¹ ^ i) (O.u (O.c e)), O.hgt_rinv_pow _ _, ?_⟩
    rw [hi, ← O.top_rinv_pow, top, O.hgt_rinv_pow]
  have h1 : ((Finset.range (H + 1)) ×ˢ W).card ≤ (Finset.univ : Finset O.I).card := by
    refine Finset.card_le_card_of_injOn (fun q => (O.u⁻¹ ^ q.1) q.2) (fun _ _ => Finset.mem_univ _) ?_
    have h2 : ∀ q ∈ (Finset.range (H + 1)) ×ˢ W, O.hgt ((O.u⁻¹ ^ q.1) q.2) = q.1 := by
      rintro ⟨j, w⟩ hq
      obtain ⟨hj, hw⟩ := Finset.mem_product.1 hq
      have hj' : j ≤ H := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      obtain ⟨q, hq1, hq2⟩ := h0 w hw
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj'
      have h3 : (O.u⁻¹ ^ j) w = (O.u ^ k) q := by
        rw [← hq2, ← Equiv.Perm.mul_apply, hk, pow_add, inv_pow, inv_mul_cancel_left]
      change O.hgt ((O.u⁻¹ ^ j) w) = j
      rw [h3, O.hgt_pow (by omega)]; omega
    intro q hq q' hq' h
    have h3 : (O.u⁻¹ ^ q.1) q.2 = (O.u⁻¹ ^ q'.1) q'.2 := h
    have h4 : q.1 = q'.1 := by rw [← h2 q hq, ← h2 q' hq', h3]
    rw [h4] at h3
    exact Prod.ext h4 ((O.u⁻¹ ^ _).injective h3)
  rwa [Finset.card_product, Finset.card_range] at h1

end Count

/-! ### The code -/

section Code

variable [Fintype E] [DecidableEq E]

/-- (D) the length of the row above `e` -/
noncomputable def wid (R : E) : ℕ := ∑ e with O.ra e = R, O.len e

/-- the height and the position below a special row are one number less than the number of the
squares -/
lemma pos_lt (e : E) : O.hgt (O.u (O.c e)) * O.wid (O.rb e) + O.dst (O.top (O.u (O.c e))) <
    Fintype.card O.I ∧ O.dst (O.top (O.u (O.c e))) < O.wid (O.rb e) := by
  have h1 := O.cyl_le e
  have hs := O.sp_top (O.u (O.c e))
  have h2 : O.dst (O.top (O.u (O.c e))) < O.wid (O.rb e) := by
    refine (O.dst_lt hs).trans_le ?_
    refine Finset.single_le_sum (f := O.len) (fun _ _ => Nat.zero_le _) ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (O.cl_nx hs).symm⟩
  refine ⟨?_, h2⟩
  have h3 : (O.hgt (O.u (O.c e)) + 1) * O.wid (O.rb e) ≤ Fintype.card O.I := h1
  rw [add_mul, one_mul] at h3
  omega

/-- (D) a corner whose upper row is the special row of `R` -/
noncomputable def rep (R : E) : E := Classical.epsilon fun e => O.rb e = R

lemma rb_rep (e : E) : O.rb (O.rep (O.ra e)) = O.ra e :=
  Classical.epsilon_spec (p := fun e₀ => O.rb e₀ = O.ra e) (O.exists_rep e)

/-- (D) the combinatorial part of the code -/
noncomputable def typ : Fin 6 → E → E :=
  ![O.next, O.bef, O.ra, O.rb, O.rep, fun e => O.nx (O.top (O.u (O.c e)))]

/-- (D) the position below a special row, as one number -/
noncomputable def pos (R : E) : ℕ :=
  O.hgt (O.u (O.c (O.rep R))) * O.wid R + O.dst (O.top (O.u (O.c (O.rep R))))

variable {O} {O' : Ori E}

/-- **the code determines the surface** -/
theorem iso_of_code (ht : O.typ = O'.typ) (hl : O.len = O'.len)
    (hp : ∀ e, O.pos (O.ra e) = O'.pos (O.ra e)) : Nonempty (Iso O O') := by
  have h0 : O.next = O'.next := congrFun ht 0
  have h1 : O.bef = O'.bef := congrFun ht 1
  have h2 : O.ra = O'.ra := congrFun ht 2
  have h3 : O.rb = O'.rb := congrFun ht 3
  have h4 : O.rep = O'.rep := congrFun ht 4
  have h5 : (fun e => O.nx (O.top (O.u (O.c e)))) = fun e => O'.nx (O'.top (O'.u (O'.c e))) :=
    congrFun ht 5
  refine Rel.iso hl h0 fun e => ?_
  -- the representative of the row
  obtain ⟨e₁, he₁⟩ : ∃ e₁, O.rb e = O.ra e₁ := ⟨_, O.cl_nx (O.sp_top _)⟩
  have hr : Rel O O' (O.u (O.c (O.rep (O.ra e₁)))) (O'.u (O'.c (O.rep (O.ra e₁)))) := by
    have a1 := hp e₁
    have hw : O.wid = O'.wid := by funext R; simp only [wid, h2, hl]
    have b1 := (O.pos_lt (O.rep (O.ra e₁))).2
    have b2 := (O'.pos_lt (O.rep (O.ra e₁))).2
    rw [O.rb_rep] at b1
    rw [← h3, O.rb_rep, ← hw] at b2
    simp only [pos, ← hw, ← h4] at a1
    have hW : 0 < O.wid (O.ra e₁) := (Nat.zero_le _).trans_lt b1
    have c1 := congrArg (· / O.wid (O.ra e₁)) a1
    have c2 := congrArg (· % O.wid (O.ra e₁)) a1
    simp only [Nat.mul_comm _ (O.wid (O.ra e₁)), Nat.mul_add_div hW, Nat.div_eq_of_lt b1,
      Nat.div_eq_of_lt b2, Nat.mul_add_mod, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at c1 c2
    exact ⟨by omega, c2, congrFun h5 _⟩
  -- the other corners of the row
  obtain ⟨i, hi⟩ := O.exists_bef (e := O.rep (O.ra e₁)) (e' := e) (by rw [O.rb_rep, he₁])
  rw [← hi]
  clear hi
  induction i with
  | zero => exact hr
  | succ i ih =>
    rw [iterate_succ_apply', O.u_bef]
    generalize (O.bef^[i]) (O.rep (O.ra e₁)) = x at ih ⊢
    rw [congrFun h1 x, O'.u_bef, ← hl]
    exact ih.rinv_pow hl h0 _

/-- a finite set of numbered places -/
lemma exists_index {α : Type*} [DecidableEq α] (M : Finset α) {k : ℕ} (h : M.card ≤ k) :
    ∃ idx : Fin k → Option α, ∀ x ∈ M, ∃ i, idx i = some x := by
  let e := M.equivFin
  refine ⟨fun i => if hi : (i : ℕ) < M.card then some (e.symm ⟨i, hi⟩ : α) else none, fun x hx => ?_⟩
  have h1 := (e ⟨x, hx⟩).2
  refine ⟨⟨e ⟨x, hx⟩, h1.trans_le h⟩, ?_⟩
  simp only [h1, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- (D) the places whose numbers are kept in the code, for a combinatorial type -/
lemma exists_places (E : Type) [Nonempty E] [Fintype E] [DecidableEq E] (τ : Fin 6 → E → E) :
    ∃ idx : Fin (Fintype.card E + 1) → Option (E ⊕ E), ∀ O : Ori E, O.typ = τ →
      ∃ N : Finset E, (∀ f ∈ Bal O.ra O.rb, (∀ e ∈ N, f e = 0) → f = 0) ∧
        (∀ e ∈ N, ∃ i, idx i = some (Sum.inl e)) ∧ ∀ e, ∃ i, idx i = some (Sum.inr (O.ra e)) := by
  by_cases h : ∃ O : Ori E, O.typ = τ
  · obtain ⟨O, rfl⟩ := h
    obtain ⟨N, hN, hNf⟩ := exists_flow_set O.ra O.rb O.connected
    obtain ⟨idx, hidx⟩ := exists_index (N.disjSum (Finset.univ.image O.ra))
      (k := Fintype.card E + 1) (by rw [Finset.card_disjSum]; exact hN)
    refine ⟨idx, fun O₁ h₁ => ?_⟩
    have h2 : O₁.ra = O.ra := congrFun h₁ 2
    have h3 : O₁.rb = O.rb := congrFun h₁ 3
    refine ⟨N, by rw [h2, h3]; exact hNf, fun e he => hidx _ (Finset.inl_mem_disjSum.2 he),
      fun e => hidx _ (Finset.inr_mem_disjSum.2 ?_)⟩
    rw [h2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  · exact ⟨fun _ => none, fun O hO => absurd ⟨O, hO⟩ h⟩

/-- **the number of square-tiled surfaces**: there is a code with at most `C n ^ (s + 1)` values
that separates the isomorphism classes of the surfaces with at most `n` squares, `s` the number of
the marked corners -/
theorem exists_code (E : Type) [Nonempty E] [Fintype E] [DecidableEq E] : ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∃ (𝒞 : Type) (_ : Fintype 𝒞) (φ : Ori E → 𝒞), Fintype.card 𝒞 ≤ C * n ^ (Fintype.card E + 1) ∧
      ∀ O O' : Ori E, Fintype.card O.I ≤ n → Fintype.card O'.I ≤ n → φ O = φ O' →
        Nonempty (Iso O O') := by
  classical
  refine ⟨Fintype.card (Fin 6 → E → E), fun n hn => ?_⟩
  choose idx hidx using exists_places E
  have hn' : NeZero n := ⟨hn.ne'⟩
  let val : Ori E → E ⊕ E → ℕ := fun O => Sum.elim (fun e => O.len e - 1) fun R => O.pos R
  let φ : Ori E → (Fin 6 → E → E) × (Fin (Fintype.card E + 1) → Fin n) := fun O =>
    (O.typ, fun i => match idx O.typ i with
      | some x => Fin.ofNat n (val O x)
      | none => 0)
  refine ⟨_, inferInstance, φ, le_of_eq ?_, fun O O' hO hO' h => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun (α := Fin (Fintype.card E + 1)), Fintype.card_fin,
      Fintype.card_fin]
  have ht : O.typ = O'.typ := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  have h2 : O.ra = O'.ra := congrFun ht 2
  have h3 : O.rb = O'.rb := congrFun ht 3
  obtain ⟨N, hN, hN1, hN2⟩ := hidx O.typ O rfl
  -- equal numbers at the places
  have key : ∀ x, (∃ i, idx O.typ i = some x) → val O x < n → val O' x < n →
      val O x = val O' x := by
    rintro x ⟨i, hi⟩ h4 h5
    have h6 := congrFun hv i
    simp only [φ] at h6
    rw [← ht, hi] at h6
    have h7 := congrArg Fin.val h6
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5] using h7
  -- the lengths
  have hl : O.len = O'.len := by
    have h4 : (fun e => ((O.len e : ℕ) : ℚ) - (O'.len e : ℕ)) = 0 := by
      refine hN _ (fun R => ?_) fun e he => ?_
      · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have a1 := O.balance R
        have a2 := O'.balance R
        rw [← h2, ← h3] at a2
        have a1' := congrArg (Nat.cast : ℕ → ℚ) a1
        have a2' := congrArg (Nat.cast : ℕ → ℚ) a2
        push_cast at a1' a2'
        rw [a1', a2']
      · have b1 := O.len_pos e
        have b2 := O'.len_pos e
        have b3 := O.len_le e
        have b4 := O'.len_le e
        have h5 : O.len e - 1 = O'.len e - 1 := key (Sum.inl e) (hN1 e he)
          (show O.len e - 1 < n by omega) (show O'.len e - 1 < n by omega)
        have h6 : O.len e = O'.len e := by omega
        rw [h6, sub_self]
    funext e
    have h5 := congrFun h4 e
    exact_mod_cast sub_eq_zero.1 h5
  refine iso_of_code ht hl fun e => ?_
  refine key (Sum.inr (O.ra e)) (hN2 e) ?_ ?_
  · have h4 := (O.pos_lt (O.rep (O.ra e))).1
    rw [O.rb_rep] at h4
    exact h4.trans_le hO
  · have h4 := (O'.pos_lt (O'.rep (O'.ra e))).1
    rw [O'.rb_rep, ← h2] at h4
    exact h4.trans_le hO'

end Code

end Ori

end Sat20
end RationalBilliards
