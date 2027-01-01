/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.LatticeDirections

/-!
# Lemma 15.4 (birth of cylinders), and Theorems 1.8 and 1.9 from the cited theorems

`lemma154`: "For each fixed `L`, L-shaped tables arbitrarily close to the square-tiled model
realize at least its augmented count in actual nonaxial cylinders of length strictly below `L`"
(tex 5711–5761). Then Theorem 1.8 and Theorem 1.9 (i), (ii) from the theorems of McMullen and
Veech, which are proved in the project, and [AEZ16, Theorem 1.7 (ii)] (`theorem_1_8_of_inputs₄`,
`theorem_1_9_i_of_inputs₄`, `noPrescribedRate_surfaces_of_inputs₄`).
-/

open Set Filter Topology Equiv Real Asymptotics

namespace RationalBilliards
namespace Sq

/-! ### The direction of a cusp -/

/-- the surface of a numbered one -/
def mkS (A : Raw) : Surf := Quotient.mk setoid A

lemma shear_mkS (A : Raw) : shear (mkS A) = mkS ⟨A.n, A.r, A.u * A.r⁻¹, A.isH2.shear⟩ := rfl

lemma mkS_congr {A B : Raw} (hn : A = B) : mkS A = mkS B := by rw [hn]

lemma shear_iterate (Y : Surf) : ∃ m : ℕ, shear^[m] (shear Y) = Y := by
  obtain ⟨A, rfl⟩ : ∃ A, mkS A = Y := Quotient.exists_rep Y
  obtain ⟨n, r, u, hA⟩ := A
  have h1 : ∀ m : ℕ, ∃ h, shear^[m] (mkS ⟨n, r, u, hA⟩) = mkS ⟨n, r, u * (r⁻¹) ^ m, h⟩ :=
      fun m => by
    induction m with
    | zero => exact ⟨by simpa using hA, mkS_congr (by simp)⟩
    | succ m ih =>
      obtain ⟨h, e⟩ := ih
      refine ⟨by rw [pow_succ, ← mul_assoc]; exact h.shear, ?_⟩
      rw [Function.iterate_succ_apply', e, shear_mkS]
      exact mkS_congr (by simp [pow_succ, mul_assoc])
  have h2 : 0 < orderOf r⁻¹ := orderOf_pos _
  obtain ⟨m, hm⟩ : ∃ m, orderOf r⁻¹ = m + 1 := ⟨orderOf r⁻¹ - 1, by omega⟩
  refine ⟨m, ?_⟩
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hm]
  obtain ⟨h, e⟩ := h1 (orderOf r⁻¹)
  rw [e]
  exact mkS_congr (by simp [pow_orderOf_eq_one])

lemma act_twist {Y₀ Y : Surf} {x : ℤ × ℤ} (h : ∃ l, Y = act l Y₀ ∧ (dirs l).1 = x) (m : ℕ) :
    ∃ l, shear^[m] Y = act l Y₀ ∧ (dirs l).1 = x := by
  induction m with
  | zero => exact h
  | succ m ih =>
    obtain ⟨l, h1, h2⟩ := ih
    exact ⟨true :: l, by rw [Function.iterate_succ_apply', h1]; rfl, h2⟩

/-- the representative of the cusp of a direction is the surface after a word for the direction -/
lemma rep_cusp {n : ℕ} {O : data.Orb} (Y₀ : {Y // Y ∈ orb n O}) {x : ℤ × ℤ} (hx : Prm x) :
    ∃ l, (cuspOf Y₀ (surfV Y₀.1 x)).rep = act l Y₀.1 ∧ (dirs l).1 = x := by
  have h1 : ∃ l, surfV Y₀.1 x = act l Y₀.1 ∧ (dirs l).1 = x := by
    have h2 : ∃ l, (dirs l).1 = x := reach_of_coprime hx.1
    exact ⟨h2.choose, dite_eq_left h2, h2.choose_spec⟩
  have h3 : ∀ Y Y', Twist Y Y' → (∃ l, Y = act l Y₀.1 ∧ (dirs l).1 = x) =
      ∃ l, Y' = act l Y₀.1 ∧ (dirs l).1 = x := by
    rintro Y _ rfl
    refine propext ⟨fun h => act_twist h 1, fun h => ?_⟩
    obtain ⟨m, hm⟩ := shear_iterate Y
    have := act_twist h m
    rwa [hm] at this
  have h4 := congrArg (Quot.lift _ h3) (mk_rep_cuspOf Y₀ (surfV_mem Y₀.2 x))
  exact h4.mp h1

section Birth

variable {w p h k : ℕ} (v : Valid w p h k)

/-! ### Lengths -/

include v in
lemma tendsto_len {ζ : ℝ → ℝ × ℝ} {x : ℝ → Fin 4 → ℝ} {ζ₀ : ℝ × ℝ}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 (size4 w p h k))) (hζ : Tendsto ζ (𝓝[>] 0) (𝓝 ζ₀)) :
    Tendsto (fun t => len (x t) (ζ t)) (𝓝[>] 0) (𝓝 (len (size4 w p h k) ζ₀)) := by
  have hp := v.pos4
  have e0 : size4 w p h k 0 ≠ 0 := (hp.h1.trans hp.h01).ne'
  have e1 : size4 w p h k 2 + size4 w p h k 3 ≠ 0 := (add_pos hp.h2 hp.h3).ne'
  have c := fun i : Fin 4 => ((continuous_apply i).tendsto _).comp hx
  have c23 := (c 2).add (c 3)
  have z := ((c 1).div (c 0) e0).prodMk_nhds ((c 2).div c23 e1)
  have s := (continuousAt_lScale hp.pz_mem).tendsto.comp z
  have a1 := (s.div (c 0) e0).mul ((continuous_fst.tendsto _).comp hζ)
  have a2 := (s.div c23 e1).mul ((continuous_snd.tendsto _).comp hζ)
  exact (Real.continuous_sqrt.tendsto _).comp ((a1.pow 2).add (a2.pow 2))

include v in
lemma len_size4 (N a b : ℝ) (hN : 0 ≤ N) : len (size4 w p h k) (N * a, N * b) =
    N * √((side w h k * a) ^ 2 + (b / side w h k) ^ 2) / √((h * w + k * p : ℕ) : ℝ) := by
  have hw : (0 : ℝ) < w := by exact_mod_cast v.hp.trans v.hpw
  have hp : (0 : ℝ) < p := by exact_mod_cast v.hp
  have hh : (0 : ℝ) < h := by exact_mod_cast v.hh
  have hk : (0 : ℝ) < k := by exact_mod_cast v.hk
  have hn : (0 : ℝ) < h * w + k * p := by positivity
  have hs : side w h k ^ 2 = (h + k) / w := Real.sq_sqrt (by positivity)
  have hs0 := side_pos v
  have g : (pz (size4 w p h k)) = ((p : ℝ) / w, (h : ℝ) / (h + k)) := rfl
  have hl : Table.lScale (pz (size4 w p h k)).1 (pz (size4 w p h k)).2 ^ 2 =
      w * (h + k) / (h * w + k * p) := by
    have : (h : ℝ) / (h + k) + p / w * (1 - h / (h + k)) = (h * w + k * p) / (w * (h + k)) := by
      field_simp; ring
    rw [g]; unfold Table.lScale
    dsimp only
    rw [this, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div_div]
  unfold len m₁ m₂
  change √((_ / (w : ℝ) * (N * a)) ^ 2 + (_ / ((h : ℝ) + k) * (N * b)) ^ 2) = _
  set lS := Table.lScale (pz (size4 w p h k)).1 (pz (size4 w p h k)).2
  rw [← Real.sqrt_sq hN, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq hN]
  congr 1
  have e1 : ∀ c d : ℝ, (lS / c * (N * a)) ^ 2 + (lS / d * (N * b)) ^ 2 =
      lS ^ 2 * N ^ 2 * (a ^ 2 / c ^ 2 + b ^ 2 / d ^ 2) := fun c d => by ring
  have e2 : (side w h k * a) ^ 2 + (b / side w h k) ^ 2 = (h + k) / w * a ^ 2 +
      b ^ 2 / ((h + k) / w) := by rw [mul_pow, div_pow, hs]
  rw [e1, e2, hl]
  push_cast
  field_simp

/-! ### The list of the cylinders and of the pairs of loops -/

/-- (D) the representative of the cusp of a direction -/
noncomputable def rp (x : ℤ × ℤ) : Surf := (cuspOf (base v) (surfV (base v).1 x)).rep

/-- (D) the primitive directions off the axes, up to a length -/
def Dr (w p h k : ℕ) (L : ℝ) : Type :=
  {x : ℤ × ℤ // Prm x ∧ (x.1 ≠ 0 ∧ x.2 ≠ 0) ∧ lenD (side w h k) x ≤ √((h * w + k * p : ℕ) : ℝ) * L}

include v in
lemma finite_Dr (L : ℝ) : Finite (Dr w p h k L) := by
  have h1 := finite_lenD (side_pos v) (√((h * w + k * p : ℕ) : ℝ) * L)
  have h2 : {x : ℤ × ℤ | Prm x ∧ (x.1 ≠ 0 ∧ x.2 ≠ 0) ∧
      lenD (side w h k) x ≤ √((h * w + k * p : ℕ) : ℝ) * L}.Finite := h1.subset fun x hx => hx.2.2
  exact h2.to_subtype

/-- (D) the cylinders of length below `L` -/
def IC (L : ℝ) : Type := {q : Σ x : Dr w p h k L, Fin (lens (rp v x.1)).nw //
  lenD (side w h k) q.1.1 < √((h * w + k * p : ℕ) : ℝ) * L / (lens (rp v q.1.1)).wd q.2}

/-- (D) the pairs of loops of combined length below `L` -/
def IP (L : ℝ) : Type := {q : Σ x : Dr w p h k L, Fin (lens (rp v x.1)).np //
  lenD (side w h k) q.1.1 < √((h * w + k * p : ℕ) : ℝ) * L / (lens (rp v q.1.1)).ps q.2}

lemma wd_one {Y : Surf} (i) : (1 : ℝ) ≤ (lens Y).wd i := by
  have key : ∀ l : Lens Y, IsLens l → ∀ i, (1 : ℝ) ≤ l.wd i := by
    rintro l (⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl, rfl⟩ |
      ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl, rfl⟩) j
    · change Fin 1 at j
      fin_cases j
      change (1 : ℝ) ≤ ((a + b + c : ℕ) : ℝ)
      exact_mod_cast (by omega : 1 ≤ a + b + c)
    · change Fin 2 at j
      fin_cases j
      · change (1 : ℝ) ≤ (p : ℝ); exact_mod_cast hp
      · change (1 : ℝ) ≤ (w : ℝ); exact_mod_cast hp.trans hw
  exact key _ (isLens Y) i

lemma ps_one {Y : Surf} (j) : (1 : ℝ) ≤ (lens Y).ps j := by
  have key : ∀ l : Lens Y, IsLens l → ∀ j, (1 : ℝ) ≤ l.ps j := by
    rintro l (⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl, rfl⟩ |
      ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl, rfl⟩) j
    · change Fin 3 at j
      fin_cases j
      · change (1 : ℝ) ≤ ((a + b : ℕ) : ℝ); exact_mod_cast (by omega : 1 ≤ a + b)
      · change (1 : ℝ) ≤ ((b + c : ℕ) : ℝ); exact_mod_cast (by omega : 1 ≤ b + c)
      · change (1 : ℝ) ≤ ((c + a : ℕ) : ℝ); exact_mod_cast (by omega : 1 ≤ c + a)
    · exact Fin.elim0 (show Fin 0 from j)
  exact key _ (isLens Y) j

lemma le_of_lt_div {l R d : ℝ} (h1 : (1 : ℝ) ≤ d) (hl : 0 ≤ l) (h2 : l < R / d) : l ≤ R := by
  have h3 := (lt_div_iff₀ (one_pos.trans_le h1)).1 h2
  nlinarith

lemma lenD_nonneg (s : ℝ) (x : ℤ × ℤ) : 0 ≤ lenD s x := Real.sqrt_nonneg _

/-- the cylinders and the pairs of a list `N`, `W` of lengths, by cusps and by directions -/
lemma card_list {s R : ℝ} (hs : 0 < s) {n : ℕ} {O : data.Orb} (Y₀ : {Y // Y ∈ orb n O})
    (N : Surf → ℕ) (W : ∀ Y, Fin (N Y) → ℝ) (hW : ∀ Y i, 1 ≤ W Y i) :
    ∑ c : Cusp n O, ∑ i, NopN Y₀ s c (R / W c.rep i) =
      Nat.card {q : Σ x : {x : ℤ × ℤ // Prm x ∧ (x.1 ≠ 0 ∧ x.2 ≠ 0) ∧ lenD s x ≤ R},
        Fin (N (cuspOf Y₀ (surfV Y₀.1 x.1)).rep) //
          lenD s q.1.1 < R / W (cuspOf Y₀ (surfV Y₀.1 q.1.1)).rep q.2} := by
  have hf : ∀ c R', {x : ℤ × ℤ | Prm x ∧ cuspOf Y₀ (surfV Y₀.1 x) = c ∧ (x.1 ≠ 0 ∧ x.2 ≠ 0) ∧
      lenD s x < R'}.Finite := fun c R' => (finite_lenD hs R').subset fun x hx => hx.2.2.2.le
  haveI : ∀ c R', Finite {x : ℤ × ℤ | Prm x ∧ cuspOf Y₀ (surfV Y₀.1 x) = c ∧
      (x.1 ≠ 0 ∧ x.2 ≠ 0) ∧ lenD s x < R'} := fun c R' => (hf c R').to_subtype
  have h1 : ∑ c : Cusp n O, ∑ i, NopN Y₀ s c (R / W c.rep i) =
      Nat.card (Σ c : Cusp n O, Σ i : Fin (N c.rep), {x : ℤ × ℤ | Prm x ∧
        cuspOf Y₀ (surfV Y₀.1 x) = c ∧ (x.1 ≠ 0 ∧ x.2 ≠ 0) ∧ lenD s x < R / W c.rep i}) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Nat.card_sigma]
    rfl
  rw [h1]
  refine Nat.card_congr
    { toFun := by
        rintro ⟨_, i, ⟨x, hP, rfl, hn, hl⟩⟩
        exact ⟨⟨⟨x, hP, hn, le_of_lt_div (hW _ _) (lenD_nonneg _ _) hl⟩, i⟩, hl⟩
      invFun := fun q => ⟨cuspOf Y₀ (surfV Y₀.1 q.1.1.1), q.1.2,
        ⟨q.1.1.1, q.1.1.2.1, rfl, q.1.1.2.2.1, q.2⟩⟩
      left_inv := by rintro ⟨_, i, ⟨x, hP, rfl, hn, hl⟩⟩; rfl
      right_inv := fun q => rfl }

lemma numCyl_eq (L : ℝ) : numCyl (base v) (side w h k) L = Nat.card (IC v L) :=
  card_list (side_pos v) (base v) (fun Y => (lens Y).nw) (fun Y => (lens Y).wd) fun _ i => wd_one i

lemma numPair_eq (L : ℝ) : numPair (base v) (side w h k) L = Nat.card (IP v L) :=
  card_list (side_pos v) (base v) (fun Y => (lens Y).np) (fun Y => (lens Y).ps) fun _ i => ps_one i

/-! ### The count in the deformed table -/

/-- finitely many functionals that are not zero have a common point without zero -/
lemma exists_dual_ne {I : Type} [Finite I] (ℓ : I → Module.Dual ℝ (Fin 4 → ℝ))
    (h : ∀ i, ℓ i ≠ 0) : ∃ u, ∀ i, ℓ i u ≠ 0 := by
  let e := Finite.equivFin I
  obtain ⟨u, hu⟩ := exists_forall_dual_ne_zero (fun i => ℓ (e.symm i)) fun i => h _
  exact ⟨u, fun i => by simpa using hu (e i)⟩

/-- one common sign for at least half of the values -/
lemma exists_sign {I : Type} [Finite I] (a : I → ℝ) (ha : ∀ i, a i ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ (Nat.card I : ℝ) ≤ 2 * (Nat.card {i // 0 < s * a i} : ℝ) := by
  let e := Finite.equivFin I
  obtain ⟨s, hs, h⟩ := exists_sign_half (fun i => a (e.symm i)) fun i => ha _
  refine ⟨s, by rcases hs with rfl | rfl <;> norm_num, h.trans_eq ?_⟩
  congr 2
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.symm.subtypeEquiv fun i => Iff.rfl)

variable {v}

/-- the determinant of two periods along the deformation, when they are parallel in the model -/
lemma det_ne {X Y : Fin 4 → ℤ} {z : ℤ × ℤ} {m n : ℤ}
    (hX : hol X (size4 w p h k) = ((m : ℝ) * z.1, (m : ℝ) * z.2))
    (hY : hol Y (size4 w p h k) = ((n : ℝ) * z.1, (n : ℝ) * z.2)) {u : Fin 4 → ℝ} :
    (ell z (fun i => m * Y i - n * X i) u ≠ 0 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), detF X Y (size4 w p h k) u t ≠ 0) ∧
    (0 < ell z (fun i => m * Y i - n * X i) u →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < detF X Y (size4 w p h k) u t) := by
  set ℓ := ell z (fun i => m * Y i - n * X i) u
  set c := (hol X u).1 * (hol Y u).2 - (hol X u).2 * (hol Y u).1
  have h1 : ∀ t, detF X Y (size4 w p h k) u t = t * (ℓ + t * c) := fun t => by
    rw [detF_eq hX hY]; ring
  have h2 : Tendsto (fun t : ℝ => ℓ + t * c) (𝓝[>] 0) (𝓝 ℓ) := by
    have h3 : Continuous fun t : ℝ => ℓ + t * c := by fun_prop
    have h4 := h3.tendsto 0
    rw [zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  constructor <;> intro h3
  · filter_upwards [h2.eventually_ne h3, self_mem_nhdsWithin] with t h4 h5
    rw [h1]; exact mul_ne_zero (ne_of_gt h5) h4
  · filter_upwards [h2.eventually (lt_mem_nhds h3), self_mem_nhdsWithin] with t h4 h5
    rw [h1]; exact mul_pos h5 h4

/-- one diagonal has one direction -/
lemma Dg.dt_eq {x : Fin 4 → ℝ} (hx : Pos4 x) {ζ ζ' : ℝ × ℝ} {d : (Fin 5 × Fin 5) × ℂ}
    (h0 : 0 < |d.2.re|) (h0' : 0 < |d.2.im|) (h1 : |d.2.re| * (m₂ x * ζ.2) =
        |d.2.im| * (m₁ x * ζ.1))
    (h2 : |d.2.re| * (m₂ x * ζ'.2) = |d.2.im| * (m₁ x * ζ'.1)) : dt ζ ζ' = 0 := by
  obtain ⟨g1, g2⟩ := hx.m_pos
  have h3 : |d.2.re| * |d.2.im| * (m₁ x * m₂ x) * dt ζ ζ' = 0 := by
    unfold dt
    linear_combination (|d.2.im| * m₁ x * ζ.1) * h2 - (|d.2.im| * m₁ x * ζ'.1) * h1
  exact (mul_eq_zero.1 h3).resolve_left (by positivity)

/-- (D) the absolute values of the coordinates of a direction -/
def ab (x : ℤ × ℤ) : ℤ × ℤ := (x.1.natAbs, x.2.natAbs)

/-- primitive directions of the same quadrant with proportional coordinates are equal -/
lemma prm_eq {x y : ℤ × ℤ} (hx : Prm x) (hy : Prm y) (hx0 : x.1 ≠ 0 ∧ x.2 ≠ 0)
    (hy0 : y.1 ≠ 0 ∧ y.2 ≠ 0) (hs : 0 < x.1 ↔ 0 < y.1)
    (h : (ab x).1 * (ab y).2 = (ab x).2 * (ab y).1) : x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  unfold ab at h
  dsimp only at hx0 hy0 hs h
  have hb : 0 < b := by rcases hx.2 with h3 | h3; exacts [h3, absurd h3.1 hx0.2]
  have hd : 0 < d := by rcases hy.2 with h3 | h3; exacts [h3, absurd h3.1 hy0.2]
  have h1 : a * d = b * c := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_pos hb, abs_of_pos hd] at h
    rcases lt_or_gt_of_ne hx0.1 with h2 | h2
    · have h3 : c < 0 := lt_of_le_of_ne (not_lt.1 fun h3 => absurd (hs.2 h3) (by omega)) hy0.1
      rw [abs_of_neg h2, abs_of_neg h3] at h
      linarith
    · rw [abs_of_pos h2, abs_of_pos (hs.1 h2)] at h
      exact h
  have h2 : b ∣ d := hx.1.symm.dvd_of_dvd_mul_left ⟨c, h1⟩
  have h3 : d ∣ b := hy.1.symm.dvd_of_dvd_mul_left ⟨a, by dsimp only; linarith⟩
  have h4 : b = d := Int.dvd_antisymm hb.le hd.le h2 h3
  subst h4
  have h5 : a = c := by
    have : b * a = b * c := by linarith
    exact mul_left_cancel₀ hb.ne' this
  rw [h5]

variable (v)

/-- the data of all directions -/
lemma exists_dir {L : ℝ} (x : Dr w p h k L) :
    Res v x.1.1.natAbs x.1.2.natAbs (lens (rp v x.1)) := by
  obtain ⟨⟨a, b⟩, hP, ⟨h1, h2⟩, -⟩ := x
  dsimp only at h1 h2 ⊢
  obtain ⟨l, hl, hd⟩ := rep_cusp (base v) hP
  have hb : 0 < b := by
    rcases hP.2 with h3 | h3
    · exact h3
    · exact absurd h3.1 h2
  refine exists_res v (Int.natAbs_pos.2 h1) (Int.natAbs_pos.2 h2) (lw := l) ?_ (isLens _) hl
  rw [hd]
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · right; ext <;> dsimp only <;> omega
  · left; ext <;> dsimp only <;> omega

/-- **the cylinders in the deformed table**: for some velocity `u` and all small `t > 0` the table
with the sizes `(w, p, h, k) + t u` has at least half as many diagonals of length below `L` as the
augmented count says -/
theorem exists_velocity (L : ℝ) : ∃ u : Fin 4 → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    augY (base v) (side w h k) L ≤ 2 * ((genDiag (pz (xt w p h k u t)) (Iio L)).ncard : ℝ) := by
  classical
  haveI := finite_Dr v L
  haveI hIC : Finite (IC v L) := Subtype.finite
  haveI hIP : Finite (IP v L) := Subtype.finite
  choose A B hAB K M U V hC hP hK hUV using fun x : Dr w p h k L => exists_dir v x
  -- the list
  let I := IC v L ⊕ IP v L
  let ix : I → Dr w p h k L := Sum.elim (fun q => q.1.1) fun q => q.1.1
  let cl : I → Fin 4 → ℤ := Sum.elim (fun q => K q.1.1 (.inl q.1.2)) fun q => K q.1.1 (.inr q.1.2)
  let mm : I → ℕ := Sum.elim (fun q => M q.1.1 (.inl q.1.2)) fun q => M q.1.1 (.inr q.1.2)
  choose m n hM hKU hPr using fun q : IP v L => (hP q.1.1 q.1.2).2
  have hol_cl : ∀ q : I, hol (cl q) (size4 w p h k) =
      (((mm q : ℤ) : ℝ) * (ab (ix q).1).1, ((mm q : ℤ) : ℝ) * (ab (ix q).1).2) := fun q => by
    rcases q with q | q
    · have := (hC q.1.1 q.1.2).2.hol (hAB _)
      simpa [cl, mm, ix, ab] using this
    · obtain ⟨h1, h2⟩ := (hPr q).hol (hAB _)
      change hol (K q.1.1 (.inr q.1.2)) _ = _
      have e : ((mm (.inr q) : ℤ) : ℝ) = m q + n q := by
        simp only [mm, Sum.elim_inr, hM q]; push_cast; ring
      rw [hKU q, hol_add, h1, h2, e, add_mul, add_mul]
      rfl
  have mm_pos : ∀ q : I, 0 < mm q := fun q => by
    rcases q with q | q
    · exact (hC q.1.1 q.1.2).2.1
    · simp only [mm, Sum.elim_inr, hM q]
      exact Nat.add_pos_left (hPr q).1 _
  have indep : ∀ p q : I, p ≠ q → ix p = ix q → ∀ α β : ℤ, α • cl p + β • cl q = 0 →
      α = 0 ∧ β = 0 := by
    rintro (⟨⟨x, i⟩, hi⟩ | ⟨⟨x, i⟩, hi⟩) (⟨⟨y, j⟩, hj⟩ | ⟨⟨y, j⟩, hj⟩) hne hxy <;>
      obtain rfl : x = y := hxy
    · exact hK x _ _ fun e => hne (by obtain rfl := Sum.inl.inj e; rfl)
    · exact hK x _ _ (by simp)
    · exact hK x _ _ (by simp)
    · exact hK x _ _ fun e => hne (by obtain rfl := Sum.inr.inj e; rfl)
  have ab_ne : ∀ x : Dr w p h k L, (ab x.1).1 ≠ 0 ∧ (ab x.1).2 ≠ 0 := fun x =>
    ⟨by simpa [ab] using x.2.2.1.1, by simpa [ab] using x.2.2.1.2⟩
  -- the velocity
  let T := {r : I × I // r.1 ≠ r.2 ∧ ix r.1 = ix r.2}
  let ℓ₁ : T → Module.Dual ℝ (Fin 4 → ℝ) := fun r => ell (ab (ix r.1.1).1)
    fun i => (mm r.1.1 : ℤ) * cl r.1.2 i - (mm r.1.2 : ℤ) * cl r.1.1 i
  let ℓ₂ : IP v L → Module.Dual ℝ (Fin 4 → ℝ) := fun q => ell (ab q.1.1.1)
    fun i => (m q : ℤ) * V q.1.1 q.1.2 i - (n q : ℤ) * U q.1.1 q.1.2 i
  have hℓ₁ : ∀ r, ℓ₁ r ≠ 0 := fun r => by
    refine ell_ne (ab_ne _).1 (ab_ne _).2 fun h0 => ?_
    have h1 := indep r.1.1 r.1.2 r.2.1 r.2.2 (-(mm r.1.2 : ℤ)) (mm r.1.1 : ℤ) (by
      funext i
      have := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith)
    have := mm_pos r.1.1
    omega
  have hℓ₂ : ∀ q, ℓ₂ q ≠ 0 := fun q => by
    refine ell_ne (ab_ne _).1 (ab_ne _).2 fun h0 => ?_
    have h1 := hUV q.1.1 q.1.2 (-(n q : ℤ)) (m q : ℤ) (by
      funext i
      have := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith)
    have := (hPr q).1
    omega
  obtain ⟨u₀, hu₀⟩ := exists_dual_ne (Sum.elim ℓ₁ ℓ₂) (by
    rintro (r | q); exacts [hℓ₁ r, hℓ₂ q])
  obtain ⟨s, hs, hhalf⟩ := exists_sign (fun q => ℓ₂ q u₀) fun q => hu₀ (.inr q)
  refine ⟨s • u₀, ?_⟩
  -- the good members of the list
  let Gd : I → Prop := Sum.elim (fun _ => True) fun q => 0 < s * ℓ₂ q u₀
  have hsn : (0 : ℝ) < √((h * w + k * p : ℕ) : ℝ) := Real.sqrt_pos.2 (by
    exact_mod_cast Nat.add_pos_left (Nat.mul_pos v.hh (v.hp.trans v.hpw)) _)
  have hx := tendsto_xt w p h k (s • u₀)
  have hlen : ∀ q : I, ∀ᶠ t in 𝓝[>] (0 : ℝ), len (xt w p h k (s • u₀) t)
      (hol (cl q) (xt w p h k (s • u₀) t)) < L := fun q => by
    have h1 := tendsto_len v hx (tendsto_hol hx (cl q))
    rw [hol_cl, len_size4 v _ _ _ (by positivity)] at h1
    refine h1.eventually (gt_mem_nhds ?_)
    have h2 : √((side w h k * ((ab (ix q).1).1 : ℝ)) ^ 2 +
        (((ab (ix q).1).2 : ℝ) / side w h k) ^ 2) = lenD (side w h k) (ix q).1 := by
      unfold lenD ab
      dsimp only
      push_cast
      simp only [mul_pow, div_pow, sq_abs]
    rw [h2, div_lt_iff₀ hsn]
    have h3 : lenD (side w h k) (ix q).1 < √((h * w + k * p : ℕ) : ℝ) * L / mm q := by
      rcases q with q | q
      · have := q.2; rwa [(hC q.1.1 q.1.2).1] at this
      · have := q.2; rwa [(hP q.1.1 q.1.2).1] at this
    have h4 := (lt_div_iff₀ (by exact_mod_cast mm_pos q)).1 h3
    rw [Int.cast_natCast]
    linarith
  have E1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q : I, Gd q →
      Dg (xt w p h k (s • u₀) t) (hol (cl q) (xt w p h k (s • u₀) t)) L := by
    rw [Filter.eventually_all]
    rintro (q | q)
    · filter_upwards [(hC q.1.1 q.1.2).2.persists (hAB _) (s • u₀), hlen (.inl q)] with t h1 h2 _
      exact h1 L h2
    · by_cases hg : 0 < s * ℓ₂ q u₀
      · obtain ⟨h1, h2⟩ := (hPr q).hol (hAB _)
        have h3 := (det_ne (z := ab q.1.1.1) (m := m q) (n := n q) (u := s • u₀)
          (by rw [h1]; simp [ab]) (by rw [h2]; simp [ab])).2 (by
            change 0 < ℓ₂ q (s • u₀)
            rwa [map_smul, smul_eq_mul])
        filter_upwards [h3, (hPr q).opens (hAB _) (s • u₀), hlen (.inr q)] with t h4 h5 h6 _
        have h7 : cl (.inr q) = U q.1.1 q.1.2 + V q.1.1 q.1.2 := hKU q
        rw [h7] at h6 ⊢
        exact h5 h4 L h6
      · exact Eventually.of_forall fun t h1 => absurd h1 hg
  have E2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i q : I, i ≠ q → (0 < (ix i).1.1 ↔ 0 < (ix q).1.1) →
      dt (hol (cl i) (xt w p h k (s • u₀) t)) (hol (cl q) (xt w p h k (s • u₀) t)) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro q
    by_cases hne : i ≠ q
    · by_cases hs' : 0 < (ix i).1.1 ↔ 0 < (ix q).1.1
      · by_cases hxy : ix i = ix q
        · have h1 := (det_ne (u := s • u₀) (hol_cl i) (by rw [hxy]; exact hol_cl q)).1 (by
            change ℓ₁ ⟨(i, q), hne, hxy⟩ (s • u₀) ≠ 0
            rw [map_smul, smul_eq_mul]
            exact mul_ne_zero hs (hu₀ (.inl ⟨(i, q), hne, hxy⟩)))
          filter_upwards [h1] with t h2 _ _
          exact h2
        · have k1 := tendsto_hol hx (cl i)
          have k2 := tendsto_hol hx (cl q)
          rw [hol_cl] at k1 k2
          have k3 := (((continuous_fst.tendsto _).comp k1).mul
            ((continuous_snd.tendsto _).comp k2)).sub (((continuous_snd.tendsto _).comp k1).mul
            ((continuous_fst.tendsto _).comp k2))
          have h2 : (ab (ix i).1).1 * (ab (ix q).1).2 - (ab (ix i).1).2 * (ab (ix q).1).1 ≠ 0 :=
            fun h2 => hxy (Subtype.ext (prm_eq (ix i).2.1 (ix q).2.1 (ix i).2.2.1 (ix q).2.2.1 hs'
              (sub_eq_zero.1 h2)))
          have h3 : ((((ab (ix i).1).1 * (ab (ix q).1).2 - (ab (ix i).1).2 * (ab (ix q).1).1 : ℤ)) :
              ℝ) ≠ 0 := by exact_mod_cast h2
          have h4 : ((mm i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (mm_pos i).ne'
          have h5 : ((mm q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (mm_pos q).ne'
          have h6 := k3.eventually_ne (b₂ := 0) (by
            have := mul_ne_zero (mul_ne_zero h4 h5) h3
            intro h7
            apply this
            push_cast
            dsimp only at h7
            linear_combination h7)
          filter_upwards [h6] with t h7 _ _
          exact h7
      · exact Eventually.of_forall fun _ _ h => absurd h hs'
    · exact Eventually.of_forall fun _ h => absurd h hne
  filter_upwards [E1, E2, eventually_pos4 v (s • u₀)] with t h1 h2 h3
  -- the count, quadrant by quadrant
  have hfin : (genDiag (pz (xt w p h k (s • u₀) t)) (Iio L)).Finite :=
    ((lDiagInputs _ h3.pz_mem).finite_genDiag_Iic L).subset (genDiag_mono Iio_subset_Iic_self)
  haveI := hfin.to_subtype
  have key : ∀ P : Prop, Nat.card {q : I // Gd q ∧ (0 < (ix q).1.1 ↔ P)} ≤
      (genDiag (pz (xt w p h k (s • u₀) t)) (Iio L)).ncard := fun P => by
    choose d hd using fun q : {q : I // Gd q ∧ (0 < (ix q).1.1 ↔ P)} => h1 q.1 q.2.1
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective (fun q => ⟨d q, (hd q).1⟩) fun q q' h4 => ?_
    have h5 : d q = d q' := congrArg Subtype.val h4
    by_contra hne
    obtain ⟨-, g1, g2, g3⟩ := hd q
    obtain ⟨-, -, -, g3'⟩ := hd q'
    rw [← h5] at g3'
    exact h2 q.1 q'.1 (fun h => hne (Subtype.ext h)) (q.2.2.trans q'.2.2.symm)
      (Dg.dt_eq h3 g1 g2 g3 g3')
  have h4 : Nat.card {q : I // Gd q} ≤ Nat.card {q : I // Gd q ∧ (0 < (ix q).1.1 ↔ True)} +
      Nat.card {q : I // Gd q ∧ (0 < (ix q).1.1 ↔ False)} := by
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_injective (fun q => if hq : 0 < (ix q.1).1.1 then
      .inl ⟨q.1, q.2, by simpa using hq⟩ else .inr ⟨q.1, q.2, by simpa using hq⟩) fun q q' h5 => ?_
    dsimp only at h5
    split_ifs at h5
    · have h6 := Sum.inl.inj h5
      exact Subtype.ext (congrArg (fun z => z.1) h6)
    · have h6 := Sum.inr.inj h5
      exact Subtype.ext (congrArg (fun z => z.1) h6)
  have h5 : Nat.card {q : I // Gd q} = Nat.card (IC v L) +
      Nat.card {q : IP v L // 0 < s * ℓ₂ q u₀} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.subtypeSum.trans
      ((Equiv.subtypeUnivEquiv fun _ => trivial).sumCongr (Equiv.refl _)))
  have h6 := key True
  have h7 := key False
  rw [augY_eq_nat, numCyl_eq, numPair_eq]
  have h8 : (Nat.card (IC v L) : ℝ) + Nat.card {q : IP v L // 0 < s * ℓ₂ q u₀} ≤
      2 * ((genDiag (pz (xt w p h k (s • u₀) t)) (Iio L)).ncard : ℝ) := by
    exact_mod_cast (by omega : Nat.card (IC v L) + Nat.card {q : IP v L // 0 < s * ℓ₂ q u₀} ≤
      2 * (genDiag (pz (xt w p h k (s • u₀) t)) (Iio L)).ncard)
  linarith

end Birth

/-- **Lemma 15.4 (birth of cylinders)** (tex 5711–5761), without input: tables arbitrarily close to
a reduced integer model realize at least its augmented count in actual nonaxial cylinders of length
strictly below `L` -/
theorem lemma154 : Lemma154 lDiagInputs IsModelR aug := by
  rintro n z0 O ⟨⟨w, p, h, k⟩, H, -, -⟩ L ε hε
  have v : Valid w p h k := H.v
  obtain ⟨u, hu⟩ := exists_velocity v L
  have h1 := (tendsto_pathF v u).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨t, h2, h3, h4⟩ := (hu.and ((eventually_pos4 v u).and h1)).exists
  refine ⟨pz (xt w p h k u t), h3.pz_mem, ?_, ?_⟩
  · have e : z0 = ((p : ℝ) / w, (h : ℝ) / (h + k)) := H.hz
    rw [e]; exact h4
  · rw [aug_eq H, (lDiagInputs _ h3.pz_mem).card_genCyl bddAbove_Iio]
    push_cast
    exact h2

end Sq

/-! ## The inputs of Section 15 that are left -/

/-- **the inputs of Theorems 1.8 and 1.9 that are left**: two theorems of other papers -/
structure LShape.Inputs₄ : Prop where
  /-- McMullen's classification, "distinguished by" (tex 5967–5969): two primitive orbits of the
  same odd degree `n ≥ 5` with the same number of integral Weierstrass points are equal -/
  hMcD : McMullenDistinct Sq.data Sq.wp
  /-- Veech's lattice orbit formula ([Le06, Lemma 2 and its proof]; tex 5782–5787) -/
  hV : Sq.VeechFormula

/-- the open excess of Theorem 15.1 from the two cited theorems -/
theorem LShape.Inputs₄.open_excess (H : LShape.Inputs₄) : Table.LShape_open_excessStatement :=
  open_excess_of_lemma154 H.hMcD H.hV Sq.lemma154

/-- **Theorem 1.8** from the two cited theorems and [AEZ16, Theorem 1.7 (ii)] (axiom) -/
theorem theorem_1_8_of_inputs₄ (H : LShape.Inputs₄) :
    ∃ a b : ℝ, Liouville a ∧ Liouville b ∧
      0 < a - 3 / 8 ∧ a - 3 / 8 < 2 ^ (-44 : ℤ) ∧ 0 < b - 5 / 16 ∧ b - 5 / 16 < 2 ^ (-44 : ℤ) ∧
      (∀ C, Tendsto (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2) atTop (𝓝 C) →
        C = 5 / (4 * π)) ∧
      (∃ᶠ m : ℕ in atTop,
        ((Table.LShape a b).N ((2 : ℝ) ^ m) : ℝ) > (5 / (4 * π) + 1 / m) * 4 ^ m) ∧
      ¬ ∃ C δ : ℝ, 0 < δ ∧ (fun R => ((Table.LShape a b).N R : ℝ) - C * R ^ 2) =O[atTop]
        (fun R => R ^ (2 - δ)) :=
  Table.LShape_noPowerSaving lshape_diagonals₀ H.open_excess

/-- **Theorem 1.9 (i)** from the two cited theorems and [AEZ16, Theorem 1.7 (ii)] (axiom) -/
theorem theorem_1_9_i_of_inputs₄ (H : LShape.Inputs₄) (ρ : ℝ → ℝ)
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
      ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R) :=
  Table.LShape_noPrescribedRate lshape_diagonals₀ H.open_excess ρ hρ hρ0

/-- **Theorem 1.9 (ii)** from the two cited theorems and [AEZ16, Theorem 1.7 (ii)] (axiom) -/
theorem noPrescribedRate_surfaces_of_inputs₄ (H : LShape.Inputs₄) :
    PolySystem.noPrescribedRate_surfacesStatement :=
  noPrescribedRate_surfaces_of_table (theorem_1_9_i_of_inputs₄ H) (lShapeUnfolds lShapeHalfCount)

end RationalBilliards
