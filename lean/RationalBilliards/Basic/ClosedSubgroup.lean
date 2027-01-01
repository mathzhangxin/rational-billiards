/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The closed subgroup theorem for matrix groups

The paper uses the closed subgroup theorem (Cartan, von Neumann) in the form: "the ray stabilizer
is a closed subgroup; by the closed subgroup theorem it suffices to show that its Lie algebra has
zero value at the center".  Mathlib does not have this theorem; this file proves the part that is
needed, for closed subgroups of `GL_n(ℝ)`.

A set `G` of real `n × n` matrices is a *closed matrix group* if it contains `1`, is closed under
products, consists of invertible matrices with inverses in `G`, and is sequentially closed in
`GL_n(ℝ)`.  Its Lie algebra is `lieSet G = {X | ∀ t, exp (t • X) ∈ G}`.

## Main results

The statements about matrices use only the standard topology of matrices (no norm).

## Idea of the proof

* `mem_lieAux_of_tendsto` (key lemma): if `X_k → 0`, `X_k ≠ 0`, `exp X_k ∈ G` and
  `X_k / ‖X_k‖ → Y`, then `Y` is in the Lie algebra: with `m_k = ⌊t / ‖X_k‖⌋` one has
  `m_k X_k → t Y` and `exp (m_k X_k) = (exp X_k) ^ m_k ∈ G`.
* `add_mem_lieAux`: `exp` has strict derivative `id` at `0`, so it has a local inverse `log`
  with derivative `id` at `1`; the curve `Z t = log (exp (t X) exp (t Y))` has derivative `X + Y`
  at `0`, and the key lemma applies to `Z t`, `t → 0⁺`.
* `exists_nhds_subset_exp_lieAux`: let `P` be a linear projection onto the Lie algebra.  The map
  `Φ W = exp (P W) exp (W - P W)` has strict derivative `id` at `0`, hence is a local
  homeomorphism there.  No small nonzero `S ∈ ker P` has `exp S ∈ G`: otherwise, by compactness
  of the unit sphere (an ultrafilter argument), the key lemma would give a unit vector in the
  Lie algebra and in `ker P`.  So if `g = Φ W ∈ G` is close to `1`, then
  `exp (W - P W) = exp (-P W) g ∈ G` forces `W = P W`, and `g = exp (P W)`.
-/

open Filter Topology NormedSpace

namespace RationalBilliards

namespace ClosedSubgroup

section Abstract

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A subset of a real Banach algebra which is a group under multiplication and is closed in the
group of units. -/
structure IsClosedGroup (G : Set A) : Prop where
  one_mem : 1 ∈ G
  mul_mem : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G
  inv_mem : ∀ g ∈ G, ∃ h ∈ G, h * g = 1
  closed : ∀ g ∈ closure G, IsUnit g → g ∈ G

/-- The Lie algebra of a set `G` in a Banach algebra: the elements all of whose exponentials lie
in `G`. -/
def lieAux (G : Set A) : Set A := {X | ∀ t : ℝ, exp (t • X) ∈ G}

private theorem exp_cont : Continuous (exp : A → A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact exp_continuous

private theorem exp_neg_mul (X : A) : exp (-X) * exp X = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [← exp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel, exp_zero]

private theorem exp_unit (X : A) : IsUnit (exp X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact isUnit_exp X

private theorem exp_natCast_smul (m : ℕ) (X : A) : exp ((m : ℝ) • X) = exp X ^ m := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [Nat.cast_smul_eq_nsmul, exp_nsmul]

variable {G : Set A}

private theorem exp_intCast_smul_mem (hG : IsClosedGroup G) {X : A} (hX : exp X ∈ G) (m : ℤ) :
    exp ((m : ℝ) • X) ∈ G := by
  have hpow : ∀ k : ℕ, exp ((k : ℝ) • X) ∈ G := by
    intro k
    rw [exp_natCast_smul]
    induction k with
    | zero => rw [pow_zero]; exact hG.one_mem
    | succ k ih => rw [pow_succ]; exact hG.mul_mem _ ih _ hX
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [Int.cast_natCast]; exact hpow k
  · obtain ⟨h, hh, hhg⟩ := hG.inv_mem _ (hpow k)
    have : h = exp (-((k : ℝ) • X)) :=
      (exp_unit ((k : ℝ) • X)).mul_left_inj.1 (hhg.trans (exp_neg_mul _).symm)
    rw [Int.cast_neg, Int.cast_natCast, neg_smul, ← this]
    exact hh

/-- **Key lemma.** If `X k → 0`, `X k ≠ 0`, `exp (X k) ∈ G` and the directions `X k / ‖X k‖`
converge to `Y`, then `Y` is in the Lie algebra of `G`. -/
theorem mem_lieAux_of_tendsto (hG : IsClosedGroup G) {ι : Type*} {l : Filter ι} [l.NeBot]
    {X : ι → A} {Y : A} (h0 : Tendsto X l (𝓝 0)) (hne : ∀ᶠ k in l, X k ≠ 0)
    (hmem : ∀ᶠ k in l, exp (X k) ∈ G) (hY : Tendsto (fun k => ‖X k‖⁻¹ • X k) l (𝓝 Y)) :
    Y ∈ lieAux G := by
  intro t
  have hnorm : Tendsto (fun k => ‖X k‖) l (𝓝 0) := by simpa using h0.norm
  have hm : Tendsto (fun k => ((⌊t / ‖X k‖⌋ : ℤ) : ℝ) * ‖X k‖) l (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hnorm
    filter_upwards [hne] with k hk
    have hpos : 0 < ‖X k‖ := norm_pos_iff.2 hk
    rw [Real.dist_eq, abs_le]
    have h1 := Int.floor_le (t / ‖X k‖)
    have h2 := Int.lt_floor_add_one (t / ‖X k‖)
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    constructor <;> nlinarith
  have hlim : Tendsto (fun k => exp (((⌊t / ‖X k‖⌋ : ℤ) : ℝ) • X k)) l (𝓝 (exp (t • Y))) := by
    refine (exp_cont.tendsto _).comp ?_
    refine (hm.smul hY).congr' ?_
    filter_upwards [hne] with k hk
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hk), mul_one]
  refine hG.closed _ (mem_closure_of_tendsto hlim ?_) (exp_unit _)
  filter_upwards [hmem] with k hk using exp_intCast_smul_mem hG hk _

omit [CompleteSpace A] in
/-- `lieAux G` is closed under multiplication by real scalars. -/
theorem smul_mem_lieAux {X : A} (hX : X ∈ lieAux G) (c : ℝ) : c • X ∈ lieAux G := fun t => by
  rw [smul_smul]; exact hX _

omit [CompleteSpace A] in
/-- `0` is in the Lie algebra of a closed group. -/
theorem zero_mem_lieAux (hG : IsClosedGroup G) : (0 : A) ∈ lieAux G := fun t => by
  rw [smul_zero, exp_zero]; exact hG.one_mem

/-- The Lie algebra of a closed group is closed under addition. -/
theorem add_mem_lieAux (hG : IsClosedGroup G) {X Y : A} (hX : X ∈ lieAux G)
    (hY : Y ∈ lieAux G) : X + Y ∈ lieAux G := by
  by_cases hXY : X + Y = 0
  · rw [hXY]; exact zero_mem_lieAux hG
  -- a local inverse `log` of `exp`
  have hexp : HasStrictFDerivAt (exp : A → A)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  obtain ⟨log, hlog⟩ : ∃ log : A → A, log = hexp.localInverse exp _ 0 := ⟨_, rfl⟩
  have hlogd : HasFDerivAt log (ContinuousLinearMap.id ℝ A) 1 := by
    have h := hexp.to_localInverse.hasFDerivAt
    rw [exp_zero, ← hlog] at h
    exact h
  have hlog1 : log 1 = 0 := by
    have h := hexp.localInverse_apply_image
    rwa [exp_zero, ← hlog] at h
  have hright : ∀ᶠ y in 𝓝 (1 : A), exp (log y) = y := by
    have h := hexp.eventually_right_inverse
    rwa [exp_zero, ← hlog] at h
  -- the curve `c t = exp (t X) exp (t Y)` and `Z = log ∘ c`
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → A, c = fun t => exp (t • X) * exp (t • Y) := ⟨_, rfl⟩
  have hc0 : c 0 = 1 := by simp [hcdef, exp_zero]
  have hc : HasDerivAt c (X + Y) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => exp (t • X)) (exp ((0 : ℝ) • X) * X) 0 :=
      hasDerivAt_exp_smul_const X 0
    have h2 : HasDerivAt (fun t : ℝ => exp (t • Y)) (exp ((0 : ℝ) • Y) * Y) 0 :=
      hasDerivAt_exp_smul_const Y 0
    have h := h1.mul h2
    simp only [zero_smul, exp_zero, one_mul, mul_one] at h
    rw [hcdef]
    exact h
  have hZ : HasDerivAt (fun t => log (c t)) (X + Y) 0 := by
    have hlogd' : HasFDerivAt log (ContinuousLinearMap.id ℝ A) (c 0) := by rw [hc0]; exact hlogd
    exact hlogd'.comp_hasDerivAt 0 hc
  have hW : Tendsto (fun t : ℝ => t⁻¹ • log (c t)) (𝓝[>] 0) (𝓝 (X + Y)) := by
    have h := hZ.tendsto_slope_zero_right
    simpa [hc0, hlog1] using h
  have key : ‖X + Y‖⁻¹ • (X + Y) ∈ lieAux G := by
    refine mem_lieAux_of_tendsto hG (l := 𝓝[>] (0 : ℝ)) (X := fun t => log (c t)) ?_ ?_ ?_ ?_
    · have h : Tendsto (fun t : ℝ => t • (t⁻¹ • log (c t))) (𝓝[>] 0) (𝓝 ((0 : ℝ) • (X + Y))) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul hW
      rw [zero_smul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
    · filter_upwards [hW.eventually_ne hXY] with t ht h0
      exact ht (by rw [h0, smul_zero])
    · have hcont : Tendsto c (𝓝[>] 0) (𝓝 1) := by
        have h := hc.continuousAt.tendsto
        rw [hc0] at h
        exact tendsto_nhdsWithin_of_tendsto_nhds h
      filter_upwards [hcont.eventually hright] with t ht
      rw [ht, hcdef]
      exact hG.mul_mem _ (hX t) _ (hY t)
    · have h : Tendsto (fun t : ℝ => ‖t⁻¹ • log (c t)‖⁻¹ • (t⁻¹ • log (c t))) (𝓝[>] 0)
          (𝓝 (‖X + Y‖⁻¹ • (X + Y))) := (hW.norm.inv₀ (norm_ne_zero_iff.2 hXY)).smul hW
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht'.le, smul_smul, mul_inv, inv_inv,
        mul_comm t, mul_assoc, mul_inv_cancel₀ ht'.ne', mul_one]
  have h := smul_mem_lieAux key ‖X + Y‖
  rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hXY), one_smul] at h

/-- **Closed subgroup theorem**, abstract form: every element of a closed group `G` in a
finite-dimensional real Banach algebra that is close enough to `1` is the exponential of an
element of the Lie algebra of `G`. -/
theorem exists_nhds_subset_exp_lieAux [FiniteDimensional ℝ A] (hG : IsClosedGroup G) :
    ∃ U ∈ 𝓝 (1 : A), ∀ g ∈ G ∩ U, ∃ X ∈ lieAux G, exp X = g := by
  -- the Lie algebra as a subspace, and a linear projection `P` onto it
  let 𝔤 : Submodule ℝ A :=
    { carrier := lieAux G
      add_mem' := add_mem_lieAux hG
      zero_mem' := zero_mem_lieAux hG
      smul_mem' := fun c _ hX => smul_mem_lieAux hX c }
  obtain ⟨p, hp⟩ := 𝔤.subtype.exists_leftInverse_of_injective 𝔤.ker_subtype
  obtain ⟨P, hPdef⟩ : ∃ P : A →L[ℝ] A, P = LinearMap.toContinuousLinearMap (𝔤.subtype ∘ₗ p) :=
    ⟨_, rfl⟩
  have hPmem : ∀ W, P W ∈ lieAux G := fun W => by rw [hPdef]; exact (p W).2
  have hPid : ∀ a ∈ lieAux G, P a = a := fun a ha => by
    have h := LinearMap.congr_fun hp (⟨a, ha⟩ : 𝔤)
    rw [hPdef]
    exact congrArg Subtype.val h
  -- `Φ W = exp (P W) * exp (W - P W)` is a local homeomorphism at `0`
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : A → A, Φ = fun W => exp (P W) * exp (W - P W) := ⟨_, rfl⟩
  have hΦ0 : Φ 0 = 1 := by simp [hΦdef, exp_zero]
  have hΦ : HasStrictFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 := by
    have hexp : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
    have h1 : HasStrictFDerivAt (fun W => exp (P W)) ((1 : A →L[ℝ] A).comp P) 0 := by
      have hexp' : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (P 0) := by
        rw [map_zero]; exact hexp
      exact hexp'.comp 0 P.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun W => exp (W - P W))
        ((1 : A →L[ℝ] A).comp (ContinuousLinearMap.id ℝ A - P)) 0 := by
      have hexp' : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A)
          ((ContinuousLinearMap.id ℝ A - P) 0) := by
        rw [map_zero]; exact hexp
      exact hexp'.comp 0 (ContinuousLinearMap.id ℝ A - P).hasStrictFDerivAt
    have h := h1.mul' h2
    rw [hΦdef]
    convert h using 1
    ext v
    simp [exp_zero]
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : A → A, Ψ = hΦ.localInverse Φ _ 0 := ⟨_, rfl⟩
  have hΨ : Tendsto Ψ (𝓝 1) (𝓝 0) := by
    have h := hΦ.localInverse_tendsto
    rwa [hΦ0, ← hΨdef] at h
  have hright : ∀ᶠ g in 𝓝 (1 : A), Φ (Ψ g) = g := by
    have h := hΦ.eventually_right_inverse
    rwa [hΦ0, ← hΨdef] at h
  -- no small nonzero element of the complement `ker P` exponentiates into `G`
  have hD : ∀ᶠ S in 𝓝 (0 : A), P S = 0 → exp S ∈ G → S = 0 := by
    by_contra hcon
    obtain ⟨B, hBdef⟩ : ∃ B : Set A, B = {S | ¬(P S = 0 → exp S ∈ G → S = 0)} := ⟨_, rfl⟩
    have hfr : ∃ᶠ S in 𝓝 (0 : A), S ∈ B := by rw [hBdef]; exact not_eventually.1 hcon
    have hne : (𝓝 (0 : A) ⊓ 𝓟 B).NeBot := frequently_mem_iff_neBot.1 hfr
    obtain ⟨f, hf⟩ : ∃ f : Ultrafilter A, (f : Filter A) ≤ 𝓝 (0 : A) ⊓ 𝓟 B :=
      ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
    have hB : ∀ᶠ S in (f : Filter A), P S = 0 ∧ exp S ∈ G ∧ S ≠ 0 := by
      have h : ∀ᶠ S in (f : Filter A), S ∈ B := hf (mem_inf_of_right (mem_principal_self B))
      filter_upwards [h] with S hS
      rw [hBdef] at hS
      have hS' : ¬(P S = 0 → exp S ∈ G → S = 0) := hS
      push Not at hS'
      exact hS'
    have h0 : Tendsto (fun S : A => S) (f : Filter A) (𝓝 0) := hf.trans inf_le_left
    have hsph : ∀ᶠ S in (f : Filter A), ‖S‖⁻¹ • S ∈ Metric.sphere (0 : A) 1 := by
      filter_upwards [hB] with S hS
      simp [norm_smul, hS.2.2]
    obtain ⟨Y, hYs, hY⟩ := (isCompact_sphere (0 : A) 1).ultrafilter_le_nhds
      (f.map fun S => ‖S‖⁻¹ • S) (le_principal_iff.2 hsph)
    have hY' : Tendsto (fun S : A => ‖S‖⁻¹ • S) (f : Filter A) (𝓝 Y) := hY
    have hYlie : Y ∈ lieAux G :=
      mem_lieAux_of_tendsto hG h0 (hB.mono fun S hS => hS.2.2) (hB.mono fun S hS => hS.2.1) hY'
    have hPY : P Y = 0 := by
      have h : Tendsto (fun S : A => P (‖S‖⁻¹ • S)) (f : Filter A) (𝓝 (P Y)) :=
        (P.continuous.tendsto _).comp hY'
      refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
      filter_upwards [hB] with S hS
      rw [map_smul, hS.1, smul_zero]
    have hY0 : Y = 0 := by rw [← hPid Y hYlie, hPY]
    rw [hY0] at hYs
    simp at hYs
  have hS : Tendsto (fun g => Ψ g - P (Ψ g)) (𝓝 (1 : A)) (𝓝 0) := by
    have h := hΨ.sub ((P.continuous.tendsto 0).comp hΨ)
    simpa using h
  refine ⟨{g | Φ (Ψ g) = g ∧
    (P (Ψ g - P (Ψ g)) = 0 → exp (Ψ g - P (Ψ g)) ∈ G → Ψ g - P (Ψ g) = 0)},
    hright.and (hS.eventually hD), ?_⟩
  rintro g ⟨hg, hgΦ, hgD⟩
  obtain ⟨W, hW⟩ : ∃ W : A, W = Ψ g := ⟨_, rfl⟩
  rw [← hW] at hgΦ hgD
  rw [hΦdef] at hgΦ
  have hgΦ' : exp (P W) * exp (W - P W) = g := hgΦ
  have hX := hPmem W
  have hPS : P (W - P W) = 0 := by rw [map_sub, hPid _ hX, sub_self]
  have hSG : exp (W - P W) ∈ G := by
    have h : exp (W - P W) = exp (-(P W)) * g := by
      rw [← hgΦ', ← mul_assoc, exp_neg_mul, one_mul]
    rw [h]
    refine hG.mul_mem _ ?_ _ hg
    have h' := hX (-1)
    rwa [neg_one_smul] at h'
  refine ⟨P W, hX, ?_⟩
  rw [← hgΦ', hgD hPS hSG, exp_zero, mul_one]

end Abstract

end ClosedSubgroup

open ClosedSubgroup Matrix

variable {n : ℕ}

end RationalBilliards
