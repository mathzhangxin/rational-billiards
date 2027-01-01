/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma52
import RationalBilliards.Statements.Sec05_Lemma55_56_FullKernel

/-!
# Lemma 5.2 (Shear bound) for the whole relative bundle

The whole relative bundle has the fibre `H¹(S, Σ; ℝ)`; its kernel is `K_all`, the relative classes
of the functions on the zeros.  In the harmonic splitting at a center `p` a class has the
coordinates `(v, z)`, `v` its absolute class and `z ∈ K_all` the difference from the harmonic
representative of `v` (tex 1641-1646).  `K_all` carries any Euclidean norm (`KallCoord`).

* `Setting.shearFull`, `Setting.shearFull_transport`: the shear `C(b, Z)` and "the transport is
  triangular, `(v, z) ↦ (A v, z + C v)`" (tex 1645-1648);
* `Setting.eq_5_1_full` (tex 1653-1657): the shear bound (5.1);
* `Setting.lemma_5_2_compact_full` (tex 1658-1659), `Setting.lemma_5_2_bounded_full` (tex
  1659-1660), `Setting.lemma_5_2_tails_full` (tex 1660-1662): the three consequences.

`Statements/Sec05_Lemma52.lean` has the same for the tangent bundle and its kernel `K`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {R : ℕ} (c : S.KallCoord R)

/-- (D) the shear `C(b, Z)` of the harmonic splitting of the whole relative bundle at the center `p`
above `Z` (tex 1645-1648), with values in `K_all ≅ ℝ^R` -/
noncomputable def shearFull (b : SL(2, ℝ)) (p : S.I.G.Mt) : Matrix (Fin R) (Fin S.I.G.V.N) ℝ :=
  FullKernel.hAll c.pA S.harmR p - FullKernel.hAll c.pA S.harmR (b • p)

/-- (D) the harmonic norm of the whole relative bundle at `p`, of the class with harmonic
coordinates `(v, z)`: "Hodge norms in absolute cohomology and independent Euclidean norms on the
labelled kernel" (tex 1636-1638) -/
noncomputable def fullN (p : S.I.G.Mt) (v : Fin S.I.G.V.N → ℝ) (z : Fin R → ℝ) : ℝ :=
  √(S.hodgeN p v ^ 2 + eucl z ^ 2)

/-- **the transport is `(v, z) ↦ (v, z + C v)`** (tex 1645-1648): a class of `H¹(S, Σ; ℝ)` with
absolute class `v` and kernel component `k` at `p` has the same absolute class and the kernel
component `k'` with coordinate `z + C(b, p) v` at `b p`.  (In the marked cover flat transport is the
identity, also on absolute classes.) -/
theorem shearFull_transport (b : SL(2, ℝ)) (p : S.I.G.Mt) (v : Fin S.I.G.V.N → ℝ)
    {k : Fin (abelianPeriodDim g m) → ℝ} (hk : k ∈ S.Kall) : ∃ k' ∈ S.Kall,
      S.harmR p v + k = S.harmR (b • p) v + k' ∧ c.pA k' = c.pA k + shearFull c b p *ᵥ v := by
  refine ⟨k + (S.harmR p v - S.harmR (b • p) v), S.Kall.add_mem hk (S.harmR_sub_mem _ _ _),
    by abel, ?_⟩
  rw [map_add, shearFull, Matrix.sub_mulVec, FullKernel.hAll_mulVec, FullKernel.hAll_mulVec,
    map_sub]

/-- **(5.1)** (Lemma 5.2 (Shear bound), tex 1653-1657): there is one constant `C` such that for all
`b ∈ SL(2, ℝ)` and all points `Z` (centers `p`),
`‖C(b, Z)‖ ≤ C ‖b‖ (r_Z⁻¹ + r_{bZ}⁻¹) r_{bZ}⁻¹`, for the Hodge norm on `𝒱_a` at `Z` and a fixed
Euclidean norm on `K_all`; `‖b‖` is the sum of the absolute values of the entries. -/
theorem eq_5_1_full : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : SL(2, ℝ)) (p : S.I.G.Mt) (a : Fin S.I.G.V.N → ℝ),
    eucl (shearFull c b p *ᵥ a) ≤
      C * entrySum b.val * ((S.rZ p)⁻¹ + (S.rZ (b • p))⁻¹) * (S.rZ (b • p))⁻¹ * S.hodgeN p a := by
  obtain ⟨Cs, hCs⟩ := FullKernel.shear_all S.per c.pA S.harmR S.harmR_eq
  refine ⟨|Cs|, abs_nonneg _, fun b p a => ?_⟩
  have h1 := S.rZ_pos p
  have h2 := S.rZ_pos (b • p)
  have h := hCs b p a
  have hq : 0 ≤ a ⬝ᵥ (S.I.G.hodgeG p *ᵥ a) := by
    have := S.I.G.quad_hodgeG_nonneg p (S.I.G.V.incl a)
    rwa [S.I.G.quad_incl] at this
  have hE := entrySum_nonneg b.val
  set r₁ := S.rZ p
  set r₂ := S.rZ (b • p)
  have hN : 0 ≤ S.hodgeN p a := Real.sqrt_nonneg _
  have h3 : eucl (shearFull c b p *ᵥ a) * (r₁ * r₂ ^ 2) ≤
      |Cs| * entrySum b.val * (r₁ + r₂) * S.hodgeN p a := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (eucl_nonneg _) (by positivity))
      (mul_nonneg (by positivity) hN) two_ne_zero).1 ?_
    have e1 : (|Cs| * entrySum b.val * (r₁ + r₂) * S.hodgeN p a) ^ 2 =
        (Cs * entrySum b.val * (r₁ + r₂)) ^ 2 * (a ⬝ᵥ (S.I.G.hodgeG p *ᵥ a)) := by
      have e2 : S.hodgeN p a ^ 2 = a ⬝ᵥ (S.I.G.hodgeG p *ᵥ a) := Real.sq_sqrt hq
      rw [← e2]
      calc _ = |Cs| ^ 2 * (entrySum b.val * (r₁ + r₂) * S.hodgeN p a) ^ 2 := by ring
        _ = _ := by rw [sq_abs]; ring
    rw [e1, mul_pow, eucl_sq]
    exact h
  have h4 : 0 < r₁ * r₂ ^ 2 := by positivity
  rw [← le_div_iff₀ h4] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Lemma 5.2, bounded elements** (tex 1659-1660): "for bounded `g` the norm of `C` is
`O(r_Z^{-2})`" -/
theorem lemma_5_2_bounded_full (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : SL(2, ℝ), entrySum b.val ≤ B →
    entrySum (b⁻¹).val ≤ B → ∀ (p : S.I.G.Mt) (a : Fin S.I.G.V.N → ℝ),
      eucl (shearFull c b p *ᵥ a) ≤ C * ((S.rZ p) ^ 2)⁻¹ * S.hodgeN p a := by
  obtain ⟨C, hC, h⟩ := eq_5_1_full c
  set Q := max 1 B
  have hQ : 1 ≤ Q := le_max_left _ _
  refine ⟨C * Q * (1 + Q) * Q, by positivity, fun b hb hb' p a => (h b p a).trans ?_⟩
  have h1 := S.rZ_pos p
  have h2 := S.rZ_pos (b • p)
  have h3 : S.rZ p ≤ Q * S.rZ (b • p) := (S.rZ_smul_ge b p).trans
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl hb') h2.le)
  have h4 : (S.rZ (b • p))⁻¹ ≤ Q * (S.rZ p)⁻¹ := by
    rw [inv_eq_one_div, div_le_iff₀ h2]
    calc (1 : ℝ) = S.rZ p * (S.rZ p)⁻¹ := (mul_inv_cancel₀ h1.ne').symm
      _ ≤ Q * S.rZ (b • p) * (S.rZ p)⁻¹ := by gcongr
      _ = _ := by ring
  have h5 : entrySum b.val ≤ Q := hb.trans (le_max_right _ _)
  have h6 : 0 ≤ S.hodgeN p a := Real.sqrt_nonneg _
  have h7 := entrySum_nonneg b.val
  calc _ ≤ C * Q * ((S.rZ p)⁻¹ + Q * (S.rZ p)⁻¹) * (Q * (S.rZ p)⁻¹) * S.hodgeN p a := by gcongr
    _ = _ := by rw [← inv_pow]; ring

/-- **Lemma 5.2, compact endpoints** (tex 1658-1659): "between two compact sets the whole relative
transport and its inverse for diagonal time `±h` are `O(e^h)`".  `L` is a compact subset of the
marked cover.  If a center `p` and `γ a_{±t} p`, `t ≥ 0`, `γ` a deck transformation, are in `L`,
then the transport `(v, z) ↦ (v, z + C v)` of the whole relative bundle from `p` to `a_{±t} p`
(`shearFull_transport`) has norm at most `C e^t` in the harmonic norms at the two points, and so has
its inverse. -/
theorem lemma_5_2_compact_full {L : Set S.I.G.Mt} (hL : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ = t ∨ σ = -t → ∀ p ∈ L, ∀ γ : S.I.G.Γ,
      γ • SL2.aSL σ • p ∈ L → ∀ (v : Fin S.I.G.V.N → ℝ) (z : Fin R → ℝ),
        fullN (SL2.aSL σ • p) v (z + shearFull c (SL2.aSL σ) p *ᵥ v) ≤
          C * Real.exp t * fullN p v z ∧
        fullN p v z ≤ C * Real.exp t *
          fullN (SL2.aSL σ • p) v (z + shearFull c (SL2.aSL σ) p *ᵥ v) := by
  obtain ⟨Cs, hCs0, hCs⟩ := eq_5_1_full c
  obtain ⟨r, hr, hrL⟩ := Sat11Com.sysLB S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic (S.I.G.pr '' L)
    (hL.image S.I.G.pr_cont) (by rintro _ ⟨p, -, rfl⟩; exact S.I.G.pr_mem p)
  have hrad : ∀ p ∈ L, r ≤ S.rZ p := fun p hp => hrL _ ⟨p, hp, rfl⟩
  set D := Cs * 2 * (2 * r⁻¹) * r⁻¹ with hD
  have hD0 : 0 ≤ D := by positivity
  -- one direction, for points of bounded radius
  have key : ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ = t ∨ σ = -t → ∀ p : S.I.G.Mt, r ≤ S.rZ p →
      r ≤ S.rZ (SL2.aSL σ • p) → ∀ (v : Fin S.I.G.V.N → ℝ) (z : Fin R → ℝ),
        fullN (SL2.aSL σ • p) v (z + shearFull c (SL2.aSL σ) p *ᵥ v) ≤
          (2 + D) * Real.exp t * fullN p v z := by
    intro t ht σ hσ p hp hp' v z
    have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hN : 0 ≤ S.hodgeN p v := Real.sqrt_nonneg _
    have hz := eucl_nonneg z
    have hle1 : S.hodgeN p v ≤ fullN p v z :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (eucl z)])
    have hle2 : eucl z ≤ fullN p v z :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (S.hodgeN p v)])
    have habs : |σ| = t := by
      rcases hσ with rfl | rfl
      · exact abs_of_nonneg ht
      · rw [abs_neg, abs_of_nonneg ht]
    have h1 : S.hodgeN (SL2.aSL σ • p) v ≤ Real.exp t * S.hodgeN p v := by
      have h := S.I.G.forni σ p (S.I.G.V.incl v)
      rw [S.I.G.quad_incl, S.I.G.quad_incl, habs] at h
      rw [hodgeN, hodgeN, show Real.exp t = √(Real.exp (2 * t)) by
        rw [← Real.sqrt_sq (Real.exp_pos t).le, ← Real.exp_natCast_mul]; norm_num,
        ← Real.sqrt_mul (Real.exp_pos _).le]
      exact Real.sqrt_le_sqrt h
    have h2 : entrySum (SL2.aSL σ).val ≤ 2 * Real.exp t := by
      have e : entrySum (SL2.aSL σ).val = Real.exp σ + Real.exp (-σ) := by
        simp [entrySum, SL2.aSL, SL2.a, Fin.sum_univ_two]
      have h3 : Real.exp σ ≤ Real.exp t := Real.exp_le_exp.2 (habs ▸ le_abs_self σ)
      have h4 : Real.exp (-σ) ≤ Real.exp t := Real.exp_le_exp.2 (habs ▸ neg_le_abs σ)
      rw [e]; linarith
    have h3 : eucl (shearFull c (SL2.aSL σ) p *ᵥ v) ≤ D * Real.exp t * S.hodgeN p v := by
      refine (hCs _ p v).trans ?_
      have i1 : (S.rZ p)⁻¹ ≤ r⁻¹ := inv_anti₀ hr hp
      have i2 : (S.rZ (SL2.aSL σ • p))⁻¹ ≤ r⁻¹ := inv_anti₀ hr hp'
      have i3 : 0 ≤ (S.rZ (SL2.aSL σ • p))⁻¹ := inv_nonneg.2 (S.rZ_pos _).le
      have i4 : 0 ≤ (S.rZ p)⁻¹ := inv_nonneg.2 (S.rZ_pos _).le
      have i5 := entrySum_nonneg (SL2.aSL σ).val
      calc _ ≤ Cs * (2 * Real.exp t) * (r⁻¹ + r⁻¹) * r⁻¹ * S.hodgeN p v := by gcongr
        _ = _ := by rw [hD]; ring
    have h4 : eucl (z + shearFull c (SL2.aSL σ) p *ᵥ v) ≤
        eucl z + D * Real.exp t * S.hodgeN p v := (Sat11Mix.eucl_add_le' _ _).trans (by linarith)
    have hf : 0 ≤ fullN p v z := Real.sqrt_nonneg _
    have h5 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → √(x ^ 2 + y ^ 2) ≤ x + y := fun x y hx hy =>
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg hx hy]⟩
    refine (h5 (S.hodgeN (SL2.aSL σ • p) v) _ (Real.sqrt_nonneg _) (eucl_nonneg _)).trans ?_
    have h6 : Real.exp t * S.hodgeN p v ≤ Real.exp t * fullN p v z := by gcongr
    have h7 : D * Real.exp t * S.hodgeN p v ≤ D * Real.exp t * fullN p v z := by gcongr
    have h8 : eucl z ≤ Real.exp t * fullN p v z :=
      hle2.trans (le_mul_of_one_le_left hf hexp)
    linarith
  refine ⟨2 + D, by positivity, fun t ht σ hσ p hp γ hγ v z => ?_⟩
  have hp' : r ≤ S.rZ (SL2.aSL σ • p) := by
    have := hrad _ hγ
    rwa [rZ, S.I.G.pr_deck] at this
  refine ⟨key t ht σ hσ p (hrad p hp) hp' v z, ?_⟩
  have e : SL2.aSL (-σ) • SL2.aSL σ • p = p := by
    rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have h := key t ht (-σ) (hσ.symm.imp (fun h => by rw [h, neg_neg]) (fun h => by rw [h]))
    (SL2.aSL σ • p) hp' (by rw [e]; exact hrad p hp) v (z + shearFull c (SL2.aSL σ) p *ᵥ v)
  have e2 : z + shearFull c (SL2.aSL σ) p *ᵥ v +
      shearFull c (SL2.aSL (-σ)) (SL2.aSL σ • p) *ᵥ v = z := by
    rw [shearFull, shearFull, e, add_assoc, ← Matrix.add_mulVec]
    simp
  rwa [e2, e] at h

/-- the entries of the one-step transports on `𝓑 = π⁻¹ B`, backward and forward, are bounded by the
shear of the step -/
private theorem step_le_full : ∃ K : ℝ, 1 ≤ K ∧ ∀ Z : unitAreaLocus S.P.A,
    entrySum ((relFull c).M (SL2.aSL (-1)) Z) ≤
      K * (1 + entrySum ((relFull c).C (SL2.aSL (-1)) Z)) ∧
    entrySum ((relFull c).M (SL2.aSL 1) (SL2.aSL (-1) • Z)) ≤
      K * (1 + entrySum ((relFull c).C (SL2.aSL (-1)) Z)) := by
  set Q := relFull c
  have hext : ∀ (P : Matrix (Fin (S.I.G.V.N - 2)) (Fin (S.I.G.V.N - 2)) ℝ)
      (Q : Matrix (Fin R) (Fin (S.I.G.V.N - 2)) ℝ),
      entrySum (extMat P Q) = entrySum P + entrySum Q + R := by
    intro P Q
    have h1 : ∀ i : Fin R, ∑ j : Fin R,
        |(1 : Matrix (Fin R) (Fin R) ℝ) i j| = 1 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, abs_zero])
        (fun h => absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, abs_one]
    simp only [entrySum, Fin.sum_univ_add, extMat_castAdd_castAdd, extMat_castAdd_natAdd,
      extMat_natAdd_castAdd, extMat_natAdd_natAdd, abs_zero, Finset.sum_const_zero,
      Finset.sum_add_distrib, h1]
    simp [add_assoc]
  set D : ℝ := entrySum S.I.G.V.Jb
  have hD : 0 ≤ D := entrySum_nonneg _
  set E : ℝ := ∑ _i : Fin (S.I.G.V.N - 2), ∑ _j : Fin (S.I.G.V.N - 2), (3 : ℝ)
  have hE : 0 ≤ E := by positivity
  have hr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  refine ⟨1 + E + D * E * D + R, by
    have : 0 ≤ D * E * D := by positivity
    linarith, fun Z => ?_⟩
  have hA : entrySum (Q.A (SL2.aSL (-1)) Z) ≤ E :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => S.I.G.abs_balCocycle_aSL_le Z i j
  have hC := entrySum_nonneg (Q.C (SL2.aSL (-1)) Z)
  have hDE : 0 ≤ D * E * D := by positivity
  -- the forward step
  have e1 : SL2.aSL 1 * SL2.aSL (-1) = 1 := by
    rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
  set A := Q.A (SL2.aSL (-1)) Z
  set A' := Q.A (SL2.aSL 1) (SL2.aSL (-1) • Z)
  have hAA : A' * A = 1 := by rw [← Q.A_mul, e1, Q.A_one]
  have hAA' : A * A' = 1 := mul_eq_one_comm.1 hAA
  have hA' : A' = Q.Jᵀ * Aᵀ * Q.J := by
    have h1 : Q.Jᵀ * Aᵀ * Q.J * A = 1 := by
      calc Q.Jᵀ * Aᵀ * Q.J * A = Q.Jᵀ * (Aᵀ * Q.J * A) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Q.A_symp, Q.J_orth]
    calc A' = (Q.Jᵀ * Aᵀ * Q.J * A) * A' := by rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hAA', Matrix.mul_one]
  have hA'le : entrySum A' ≤ D * E * D := by
    rw [hA']
    refine (entrySum_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((entrySum_mul_le _ _).trans ?_) hD)
    rw [RelPrefix58.entrySum_transpose, RelPrefix58.entrySum_transpose]
    exact mul_le_mul_of_nonneg_left hA hD
  have hC' : Q.C (SL2.aSL 1) (SL2.aSL (-1) • Z) = -(Q.C (SL2.aSL (-1)) Z * A') := by
    have h1 := Q.C_mul (SL2.aSL 1) (SL2.aSL (-1)) Z
    rw [e1, Q.C_one] at h1
    have h2 : Q.C (SL2.aSL 1) (SL2.aSL (-1) • Z) * A = -Q.C (SL2.aSL (-1)) Z :=
      eq_neg_of_add_eq_zero_left h1.symm
    rw [← Matrix.neg_mul, ← h2, Matrix.mul_assoc, hAA', Matrix.mul_one]
  have hneg : ∀ Q : Matrix (Fin R) (Fin (S.I.G.V.N - 2)) ℝ,
      entrySum (-Q) = entrySum Q := fun Q => by simp [entrySum]
  constructor
  · rw [RelCocycle.M, hext]
    nlinarith [mul_nonneg hE hC, mul_nonneg hDE hC, mul_nonneg hr hC]
  · rw [RelCocycle.M, hext, hC', hneg]
    have h3 := (entrySum_mul_le (Q.C (SL2.aSL (-1)) Z) A').trans
      (mul_le_mul_of_nonneg_left hA'le hC)
    nlinarith [mul_nonneg hE hC, mul_nonneg hDE hC, mul_nonneg hr hC]

/-- **Lemma 5.2, exponential tails** (tex 1660–1662): "the one-step logarithmic norms and inverse
logarithmic norms have uniform exponential tails under the measures `ρ_s`".  `ν` satisfies the
hypotheses of Theorem 1.10 and `ν_s = (a_{-s})_* ν` for **real** `s ≥ 0`.  There are `C` and `c > 0`
such that for all `s ≥ 0` and `t ≥ 0`, for the transport `T` from `Z` to `a_{-1} Z` on the preimage
of `B` in the whole relative bundle,
`ν_s{log ‖T‖ > t} ≤ C e^{-ct}` and `ν_s{log ‖T⁻¹‖ > t} ≤ C e^{-ct}`.  The norm is the sum of the
entries in orthonormal coordinates of the harmonic norm.  (On the tautological plane, the rest of
the relative bundle, `T` is multiplication of the rows by `e^{±1}`.) -/
theorem lemma_5_2_tails_full {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t →
      (ν.map fun y => SL2.aSL (-s) • y) {Z | t <
        Real.log (entrySum ((relFull c).M (SL2.aSL (-1)) Z))} ≤
          ENNReal.ofReal (C * Real.exp (-c' * t)) ∧
      (ν.map fun y => SL2.aSL (-s) • y) {Z | t <
        Real.log (entrySum ((relFull c).M (SL2.aSL 1) (SL2.aSL (-1) • Z)))} ≤
          ENNReal.ofReal (C * Real.exp (-c' * t)) := by
  have := h.prob
  obtain ⟨C₁, c', hc, H⟩ := h.stepTails_full c
  obtain ⟨K, hK, hstep⟩ := step_le_full c
  have hK0 : 0 < K := by linarith
  refine ⟨max C₁ 1 * Real.exp (c' * Real.log K), c', hc, fun s hs t ht => ?_⟩
  set ρ := ν.map fun y : unitAreaLocus S.P.A => SL2.aSL (-s) • y with hρdef
  have hcl : backwardClass ν ρ := ⟨s, hs, rfl⟩
  have hp : IsProbabilityMeasure ρ := backwardClass_prob measurable_smul_unitArea ν hcl
  have key : ∀ F : unitAreaLocus S.P.A → ℝ, (∀ Z, 0 ≤ F Z) →
      (∀ Z, F Z ≤ K * (1 + entrySum ((relFull c).C (SL2.aSL (-1)) Z))) →
      ρ {Z | t < Real.log (F Z)} ≤
        ENNReal.ofReal (max C₁ 1 * Real.exp (c' * Real.log K) * Real.exp (-c' * t)) := by
    intro F hF0 hF
    rw [mul_assoc, ← Real.exp_add]
    rcases lt_or_ge t (Real.log K) with htK | htK
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 1 ≤ Real.exp (c' * Real.log K + -c' * t) := Real.one_le_exp (by nlinarith)
      nlinarith [le_max_right C₁ 1]
    · have h1 := H ρ hcl (t - Real.log K) (by linarith)
      have hsub : {Z | t < Real.log (F Z)} ⊆ {Z | t - Real.log K <
          Real.log (1 + entrySum ((relFull c).C (SL2.aSL (-1)) Z))} := by
        intro Z hZ
        have hZ' : t < Real.log (F Z) := hZ
        have hC := entrySum_nonneg ((relFull c).C (SL2.aSL (-1)) Z)
        have hF1 : 0 < F Z := by
          refine lt_of_le_of_ne (hF0 Z) fun h0 => ?_
          rw [← h0, Real.log_zero] at hZ'
          linarith
        have h2 := Real.log_le_log hF1 (hF Z)
        rw [Real.log_mul hK0.ne' (by positivity)] at h2
        exact (show t - Real.log K <
          Real.log (1 + entrySum ((relFull c).C (SL2.aSL (-1)) Z)) by linarith)
      refine (measure_mono hsub).trans ?_
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
      rw [show -c' * (t - Real.log K) = c' * Real.log K + -c' * t by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact ⟨key _ (fun _ => entrySum_nonneg _) fun Z => (hstep Z).1,
    key _ (fun _ => entrySum_nonneg _) fun Z => (hstep Z).2⟩

end Setting

end Sat21
end RationalBilliards
