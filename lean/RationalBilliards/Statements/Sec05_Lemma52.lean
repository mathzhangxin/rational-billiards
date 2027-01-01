/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec02_Lemma23
import RationalBilliards.Statements.Sec05_Proposition53_Lemma56
import RationalBilliards.Sec05_Flags.TransportBetweenCompacts
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Strata.SystoleDistortion

/-!
# Lemma 5.2 (Shear bound) for the points of a stratum

* `Setting.eq_5_1` (tex 1653–1658): the shear bound (5.1);
* `Setting.lemma_5_2_compact`: "between two compact sets the … transport and its inverse for
  diagonal time `±h` are `O(e^h)`", on the tangent bundle;
* `Setting.lemma_5_2_bounded`: "for bounded `g` the norm of `C` is `O(r_Z^{-2})`";
* `Setting.lemma_5_2_tails`: "the one-step logarithmic norms and inverse logarithmic norms have
  uniform exponential tails under the measures `ρ_s`".

Here the kernel coordinate is in the kernel `K` of the tangent bundle, as in the `J` norm.  The same
statements for the whole relative bundle are in `Statements/Sec05_Lemma52_FullKernel.lean`.

The proof uses the linear distortion of the systole under any element of `SL(2, ℝ)`
(`sys_le_smul`).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

/-! ### The systole under a linear map -/

section Systole

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- every saddle connection of `b x` comes from one of `x` which is at most `‖b⁻¹‖₁` times longer,
`‖·‖₁` the sum of the absolute values of the entries -/
private theorem exists_length_le_smul (𝔐 : SurfaceModel g κ A) (b : SL(2, ℝ)) (x : X) {ℓ : ℝ}
    (hℓ : ℓ ∈ saddleLengths (𝔐.α (b • x))) :
    ∃ ℓ' ∈ saddleLengths (𝔐.α x), ℓ' ≤ entrySum (b⁻¹).val * ℓ := by
  obtain ⟨γ, c, hγ, rfl⟩ := hℓ
  obtain ⟨f, hf⟩ := 𝔐.spec.2.2.1 b⁻¹ (b • x)
  rw [inv_smul_smul] at hf
  have hu : IsUnit (b⁻¹).val.det := by rw [(b⁻¹).2]; exact isUnit_one
  have hs := hγ.affine hf hu
  refine ⟨_, ⟨_, _, hs, rfl⟩, ?_⟩
  set B := (b⁻¹).val
  have hre := Complex.abs_re_le_norm c
  have him := Complex.abs_im_le_norm c
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |B 0 0 * c.re + B 0 1 * c.im| ≤ (|B 0 0| + |B 0 1|) * ‖c‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    gcongr
  have h2 : |B 1 0 * c.re + B 1 1 * c.im| ≤ (|B 1 0| + |B 1 1|) * ‖c‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    gcongr
  simp only [entrySum, Fin.sum_univ_two]
  calc _ ≤ (|B 0 0| + |B 0 1|) * ‖c‖ + (|B 1 0| + |B 1 1|) * ‖c‖ := add_le_add h1 h2
    _ = _ := by ring

/-- **linear distortion of the systole**: `sys x ≤ ‖b⁻¹‖₁ sys (b x)` for every `b ∈ SL(2, ℝ)` -/
theorem sys_le_smul (𝔐 : SurfaceModel g κ A) (b : SL(2, ℝ)) (x : X) :
    𝔐.sys x ≤ entrySum (b⁻¹).val * 𝔐.sys (b • x) := by
  have hbdd : ∀ y : X, BddBelow (saddleLengths (𝔐.α y)) := fun y =>
    ⟨0, by rintro ℓ ⟨γ, c, -, rfl⟩; exact norm_nonneg c⟩
  have hE : 0 ≤ entrySum (b⁻¹).val := entrySum_nonneg _
  rcases (saddleLengths (𝔐.α (b • x))).eq_empty_or_nonempty with he | hne
  · have hx : saddleLengths (𝔐.α x) = ∅ := by
      by_contra h
      obtain ⟨ℓ, hℓ⟩ := ne_empty_iff_nonempty.1 h
      have h1 : b⁻¹ • b • x = x := inv_smul_smul _ _
      rw [← h1] at hℓ
      obtain ⟨ℓ', hℓ', -⟩ := exists_length_le_smul 𝔐 b⁻¹ _ hℓ
      rw [he] at hℓ'
      exact hℓ'
    simp [SurfaceModel.sys, systole, he, hx]
  · have h0 : ∀ ℓ ∈ saddleLengths (𝔐.α (b • x)), 𝔐.sys x ≤ entrySum (b⁻¹).val * ℓ := fun ℓ hℓ => by
      obtain ⟨ℓ', hℓ', hle⟩ := exists_length_le_smul 𝔐 b x hℓ
      exact (csInf_le (hbdd x) hℓ').trans hle
    rcases hE.eq_or_lt with hE0 | hE0
    · obtain ⟨ℓ, hℓ⟩ := hne
      have := h0 ℓ hℓ
      rw [← hE0, zero_mul] at this ⊢
      exact this
    · rw [← div_le_iff₀' hE0]
      exact le_csInf hne fun ℓ hℓ => (div_le_iff₀' hE0).2 (h0 ℓ hℓ)

end Systole

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) `r_Z = min(1, sys Z) / 100` (tex 1653) at a center `p` of the marked cover -/
noncomputable abbrev rZ (p : S.I.G.Mt) : ℝ := rsys S.P.𝔐 (S.I.G.pr p)

/-- (D) the shear `C(b, Z)` of the harmonic splitting (tex 1641–1646) at the center `p` above `Z`:
the transport along `b` maps the vector with harmonic coordinates `(v, z)` at `p` to the one with
coordinates `(v, z + C v)` at `b p`, `C(b, p) = H(p) - H(b p)`, `H = hs` the matrix of the harmonic
splitting `𝒱_a → V` (in the marked cover the absolute transport is the identity; see
`Cover.transport_harmonic`).  The kernel coordinate is in `K`, as in the `J` norm of Section 5.3. -/
noncomputable def shearC (b : SL(2, ℝ)) (p : S.I.G.Mt) :
    Matrix (Fin S.I.G.V.r) (Fin S.I.G.V.N) ℝ := S.I.G.hs p - S.I.G.hs (b • p)

/-- (D) the Hodge norm of an absolute class at the center `p` -/
noncomputable def hodgeN (p : S.I.G.Mt) (a : Fin S.I.G.V.N → ℝ) : ℝ :=
  √(a ⬝ᵥ (S.I.G.hodgeG p *ᵥ a))

/-- the systole is positive on the orbit closure -/
theorem rZ_pos (p : S.I.G.Mt) : 0 < S.rZ p := by
  obtain ⟨c, hc, h⟩ := Sat11Com.sysLB S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic {S.I.G.pr p}
    isCompact_singleton (singleton_subset_iff.2 (S.I.G.pr_mem p))
  exact hc.trans_le (h _ rfl)

/-- **(5.1)** (Lemma 5.2 (Shear bound), tex 1653–1658): there is one constant `C` such that for all
`b ∈ SL(2, ℝ)` and all points `Z` (centers `p`),
`‖C(b, Z)‖ ≤ C ‖b‖ (r_Z⁻¹ + r_{bZ}⁻¹) r_{bZ}⁻¹`, for the Hodge norm on `𝒱_a` at `Z` and a fixed
Euclidean norm on the kernel; `‖b‖` is the sum of the absolute values of the entries.

Difference from the paper: the kernel coordinate is `pr_K C`, `K` the kernel of the tangent bundle
`V`, not `C` with values in the whole relative kernel, for which see `Setting.eq_5_1_full`
(`Statements/Sec05_Lemma52_FullKernel.lean`). -/
theorem eq_5_1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : SL(2, ℝ)) (p : S.I.G.Mt) (a : Fin S.I.G.V.N → ℝ),
    eucl (S.shearC b p *ᵥ a) ≤
      C * entrySum b.val * ((S.rZ p)⁻¹ + (S.rZ (b • p))⁻¹) * (S.rZ (b • p))⁻¹ * S.hodgeN p a := by
  obtain ⟨Cs, hCs⟩ := S.I.shear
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
  have h3 : eucl (S.shearC b p *ᵥ a) * (r₁ * r₂ ^ 2) ≤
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

/-- **Lemma 5.2, compact endpoints** (tex 1658–1659): "between two compact sets the whole relative
transport and its inverse for diagonal time `±h` are `O(e^h)`".  `L` is a compact subset of the
marked cover.  If a center `z` and `γ a_{±t} z`, `t ≥ 0`, `γ` a deck transformation, are in `L`,
then the transport of `V` from `z` to `a_{±t} z`, which is the identity in the marked cover, has
norm at most `C e^t` in the harmonic norms at the two points, and so has its inverse.

Difference from the paper: as in `eq_5_1` the kernel coordinate of the harmonic norm is in `K`.  For
the whole relative bundle, with the coordinate in the whole relative kernel, see
`Setting.lemma_5_2_compact_full` (`Statements/Sec05_Lemma52_FullKernel.lean`). -/
theorem lemma_5_2_compact {L : Set S.I.G.Mt} (hL : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ = t ∨ σ = -t → ∀ z ∈ L, ∀ γ : S.I.G.Γ,
      γ • SL2.aSL σ • z ∈ L → ∀ v : Fin S.I.G.V.dV → ℝ,
        √(S.I.G.harmQ (SL2.aSL σ • z) v) ≤ C * Real.exp t * √(S.I.G.harmQ z v) ∧
        √(S.I.G.harmQ z v) ≤ C * Real.exp t * √(S.I.G.harmQ (SL2.aSL σ • z) v) := by
  have hlb := Sat11Com.sysLB S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic
  obtain ⟨C₁, hC₁, h₁⟩ := Sat9Box.exists_growth hlb S.I.G S.I.shear hL hL
  obtain ⟨C₂, hC₂, h₂⟩ := Sat11Com.exists_growth_neg hlb S.I.G S.I.shear hL hL
  obtain ⟨C₃, hC₃, h₃⟩ := S.I.G.harmQ_comparable_on_compact L hL
  -- both directions at once
  have key : ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ = t ∨ σ = -t → ∀ z ∈ L, ∀ γ : S.I.G.Γ,
      γ • SL2.aSL σ • z ∈ L → ∀ v : Fin S.I.G.V.dV → ℝ,
        S.I.G.harmQ (SL2.aSL σ • z) v ≤
          (C₁ + C₂) * C₃ * Real.exp (2 * t) * S.I.G.harmQ z v := by
    intro t ht σ hσ z hz γ hγ v
    have h4 := (h₃ z hz v).1
    have h5 : S.I.G.harmQ (SL2.aSL σ • z) v ≤ (C₁ + C₂) * Real.exp (2 * t) * ‖v‖ ^ 2 := by
      rcases hσ with rfl | rfl
      · refine (h₁ z hz _ ht γ hγ v).trans ?_
        gcongr; linarith
      · refine (h₂ z hz _ ht γ hγ v).trans ?_
        gcongr; linarith
    refine h5.trans ?_
    calc _ ≤ (C₁ + C₂) * Real.exp (2 * t) * (C₃ * S.I.G.harmQ z v) := by gcongr
      _ = _ := by ring
  have hsq : ∀ t : ℝ, Real.exp t = √(Real.exp (2 * t)) := fun t => by
    rw [← Real.sqrt_sq (Real.exp_pos t).le, ← Real.exp_natCast_mul]; norm_num
  have hroot : ∀ (t a b : ℝ), 0 ≤ b → a ≤ (C₁ + C₂) * C₃ * Real.exp (2 * t) * b →
      √a ≤ √((C₁ + C₂) * C₃) * Real.exp t * √b := by
    intro t a b hb hab
    rw [hsq, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hab
  refine ⟨√((C₁ + C₂) * C₃), by positivity, fun t ht σ hσ z hz γ hγ v => ⟨?_, ?_⟩⟩
  · exact hroot t _ _ (S.I.G.harmQ_nonneg _ _) (key t ht σ hσ z hz γ hγ v)
  · refine hroot t _ _ (S.I.G.harmQ_nonneg _ _) ?_
    -- the inverse is the transport from `γ a_σ z` for the time `-σ`
    have e : SL2.aSL (-σ) • γ • SL2.aSL σ • z = γ • z := by
      rw [S.I.G.deck_comm, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
    have h5 := key t ht (-σ) (hσ.symm.imp (fun h => by rw [h, neg_neg]) (fun h => by rw [h]))
      _ hγ γ⁻¹ (by rw [e, inv_smul_smul]; exact hz) (S.I.G.ρ γ v)
    rwa [e, S.I.G.harmQ_deck, S.I.G.harmQ_deck] at h5

/-- comparison of the radii `r_Z` at two points of a bounded orbit segment -/
theorem rZ_smul_ge (b : SL(2, ℝ)) (p : S.I.G.Mt) :
    S.rZ p ≤ max 1 (entrySum (b⁻¹).val) * S.rZ (b • p) := by
  have h := sys_le_smul S.P.𝔐 b (S.I.G.pr p : S.P.X)
  have h0 := S.P.𝔐.sys_nonneg (b • (S.I.G.pr p : S.P.X))
  change min 1 _ / 100 ≤ _ * (min 1 (S.P.𝔐.sys ((S.I.G.pr (b • p) : unitAreaLocus S.P.A) : S.P.X))
    / 100)
  rw [S.I.G.pr_smul, show ((b • S.I.G.pr p : unitAreaLocus S.P.A) : S.P.X) =
    b • (S.I.G.pr p : S.P.X) from rfl]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans (le_max_left _ _)), mul_one]
  exact min_le_min (le_max_left _ _) (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0))

/-- **Lemma 5.2, bounded elements** (tex 1659–1660): "for bounded `g` the norm of `C` is
`O(r_Z^{-2})`": for every bound `R` there is `C` such that for all `b` with `‖b‖, ‖b⁻¹‖ ≤ R` and all
points `Z`, `‖C(b, Z)‖ ≤ C r_Z⁻²` -/
theorem lemma_5_2_bounded (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : SL(2, ℝ), entrySum b.val ≤ R →
    entrySum (b⁻¹).val ≤ R → ∀ (p : S.I.G.Mt) (a : Fin S.I.G.V.N → ℝ),
      eucl (S.shearC b p *ᵥ a) ≤ C * ((S.rZ p) ^ 2)⁻¹ * S.hodgeN p a := by
  obtain ⟨C, hC, h⟩ := S.eq_5_1
  set Q := max 1 R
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

/-- the entries of the one-step transports on `𝓑 = π⁻¹ B`, backward and forward, are bounded by the
shear of the step -/
private theorem step_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ Z : unitAreaLocus S.P.A,
    entrySum (S.I.G.relCocycle.M (SL2.aSL (-1)) Z) ≤
      K * (1 + entrySum (S.I.G.relCocycle.C (SL2.aSL (-1)) Z)) ∧
    entrySum (S.I.G.relCocycle.M (SL2.aSL 1) (SL2.aSL (-1) • Z)) ≤
      K * (1 + entrySum (S.I.G.relCocycle.C (SL2.aSL (-1)) Z)) := by
  set R := S.I.G.relCocycle
  have hext : ∀ (P : Matrix (Fin (S.I.G.V.N - 2)) (Fin (S.I.G.V.N - 2)) ℝ)
      (Q : Matrix (Fin S.I.G.V.r) (Fin (S.I.G.V.N - 2)) ℝ),
      entrySum (extMat P Q) = entrySum P + entrySum Q + S.I.G.V.r := by
    intro P Q
    have h1 : ∀ i : Fin S.I.G.V.r, ∑ j : Fin S.I.G.V.r,
        |(1 : Matrix (Fin S.I.G.V.r) (Fin S.I.G.V.r) ℝ) i j| = 1 := fun i => by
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
  have hr : (0 : ℝ) ≤ S.I.G.V.r := Nat.cast_nonneg _
  refine ⟨1 + E + D * E * D + S.I.G.V.r, by
    have : 0 ≤ D * E * D := by positivity
    linarith, fun Z => ?_⟩
  have hA : entrySum (R.A (SL2.aSL (-1)) Z) ≤ E :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => S.I.G.abs_balCocycle_aSL_le Z i j
  have hC := entrySum_nonneg (R.C (SL2.aSL (-1)) Z)
  have hDE : 0 ≤ D * E * D := by positivity
  -- the forward step
  have e1 : SL2.aSL 1 * SL2.aSL (-1) = 1 := by
    rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
  set A := R.A (SL2.aSL (-1)) Z
  set A' := R.A (SL2.aSL 1) (SL2.aSL (-1) • Z)
  have hAA : A' * A = 1 := by rw [← R.A_mul, e1, R.A_one]
  have hAA' : A * A' = 1 := mul_eq_one_comm.1 hAA
  have hA' : A' = R.Jᵀ * Aᵀ * R.J := by
    have h1 : R.Jᵀ * Aᵀ * R.J * A = 1 := by
      calc R.Jᵀ * Aᵀ * R.J * A = R.Jᵀ * (Aᵀ * R.J * A) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [R.A_symp, R.J_orth]
    calc A' = (R.Jᵀ * Aᵀ * R.J * A) * A' := by rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hAA', Matrix.mul_one]
  have hA'le : entrySum A' ≤ D * E * D := by
    rw [hA']
    refine (entrySum_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((entrySum_mul_le _ _).trans ?_) hD)
    rw [RelPrefix58.entrySum_transpose, RelPrefix58.entrySum_transpose]
    exact mul_le_mul_of_nonneg_left hA hD
  have hC' : R.C (SL2.aSL 1) (SL2.aSL (-1) • Z) = -(R.C (SL2.aSL (-1)) Z * A') := by
    have h1 := R.C_mul (SL2.aSL 1) (SL2.aSL (-1)) Z
    rw [e1, R.C_one] at h1
    have h2 : R.C (SL2.aSL 1) (SL2.aSL (-1) • Z) * A = -R.C (SL2.aSL (-1)) Z :=
      eq_neg_of_add_eq_zero_left h1.symm
    rw [← Matrix.neg_mul, ← h2, Matrix.mul_assoc, hAA', Matrix.mul_one]
  have hneg : ∀ Q : Matrix (Fin S.I.G.V.r) (Fin (S.I.G.V.N - 2)) ℝ,
      entrySum (-Q) = entrySum Q := fun Q => by simp [entrySum]
  constructor
  · rw [RelCocycle.M, hext]
    nlinarith [mul_nonneg hE hC, mul_nonneg hDE hC, mul_nonneg hr hC]
  · rw [RelCocycle.M, hext, hC', hneg]
    have h3 := (entrySum_mul_le (R.C (SL2.aSL (-1)) Z) A').trans
      (mul_le_mul_of_nonneg_left hA'le hC)
    nlinarith [mul_nonneg hE hC, mul_nonneg hDE hC, mul_nonneg hr hC]

/-- **Lemma 5.2, exponential tails** (tex 1660–1662): "the one-step logarithmic norms and inverse
logarithmic norms have uniform exponential tails under the measures `ρ_s`".  `ν` satisfies the
hypotheses of Theorem 1.10 and `ν_s = (a_{-s})_* ν` for **real** `s ≥ 0`.  There are `C` and `c > 0`
such that for all `s ≥ 0` and `t ≥ 0`, for the transport `T` of `𝓑 = π⁻¹ B` from `Z` to `a_{-1} Z`,
`ν_s{log ‖T‖ > t} ≤ C e^{-ct}` and `ν_s{log ‖T⁻¹‖ > t} ≤ C e^{-ct}`.  The norm is the sum of the
entries in orthonormal coordinates of the `J` norm.  (On the tautological plane, the rest of the
relative bundle, `T` is multiplication of the rows by `e^{±1}`.) -/
theorem lemma_5_2_tails {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) :
    ∃ C c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t →
      (ν.map fun y => SL2.aSL (-s) • y) {Z | t <
        Real.log (entrySum (S.I.G.relCocycle.M (SL2.aSL (-1)) Z))} ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) ∧
      (ν.map fun y => SL2.aSL (-s) • y) {Z | t <
        Real.log (entrySum (S.I.G.relCocycle.M (SL2.aSL 1) (SL2.aSL (-1) • Z)))} ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) := by
  have := S.coverFacts
  have := h.prob
  obtain ⟨M, hM, hMs⟩ := BackwardMoments.sysmoment S.hg S.hκ S.P.𝔐 (Sat6.hlen S.P.𝔐) ν h.sys ν
    ENNReal.one_ne_top (by rw [one_smul])
  obtain ⟨C₁, c, hc, H⟩ := S.I.stepTails_backwardClass S.hg S.hκ ν ⟨M, hM, hMs⟩
  obtain ⟨K, hK, hstep⟩ := S.step_le
  have hK0 : 0 < K := by linarith
  refine ⟨max C₁ 1 * Real.exp (c * Real.log K), c, hc, fun s hs t ht => ?_⟩
  set ρ := ν.map fun y : unitAreaLocus S.P.A => SL2.aSL (-s) • y with hρdef
  have hcl : backwardClass ν ρ := ⟨s, hs, rfl⟩
  have hp : IsProbabilityMeasure ρ := backwardClass_prob measurable_smul_unitArea ν hcl
  have key : ∀ F : unitAreaLocus S.P.A → ℝ, (∀ Z, 0 ≤ F Z) →
      (∀ Z, F Z ≤ K * (1 + entrySum (S.I.G.relCocycle.C (SL2.aSL (-1)) Z))) →
      ρ {Z | t < Real.log (F Z)} ≤
        ENNReal.ofReal (max C₁ 1 * Real.exp (c * Real.log K) * Real.exp (-c * t)) := by
    intro F hF0 hF
    rw [mul_assoc, ← Real.exp_add]
    rcases lt_or_ge t (Real.log K) with htK | htK
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 1 ≤ Real.exp (c * Real.log K + -c * t) := Real.one_le_exp (by nlinarith)
      nlinarith [le_max_right C₁ 1]
    · have h1 := H ρ hcl (t - Real.log K) (by linarith)
      have hsub : {Z | t < Real.log (F Z)} ⊆ {Z | t - Real.log K <
          Real.log (1 + entrySum (S.I.G.relCocycle.C (SL2.aSL (-1)) Z))} := by
        intro Z hZ
        have hZ' : t < Real.log (F Z) := hZ
        have hC := entrySum_nonneg (S.I.G.relCocycle.C (SL2.aSL (-1)) Z)
        have hF1 : 0 < F Z := by
          refine lt_of_le_of_ne (hF0 Z) fun h0 => ?_
          rw [← h0, Real.log_zero] at hZ'
          linarith
        have h2 := Real.log_le_log hF1 (hF Z)
        rw [Real.log_mul hK0.ne' (by positivity)] at h2
        exact (show t - Real.log K <
          Real.log (1 + entrySum (S.I.G.relCocycle.C (SL2.aSL (-1)) Z)) by linarith)
      refine (measure_mono hsub).trans ?_
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
      rw [show -c * (t - Real.log K) = c * Real.log K + -c * t by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  exact ⟨key _ (fun _ => entrySum_nonneg _) fun Z => (hstep Z).1,
    key _ (fun _ => entrySum_nonneg _) fun Z => (hstep Z).2⟩

end Setting

end Sat21
end RationalBilliards
