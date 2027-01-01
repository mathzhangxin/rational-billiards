/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma 11.4, bounded increments: the star norm

For a linear cocycle over a group `G` acting on `Z`, with the growth bound of Lemma 5.2 in degree
`d₀`, the star norm `‖w‖_*` is the supremum over the orbit of the norm of the transported vector,
weighted by the size of the group element. It is comparable to the fibre norm on compact sets
(`nrm_le_starNorm`, `starNorm_le`), and its logarithm changes by at most `p log ‖h‖` along `h`
(`abs_log_starNorm_cocycle_le`).
-/

open Real

namespace RationalBilliards

namespace RelDirections

section StarNorm

variable {G Z E : Type*} [Group G] [MulAction G Z] [AddCommGroup E] [Module ℝ E]

/-- the star norm `‖w‖_{*,Z} = sup_g ‖A(g, Z) w‖_{gZ} / ‖g‖^p` -/
noncomputable def starNorm (A : G → Z → E →ₗ[ℝ] E) (nrm : Z → E → ℝ) (sz : G → ℝ) (p : ℕ)
    (z : Z) (w : E) : ℝ :=
  ⨆ g : G, nrm (g • z) (A g z w) / sz g ^ p

variable (A : G → Z → E →ₗ[ℝ] E) (nrm : Z → E → ℝ) (sz : G → ℝ) (p : ℕ)

/-- the family defining the star norm is bounded above, by the growth bound -/
lemma bddAbove_star {Cz : Z → ℝ} (hsz1 : ∀ g, 1 ≤ sz g)
    (hgrowth : ∀ g z w, nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w)
    (z : Z) (w : E) :
    BddAbove (Set.range fun g : G => nrm (g • z) (A g z w) / sz g ^ p) := by
  refine ⟨Cz z * nrm z w, ?_⟩
  rintro _ ⟨g, rfl⟩
  have hpos : 0 < sz g ^ p := pow_pos (lt_of_lt_of_le one_pos (hsz1 g)) p
  rw [div_le_iff₀ hpos]
  calc nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w := hgrowth g z w
    _ = Cz z * nrm z w * sz g ^ p := by ring

/-- **Bounded increments, lower comparison**: `‖w‖_J ≤ ‖w‖_*` (take `g = 1`) -/
theorem nrm_le_starNorm {Cz : Z → ℝ} (hsz1 : ∀ g, 1 ≤ sz g) (hsz_one : sz 1 = 1)
    (hA1 : ∀ z, A 1 z = LinearMap.id)
    (hgrowth : ∀ g z w, nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w) (z : Z) (w : E) :
    nrm z w ≤ starNorm A nrm sz p z w := by
  have h := le_ciSup (bddAbove_star A nrm sz p hsz1 hgrowth z w) 1
  unfold starNorm
  refine le_of_eq_of_le ?_ h
  simp [hsz_one, hA1]

/-- **Bounded increments, upper comparison**: `‖w‖_* ≤ C_Z ‖w‖_J`, where `C_Z = C^{d₀} r_Z^{-2d₀}`
is the constant of the growth bound -/
theorem starNorm_le {Cz : Z → ℝ} (hsz1 : ∀ g, 1 ≤ sz g)
    (hgrowth : ∀ g z w, nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w) (z : Z) (w : E) :
    starNorm A nrm sz p z w ≤ Cz z * nrm z w := by
  refine ciSup_le fun g => ?_
  have hpos : 0 < sz g ^ p := pow_pos (lt_of_lt_of_le one_pos (hsz1 g)) p
  rw [div_le_iff₀ hpos]
  calc nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w := hgrowth g z w
    _ = Cz z * nrm z w * sz g ^ p := by ring

/-- one term of the supremum, rewritten through the cocycle relation -/
private lemma term_le {Cz : Z → ℝ} (hsz1 : ∀ g, 1 ≤ sz g) (hnrm : ∀ z w, 0 ≤ nrm z w)
    (hgrowth : ∀ g z w, nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w)
    {a b c : G} (habc : sz a ≤ sz b * sz c) (z : Z) (w : E) :
    nrm (a • z) (A a z w) / sz b ^ p ≤ sz c ^ p * starNorm A nrm sz p z w := by
  have hb : 0 < sz b ^ p := pow_pos (lt_of_lt_of_le one_pos (hsz1 b)) p
  have ha : 0 < sz a ^ p := pow_pos (lt_of_lt_of_le one_pos (hsz1 a)) p
  have hc : 0 ≤ sz c ^ p := (pow_pos (lt_of_lt_of_le one_pos (hsz1 c)) p).le
  have hle := le_ciSup (bddAbove_star A nrm sz p hsz1 hgrowth z w) a
  have hpow : sz a ^ p ≤ sz b ^ p * sz c ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (le_trans zero_le_one (hsz1 a)) habc p
  have hx := hnrm (a • z) (A a z w)
  calc nrm (a • z) (A a z w) / sz b ^ p
      ≤ sz c ^ p * (nrm (a • z) (A a z w) / sz a ^ p) := by
        rw [mul_div_assoc', div_le_div_iff₀ hb ha]
        calc nrm (a • z) (A a z w) * sz a ^ p ≤ nrm (a • z) (A a z w) * (sz b ^ p * sz c ^ p) :=
              mul_le_mul_of_nonneg_left hpow hx
          _ = sz c ^ p * nrm (a • z) (A a z w) * sz b ^ p := by ring
    _ ≤ sz c ^ p * starNorm A nrm sz p z w := mul_le_mul_of_nonneg_left hle hc

/-- **Bounded distortion along the cocycle, upper bound** ("changing `g` to `g h`"):
`‖A(h, Z) w‖_{*,hZ} ≤ ‖h‖^p ‖w‖_{*,Z}` -/
theorem starNorm_cocycle_le {Cz : Z → ℝ} (hsz1 : ∀ g, 1 ≤ sz g) (hnrm : ∀ z w, 0 ≤ nrm z w)
    (hsz_mul : ∀ g h, sz (g * h) ≤ sz g * sz h)
    (hA_mul : ∀ g h z, A (g * h) z = (A g (h • z)).comp (A h z))
    (hgrowth : ∀ g z w, nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w)
    (h : G) (z : Z) (w : E) :
    starNorm A nrm sz p (h • z) (A h z w) ≤ sz h ^ p * starNorm A nrm sz p z w := by
  refine ciSup_le fun g => ?_
  have e : nrm (g • h • z) (A g (h • z) (A h z w)) = nrm ((g * h) • z) (A (g * h) z w) := by
    rw [hA_mul, mul_smul]
    rfl
  rw [e]
  exact term_le A nrm sz p hsz1 hnrm hgrowth (hsz_mul g h) z w

/-- **Bounded distortion along the cocycle, lower bound** ("using `‖h⁻¹‖ = ‖h‖`"):
`‖w‖_{*,Z} ≤ ‖h‖^p ‖A(h, Z) w‖_{*,hZ}` -/
theorem starNorm_le_cocycle {Cz : Z → ℝ} (hsz1 : ∀ g, 1 ≤ sz g) (hnrm : ∀ z w, 0 ≤ nrm z w)
    (hsz_mul : ∀ g h, sz (g * h) ≤ sz g * sz h) (hsz_inv : ∀ g, sz g⁻¹ = sz g)
    (hA_mul : ∀ g h z, A (g * h) z = (A g (h • z)).comp (A h z))
    (hgrowth : ∀ g z w, nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w)
    (h : G) (z : Z) (w : E) :
    starNorm A nrm sz p z w ≤ sz h ^ p * starNorm A nrm sz p (h • z) (A h z w) := by
  refine ciSup_le fun g => ?_
  have e : nrm (g • z) (A g z w) =
      nrm ((g * h⁻¹) • h • z) (A (g * h⁻¹) (h • z) (A h z w)) := by
    have h1 : A g z = (A (g * h⁻¹) (h • z)).comp (A h z) := by
      rw [← hA_mul, inv_mul_cancel_right]
    rw [h1, ← mul_smul, inv_mul_cancel_right]
    rfl
  rw [e]
  have hs : sz g ≤ sz (g * h⁻¹) * sz h := by
    calc sz g = sz (g * h⁻¹ * h) := by rw [inv_mul_cancel_right]
      _ ≤ sz (g * h⁻¹) * sz h := hsz_mul _ _
  have hs' : sz (g * h⁻¹) ≤ sz g * sz h := by
    calc sz (g * h⁻¹) ≤ sz g * sz h⁻¹ := hsz_mul _ _
      _ = sz g * sz h := by rw [hsz_inv]
  -- the term for `g` is the term for `g h⁻¹` at `h z`, up to the weight
  have := term_le A nrm sz p hsz1 hnrm hgrowth (a := g * h⁻¹) (b := g) (c := h) hs' (h • z)
    (A h z w)
  exact this

/-- **The logarithmic distortion is at most `p log ‖h‖`** (`p = 4 d₀`): "The logarithmic
distortion for `h ∈ SL` is at most `4 d₀ log ‖h‖` in absolute value, by changing `g` to `g h` and
using `‖h⁻¹‖ = ‖h‖`."  This is the bounded increment of the walk of Lemma 11.4 (the hypotheses
`c_bdd_u`, `c_bdd_a` of `GrowthSetup`, for the steps `u_s`, `|s| ≤ 2`, and `a_1`). -/
theorem abs_log_starNorm_cocycle_le {Cz : Z → ℝ} (hsz1 : ∀ g, 1 ≤ sz g)
    (hnrm : ∀ z w, 0 ≤ nrm z w) (hsz_one : sz 1 = 1) (hA1 : ∀ z, A 1 z = LinearMap.id)
    (hsz_mul : ∀ g h, sz (g * h) ≤ sz g * sz h) (hsz_inv : ∀ g, sz g⁻¹ = sz g)
    (hA_mul : ∀ g h z, A (g * h) z = (A g (h • z)).comp (A h z))
    (hgrowth : ∀ g z w, nrm (g • z) (A g z w) ≤ Cz z * sz g ^ p * nrm z w)
    (h : G) (z : Z) (w : E) (hw : 0 < nrm z w) :
    |Real.log (starNorm A nrm sz p (h • z) (A h z w)) - Real.log (starNorm A nrm sz p z w)| ≤
      p * Real.log (sz h) := by
  have h0 : 0 < starNorm A nrm sz p z w :=
    lt_of_lt_of_le hw (nrm_le_starNorm A nrm sz p hsz1 hsz_one hA1 hgrowth z w)
  have hp : 0 < sz h ^ p := pow_pos (lt_of_lt_of_le one_pos (hsz1 h)) p
  have h1 := starNorm_cocycle_le A nrm sz p hsz1 hnrm hsz_mul hA_mul hgrowth h z w
  have h2 := starNorm_le_cocycle A nrm sz p hsz1 hnrm hsz_mul hsz_inv hA_mul hgrowth h z w
  have h0' : 0 < starNorm A nrm sz p (h • z) (A h z w) := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hp.le
    linarith
  have hlog : Real.log (sz h ^ p) = p * Real.log (sz h) := by rw [Real.log_pow]
  rw [abs_le]
  constructor
  · -- lower bound from `h2`
    have := Real.log_le_log h0 h2
    rw [Real.log_mul hp.ne' h0'.ne', hlog] at this
    linarith
  · have := Real.log_le_log h0' h1
    rw [Real.log_mul hp.ne' h0.ne', hlog] at this
    linarith

end StarNorm

end RelDirections

end RationalBilliards
