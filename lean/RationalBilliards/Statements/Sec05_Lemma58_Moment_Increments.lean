/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemmas55_58_Sec11_Estimate
import RationalBilliards.Sec05_Flags.PrefixRelativeMoment

/-!
# Lemma 5.8, second row, with the moment bound (5.5), and the increments (5.7)

* `Setting.lemma_5_8_second_row` (tex 1992-2012): the prefix estimate (5.5), (5.6) for
  `π⁻¹(E_n + ℝ πy) → y^⊥ → E_n^*`, with the component along `y`;
* `Setting.eq_5_7_relative`, `Setting.eq_5_7_absolute` (tex 2015-2050): the tails of the increments
  `Δ_l` in both rows of the table.

`Setting.lemma_5_8_absolute` is the first row of Lemma 5.8.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle MixedCase
open FlatGr StageRelV7 Pencils115 RelPrefix58 Cor59Alg

theorem eucl_append_sq {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) :
    eucl (Fin.append x z) ^ 2 = eucl x ^ 2 + eucl z ^ 2 := by
  rw [eucl_sq, eucl_sq, eucl_sq, dotProduct, Fin.sum_univ_add]
  simp [dotProduct]

theorem eucl_le_append_left {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) :
    eucl x ≤ eucl (Fin.append x z) :=
  le_of_sq_le_sq (by rw [eucl_append_sq]; nlinarith [sq_nonneg (eucl z)]) (eucl_nonneg _)

theorem eucl_le_append_right {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) :
    eucl z ≤ eucl (Fin.append x z) :=
  le_of_sq_le_sq (by rw [eucl_append_sq]; nlinarith [sq_nonneg (eucl x)]) (eucl_nonneg _)

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-! ### The space `y^⊥` -/

/-- (D) the `J` norm on `y^⊥ ⊂ V`.  A vector of `y^⊥` is `w + t y`, `w ∈ 𝓑 = π⁻¹ B`, and is written
`(w, t)`; the row `y` has norm one and is orthogonal to `𝓑` (`yperp_split`). -/
noncomputable def normYp (w : S.VB × ℝ) : ℝ := Real.sqrt (eucl w.1 ^ 2 + w.2 ^ 2)

/-- (D) the transport of `y^⊥` from `Z` to `a_s Z`: the relative cocycle on `𝓑`, and
`y_Z = e^s y_{a_s Z}` on the row (`y_{a_s Z} = e^{-s} y_Z`, `Cover.dev_aSL`) -/
noncomputable def transYp (s : ℝ) (Z : unitAreaLocus S.P.A) (w : S.VB × ℝ) : S.VB × ℝ :=
  (S.I.G.relCocycle.M (SL2.aSL s) Z *ᵥ w.1, Real.exp s * w.2)

theorem normYp_le (w : S.VB × ℝ) : S.normYp w ≤ eucl w.1 + |w.2| := by
  rw [normYp]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (eucl_nonneg _) (abs_nonneg _), ?_⟩
  nlinarith [eucl_nonneg w.1, abs_nonneg w.2, sq_abs w.2]

theorem eucl_le_normYp (w : S.VB × ℝ) : eucl w.1 ≤ S.normYp w := by
  rw [normYp]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem abs_le_normYp (w : S.VB × ℝ) : |w.2| ≤ S.normYp w := by
  rw [normYp]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem normYp_le_mul {w w' : S.VB × ℝ} {α : ℝ} (hα : 0 ≤ α) (h1 : eucl w'.1 ≤ α * eucl w.1)
    (h2 : |w'.2| ≤ α * |w.2|) : S.normYp w' ≤ α * S.normYp w := by
  rw [normYp, normYp, ← Real.sqrt_sq hα, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h3 := pow_le_pow_left₀ (eucl_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [mul_pow] at h3 h4
  rw [sq_abs, sq_abs] at h4
  linarith

/-- the transports compose -/
theorem transYp_add (s t : ℝ) (Z : unitAreaLocus S.P.A) (w : S.VB × ℝ) :
    S.transYp s (SL2.aSL t • Z) (S.transYp t Z w) = S.transYp (s + t) Z w := by
  refine Prod.ext ?_ ?_
  · change S.I.G.relCocycle.M (SL2.aSL s) (SL2.aSL t • Z) *ᵥ
      (S.I.G.relCocycle.M (SL2.aSL t) Z *ᵥ w.1) = S.I.G.relCocycle.M (SL2.aSL (s + t)) Z *ᵥ w.1
    rw [Matrix.mulVec_mulVec, ← S.I.G.relCocycle.M_mul, SL2.aSL_mul]
  · change Real.exp s * (Real.exp t * w.2) = Real.exp (s + t) * w.2
    rw [Real.exp_add, mul_assoc]

/-- (D) **a terminal right inverse `σ_*` of `y^⊥ → E_n^*` of size at most `M`** (tex 1986-1996): the
reference inverse ("the Hodge minimum norm absolute inverse and zero kernel coordinate in `J`") plus
a correction `(P(Y) H_c(Y) b, K_c(Y) b) + (y_c(Y) · b) y` with values in
`B₀ = π⁻¹(E_n + ℝ πy) = E_n ⊕ K ⊕ ℝ y`, whose three components have norm at most `M ‖b‖`.  Every
right inverse is of this form. -/
structure IsTerminalYp (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (M : ℝ)
    (Hc : unitAreaLocus S.P.A → Matrix (Fin S.nB) (Fin S.nB) ℝ)
    (Kc : unitAreaLocus S.P.A → Matrix (Fin S.I.G.V.r) (Fin S.nB) ℝ)
    (yc : unitAreaLocus S.P.A → Fin S.nB → ℝ) : Prop where
  bal : S.IsTerminalRel Fl M Hc Kc
  row : ∀ Y b, |yc Y ⬝ᵥ b| ≤ M * S.dualNorm Fl 0 Y b

/-- (D) `σ_* b ∈ y^⊥` at the terminal point `Y`, for the class with pairing `b` with `E_n(Y)` -/
noncomputable def termYp (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
    (Hc : unitAreaLocus S.P.A → Matrix (Fin S.nB) (Fin S.nB) ℝ)
    (Kc : unitAreaLocus S.P.A → Matrix (Fin S.I.G.V.r) (Fin S.nB) ℝ)
    (yc : unitAreaLocus S.P.A → Fin S.nB → ℝ) (Y : unitAreaLocus S.P.A) (b : Fin S.nB → ℝ) :
    S.VB × ℝ :=
  (termV S.I.G (S.Pk Fl S.nB) (Hc Y) (Kc Y) Y b, yc Y ⬝ᵥ b)

/-- (D) `S^{[j]} b = T_j⁻¹ σ_* T̄_j b ∈ y^⊥` at `Z_j = a_{-j} Y`; `b` is the pairing of the class
with the transported frame of `E_n`, so `T̄_j` does not change it -/
noncomputable def SjYp (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
    (Hc : unitAreaLocus S.P.A → Matrix (Fin S.nB) (Fin S.nB) ℝ)
    (Kc : unitAreaLocus S.P.A → Matrix (Fin S.I.G.V.r) (Fin S.nB) ℝ)
    (yc : unitAreaLocus S.P.A → Fin S.nB → ℝ) (j : ℕ) (Y : unitAreaLocus S.P.A)
    (b : Fin S.nB → ℝ) : S.VB × ℝ :=
  S.transYp (-(j : ℝ)) Y (S.termYp Fl Hc Kc yc Y b)

/-- the Hodge bound for one or more backward steps on the quotient `E_n^*` -/
theorem dualNorm_le_exp (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {Y : unitAreaLocus S.P.A}
    (hP : 0 < gramDet (S.Pk Fl S.nB Y)) (j : ℕ) (b : Fin S.nB → ℝ) :
    S.dualNorm Fl 0 Y b ≤ Real.exp j * S.dualNorm Fl j Y b := by
  refine sqrt_qf_le S.I.G.V.Jb_orth (GY_pos S.I _ hP 0) (GY_pos S.I _ hP j) (Real.exp_pos _).le
    (fun v => ?_) b
  have h0 : GY S.I.G (S.Pk Fl S.nB) 0 Y = S.Pk Fl S.nB Y := by
    rw [GY_eq S.I, Nat.cast_zero, neg_zero, SL2.aSL_zero, S.I.G.balCocycle_one, Matrix.one_mul]
  rw [h0, GY_eq S.I, ← Matrix.mulVec_mulVec]
  refine (S.I.G.eucl_balCocycle_le _ Y _).trans (le_of_eq ?_)
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]

/-- the size of a pulled-back terminal inverse at `Z_i`, for a class at the earlier point
`Z_{i+R}` -/
theorem normYp_SjYp_le {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} {Y : unitAreaLocus S.P.A}
    (hY : S.I.BaseGood S.FI Fl Y) {M : ℝ} (hM : 0 ≤ M) {Hc Kc yc}
    (hT : S.IsTerminalYp Fl M Hc Kc yc) (i R : ℕ) (b : Fin S.nB → ℝ) :
    S.normYp (S.SjYp Fl Hc Kc yc i Y b) ≤
      (SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) M i Y + M) *
        BdY S.I.G (S.Pk Fl S.nB) i R Y * S.dualNorm Fl (i + R) Y b := by
  obtain ⟨hP, hiso, hlag⟩ := frame_props S.I S.FI Fl hY
  refine (S.normYp_le _).trans ?_
  have h1 := NY_le S.I.G (S.Pk Fl S.nB) Y hP hiso hlag Hc Kc hM (fun b => hT.bal.bdd Y b) i R b
  have h2 : S.dualNorm Fl i Y b ≤
      BdY S.I.G (S.Pk Fl S.nB) i R Y * S.dualNorm Fl (i + R) Y b :=
    sqrt_qf_le S.I.G.V.Jb_orth (GY_pos S.I _ hP i) (GY_pos S.I _ hP (i + R)) (entrySum_nonneg _)
      (fun v => eucl_le_majX (GY_pos S.I _ hP i) _ v) b
  have h3 : |(S.SjYp Fl Hc Kc yc i Y b).2| ≤ M * S.dualNorm Fl i Y b := by
    change |Real.exp (-(i : ℝ)) * (yc Y ⬝ᵥ b)| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(i : ℝ)) * |yc Y ⬝ᵥ b|
        ≤ Real.exp (-(i : ℝ)) * (M * (Real.exp i * S.dualNorm Fl i Y b)) := by
          refine mul_le_mul_of_nonneg_left ((hT.row Y b).trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (S.dualNorm_le_exp Fl hP i b) hM
      _ = M * S.dualNorm Fl i Y b * (Real.exp (-(i : ℝ)) * Real.exp i) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h4 := mul_le_mul_of_nonneg_left h2 hM
  have h5 : eucl (S.SjYp Fl Hc Kc yc i Y b).1 = NY S.I.G (S.Pk Fl S.nB) Hc Kc i Y b := rfl
  rw [h5]
  calc _ ≤ _ + _ := add_le_add h1 (h3.trans h4)
    _ = _ := by ring

variable {S} in
/-- the inputs of the prefix estimate for `ν` -/
theorem Initial.prefixIn {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl)
    (hn : 0 < S.nB) :
    PrefixIn ν (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) (-S.lam S.nB) (KS S.I.G) (DS S.I.G) := by
  have := S.coverFacts
  have := h.prob
  have e : -S.lam S.nB = S.I.Λ (S.nB - 1) - S.I.Λ S.nB := by
    change -(S.I.Λ S.nB - S.I.Λ (S.nB - 1)) = _; ring
  rw [e]
  exact prefixIn_stratum S.I S.FI Fl S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich
    S.huniq (Sat6.hlen S.P.𝔐) S.osel ν h.uInv h.sys h.height h.ae_good hFl hn

/-- **Lemma 5.8 (Prefix estimate), second row of the table** (tex 1980-2012): `n > 0`,
`B₀ = π⁻¹(E_n + ℝ πy)`, `B_* = y^⊥ ⊂ V`, `B₁ = E_n^*`, `χ = -λ_n`.

`ν` satisfies the hypotheses of Theorem 1.10, `F_•` is its canonical flag, `Y ∼ ν`.  There is
`0 < p ≤ 1` such that for every `M` there is `C_M` with (5.5): for every terminal right inverse
`σ_*` of size at most `M`, `sup_{j ≥ 0} 𝔼 ‖S^{[j]}‖^p ≤ C_M`; and for every `ε > 0` there is
`c_ε > 0`, which does not depend on `M`, and for every `M` a `C_{ε,M}` with (5.6): outside mass
`C_{ε,M} e^{-c_ε R}`, `‖T_R S^{[j]} b‖ ≤ e^{(χ+ε)R} ‖b‖` for all `b`, for all `R ≤ j`.

`‖S^{[j]}‖` is the supremum over `b` of `‖S^{[j]} b‖ / ‖b‖` (`0/0 = 0`), `‖b‖ = dualNorm j` the dual
Hodge norm on `E_n(Z_j)^*`, and the norm on `y^⊥` is the `J` norm.  "Norm at most `M`" is asked of
the three components of the correction, which gives the same class of inverses up to the value of
`M`. -/
theorem lemma_5_8_second_row {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl)
    (hn : 0 < S.nB) :
    (∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ M : ℝ, 0 ≤ M →
      ∃ C : ℝ, ∀ Hc Kc yc, S.IsTerminalYp Fl M Hc Kc yc → ∀ j : ℕ,
        ∫⁻ Y, (⨆ b : Fin S.nB → ℝ, ENNReal.ofReal (S.normYp (S.SjYp Fl Hc Kc yc j Y b)) /
          ENNReal.ofReal (S.dualNorm Fl j Y b)) ^ p ∂ν ≤ ENNReal.ofReal C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ,
        ∀ Hc Kc yc, S.IsTerminalYp Fl M Hc Kc yc → ∀ j R : ℕ, R ≤ j →
          ν {Y | ∃ b : Fin S.nB → ℝ, Real.exp ((-S.lam S.nB + ε) * R) * S.dualNorm Fl j Y b <
            S.normYp (S.transYp R (SL2.aSL (-(j : ℝ)) • Y) (S.SjYp Fl Hc Kc yc j Y b))} ≤
          ENNReal.ofReal (C * Real.exp (-c * R)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  have H := h.prefixIn hFl hn
  have hbase := S.I.ae_baseGood S.hg S.hκ S.x₀ S.FI ν h.ae_good Fl hFl
  obtain ⟨p, C₁, hp, hp1, hC₁, hmom⟩ := H.moment zero_le_one
  have hD := H.hD
  have hK := H.hK
  -- the bound is affine in `M`
  have hSF1 : ∀ i Y, 1 ≤ SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1 i Y := by
    intro i Y
    have h1 : 0 ≤ ∑ m ∈ Finset.range i,
        DlF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) i m Y :=
      Finset.sum_nonneg fun m _ => H.DlF_nonneg i m Y
    have h2 := H.TmF_nonneg zero_le_one i Y
    unfold SF; linarith
  have hSFM : ∀ M : ℝ, 0 ≤ M → ∀ i Y,
      SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) M i Y + M ≤
        (2 * M + 1) * SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1 i Y := by
    intro M hM i Y
    have h1 : 0 ≤ ∑ m ∈ Finset.range i,
        DlF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) i m Y :=
      Finset.sum_nonneg fun m _ => H.DlF_nonneg i m Y
    have h2 := H.TmF_nonneg zero_le_one i Y
    have h3 : TmF (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) M i Y =
        M * TmF (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1 i Y := by unfold TmF; ring
    unfold SF
    rw [h3]
    nlinarith [mul_nonneg hM h1, mul_nonneg hM h2]
  refine ⟨⟨p, hp, hp1, fun M hM => ?_⟩, fun ε hε => ?_⟩
  · refine ⟨((2 * M + 1) * DS S.I.G) ^ p * C₁, fun Hc Kc yc hT j => ?_⟩
    calc _ ≤ ∫⁻ Y, ENNReal.ofReal ((2 * M + 1) * DS S.I.G) ^ p *
          ENNReal.ofReal (SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1 j Y) ^ p ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbase, H.hH] with Y hY hB
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.rpow_le_rpow (iSup_le fun b => ?_) hp.le
          refine ENNReal.div_le_of_le_mul ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith [hSF1 j Y]))]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := S.normYp_SjYp_le hY hM hT j 0 b
          rw [add_zero] at h1
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
          have h2 : BdY S.I.G (S.Pk Fl S.nB) j 0 Y ≤ DS S.I.G := by simpa using hB j 0
          have h3 := hSFM M hM j Y
          have h4 := hSF1 j Y
          calc _ ≤ ((2 * M + 1) * SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1 j Y) *
                DS S.I.G := mul_le_mul h3 h2 (H.hBd0 _ _ _) (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal ((2 * M + 1) * DS S.I.G) ^ p * ∫⁻ Y, ENNReal.ofReal
          (SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1 j Y) ^ p ∂ν :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((2 * M + 1) * DS S.I.G) ^ p * ENNReal.ofReal C₁ := by
          gcongr; exact hmom j
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
            ← ENNReal.ofReal_mul (by positivity)]
  · obtain ⟨C, c, hc, hcut⟩ := H.cut_tail zero_le_one (ε := ε / 2) (half_pos hε)
    refine ⟨c, hc, fun M hM => ?_⟩
    -- the factor `2 M + 1` costs `e^{εR/2}` for `R ≥ R₀`
    set R₀ := 2 / ε * Real.log (2 * M + 1) with hR₀
    refine ⟨max C 0 + Real.exp (c * R₀), fun Hc Kc yc hT j R hRj => ?_⟩
    have hq : ∀ (Y : unitAreaLocus S.P.A) b,
        S.transYp R (SL2.aSL (-(j : ℝ)) • Y) (S.SjYp Fl Hc Kc yc j Y b) =
          S.SjYp Fl Hc Kc yc (j - R) Y b := by
      intro Y b
      rw [SjYp, S.transYp_add, SjYp]
      congr 1
      push_cast [Nat.cast_sub hRj]; ring
    simp only [hq]
    have hbd : 0 ≤ max C 0 * Real.exp (-c * R) :=
      mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    rcases lt_or_ge (R : ℝ) R₀ with hR | hR
    · refine (prob_le_one (μ := ν)).trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [add_mul, ← Real.exp_add]
      have : 1 ≤ Real.exp (c * R₀ + -c * R) := Real.one_le_exp (by nlinarith)
      linarith
    · have hfac : 2 * M + 1 ≤ Real.exp (ε / 2 * R) := by
        rw [← Real.log_le_iff_le_exp (by positivity)]
        have := mul_le_mul_of_nonneg_left hR (half_pos hε).le
        rw [hR₀] at this
        calc Real.log (2 * M + 1) = ε / 2 * (2 / ε * Real.log (2 * M + 1)) := by field_simp
          _ ≤ _ := this
      have hnull : ν {Y | ¬ S.I.BaseGood S.FI Fl Y} = 0 := by rw [← ae_iff]; exact hbase
      calc _ ≤ ν ({Y | ¬ S.I.BaseGood S.FI Fl Y} ∪
            {Y | Real.exp ((-S.lam S.nB + ε / 2) * R) <
              SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1 (j - R) Y *
                BdY S.I.G (S.Pk Fl S.nB) (j - R) R Y}) := by
            refine measure_mono ?_
            rintro Y ⟨b, hb⟩
            by_contra hno
            rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_lt]
              at hno
            obtain ⟨hY, hle⟩ := hno
            refine absurd hb (not_lt.2 ?_)
            have h1 := S.normYp_SjYp_le hY hM hT (j - R) R b
            rw [Nat.sub_add_cancel hRj] at h1
            refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
            have hB0 := H.hBd0 (j - R) R Y
            calc _ ≤ ((2 * M + 1) * SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1
                  (j - R) Y) * BdY S.I.G (S.Pk Fl S.nB) (j - R) R Y :=
                  mul_le_mul_of_nonneg_right (hSFM M hM _ _) hB0
              _ = (2 * M + 1) * (SF (KS S.I.G) (BdY S.I.G (S.Pk Fl S.nB)) (scY S.I.G) 1
                  (j - R) Y * BdY S.I.G (S.Pk Fl S.nB) (j - R) R Y) := by ring
              _ ≤ Real.exp (ε / 2 * R) * Real.exp ((-S.lam S.nB + ε / 2) * R) :=
                  mul_le_mul hfac hle (mul_nonneg (by linarith [hSF1 (j - R) Y]) hB0)
                    (Real.exp_pos _).le
              _ = _ := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 0 + ENNReal.ofReal (C * Real.exp (-c * R)) :=
            (measure_union_le _ _).trans (add_le_add hnull.le (hcut _ _))
        _ ≤ _ := by
            rw [zero_add]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
            exact (le_max_left _ _).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

/-! ### The increments (5.7) -/

/-- (D) the reference inverse at `Z_m = a_{-m} Y` (tex 1990-1994): the Hodge minimum norm
representative in `B` of the class with pairing `b`, with zero kernel and zero row coordinate -/
noncomputable def refYp (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (m : ℕ)
    (Y : unitAreaLocus S.P.A) (b : Fin S.nB → ℝ) : S.VB × ℝ :=
  (Fin.append (yv S.I.G.V.Jb (GY S.I.G (S.Pk Fl S.nB) m Y) b) 0, 0)

/-- (D) the inverses of the telescoping sum in the proof of Lemma 5.8: the reference inverse at
`Z_m`, `m ≥ 1`, and the terminal inverse `σ_*` at `Z_0 = Y` ("using `σ_*` for the very last choice",
tex 2016) -/
noncomputable def choiceYp (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
    (Hc : unitAreaLocus S.P.A → Matrix (Fin S.nB) (Fin S.nB) ℝ)
    (Kc : unitAreaLocus S.P.A → Matrix (Fin S.I.G.V.r) (Fin S.nB) ℝ)
    (yc : unitAreaLocus S.P.A → Fin S.nB → ℝ) (m : ℕ) (Y : unitAreaLocus S.P.A)
    (b : Fin S.nB → ℝ) : S.VB × ℝ :=
  if m = 0 then S.termYp Fl Hc Kc yc Y b else S.refYp Fl m Y b

/-- **(5.7) in the second row** (tex 2015-2050).  `Z_m = a_{-m} Y`; in the notation of the paper
`j = m + 1 + l` is the starting point `Z_j`, `T_l` is the transport from `Z_j` to
`Z_{j-l} = Z_{m+1}` and `τ_l` the next step, from `Z_{m+1}` to `Z_m`.  `Δ_l = α β γ` is the product
of three operator norms:

* `α = ‖T_l⁻¹|_{B₀}‖`, `B₀ = E_n ⊕ K ⊕ ℝ y` at `Z_{m+1}`;
* `β = ‖T̄_l‖` on the dual Hodge norms of `E_n^*`;
* `γ = ‖τ_l⁻¹ σ_m τ̄_l - σ_{m+1}‖`, with `σ_*` in place of `σ_0`.

There are `a, b > 0`, and `C_M` for every `M`, such that `Δ_l ≤ C_M e^{-al}` outside mass
`C_M e^{-bl}`, for every terminal inverse of size at most `M`, for all `m` and `l`.  (An operator
norm is the least admissible constant, so the statement for some constants `α`, `β`, `γ` is the
statement for the norms.) -/
theorem eq_5_7_relative {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl)
    (hn : 0 < S.nB) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ Hc Kc yc, S.IsTerminalYp Fl M Hc Kc yc → ∀ m l : ℕ,
        ν {Y | ¬ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α * β * γ ≤ C * Real.exp (-a * l) ∧
          (∀ (v : Fin S.nB → ℝ) (k : Fin S.I.G.V.r → ℝ) (t : ℝ),
            S.normYp (S.transYp (-(l : ℝ)) (SL2.aSL (-((m + 1 : ℕ) : ℝ)) • Y)
              (Fin.append (GY S.I.G (S.Pk Fl S.nB) (m + 1) Y *ᵥ v) k, t)) ≤
              α * S.normYp (Fin.append (GY S.I.G (S.Pk Fl S.nB) (m + 1) Y *ᵥ v) k, t)) ∧
          (∀ b, S.dualNorm Fl (m + 1) Y b ≤ β * S.dualNorm Fl (m + 1 + l) Y b) ∧
          ∀ b, S.normYp (S.transYp (-1) (SL2.aSL (-(m : ℝ)) • Y) (S.choiceYp Fl Hc Kc yc m Y b) -
            S.refYp Fl (m + 1) Y b) ≤ γ * S.dualNorm Fl (m + 1) Y b} ≤
        ENNReal.ofReal (C * Real.exp (-b * l)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  have H := h.prefixIn hFl hn
  have hbase := S.I.ae_baseGood S.hg S.hκ S.x₀ S.FI ν h.ae_good Fl hFl
  obtain ⟨C₀, a, b, hC₀, ha, hb, hΔ⟩ := H.delta_tail
  have hD := H.hD
  have hK := H.hK
  set P := S.Pk Fl S.nB with hPdef
  set K := KS S.I.G with hKdef
  set D := DS S.I.G with hDdef
  refine ⟨a, b, ha, hb, fun M hM => ⟨C₀ * (3 * M + 1), by positivity, fun Hc Kc yc hT m l => ?_⟩⟩
  have hbad : ν {Y | ¬ (S.I.BaseGood S.FI Fl Y ∧ ∀ m l, BdY S.I.G P m l Y ≤ D * K ^ l)} = 0 := by
    rw [← ae_iff]; exact hbase.and H.hH
  refine le_trans (measure_mono (t := {Y | ¬ (S.I.BaseGood S.FI Fl Y ∧
    ∀ m l, BdY S.I.G P m l Y ≤ D * K ^ l)} ∪ _) ?_) ((measure_union_le _ _).trans
      (add_le_add hbad.le (hΔ m l))) |>.trans ?_
  swap
  · rw [zero_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    nlinarith
  intro Y hY
  by_contra hno
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_lt] at hno
  obtain ⟨⟨hYg, hBK⟩, hle⟩ := hno
  refine hY ?_
  obtain ⟨hP, hiso, hlag⟩ := frame_props S.I S.FI Fl hYg
  have hstepA : ∀ i, GY S.I.G P (i + 1) Y = S.I.G.relCocycle.stepA Y i * GY S.I.G P i Y := by
    intro i
    rw [GY, GY, segProd_succ, zero_add, Matrix.mul_assoc]
  have hGp : ∀ i, 0 < gramDet (GY S.I.G P i Y) := GY_pos S.I P hP
  set X := SL2.aSL (-((m + 1 : ℕ) : ℝ)) • Y with hX
  have hXt : ∀ t : ℕ, SL2.aSL (-(t : ℝ)) • X = SL2.aSL (-((m + 1 + t : ℕ) : ℝ)) • Y := by
    intro t
    rw [hX, ← mul_smul, SL2.aSL_mul]; congr 2; push_cast; ring
  have hsA : ∀ t, S.I.G.relCocycle.stepA X t = S.I.G.relCocycle.stepA Y (m + 1 + t) := fun t => by
    rw [RelCocycle.stepA, hXt]; rfl
  have hsC : ∀ t, S.I.G.relCocycle.stepC X t = S.I.G.relCocycle.stepC Y (m + 1 + t) := fun t => by
    rw [RelCocycle.stepC, hXt]; rfl
  have hGX : ∀ t, segProd (S.I.G.relCocycle.stepA X) 0 t * GY S.I.G P (m + 1) Y =
      GY S.I.G P (m + 1 + t) Y := by
    intro t
    induction t with
    | zero => rw [segProd, Matrix.one_mul, add_zero]
    | succ t ih =>
      rw [segProd_succ, zero_add, Matrix.mul_assoc, ih, hsA, ← add_assoc, hstepA]
  have hBdv : ∀ k l v, eucl (GY S.I.G P (k + l) Y *ᵥ v) ≤
      BdY S.I.G P k l Y * eucl (GY S.I.G P k Y *ᵥ v) := fun k l v => eucl_le_majX (hGp k) _ v
  have hBd0 : ∀ k l, 0 ≤ BdY S.I.G P k l Y := fun k l => H.hBd0 k l Y
  have hsc0 : ∀ t, 0 ≤ scY S.I.G t Y := fun t => H.hsc0 t Y
  have hCs : ∀ t (w : Fin (S.I.G.V.N - 2) → ℝ),
      eucl (S.I.G.relCocycle.stepC Y t *ᵥ w) ≤ scY S.I.G t Y * eucl w := fun t w =>
    eucl_mulVec_le _ w
  have hq : ∀ k l b, S.dualNorm Fl k Y b ≤ BdY S.I.G P k l Y * S.dualNorm Fl (k + l) Y b :=
    fun k l b => sqrt_qf_le S.I.G.V.Jb_orth (hGp k) (hGp (k + l)) (hBd0 k l) (hBdv k l) b
  set Sg := ∑ t ∈ Finset.range l, scY S.I.G (m + 1 + t) Y * BdY S.I.G P (m + 1) t Y with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun t _ => mul_nonneg (hsc0 _) (hBd0 _ _)
  have hγ0 : 0 ≤ D * K * (K + scY S.I.G m Y) := by have := hsc0 m; positivity
  refine ⟨BdY S.I.G P (m + 1) l Y + Sg + 1, BdY S.I.G P (m + 1) l Y,
    (3 * M + 1) * (D * K * (K + scY S.I.G m Y)), by have := hBd0 (m + 1) l; linarith, hBd0 _ _,
    mul_nonneg (by linarith) hγ0, ?_, fun v k t => ?_, fun b => hq (m + 1) l b, fun b => ?_⟩
  · calc _ = (3 * M + 1) * ((BdY S.I.G P (m + 1) l Y + Sg + 1) * BdY S.I.G P (m + 1) l Y *
          (D * K * (K + scY S.I.G m Y))) := by ring
      _ ≤ (3 * M + 1) * (C₀ * Real.exp (-a * l)) := mul_le_mul_of_nonneg_left hle (by linarith)
      _ = _ := by ring
  · -- the backward transport of `B₀`
    set w := GY S.I.G P (m + 1) Y *ᵥ v with hw
    have h1 := eucl_le_append_left w k
    have h2 := eucl_le_append_right w k
    refine S.normYp_le_mul (by have := hBd0 (m + 1) l; linarith) ?_ ?_
    · change eucl (S.I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) X *ᵥ Fin.append w k) ≤ _
      rw [M_aSL_neg_eq, extMat_mulVec]
      have e1 : segProd (S.I.G.relCocycle.stepA X) 0 l *ᵥ w = GY S.I.G P (m + 1 + l) Y *ᵥ v := by
        rw [hw, Matrix.mulVec_mulVec, hGX]
      have e2 : (∑ t ∈ Finset.range l, S.I.G.relCocycle.stepC X t *
          segProd (S.I.G.relCocycle.stepA X) 0 t) *ᵥ w =
          ∑ t ∈ Finset.range l, S.I.G.relCocycle.stepC Y (m + 1 + t) *ᵥ
            (GY S.I.G P (m + 1 + t) Y *ᵥ v) := by
        rw [Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec v, hGX, hsC]
      rw [e1, e2]
      have h3 : eucl (∑ t ∈ Finset.range l, S.I.G.relCocycle.stepC Y (m + 1 + t) *ᵥ
          (GY S.I.G P (m + 1 + t) Y *ᵥ v)) ≤ Sg * eucl w := by
        refine (eucl_sum_le' _ _).trans ?_
        rw [hSg, Finset.sum_mul]
        refine Finset.sum_le_sum fun t _ => (hCs _ _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hBdv (m + 1) t v) (hsc0 _)
      calc _ ≤ _ + _ := eucl_append_le _ _
        _ ≤ BdY S.I.G P (m + 1) l Y * eucl w + (Sg * eucl w + eucl k) :=
            add_le_add (hBdv (m + 1) l v) ((eucl_add_le _ _).trans (add_le_add_left h3 _))
        _ ≤ BdY S.I.G P (m + 1) l Y * eucl (Fin.append w k) +
              (Sg * eucl (Fin.append w k) + eucl (Fin.append w k)) := by
            have := hBd0 (m + 1) l
            gcongr
        _ = _ := by ring
    · change |Real.exp (-(l : ℝ)) * t| ≤ _ * |t|
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := hBd0 (m + 1) l
      have h3 : Real.exp (-(l : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg l))
      linarith
  · -- one step of the reference inverses
    have hJo : S.I.G.V.Jbᵀ * S.I.G.V.Jb = 1 := S.I.G.V.Jb_orth
    have hq0 : 0 ≤ S.dualNorm Fl m Y b := Real.sqrt_nonneg _
    have hpair : ∀ k, (GY S.I.G P k Y)ᵀ *ᵥ (S.I.G.V.Jbᵀ *ᵥ yv S.I.G.V.Jb (GY S.I.G P k Y) b) =
        b := by
      intro k
      rw [yv, Matrix.mulVec_mulVec (M := S.I.G.V.Jbᵀ), hJo, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gram (hGp k)),
        Matrix.one_mulVec]
    have hyvn : ∀ k, eucl (yv S.I.G.V.Jb (GY S.I.G P k Y) b) = S.dualNorm Fl k Y b := fun k => by
      rw [eucl, yv_dot_self hJo (hGp k)]; rfl
    have hGiso : ∀ k, (GY S.I.G P k Y)ᵀ * S.I.G.V.Jb * GY S.I.G P k Y = 0 := fun k => by
      rw [GY_eq S.I]; exact iso_transport (S.I.G.balCocycle_symp _ _) hiso
    have hGlag : ∀ k, IsLag S.I.G.V.Jb (GY S.I.G P k Y) := fun k => by
      rw [GY_eq S.I]
      exact lag_transport (S.I.G.balCocycle_symp _ _)
        (isUnit_det_of_symp hJo (S.I.G.balCocycle_symp _ _)) hlag
    -- the choice at `Z_m`
    obtain ⟨u, k₀, t₀, hch, hub, hu, hk₀, ht₀⟩ : ∃ (u : Fin (S.I.G.V.N - 2) → ℝ)
        (k₀ : Fin S.I.G.V.r → ℝ) (t₀ : ℝ),
        S.choiceYp Fl Hc Kc yc m Y b = (Fin.append u k₀, t₀) ∧
        (GY S.I.G P m Y)ᵀ *ᵥ (S.I.G.V.Jbᵀ *ᵥ u) = b ∧ eucl u ≤ (1 + M) * S.dualNorm Fl m Y b ∧
        eucl k₀ ≤ M * S.dualNorm Fl m Y b ∧ |t₀| ≤ M * S.dualNorm Fl m Y b := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hG0 : GY S.I.G P 0 Y = P Y := by
          rw [GY, segProd, Matrix.one_mul]
        refine ⟨_, _, _, by rw [choiceYp, ite_eq_left rfl, termYp, termV], ?_, ?_,
          (hT.bal.bdd Y b).2, hT.row Y b⟩
        · have h4 := hpair 0
          rw [hG0] at h4 ⊢
          have h5 : (P Y)ᵀ * S.I.G.V.Jbᵀ * P Y = 0 := by
            have := congrArg Matrix.transpose hiso
            rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.transpose_zero, ← Matrix.mul_assoc] at this
          rw [Matrix.mulVec_add, Matrix.mulVec_add, h4, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            h5, Matrix.zero_mulVec, add_zero]
        · have h4 := hyvn 0
          rw [hG0] at h4
          refine (eucl_add_le _ _).trans ?_
          rw [h4, add_mul, one_mul]
          exact add_le_add_right (hT.bal.bdd Y b).1 _
      · refine ⟨yv S.I.G.V.Jb (GY S.I.G P m Y) b, 0, 0,
          by rw [choiceYp, ite_eq_right hm.ne', refYp], hpair m, ?_, ?_, ?_⟩
        · rw [hyvn, add_mul, one_mul]
          exact le_add_of_nonneg_right (mul_nonneg hM hq0)
        · rw [show eucl (0 : Fin S.I.G.V.r → ℝ) = 0 by simp [eucl]]; exact mul_nonneg hM hq0
        · rw [abs_zero]; exact mul_nonneg hM hq0
    set A₁ := S.I.G.relCocycle.stepA Y m with hA₁
    set C₁ := S.I.G.relCocycle.stepC Y m with hC₁
    have hG1 : GY S.I.G P (m + 1) Y = A₁ * GY S.I.G P m Y := hstepA m
    have hres : res (GY S.I.G P (m + 1) Y) (A₁ *ᵥ u) =
        yv S.I.G.V.Jb (GY S.I.G P (m + 1) Y) b :=
      res_eq_yv hJo (hGp _) (hGiso _) (hGlag _) (by
        rw [hG1, pair_transport (stepA_symp S.I.G Y m), hub])
    have hAu : eucl (A₁ *ᵥ u) ≤ K * eucl u := eucl_stepA_le S.I.G Y m u
    have hCu : eucl (C₁ *ᵥ u) ≤ scY S.I.G m Y * eucl u := hCs m u
    have hdiff : S.transYp (-1) (SL2.aSL (-(m : ℝ)) • Y) (S.choiceYp Fl Hc Kc yc m Y b) -
        S.refYp Fl (m + 1) Y b =
        (Fin.append (A₁ *ᵥ u - res (GY S.I.G P (m + 1) Y) (A₁ *ᵥ u)) (C₁ *ᵥ u + k₀),
          Real.exp (-1) * t₀) := by
      rw [hch, transYp, refYp, hres]
      refine Prod.ext ?_ (sub_zero _)
      change extMat A₁ C₁ *ᵥ Fin.append u k₀ - _ = _
      rw [extMat_mulVec]
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp [Fin.append_left, hPdef]
    rw [hdiff]
    refine (S.normYp_le _).trans ?_
    have h6 : |Real.exp (-1) * t₀| ≤ M * S.dualNorm Fl m Y b := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      exact (mul_le_of_le_one_left (abs_nonneg _) this).trans ht₀
    have h7 : S.dualNorm Fl m Y b ≤ D * K * S.dualNorm Fl (m + 1) Y b :=
      (hq m 1 b).trans (mul_le_mul_of_nonneg_right (by simpa using hBK m 1) (Real.sqrt_nonneg _))
    have hs := hsc0 m
    calc _ ≤ (K * ((1 + M) * S.dualNorm Fl m Y b) + (scY S.I.G m Y *
            ((1 + M) * S.dualNorm Fl m Y b) + M * S.dualNorm Fl m Y b)) +
              M * S.dualNorm Fl m Y b := by
          refine add_le_add ((eucl_append_le _ _).trans (add_le_add ?_ ?_)) h6
          · refine (eucl_sub_res_le (hGp _) _).trans (hAu.trans ?_)
            exact mul_le_mul_of_nonneg_left hu (by linarith)
          · refine (eucl_add_le _ _).trans (add_le_add (hCu.trans ?_) hk₀)
            exact mul_le_mul_of_nonneg_left hu hs
      _ = ((1 + M) * (K + scY S.I.G m Y) + 2 * M) * S.dualNorm Fl m Y b := by ring
      _ ≤ ((3 * M + 1) * (K + scY S.I.G m Y)) * S.dualNorm Fl m Y b := by
          refine mul_le_mul_of_nonneg_right ?_ hq0
          nlinarith
      _ ≤ ((3 * M + 1) * (K + scY S.I.G m Y)) * (D * K * S.dualNorm Fl (m + 1) Y b) :=
          mul_le_mul_of_nonneg_left h7 (mul_nonneg (by linarith) (by linarith))
      _ = _ := by ring

/-- (D) the reference inverse of `F → F/G` at `Z_m = a_{-m} Y` on the class of the transported
vector `A(a_{-m}, Y) u(Y)`: the shortest representative -/
noncomputable def refVec (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ} (hr : r + 1 ≤ S.dimB)
    (u : S.Base → Fin S.dimB → ℝ) (m : ℕ) (Y : S.Base) : Fin S.dimB → ℝ :=
  res (Abw S.FI m Y * S.frG Fl hr Y) (Abw S.FI m Y *ᵥ u Y)

/-- (D) the choices of the telescoping sum: the reference inverse at `Z_m`, `m ≥ 1`, and the
terminal inverse `σ_*` at `Z_0 = Y` -/
noncomputable def choiceVec (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ}
    (hr : r + 1 ≤ S.dimB) (u : S.Base → Fin S.dimB → ℝ) (m : ℕ) (Y : S.Base) : Fin S.dimB → ℝ :=
  if m = 0 then u Y else S.refVec Fl hr u m Y

/-- **(5.7) in the first row** (tex 2015-2050): `G = F_{k-1} ⊂ F = F_k`, `k = r + 1 ≥ 2`.
`Z_m = a_{-m} Y`, `Z_j` with `j = m + 1 + l` is the starting point and `Δ_l = α β γ` with

* `α = ‖T_l⁻¹|_G‖` over the `l` steps from `Z_{m+1}` back to `Z_j`;
* `β = ‖T̄_l‖` on the line `F/G`, read on the class of `u`;
* `γ = ‖τ_l⁻¹ σ_m τ̄_l - σ_{m+1}‖`, with `σ_*` in place of `σ_0`.

There are `a, b > 0`, and `C_M` for every `M`, such that `Δ_l ≤ C_M e^{-al}` outside mass
`C_M e^{-bl}`, for every terminal inverse of norm at most `M`, for all `m` and `l`. -/
theorem eq_5_7_absolute {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl)
    {r : ℕ} (hr0 : 0 < r) (hr : r + 1 ≤ S.dimB) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ u, S.IsTerminal Fl hr (ν.map (τB S.FI)) M u → ∀ m l : ℕ,
        ν.map (τB S.FI) {Y | ¬ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
          α * β * γ ≤ C * Real.exp (-a * l) ∧
          (∀ v : Fin r → ℝ, eucl (cocB S.FI (SL2.aSL (-(l : ℝ)))
              (SL2.aSL (-((m + 1 : ℕ) : ℝ)) • Y) *ᵥ
                ((Abw S.FI (m + 1) Y * S.frG Fl hr Y) *ᵥ v)) ≤
              α * eucl ((Abw S.FI (m + 1) Y * S.frG Fl hr Y) *ᵥ v)) ∧
          S.quotLen Fl hr u (m + 1) Y ≤ β * S.quotLen Fl hr u (m + 1 + l) Y ∧
          eucl (cocB S.FI (SL2.aSL (-((1 : ℕ) : ℝ))) (SL2.aSL (-(m : ℝ)) • Y) *ᵥ
            S.choiceVec Fl hr u m Y - S.refVec Fl hr u (m + 1) Y) ≤
              γ * S.quotLen Fl hr u (m + 1) Y} ≤
        ENNReal.ofReal (C * Real.exp (-b * l)) := by
  have := S.coverFacts
  have := S.isProb
  have := h.prob
  obtain ⟨Cb, hCb, hL⟩ := h.exists_law
  set ρ := ν.map (τB S.FI) with hρdef
  have := hL.prob
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  have hwT := S.isTerminal_wCan h Fl hFl hr
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ S.dimB := Nat.le_of_succ_le hr
  set w := S.I.wCan S.FI (Fl r hr') (Fl (r + 1) hr) with hwdef
  have hwF := hwT.frame
  have hgap := S.I.Λ_gap (S.I.G.V.N - 2 - r) (by omega) (by omega)
  rw [show S.I.G.V.N - 2 - (S.I.G.V.N - 2 - r) = r by omega] at hgap
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (2 * S.I.Λ r - S.I.Λ (r - 1) - S.I.Λ (r + 1)) / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C₁, c₁, hc₁, hG⟩ := tail_G S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.uInv hL.height
    hr0 hr' (hm r hr') (hπ r hr') (hFU r hr') hε
  obtain ⟨C₂, c₂, hc₂, hD⟩ := tail_D S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
    S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.height hr (hm r hr') (hπ r hr')
    (hFU r hr') (hm (r + 1) hr) (hπ (r + 1) hr) (hFU (r + 1) hr) hwF hε
  set K := (81 : ℝ) ^ (S.I.G.V.N - 2) with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hstep : ∀ {s t : ℝ}, 0 ≤ t → s ≤ K ^ 1 * t → √s ≤ K * √t := by
    intro s t ht hst
    rw [pow_one] at hst
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ K), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hst.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ K) ht]))
  have hfwd : ∀ Y n x, eucl (Abw S.FI n Y *ᵥ x) ≤ K * eucl (Abw S.FI (n + 1) Y *ᵥ x) :=
    fun Y n x => hstep (dotProduct_self_nonneg' _) (Abw_fwd S.FI Y n 1 x)
  have hbwd : ∀ Y n x, eucl (Abw S.FI (n + 1) Y *ᵥ x) ≤ K * eucl (Abw S.FI n Y *ᵥ x) :=
    fun Y n x => hstep (dotProduct_self_nonneg' _) (Abw_bwd S.FI Y n 1 x)
  set b := min c₁ c₂ with hb
  refine ⟨2 * ε, b, by positivity, lt_min hc₁ hc₂, fun M hM => ?_⟩
  refine ⟨(M + 1) * K ^ 2 + (max C₁ 0 + max C₂ 0), by positivity, fun u hu m l => ?_⟩
  set E₁ := {Y | ∃ v : Fin r → ℝ, Real.exp (2 * l * (S.I.Λ (r - 1) - S.I.Λ r + ε)) *
        (((Abw S.FI (m + 1) Y * frS S.FI r (Fl r hr' Y).1) *ᵥ v) ⬝ᵥ
          ((Abw S.FI (m + 1) Y * frS S.FI r (Fl r hr' Y).1) *ᵥ v)) <
      ((Abw S.FI (m + 1 + l) Y * frS S.FI r (Fl r hr' Y).1) *ᵥ v) ⬝ᵥ
        ((Abw S.FI (m + 1 + l) Y * frS S.FI r (Fl r hr' Y).1) *ᵥ v)} with hE₁
  set E₂ := {Y | Real.exp (l * (S.I.Λ (r + 1) - S.I.Λ r + ε)) *
          DqΩ (Abw S.FI) (fun Y => frS S.FI r (Fl r hr' Y).1) w (m + 1 + l) Y <
        DqΩ (Abw S.FI) (fun Y => frS S.FI r (Fl r hr' Y).1) w (m + 1) Y} with hE₂
  have hexp : ∀ {C' c' : ℝ}, b ≤ c' →
      C' * Real.exp (-c' * l) ≤ max C' 0 * Real.exp (-b * l) := by
    intro C' c' hc
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (le_max_right _ _))
  have hbound : ρ E₁ + ρ E₂ ≤
      ENNReal.ofReal (((M + 1) * K ^ 2 + (max C₁ 0 + max C₂ 0)) * Real.exp (-b * l)) := by
    calc _ ≤ ENNReal.ofReal (max C₁ 0 * Real.exp (-b * l)) +
          ENNReal.ofReal (max C₂ 0 * Real.exp (-b * l)) :=
          add_le_add ((hG (m + 1) l).trans (ENNReal.ofReal_le_ofReal (hexp (min_le_left _ _))))
            ((hD (m + 1) l).1.trans (ENNReal.ofReal_le_ofReal (hexp (min_le_right _ _))))
      _ = ENNReal.ofReal ((max C₁ 0 + max C₂ 0) * Real.exp (-b * l)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le)
  refine le_trans ?_ ((measure_union_le _ _).trans hbound)
  refine measure_mono_ae ?_
  filter_upwards [hu.frame, hwF, hu.bdd] with Y ⟨E, _, hE⟩ ⟨E', hE'u, hE'⟩ hbdd hY
  by_contra hno
  have hno' : Y ∉ E₁ ∪ E₂ := hno
  rw [Set.mem_union, not_or, hE₁, hE₂, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt] at hno'
  obtain ⟨g1, g2⟩ := hno'
  simp only [not_exists, not_lt] at g1
  refine hY ?_
  obtain ⟨c, s, hcs⟩ := exists_comb hE hE'u hE'
  have hpos : ∀ n, 0 < gramDet (Abw S.FI n Y * S.frG Fl hr Y) := fun n =>
    gramDet_Abw_pos S.FI n Y (Fl r hr' Y)
  set Q := S.frG Fl hr Y with hQ
  -- the quotient lengths in one step
  have hDstep : ∀ n, S.quotLen Fl hr u n Y ≤ K * S.quotLen Fl hr u (n + 1) Y := by
    intro n
    have e : res (Abw S.FI (n + 1) Y * Q) (Abw S.FI (n + 1) Y *ᵥ u Y) = Abw S.FI (n + 1) Y *ᵥ
        (u Y - Q *ᵥ coef (Abw S.FI (n + 1) Y * Q) (Abw S.FI (n + 1) Y *ᵥ u Y)) := by
      rw [res, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    have h1 := eucl_res_le (hpos n) (Abw S.FI n Y *ᵥ u Y)
      (coef (Abw S.FI (n + 1) Y * Q) (Abw S.FI (n + 1) Y *ᵥ u Y))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub] at h1
    change eucl (res (Abw S.FI n Y * Q) (Abw S.FI n Y *ᵥ u Y)) ≤
      K * eucl (res (Abw S.FI (n + 1) Y * Q) (Abw S.FI (n + 1) Y *ᵥ u Y))
    rw [e]
    exact h1.trans (hfwd Y n _)
  refine ⟨Real.exp (l * (S.I.Λ (r - 1) - S.I.Λ r + ε)),
    Real.exp (l * (S.I.Λ (r + 1) - S.I.Λ r + ε)), (M + 1) * K ^ 2, (Real.exp_pos _).le,
    (Real.exp_pos _).le, by positivity, ?_, fun v => ?_, ?_, ?_⟩
  · have e : Real.exp (l * (S.I.Λ (r - 1) - S.I.Λ r + ε)) *
        Real.exp (l * (S.I.Λ (r + 1) - S.I.Λ r + ε)) = Real.exp (-(2 * ε) * l) := by
      rw [← Real.exp_add]; congr 1; rw [hεdef]; ring
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  · have h1 := g1 v
    have e : cocB S.FI (SL2.aSL (-(l : ℝ))) (SL2.aSL (-((m + 1 : ℕ) : ℝ)) • Y) *ᵥ
        ((Abw S.FI (m + 1) Y * Q) *ᵥ v) = (Abw S.FI (m + 1 + l) Y * Q) *ᵥ v := by
      rw [Abw_add S.FI (m + 1) l Y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, eucl, eucl, ← Real.sqrt_sq (Real.exp_pos (l * (S.I.Λ (r - 1) - S.I.Λ r + ε))).le,
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (h1.trans (le_of_eq ?_))
    congr 1
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · change DqΩ _ _ u _ _ ≤ _ * DqΩ _ _ u _ _
    rw [DqΩ_comb hcs _ (hpos _), DqΩ_comb hcs _ (hpos _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)
  · obtain ⟨c', hc', hcn⟩ : ∃ c' : Fin r → ℝ,
        S.choiceVec Fl hr u m Y = Abw S.FI m Y *ᵥ (u Y - Q *ᵥ c') ∧
        eucl (S.choiceVec Fl hr u m Y) ≤ (M + 1) * S.quotLen Fl hr u m Y := by
      have hD0 : 0 ≤ S.quotLen Fl hr u m Y := eucl_nonneg _
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · refine ⟨0, ?_, ?_⟩
        · rw [choiceVec, ite_eq_left rfl, Matrix.mulVec_zero, sub_zero, Abw_zero, Matrix.one_mulVec]
        · rw [choiceVec, ite_eq_left rfl]
          have e : S.quotLen Fl hr u 0 Y = eucl (res Q (u Y)) := by
            change eucl (res (Abw S.FI 0 Y * Q) (Abw S.FI 0 Y *ᵥ u Y)) = _
            rw [Abw_zero, Matrix.one_mul, Matrix.one_mulVec]
          rw [e]
          refine hbdd.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
          linarith
      · refine ⟨coef (Abw S.FI m Y * Q) (Abw S.FI m Y *ᵥ u Y), ?_, ?_⟩
        · rw [choiceVec, ite_eq_right hm0.ne', refVec, res, Matrix.mulVec_sub,
            ← Matrix.mulVec_mulVec]
        · rw [choiceVec, ite_eq_right hm0.ne']
          change S.quotLen Fl hr u m Y ≤ _
          nlinarith
    have e1 : cocB S.FI (SL2.aSL (-((1 : ℕ) : ℝ))) (SL2.aSL (-(m : ℝ)) • Y) *ᵥ
        S.choiceVec Fl hr u m Y = Abw S.FI (m + 1) Y *ᵥ (u Y - Q *ᵥ c') := by
      rw [hc', Matrix.mulVec_mulVec, ← Abw_add S.FI m 1 Y]
    have e2 : S.refVec Fl hr u (m + 1) Y =
        res (Abw S.FI (m + 1) Y * Q) (Abw S.FI (m + 1) Y *ᵥ (u Y - Q *ᵥ c')) := by
      have e3 : Abw S.FI (m + 1) Y *ᵥ (u Y - Q *ᵥ c') = Abw S.FI (m + 1) Y *ᵥ u Y +
          (Abw S.FI (m + 1) Y * Q) *ᵥ (-c') := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, sub_eq_add_neg]
      rw [e3, res_add (hpos _), refVec]
    rw [e1, e2]
    refine (eucl_sub_res_le (hpos _) _).trans ((hbwd Y m _).trans ?_)
    rw [← hc']
    calc K * eucl (S.choiceVec Fl hr u m Y) ≤ K * ((M + 1) * (K * S.quotLen Fl hr u (m + 1) Y)) :=
          mul_le_mul_of_nonneg_left (hcn.trans (mul_le_mul_of_nonneg_left (hDstep m)
            (by linarith))) (by linarith)
      _ = _ := by ring

end Setting

end Sat21
end RationalBilliards
