/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec11_Lemma115
import RationalBilliards.Statements.Sec10_Lemma101
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Sec11_Relative.Forecast

/-!
# Lemma 5.5, the second row of Lemma 5.8 and the estimate (11.4) for the points of a stratum

* `Setting.lemma_5_5` (tex 1798–1812): the relative exterior norms along the backward orbit, in both
  directions, uniformly over the earlier laws;
* `Setting.lemma_5_8_relative` (tex 1992–2012): the prefix estimate for the row `B₁ = E_n^*`;
* `Setting.eq_11_4` (tex 4745–4783): the decomposition of a bounded input along
  `P₊ ⊕ C_j ⊕ K` and the upper bound for `(⋀^{d₀} T_R)(p₀ ∧ w_𝓑)`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle MixedCase
open FlatGr StageRelV7 Pencils115 RelPrefix58 Cor59Alg

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) `M_i = max {Λ_b : 0 ≤ b ≤ 2n, 0 ≤ i - b ≤ r}` (tex 1793–1796), `r = dim K` -/
noncomputable def Mrate (i : ℕ) : ℝ := RelCocycle.relRate S.Λ S.dimB S.I.G.V.r i

/-- all rates are at most `Λ_n` -/
theorem Mrate_le (i : ℕ) : S.Mrate i ≤ S.Λ S.nB := by
  have := S.isProb
  unfold Mrate RelCocycle.relRate
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun b hb => ?_
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    exact L57R.Λ_le_mid S.I (Nat.lt_succ_iff.1 h1)
  · exact S.I.Λ_nonneg (Nat.div_le_self _ _)

/-- **Lemma 5.5 (Relative exterior norms)** (tex 1798–1812): "In the `J` norms, the logarithmic
exterior operator norm of the transport on `π⁻¹B` in degree `i` over a segment of length `j` differs
from `j M_i` by at most `ε j`, outside probability `C_ε e^{-c_ε j}`.  This holds in either direction
for the segment from `Z_{p+j}` to `Z_p`, uniformly in `p ≥ 0`."

`ν` satisfies the hypotheses of Theorem 1.10 and `Y ∼ ν`, `Z_p = a_{-p} Y`; the coordinates of
`𝓑 = π⁻¹B` are orthonormal for the `J` norm, and `extNormSq i T = ‖⋀^i T‖²`.  The first estimate is
for the transport from `Z_{p+j}` to `Z_p`, the second for the transport from `Z_p` to `Z_{p+j}`.
(The last sentence of the lemma, on compact endpoint restrictions in the original norms, is
`Setting.lemma_5_5_compact` in `Statements/Sec05_Lemma55_CompactEndpoints_Growth.lean`.) -/
theorem lemma_5_5 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) {i : ℕ}
    (hi : i ≤ S.dimB + S.I.G.V.r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ p j : ℕ,
      (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) {Z | ε * j <
        |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Z))) / 2
          - j * S.Mrate i|} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) ∧
      (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) {Z | ε * j <
        |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z)) / 2
          - j * S.Mrate i|} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  choose Cb hCb hH using fun a : S.Loci => h.height a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment S.hg S.hκ S.P.𝔐 (Sat6.hlen S.P.𝔐) ν h.sys ν
    ENNReal.one_ne_top (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ S.I.G.V.N - 2 then S.I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ S.I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact S.I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛΛ' : ∀ b ≤ S.I.G.V.N - 2, S.I.Λ b = Λ' b := fun b hb => by
    simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := S.I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
      S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel ν h.uInv h.ae_good Cb hCb
      (fun j a => hH a j))
  have hstep := S.I.stepTails_backwardClass S.hg S.hκ ν ⟨C, hC, hCs⟩
  have hrate : RelCocycle.relRate Λ' (S.I.G.V.N - 2) S.I.G.V.r i = S.Mrate i :=
    (L57R.relRate_congr hΛΛ').symm
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := S.I.G.relCocycle.ext_norm_bound_inv measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hi hε
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := S.I.G.relCocycle.ext_norm_bound measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hi hε
  rw [hrate] at h₁ h₂
  have hexp : ∀ {C' c' : ℝ} (j : ℕ), c₁ ⊓ c₂ ≤ c' → C' ≤ |C₁| + |C₂| →
      C' * Real.exp (-c' * j) ≤ (|C₁| + |C₂|) * Real.exp (-(c₁ ⊓ c₂) * j) := by
    intro C' c' j hc hC'
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h3 : Real.exp (-c' * j) ≤ Real.exp (-(c₁ ⊓ c₂) * j) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  refine ⟨|C₁| + |C₂|, c₁ ⊓ c₂, lt_min hc₁ hc₂, fun p j => ?_⟩
  have hcl : backwardClass ν (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) :=
    ⟨p, Nat.cast_nonneg p, rfl⟩
  have hp : IsProbabilityMeasure (ν.map fun y : unitAreaLocus S.P.A => SL2.aSL (-(p : ℝ)) • y) :=
    (h.earlier p).prob
  constructor
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((h₁ j _ hcl).trans (hexp j inf_le_left
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))))
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((h₂ j _ hcl).trans (hexp j inf_le_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))))

/-! ### The splitting `S^{[j]}` of Section 11.4 -/

/-- (D) `θ = Ω(πw, ·)|_{E_n}` (tex 4771), read on the frame `A(a_{-j}, Y) P(Y)` of `E_n(a_{-j} Y)`,
`P(Y)` the canonical frame of `E_n(Y)` -/
noncomputable def pairE (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (j : ℕ)
    (Y : unitAreaLocus S.P.A) (w : S.VB) : Fin S.nB → ℝ :=
  (GY S.I.G (S.Pk Fl S.nB) j Y)ᵀ *ᵥ (S.I.G.V.Jbᵀ *ᵥ Sat9Rel.bP w)

/-- (D) `‖b‖`: the dual Hodge norm on `E_n(a_{-j} Y)^*` of the class with pairing `b` -/
noncomputable abbrev dualNorm (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (j : ℕ)
    (Y : unitAreaLocus S.P.A) (b : Fin S.nB → ℝ) : ℝ :=
  qY S.I.G (S.Pk Fl S.nB) j Y b

/-- (D) **A terminal right inverse `σ_*` of `𝓑 → E_n^*`, of size at most `M`** (tex 1986–1996):
`σ_* = σ + (P(Y) H_c(Y), K_c(Y))`, `σ` the reference inverse ("the Hodge minimum norm absolute
inverse and zero kernel coordinate in `J`"), and the correction into `B₀ = E_n ⊕ K` has both
components of norm at most `M` for the dual Hodge norm at `Y`.  Every right inverse has this
form. -/
structure IsTerminalRel (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (M : ℝ)
    (Hc : unitAreaLocus S.P.A → Matrix (Fin S.nB) (Fin S.nB) ℝ)
    (Kc : unitAreaLocus S.P.A → Matrix (Fin S.I.G.V.r) (Fin S.nB) ℝ) : Prop where
  bdd : ∀ Y b, eucl (S.Pk Fl S.nB Y *ᵥ (Hc Y *ᵥ b)) ≤ M * S.dualNorm Fl 0 Y b ∧
    eucl (Kc Y *ᵥ b) ≤ M * S.dualNorm Fl 0 Y b

/-- (D) `S^{[j]} b = T_j⁻¹ σ_* T̄_j b ∈ 𝓑` at `Z_j = a_{-j} Y`, for the class with pairing `b` -/
noncomputable def SjRel (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
    (Hc : unitAreaLocus S.P.A → Matrix (Fin S.nB) (Fin S.nB) ℝ)
    (Kc : unitAreaLocus S.P.A → Matrix (Fin S.I.G.V.r) (Fin S.nB) ℝ) (j : ℕ)
    (Y : unitAreaLocus S.P.A) (b : Fin S.nB → ℝ) : S.VB :=
  S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y *ᵥ termV S.I.G (S.Pk Fl S.nB) (Hc Y) (Kc Y) Y b

/-- `T_R S^{[j]}` is the splitting pulled back to `Z_{j-R}` -/
theorem T_SjRel (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
    (Hc : unitAreaLocus S.P.A → Matrix (Fin S.nB) (Fin S.nB) ℝ)
    (Kc : unitAreaLocus S.P.A → Matrix (Fin S.I.G.V.r) (Fin S.nB) ℝ) {j R : ℕ} (hR : R ≤ j)
    (Y : unitAreaLocus S.P.A) (b : Fin S.nB → ℝ) :
    S.I.G.relCocycle.M (SL2.aSL (R : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *ᵥ S.SjRel Fl Hc Kc j Y b =
      S.SjRel Fl Hc Kc (j - R) Y b := by
  have e : SL2.aSL (R : ℝ) * SL2.aSL (-(j : ℝ)) = SL2.aSL (-((j - R : ℕ) : ℝ)) := by
    rw [SL2.aSL_mul]; congr 1; push_cast [Nat.cast_sub hR]; ring
  rw [SjRel, SjRel, Matrix.mulVec_mulVec, ← S.I.G.relCocycle.M_mul, e]

/-- **Lemma 5.8 (Prefix estimate), second row of the table** (tex 1992–2012), (5.6): `B₁ = E_n^*`,
`χ = -λ_n`, read on `𝓑 = π⁻¹B` after the projection `𝒫` along the tautological plane (tex
4753–4756).
For every size `M` and `ε > 0` there are `C`, `c > 0` such that for every terminal right inverse of
size at most `M` and all `R ≤ j`, outside `ν`-mass `C e^{-cR}`,
`‖T_R S^{[j]} b‖ ≤ e^{(-λ_n+ε)R} ‖b‖` for all `b`.
The moment bound (5.5), and both bounds with the `y` component that `𝒫` removes, are
`Setting.lemma_5_8_second_row` (`Statements/Sec05_Lemma58_Moment_Increments.lean`). -/
theorem lemma_5_8_relative {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl)
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ Hc Kc, S.IsTerminalRel Fl M Hc Kc → ∀ j R : ℕ, R ≤ j →
      ν {Y | ∃ b : Fin S.nB → ℝ, Real.exp ((-S.lam S.nB + ε) * R) * S.dualNorm Fl j Y b <
        eucl (S.I.G.relCocycle.M (SL2.aSL (R : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *ᵥ
          S.SjRel Fl Hc Kc j Y b)} ≤ ENNReal.ofReal (C * Real.exp (-c * R)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  obtain ⟨C, c, hc, H⟩ := (relPrefixTail_stratum S.I S.FI Fl S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.osel ν h.uInv h.sys h.height h.ae_good
    hFl).2 M hM ε hε
  refine ⟨C, c, hc, fun Hc Kc hT j R hR => ?_⟩
  have e : -S.lam S.nB = S.I.Λ (S.nB - 1) - S.I.Λ S.nB := by
    change -(S.I.Λ S.nB - S.I.Λ (S.nB - 1)) = _; ring
  simp only [S.T_SjRel Fl Hc Kc hR, e]
  exact H Hc Kc hT.bdd j R hR

/-- **(11.4)** (tex 4745–4783).  `ν` satisfies the hypotheses of Theorem 1.10, `F_•` is a canonical
flag of all earlier laws, `Y ∼ ν`, `Z = a_{-j} Y`, `T_R = A(a_R, Z)` on `𝓑 = B ⊕ K`, `P₊ = Ê_n(Z)`,
`S^{[j]}` the pulled-back terminal splitting for a terminal right inverse of size at most `M`.
For `ε > 0` there are `C`, `c > 0` such that for all `R ≤ j`, outside `ν`-mass `C e^{-cR}`:

1. every `w ∈ 𝓑` is `e + S^{[j]} θ + k` with `θ = Ω(πw, ·)|_{E_n}`, `e ∈ P₊`, `k ∈ K`;
2. let `ξ` be a unit covector on `K`, `K₀ = ker ξ`, and `p₀` the wedge of the columns of a frame
   `P₀` of `P₊ + K₀` (`n + r - 1` columns).  If `w = e + S^{[j]} θ + k` as in 1 and `|ξ(k)| ≤ v`,
   then `‖(⋀^{d₀} T_R)(p₀ ∧ w)‖ ≤ ‖p₀‖ e^{(Λ_n+ε)R} (e^{-(λ_n-ε)R} |w| + v)`.

The exceptional set does not depend on `w`, `v`, `ξ`, `p₀` ("All the bounds precede conditioning on
a row or label").  In the paper `k = z + u z_*`, `z ∈ K₀`, `u = ξ(k)`, and `k = Γ_j w` modulo
`S`, so that `ξ(k) = ξ Γ_j w` when `ξ` kills `S`; `w` and `p₀` are bounded there, here their norms
are written out.  Transport of the row point `Z` to the centre of the horocycle interval is the
identity in flat coordinates. -/
theorem eq_11_4 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl)
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ Hc Kc, S.IsTerminalRel Fl M Hc Kc → ∀ j R : ℕ, R ≤ j →
      ν {Y | ¬ ((∀ w : S.VB, ∃ e ∈ colSpan (S.Phat Fl (SL2.aSL (-(j : ℝ)) • Y)),
          ∃ k : Fin S.I.G.V.r → ℝ,
            w = e + S.SjRel Fl Hc Kc j Y (S.pairE Fl j Y w) + Fin.append 0 k) ∧
        ∀ (ξ : Fin S.I.G.V.r → ℝ)
          (P₀ : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin (S.nB + S.I.G.V.r - 1)) ℝ),
          eucl ξ = 1 →
          (∀ x : S.VB, x ∈ colSpan P₀ ↔ ∃ e ∈ colSpan (S.Phat Fl (SL2.aSL (-(j : ℝ)) • Y)),
            ∃ z : Fin S.I.G.V.r → ℝ, ξ ⬝ᵥ z = 0 ∧ x = e + Fin.append 0 z) →
          ∀ (w e : S.VB) (k : Fin S.I.G.V.r → ℝ) (v : ℝ),
            e ∈ colSpan (S.Phat Fl (SL2.aSL (-(j : ℝ)) • Y)) →
            w = e + S.SjRel Fl Hc Kc j Y (S.pairE Fl j Y w) + Fin.append 0 k → |ξ ⬝ᵥ k| ≤ v →
            Real.sqrt (gramDet (S.I.G.relCocycle.M (SL2.aSL (R : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *
              snocCol P₀ w)) ≤
              Real.sqrt (gramDet P₀) * Real.exp ((S.Λ S.nB + ε) * R) *
                (Real.exp (-((S.lam S.nB - ε) * R)) * eucl w + v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * R)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  have hn : S.nB ≤ S.dimB := Nat.div_le_self _ _
  have hFl0 : S.I.IsCanonFlag S.FI ν Fl := by
    have h0 := hFl 0
    simpa only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, Measure.map_id'] using h0
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := S.lemma_5_8_relative h hFl0 hM hε
  by_cases hdeg : S.nB + S.I.G.V.r - 1 ≤ S.dimB + S.I.G.V.r
  swap
  · omega
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := S.lemma_5_5 h hdeg hε
  refine ⟨|C₁| + |C₂|, c₁ ⊓ c₂, lt_min hc₁ hc₂, fun Hc Kc hT j R hR => ?_⟩
  have hexp : ∀ {C' c' : ℝ}, c₁ ⊓ c₂ ≤ c' →
      C' * Real.exp (-c' * R) ≤ |C'| * Real.exp (-(c₁ ⊓ c₂) * R) := by
    intro C' c' hc
    have hj : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h3 : Real.exp (-c' * R) ≤ Real.exp (-(c₁ ⊓ c₂) * R) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  have hX : Measurable fun x : unitAreaLocus S.P.A => SL2.aSL (-((j - R : ℕ) : ℝ)) • x :=
    (continuous_const_smul _).measurable
  have hbound : ENNReal.ofReal (C₁ * Real.exp (-c₁ * R)) +
      ENNReal.ofReal (C₂ * Real.exp (-c₂ * R)) ≤
      ENNReal.ofReal ((|C₁| + |C₂|) * Real.exp (-(c₁ ⊓ c₂) * R)) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hexp inf_le_left))
      (ENNReal.ofReal_le_ofReal (hexp inf_le_right))
  refine le_trans ?_ hbound
  refine le_trans ?_ (add_le_add (h₁ Hc Kc hT j R hR)
    ((Measure.le_map_apply hX.aemeasurable _).trans (h₂ (j - R) R).1))
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [h.ae_Pk_transport hFl hn j,
    S.I.ae_baseGood S.hg S.hκ S.x₀ S.FI ν h.ae_good Fl hFl0] with Y ht1 hbase hbad
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨g1, g2⟩ := hcon
  refine hbad ?_
  obtain ⟨⟨c₀, hc₀, hPt⟩, -⟩ := ht1
  obtain ⟨hP, hiso, hlag⟩ := frame_props S.I S.FI Fl hbase
  have hZR : SL2.aSL (-(R : ℝ)) • SL2.aSL (-((j - R : ℕ) : ℝ)) • Y = SL2.aSL (-(j : ℝ)) • Y := by
    rw [← mul_smul, SL2.aSL_mul]; congr 2; push_cast [Nat.cast_sub hR]; ring
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt, hZR] at g2
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at g1
  set Z : unitAreaLocus S.P.A := SL2.aSL (-(j : ℝ)) • Y with hZ
  set T := S.I.G.relCocycle.M (SL2.aSL (R : ℝ)) Z with hTdef
  set A₁ := S.I.G.relCocycle.A (SL2.aSL (-(j : ℝ))) Y with hA₁
  have hsymp : A₁ᵀ * S.I.G.V.Jb * A₁ = S.I.G.V.Jb := S.I.G.relCocycle.A_symp _ _
  have hAu : IsUnit A₁.det := isUnit_det_of_symp S.I.G.relCocycle.J_orth hsymp
  set G := GY S.I.G (S.Pk Fl S.nB) j Y with hG
  have hGe : G = A₁ * S.Pk Fl S.nB Y := GY_eq S.I _ j Y
  have hGpos : 0 < gramDet G := GY_pos S.I _ hP j
  have hGiso : Gᵀ * S.I.G.V.Jb * G = 0 := by rw [hGe]; exact iso_transport hsymp hiso
  have hGlag : IsLag S.I.G.V.Jb G := by rw [hGe]; exact lag_transport hsymp hAu hlag
  -- the absolute part of `S^{[j]} b` has pairing `b`
  have hbM : ∀ (a : SL(2, ℝ)) (x : unitAreaLocus S.P.A) (v : S.VB),
      Sat9Rel.bP (S.I.G.relCocycle.M a x *ᵥ v) = S.I.G.relCocycle.A a x *ᵥ Sat9Rel.bP v := by
    intro a x v
    obtain ⟨x, z, rfl⟩ : ∃ x z, v = Fin.append x z :=
      ⟨fun i => v (Fin.castAdd _ i), fun i => v (Fin.natAdd _ i), by
        funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
    rw [RelCocycle.M, extMat_mulVec, Sat9Rel.bP_append, Sat9Rel.bP_append]
  have hJo : S.I.G.V.Jbᵀ * S.I.G.V.Jb = 1 := S.I.G.relCocycle.J_orth
  have hpair : ∀ b, Gᵀ *ᵥ (S.I.G.V.Jbᵀ *ᵥ Sat9Rel.bP (S.SjRel Fl Hc Kc j Y b)) = b := by
    intro b
    rw [SjRel, hbM, termV, Sat9Rel.bP_append, hGe, pair_transport hsymp, Matrix.mulVec_add,
      Matrix.mulVec_add]
    have e1 : (S.Pk Fl S.nB Y)ᵀ *ᵥ (S.I.G.V.Jbᵀ *ᵥ yv S.I.G.V.Jb (S.Pk Fl S.nB Y) b) = b := by
      rw [yv, Matrix.mulVec_mulVec (M := S.I.G.V.Jbᵀ), hJo, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_gram hP),
        Matrix.one_mulVec]
    have e2 : (S.Pk Fl S.nB Y)ᵀ * S.I.G.V.Jbᵀ * S.Pk Fl S.nB Y = 0 := by
      have := congrArg Matrix.transpose hiso
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_zero, ← Matrix.mul_assoc] at this
    rw [e1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e2, Matrix.zero_mulVec,
      add_zero]
  constructor
  · -- the decomposition
    intro w
    set y := w - S.SjRel Fl Hc Kc j Y (S.pairE Fl j Y w) with hy
    have hy0 : Gᵀ *ᵥ (S.I.G.V.Jbᵀ *ᵥ Sat9Rel.bP y) = 0 := by
      rw [hy, map_sub, Matrix.mulVec_sub, Matrix.mulVec_sub, hpair, pairE, sub_self]
    obtain ⟨u, hu⟩ := hGlag (Sat9Rel.bP y) fun u => by
      rw [dot_mulVec_r, dot_mulVec_r, hy0, zero_dotProduct]
    have hu' : Sat9Rel.bP y = S.Pk Fl S.nB Z *ᵥ (c₀⁻¹ *ᵥ u) := by
      rw [hu, hPt, ← hGe, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hc₀,
        Matrix.mul_one]
    refine ⟨S.Phat Fl Z *ᵥ (c₀⁻¹ *ᵥ u), mem_colSpan_iff.2 ⟨_, rfl⟩,
      fun i => (y - S.Phat Fl Z *ᵥ (c₀⁻¹ *ᵥ u)) (Fin.natAdd _ i), ?_⟩
    have h3 : Sat9Rel.bP (y - S.Phat Fl Z *ᵥ (c₀⁻¹ *ᵥ u)) = 0 := by
      rw [map_sub, Sat9Rel.bP_hat, hu', sub_self]
    have h4 : (Fin.append 0 fun i => (y - S.Phat Fl Z *ᵥ (c₀⁻¹ *ᵥ u)) (Fin.natAdd _ i)) =
        y - S.Phat Fl Z *ᵥ (c₀⁻¹ *ᵥ u) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · rw [Fin.append_left]; exact (congrFun h3 a).symm
      · rw [Fin.append_right]
    rw [h4, hy]; abel
  · intro ξ P₀ hξ hspan w e k v he hw hv
    have hξ1 : ξ ⬝ᵥ ξ = 1 := by rw [← eucl_sq, hξ, one_pow]
    -- `k = z + u z_*`
    set z := k - (ξ ⬝ᵥ k) • ξ with hz
    have hz0 : ξ ⬝ᵥ z = 0 := by
      rw [hz, dotProduct_sub, dotProduct_smul, hξ1, smul_eq_mul, mul_one, sub_self]
    obtain ⟨a, ha⟩ := mem_colSpan_iff.1 ((hspan (e + Fin.append 0 z)).2 ⟨e, he, z, hz0, rfl⟩)
    have happ : ∀ (z z' : Fin S.I.G.V.r → ℝ) (t : ℝ), (Fin.append 0 (z + t • z') : S.VB) =
        Fin.append 0 z + t • Fin.append 0 z' := by
      intro z z' t
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
    have hk : (Fin.append 0 k : S.VB) = Fin.append 0 z + (ξ ⬝ᵥ k) • Fin.append 0 ξ := by
      rw [← happ, hz, sub_add_cancel]
    have hTz : T *ᵥ (Fin.append 0 ξ : S.VB) = Fin.append 0 ξ := by
      rw [hTdef, RelCocycle.M, extMat_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
    have hξn : eucl (Fin.append 0 ξ : S.VB) ≤ 1 := by
      refine (eucl_append_le _ _).trans ?_
      rw [hξ]; simp [eucl]
    have hG0 : 0 ≤ Real.sqrt (gramDet P₀) * Real.exp ((S.Λ S.nB + ε) * R) := by positivity
    have hG2 : gramDet (T * P₀) ≤
        (Real.sqrt (gramDet P₀) * Real.exp ((S.Λ S.nB + ε) * R)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (gramDet_nonneg _), mul_comm]
      refine (gramDet_mul_le_extNormSq T P₀).trans
        (mul_le_mul_of_nonneg_right ?_ (gramDet_nonneg _))
      rcases (extNormSq_nonneg (l := S.nB + S.I.G.V.r - 1) T).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      have h5 := (abs_le.1 g2).2
      have h6 := S.Mrate_le (S.nB + S.I.G.V.r - 1)
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have h7 : Real.log (extNormSq (S.nB + S.I.G.V.r - 1) T) ≤ 2 * ((S.Λ S.nB + ε) * R) := by
        have := mul_le_mul_of_nonneg_left h6 hR0
        linarith
      calc extNormSq (S.nB + S.I.G.V.r - 1) T
          = Real.exp (Real.log (extNormSq (S.nB + S.I.G.V.r - 1) T)) := (Real.exp_log h0).symm
        _ ≤ Real.exp (2 * ((S.Λ S.nB + ε) * R)) := Real.exp_le_exp.2 h7
        _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; rfl
    refine RelDirections.rel_wedge_upper T P₀ w (S.SjRel Fl Hc Kc j Y (S.pairE Fl j Y w))
      (Fin.append 0 ξ) a (ξ ⬝ᵥ k) ?_ hTz hξn hG0 hG2 ?_ hv
    · rw [ha]
      conv_lhs => rw [hw, hk]
      abel
    · refine (g1 (S.pairE Fl j Y w)).trans ?_
      have e3 : (-S.lam S.nB + ε) * (R : ℝ) = -((S.lam S.nB - ε) * R) := by ring
      rw [e3]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      -- the dual norm of `θ` is at most `|w|`
      have h8 : S.dualNorm Fl j Y (S.pairE Fl j Y w) = eucl (res G (Sat9Rel.bP w)) :=
        (eucl_res_eq hJo hGpos hGiso hGlag rfl).symm
      rw [h8]
      have h9 := Cor59Alg.eucl_res_le hGpos (Sat9Rel.bP w) 0
      rw [Matrix.mulVec_zero, sub_zero] at h9
      exact h9.trans (Sat9Rel.eucl_bP_le w)

end Setting

end Sat21
end RationalBilliards
