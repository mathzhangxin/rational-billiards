/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec09_Lemma92
import RationalBilliards.Sec08_Matching.LiftedLine
import RationalBilliards.Sec08_Matching.CorrectionNegativeStages

/-!
# Lemma 8.3: the correction `P_Y T` has size `1 / b_j`

`Setting.lemma_8_3` (tex 3092–3117), with the estimate (8.6): for every orbit closure of every
stratum (`Setting`), every measure `ν` with the hypotheses of Theorem 1.10 (`Setting.Initial`) and
every choice of the data of the stages (`Setting.StageData`; they exist), with no further premise.

* `StageData.b`: the factor `b_j` of (5.4), (5.8);
* `Setting.Visit`: a source `p` at the time `-j` and its terminal point `Y = a_j p`, with the flat
  matrix `T` of the transport.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- (D) **`b_j(Y)`**: the norm of the transport `F_j/G_j → F_Y/G_Y`, `F = F_{r+1}`, `G = F_r`
(tex 1946–1957), in the Hodge norms -/
noncomputable def StageData.b (D : S.StageData ν) {r : ℕ} (hr : r + 1 ≤ S.dimB) (j : ℕ)
    (Y : unitAreaLocus S.P.A) : ℝ := Sat15Com.bT S.I S.FI D.Fl hr j Y

/-- (D) **a visit**: `p` is a marked source in the compact set `K` (over a single-branch point, in
the sheet of the Borel section of the marked cover, "the unique marked lift"), `Y = a_j pr(p)` its
terminal point, whose marked lift lies in the compact set `L` -/
structure Visit (S : Setting g κ) (K L : Set S.I.G.Mt) (j : ℕ) (Y : unitAreaLocus S.P.A)
    (p : S.I.G.Mt) : Prop where
  mem : p ∈ K
  good : S.I.G.pr p ∈ S.I.G.good
  marked : S.I.G.sec (S.I.G.pr p) = p
  terminal : Y = SL2.aSL (j : ℝ) • S.I.G.pr p
  mem_terminal : S.I.G.sec Y ∈ L

/-- (D) the flat matrix `T` of the transport from the marked source `p` to the marked terminal point
`Y = a_j pr(p)` -/
noncomputable def transp (S : Setting g κ) (j : ℕ) (p : S.I.G.Mt) :
    (Fin S.I.G.V.dV → ℝ) ≃ₗ[ℝ] (Fin S.I.G.V.dV → ℝ) := S.I.G.ρ (Sat13Rel.trMat S.I.G j p)⁻¹

/-- `T` is the matrix of the transport: it carries the marked source at the time `j` to the marked
terminal point, `a_j p` and its image under the deck map being the two lifts of `Y`; in the
developed rows `T (e^j x) = X`, `T (e^{-j} y) = Y₂` -/
theorem Visit.transp_dev {K L : Set S.I.G.Mt} {j : ℕ} {Y : unitAreaLocus S.P.A} {p : S.I.G.Mt}
    (h : S.Visit K L j Y p) :
    S.I.G.dev (S.I.G.sec Y) = (S.transp j p (Real.exp j • (S.I.G.dev p).1),
      S.transp j p (Real.exp (-j) • (S.I.G.dev p).2)) := by
  have hY : S.I.G.pr (SL2.aSL (j : ℝ) • p) = Y := by rw [S.I.G.pr_smul, h.terminal]
  have hg : S.I.G.pr (SL2.aSL (j : ℝ) • p) ∈ S.I.G.good := by
    rw [S.I.G.pr_smul]; exact (S.I.G.smul_mem_good_iff _ _).2 h.good
  have h1 := Sat10Rel.mk_spec hg
  rw [hY] at h1
  have h2 : S.I.G.sec Y = (Sat13Rel.trMat S.I.G j p)⁻¹ • SL2.aSL (j : ℝ) • p := by
    rw [eq_inv_smul_iff]; exact h1
  rw [h2, S.I.G.dev_deck, S.I.G.dev_aSL]
  rfl

/-- **Lemma 8.3** (tex 3092–3101), with **(8.6)**: "For unit inputs, `b_j ‖P_Y T‖ ≪ 1`. Moreover,
when `S ≠ K`, the operator `b_j T` modulo `T D` has image in the terminal lifted next line up to
`o(1)`, with zero limiting `Q` component in (7.3)."

The order of the constants: the compact sets `K` of marked sources and `L` of marked terminal points
("on the retained patches"), the bound `C_P` of the projections ("The projection is uniformly
bounded", tex 3089) and the loss `ε`; then the constant `C`, the first time `j₀`, and at each time
an exceptional set `Bad j` of terminal points, of `ν` mass at most `ε`.

* Positive stages `0 ≤ ℓ < n`, where `k = 2n - ℓ = r + 1` (these are the stages with `S ≠ K`, or
  `ℓ = 0 … n - 1` in general; the assertion does not use `S ≠ K`).  `D₀` is any plane that contains
  `x`, `y` and `Ê_ℓ` at the source: the plane `D = span(x, y, Ê_ℓ, S)` of (7.2) is one.  `P_Y` is
  any linear map of norm at most `C_P` that vanishes on `T D₀`: the projection of tex 3083–3090 is
  one. First assertion: `b_j ‖P_Y T v‖ ≤ C ‖v‖`.  Second assertion: with the vector `ê =
  Sat17Com.eH` of the terminal lifted plane `Ê_{ℓ+1,Y}`, `‖ê‖ ≤ C`, dual to the unit representative
  `f_Y` of `F_Y/G_Y`, the vector `b_j T v` differs from a multiple of `ê`, of size at most `C ‖v‖`,
  by an element of `T span(x, y, Ê_ℓ) ⊂ T D` and an error of norm at most `C e^{-ε₁ j} ‖v‖`.  The
  line of `ê` is in `Ê_{ℓ+1,Y}`, whose `Q` component in (7.3) is zero, so the limit has zero `Q`
  component.
* Negative stages `1 ≤ k ≤ n`, `k = r + 1`, where `S = K`: `D₀` is any plane that contains
  `D = π⁻¹ F_k^⊥`; the first assertion. -/
theorem lemma_8_3 (h : S.Initial ν) (D : S.StageData ν) {K L : Set S.I.G.Mt} (hK : IsCompact K)
    (hL : IsCompact L) {CP : ℝ} (hCP : 0 ≤ CP) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    (∀ ℓ < D.n, ∀ {r : ℕ} (_ : r + (ℓ + 1) = S.dimB) (hr1 : r + 1 ≤ S.dimB),
      ∃ (C ε₁ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus S.P.A)), 0 ≤ C ∧ 0 < ε₁ ∧
        (∀ j ≥ j₀, ν (Bad j) ≤ ε) ∧ ∀ j ≥ j₀, ∀ Y ∉ Bad j, ∀ p, S.Visit K L j Y p →
          (∀ D₀ : Submodule ℝ (Fin S.I.G.V.dV → ℝ), (S.I.G.dev p).1 ∈ D₀ → (S.I.G.dev p).2 ∈ D₀ →
            (∀ u, S.I.ptLift S.FI D.Fl ℓ p *ᵥ u ∈ D₀) →
            ∀ PY : (Fin S.I.G.V.dV → ℝ) →ₗ[ℝ] (Fin S.I.G.V.dV → ℝ), (∀ v, ‖PY v‖ ≤ CP * ‖v‖) →
              (∀ v ∈ D₀, PY (S.transp j p v) = 0) →
              ∀ v, D.b hr1 j Y * ‖PY (S.transp j p v)‖ ≤ C * ‖v‖) ∧
          (∃ e, Sat17Com.eH S.I S.FI D.Fl hr1 ℓ Y =
            S.I.ptLift S.FI D.Fl (ℓ + 1) (S.I.G.sec Y) *ᵥ e) ∧
          ‖Sat17Com.eH S.I S.FI D.Fl hr1 ℓ Y‖ ≤ C ∧
          S.I.G.V.Ωf (Sat17Com.eH S.I S.FI D.Fl hr1 ℓ Y) (Sat17Com.fN S.I S.FI D.Fl hr1 Y) = 1 ∧
          ∀ v, ∃ t : ℝ, |t| ≤ C * ‖v‖ ∧ ∃ u ∈ Sat17Com.coreD S.I S.FI D.Fl ℓ p,
            ‖D.b hr1 j Y • S.transp j p v - t • Sat17Com.eH S.I S.FI D.Fl hr1 ℓ Y -
              S.transp j p u‖ ≤ C * Real.exp (-(ε₁ * j)) * ‖v‖) ∧
    ∀ {r : ℕ} (_ : r + 1 ≤ D.n) (hr1 : r + 1 ≤ S.dimB),
      ∃ (C : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus S.P.A)), 0 ≤ C ∧
        (∀ j ≥ j₀, ν (Bad j) ≤ ε) ∧ ∀ j ≥ j₀, ∀ Y ∉ Bad j, ∀ p, S.Visit K L j Y p →
          ∀ D₀ : Submodule ℝ (Fin S.I.G.V.dV → ℝ),
            (∀ v, (∀ u, S.I.G.V.Ωf v (S.I.ptLift S.FI D.Fl (r + 1) p *ᵥ u) = 0) → v ∈ D₀) →
            ∀ PY : (Fin S.I.G.V.dV → ℝ) →ₗ[ℝ] (Fin S.I.G.V.dV → ℝ), (∀ v, ‖PY v‖ ≤ CP * ‖v‖) →
              (∀ v ∈ D₀, PY (S.transp j p v) = 0) →
              ∀ v, D.b hr1 j Y * ‖PY (S.transp j p v)‖ ≤ C * ‖v‖ := by
  have := S.coverFacts
  have := h.prob
  have := S.isProb
  obtain ⟨e, he, -, hev⟩ : ∃ e : ℝ≥0∞, e ≠ 0 ∧ True ∧ e + (e + e) ≤ ε :=
    ⟨ε / 3, ENNReal.div_ne_zero.2 ⟨hε, by norm_num⟩, trivial, by
      rw [← add_assoc, ENNReal.add_thirds]⟩
  refine ⟨fun ℓ hℓ r hr hr1 => ?_, fun {r} hrn hr1 => ?_⟩
  · have hℓ2 : 2 * (ℓ + 1) ≤ S.dimB := by
      have : ℓ < S.dimB / 2 := hℓ
      omega
    have ht := S.I.tightSeq_qnPin_any S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
      S.hdich S.huniq S.osel S.hmb ν h.carried h.uInv h.height D.Fl D.flag.1 hr1 D.lab univ
      (by rw [preimage_univ, measure_univ]; exact one_ne_zero)
    obtain ⟨Cq, hq⟩ := ht e (pos_iff_ne_zero.2 he)
    have hst : StratumDisc2.stageMeas ν D.lab univ = ν := by
      simp [StratumDisc2.stageMeas]
    rw [hst] at hq
    obtain ⟨C₈, j₈, B₈, h80, h8, k8⟩ := Sat15Com.exists_pyt S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
      S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height
      h.ae_good (StageData.diag D) (gap_Γ S.I) D.flag hℓ2 hr hr1 hK hL hCP (le_max_right Cq 0) he
    obtain ⟨C₉, ε₁, j₉, B₉, h90, hε₁, h9, k9⟩ := Sat17Com.exists_line S.hg S.hκ S.x₀ S.hμ.affine
      S.hμ.ergodic S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys
      h.height h.ae_good (StageData.diag D) (gap_Γ S.I) D.flag hℓ2 hr hr1 hK hL (le_max_right Cq 0)
          he
    refine ⟨max C₈ C₉, ε₁, max j₈ j₉, fun j => {Y | Cq < S.I.qnPin S.FI D.Fl hr1 j Y} ∪
      (B₈ j ∪ B₉ j), h80.trans (le_max_left _ _), hε₁, fun j hj => ?_, fun j hj Y hY p hp => ?_⟩
    · exact (measure_union_le _ _).trans ((add_le_add (hq j) ((measure_union_le _ _).trans
        (add_le_add (h8 j ((le_max_left _ _).trans hj)) (h9 j ((le_max_right _ _).trans
            hj))))).trans
        hev)
    · simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hY
      have hq' := hY.1.trans (le_max_left Cq 0)
      refine ⟨fun D₀ a1 a2 a3 PY b1 b2 v => ?_, ?_⟩
      · exact (k8 j Y hY.2.1 p hp.mem hp.good hp.marked hp.terminal hp.mem_terminal hq' D₀ a1 a2 a3
          PY b1 b2 v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · obtain ⟨c1, c2, c3, c4⟩ := k9 j Y hY.2.2 p hp.mem hp.good hp.marked hp.terminal
          hp.mem_terminal hq'
        refine ⟨⟨_, rfl⟩, c2.trans (le_max_right _ _), c3, fun v => ?_⟩
        obtain ⟨d1, u, hu, d2⟩ := c4 v
        refine ⟨_, d1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), u, hu,
          d2.trans ?_⟩
        gcongr
        exact le_max_right _ _
  · obtain ⟨C, j₀, Bad, h0, h1, h2⟩ := Sat15Com.exists_pyt_neg S.hg S.hκ S.x₀ S.hμ.affine
      S.hμ.ergodic
      S.hμ.support S.hdich S.huniq S.I S.FI S.osel ν h.uInv h.height h.ae_good (StageData.diag D)
      (gap_Γ S.I) D.flag hrn hr1 hK hL hCP hε
    exact ⟨C, j₀, Bad, h0, h1, fun j _ Y hY p hp => h2 j Y hY p hp.mem hp.good hp.marked hp.terminal
      hp.mem_terminal⟩

end Setting
end Sat21
end RationalBilliards

