/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma58_Corollary59

/-!
# The growth of the last quotient, for the points of a stratum

"Then `log b_j = λ_k j + o_ℙ(j)` on compact hits, and both `D_j` and `d / b_j` tend to zero"
(tex 1955-1956), with `b_j = ‖T_a : F_j / G_j → F_Y / G_Y‖`, `D_j = d b_j`, `d = e^{-j}`:
`Setting.log_bj` for the Hodge quotient norms, and `Setting.log_bj_flat` for the two norms of the
paper, a flat norm at the earlier end and the norm of the projected quotient at the terminal end, on
compact hits.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

/-- the quotient norm of the class of `u` modulo the column span of `P`, for the norm `nrm` -/
noncomputable def quotNorm {d r : ℕ} (nrm : (Fin d → ℝ) → ℝ) (P : Matrix (Fin d) (Fin r) ℝ)
    (u : Fin d → ℝ) : ℝ := ⨅ a : Fin r → ℝ, nrm (u + P *ᵥ a)

/-- the quotient norm of a norm that is comparable to the Hodge norm -/
theorem quotNorm_comparable {d r : ℕ} {nrm : (Fin d → ℝ) → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ x, eucl x ≤ c₀ * nrm x ∧ nrm x ≤ c₀ * eucl x) {P : Matrix (Fin d) (Fin r) ℝ}
    (hP : 0 < gramDet P) (u : Fin d → ℝ) :
    eucl (res P u) ≤ c₀ * quotNorm nrm P u ∧ quotNorm nrm P u ≤ c₀ * eucl (res P u) := by
  have hn : ∀ x, 0 ≤ nrm x := fun x => by
    have := (eucl_nonneg x).trans (h x).1
    exact nonneg_of_mul_nonneg_right this hc₀
  constructor
  · rw [quotNorm, Real.mul_iInf_of_nonneg hc₀.le]
    refine le_ciInf fun a => ?_
    have h1 := eucl_res_le hP u (-a)
    rw [Matrix.mulVec_neg, sub_neg_eq_add] at h1
    exact h1.trans (h _).1
  · have e : res P u = u + P *ᵥ (-coef P u) := by rw [res, Matrix.mulVec_neg, sub_eq_add_neg]
    refine (ciInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact hn _⟩ (-coef P u)).trans ?_
    rw [e]; exact (h _).2

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- `|λ_k| < 1` for `1 ≤ k ≤ 2n` (Theorem 1.11 and the symmetry of the spectrum) -/
theorem abs_lam_lt_one {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ S.dimB) : |S.lam k| < 1 := by
  have := S.isProb
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  have hlam : ∀ l, S.lam l = S.I.Λ l - S.I.Λ (l - 1) := fun _ => rfl
  have hdec : ∀ l, 1 ≤ l → l + 1 ≤ S.dimB → S.lam (l + 1) < S.lam l := by
    intro l hl hl'
    have hgap := S.I.Λ_gap (S.I.G.V.N - 2 - l) (by omega) (by omega)
    rw [show S.I.G.V.N - 2 - (S.I.G.V.N - 2 - l) = l by omega] at hgap
    rw [hlam, hlam, Nat.add_sub_cancel]
    linarith
  have hanti : ∀ l, 1 ≤ l → ∀ t, l + t ≤ S.dimB → S.lam (l + t) ≤ S.lam l := by
    intro l hl t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih => intro ht; exact (hdec (l + t) (by omega) (by omega)).le.trans (ih (by omega))
  have h1 : S.lam 1 < 1 := by
    rw [hlam, Nat.sub_self, S.I.Λ_zero, sub_zero]; exact S.I.Λ_one_lt
  have h2 : -1 < S.lam S.dimB := by
    have e0 := S.I.Λ_symm (l := 0) (Nat.zero_le _)
    have e1 := S.I.Λ_symm (l := 1) (by omega)
    rw [Nat.sub_zero, S.I.Λ_zero] at e0
    rw [hlam, hd, e0, e1]
    linarith [S.I.Λ_one_lt]
  refine abs_lt.2 ⟨?_, ?_⟩
  · have := hanti k hk (S.dimB - k) (by omega)
    rw [Nat.add_sub_cancel' hk'] at this
    linarith
  · have := hanti 1 le_rfl (k - 1) (by omega)
    rw [Nat.add_sub_cancel' hk] at this
    linarith

/-- **`log b_j = λ_k j + o_ℙ(j)`** (tex 1949-1956), for the Hodge quotient norms at both ends, with
exponential bounds and on all hits: for `ε > 0` there are `C`, `c > 0` with
`ρ{|log b_j - λ_k j| > ε j} ≤ C e^{-cj}` for all `j`.  `ν` satisfies the hypotheses of Theorem 1.10,
`F_•` is its canonical flag, `Y ∼ ρ = ν`, `k = r + 1`, `1 ≤ k ≤ 2n`.  `u(Y)` is any
representative (measurable or not) of a generator of `F_Y / G_Y`; `b_j` does not depend on it
(`bj_eq`). -/
theorem log_bj {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl)
    {r : ℕ} (hr : r + 1 ≤ S.dimB) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ u : S.Base → Fin S.dimB → ℝ,
      (∀ᵐ Y ∂(ν.map (τB S.FI)), ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
        snocCol (S.frG Fl hr Y) (u Y) = frS S.FI (r + 1) (Fl (r + 1) hr Y).1 * E) →
      ∀ j : ℕ, ν.map (τB S.FI) {Y | ¬ (0 < S.bj Fl hr u j Y ∧
        |Real.log (S.bj Fl hr u j Y) - S.lam (r + 1) * j| ≤ ε * j)} ≤
          ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have := S.coverFacts
  have := S.isProb
  have := h.prob
  obtain ⟨Cb, hCb, hL⟩ := h.exists_law
  set ρ := ν.map (τB S.FI) with hρdef
  have := hL.prob
  have hwT := S.isTerminal_wCan h Fl hFl hr
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ S.dimB := Nat.le_of_succ_le hr
  set w := S.I.wCan S.FI (Fl r hr') (Fl (r + 1) hr) with hwdef
  have hwF := hwT.frame
  obtain ⟨C, c, hc, hD⟩ := tail_D S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
    S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb ρ hL.height hr (hm r hr') (hπ r hr')
    (hFU r hr') (hm (r + 1) hr) (hπ (r + 1) hr) (hFU (r + 1) hr) hwF hε
  refine ⟨2 * max C 0, c, hc, fun u hu j => ?_⟩
  have hb : ENNReal.ofReal (C * Real.exp (-c * j)) + ENNReal.ofReal (C * Real.exp (-c * j)) ≤
      ENNReal.ofReal (2 * max C 0 * Real.exp (-c * j)) := by
    have h1 : C * Real.exp (-c * j) ≤ max C 0 * Real.exp (-c * j) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    refine (add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h1)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans ?_ ((measure_union_le _ _).trans ((add_le_add (hD 0 j).1 (hD 0 j).2).trans hb))
  refine measure_mono_ae ?_
  filter_upwards [hu, hwF] with Y hY hY' hbad
  by_contra hno
  have hno' := hno
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at hno'
  obtain ⟨g1, g2⟩ := hno'
  refine hbad ?_
  have hpos := fun j => DqΩ_pos S.FI hY' j
  rw [S.bj_eq Fl hr hY hY' j]
  simp only [zero_add] at g1 g2
  have e0 : S.quotLen Fl hr w 0 Y =
      DqΩ (Abw S.FI) (fun Y => frS S.FI r (Fl r hr' Y).1) w 0 Y := rfl
  have h0 := hpos 0
  have hj := hpos j
  have hbp : 0 < S.bj Fl hr w j Y := div_pos h0 hj
  refine ⟨hbp, abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 : Real.exp (j * (S.lam (r + 1) - ε)) ≤ S.bj Fl hr w j Y := (le_div_iff₀ hj).2 g2
    have h2 := (Real.le_log_iff_exp_le hbp).2 h1
    linarith
  · have h1 : S.bj Fl hr w j Y ≤ Real.exp (j * (S.lam (r + 1) + ε)) := (div_le_iff₀ hj).2 g1
    have h2 := (Real.log_le_iff_le_exp hbp).2 h1
    linarith

/-- (D) `b_j` for the two norms of the paper (tex 1935-1941, 1949-1955), in Hodge-orthonormal
coordinates: `nrmE Z` is the norm of `B` at an earlier point `Z` ("on each earlier patch choose a
flat Euclidean norm on `F/G` by the orthogonal representative in `F`"), and `nrmT Y` the norm of `B`
at a terminal point `Y` ("at the terminal end use the norm of the projected quotient").  The length
of the class of `u(Y)` in `F_Y / G_Y` is the quotient norm of `nrmT Y`, and the length of its
transport in `F_j / G_j` the quotient norm of `nrmE (a_{-j} Y)`. -/
noncomputable def bjFlat (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {r : ℕ} (hr : r + 1 ≤ S.dimB)
    (nrmE nrmT : S.Base → (Fin S.dimB → ℝ) → ℝ) (u : S.Base → Fin S.dimB → ℝ) (j : ℕ)
    (Y : S.Base) : ℝ :=
  quotNorm (nrmT Y) (S.frG Fl hr Y) (u Y) /
    quotNorm (nrmE (SL2.aSL (-(j : ℝ)) • Y)) (Abw S.FI j Y * S.frG Fl hr Y) (Abw S.FI j Y *ᵥ u Y)

/-- **Tex 1949-1956 in the flat norms, on compact hits**: "Then `log b_j = λ_k j + o_ℙ(j)` on
compact hits, and both `D_j` and `d/b_j` tend to zero", `D_j = d b_j`, `d = e^{-j}`.

`KE` and `KT` are the sets of the working charts at the earlier and at the terminal end, on which
the norms `nrmE` and `nrmT` are comparable to the Hodge norm with a constant `c₀` ("uniformly
comparable to the ordinary quotient norm on compact boxes").  The restriction to `Y ∈ KT`,
`a_{-j} Y ∈ KE` is "on compact hits"; convergence is in probability.  The two norms may differ at a
point that lies in both sets.  At the terminal end the paper uses the norm of the projected quotient
in `(πY₂)^⊥ / ℝπY₂`; this space is `B_Y`, and the norm is `nrmT Y`. -/
theorem log_bj_flat {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl)
    {r : ℕ} (hr : r + 1 ≤ S.dimB) (KE KT : Set S.Base)
    (nrmE nrmT : S.Base → (Fin S.dimB → ℝ) → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hE : ∀ Z ∈ KE, ∀ x, eucl x ≤ c₀ * nrmE Z x ∧ nrmE Z x ≤ c₀ * eucl x)
    (hT : ∀ Y ∈ KT, ∀ x, eucl x ≤ c₀ * nrmT Y x ∧ nrmT Y x ≤ c₀ * eucl x)
    (u : S.Base → Fin S.dimB → ℝ)
    (hu : ∀ᵐ Y ∂(ν.map (τB S.FI)), ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (S.frG Fl hr Y) (u Y) = frS S.FI (r + 1) (Fl (r + 1) hr Y).1 * E) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j : ℕ => ν.map (τB S.FI) {Y | Y ∈ KT ∧
      SL2.aSL (-(j : ℝ)) • Y ∈ KE ∧ ε * j < |Real.log (S.bjFlat Fl hr nrmE nrmT u j Y) -
        S.lam (r + 1) * j|}) atTop (𝓝 0)) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun j : ℕ => ν.map (τB S.FI) {Y | Y ∈ KT ∧
      SL2.aSL (-(j : ℝ)) • Y ∈ KE ∧ δ < Real.exp (-(j : ℝ)) * S.bjFlat Fl hr nrmE nrmT u j Y})
        atTop (𝓝 0)) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun j : ℕ => ν.map (τB S.FI) {Y | Y ∈ KT ∧
      SL2.aSL (-(j : ℝ)) • Y ∈ KE ∧ δ < Real.exp (-(j : ℝ)) / S.bjFlat Fl hr nrmE nrmT u j Y})
        atTop (𝓝 0) := by
  have hlim : ∀ {C c : ℝ}, 0 < c →
      Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c * j))) atTop (𝓝 0) := by
    intro C c hc
    have h1 : Tendsto (fun j : ℕ => C * Real.exp (-c * j)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j : ℕ => Real.exp (-c * j)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith))
      simpa using h2.const_mul C
    simpa using ENNReal.tendsto_ofReal h1
  -- the flat `b_j` and the Hodge `b_j` differ by a bounded factor
  have hkey : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      ν.map (τB S.FI) {Y | Y ∈ KT ∧ SL2.aSL (-(j : ℝ)) • Y ∈ KE ∧
        ¬ (0 < S.bjFlat Fl hr nrmE nrmT u j Y ∧ |Real.log (S.bjFlat Fl hr nrmE nrmT u j Y) -
          S.lam (r + 1) * j| ≤ ε * j)} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
    intro ε hε
    obtain ⟨C, c, hc, hb⟩ := S.log_bj h hFl hr (half_pos hε)
    refine ⟨C, c, hc, ?_⟩
    have hev : ∀ᶠ j : ℕ in atTop, |Real.log (c₀ ^ 2)| ≤ ε / 2 * j := by
      have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hε)
      exact h1.eventually_ge_atTop _
    filter_upwards [hev] with j hj
    refine le_trans (measure_mono_ae ?_) (hb u hu j)
    filter_upwards [hu] with Y hY ⟨hK, hKj, hbad⟩ ⟨hbp, hbl⟩
    refine hbad ?_
    have hposP : ∀ n, 0 < gramDet (Abw S.FI n Y * S.frG Fl hr Y) := fun n =>
      gramDet_Abw_pos S.FI n Y (Fl r (Nat.le_of_succ_le hr) Y)
    have hP0 : 0 < gramDet (S.frG Fl hr Y) := by
      have := hposP 0; rwa [Abw_zero, Matrix.one_mul] at this
    have h0 := quotNorm_comparable hc₀ (hT Y hK) hP0 (u Y)
    have h1 := quotNorm_comparable hc₀ (hE _ hKj) (hposP j) (Abw S.FI j Y *ᵥ u Y)
    have e0 : S.quotLen Fl hr u 0 Y = eucl (res (S.frG Fl hr Y) (u Y)) := by
      change eucl (res (Abw S.FI 0 Y * S.frG Fl hr Y) (Abw S.FI 0 Y *ᵥ u Y)) = _
      rw [Abw_zero, Matrix.one_mul, Matrix.one_mulVec]
    have e1 : S.quotLen Fl hr u j Y =
        eucl (res (Abw S.FI j Y * S.frG Fl hr Y) (Abw S.FI j Y *ᵥ u Y)) := rfl
    rw [← e0] at h0
    rw [← e1] at h1
    have hD0 : 0 < S.quotLen Fl hr u 0 Y := DqΩ_pos S.FI hY 0
    have hDj : 0 < S.quotLen Fl hr u j Y := DqΩ_pos S.FI hY j
    set q₀ := quotNorm (nrmT Y) (S.frG Fl hr Y) (u Y) with hq₀
    set q₁ := quotNorm (nrmE (SL2.aSL (-(j : ℝ)) • Y)) (Abw S.FI j Y * S.frG Fl hr Y)
      (Abw S.FI j Y *ᵥ u Y) with hq₁
    have hq0p : 0 < q₀ := (mul_pos_iff_of_pos_left hc₀).1 (hD0.trans_le h0.1)
    have hq1p : 0 < q₁ := (mul_pos_iff_of_pos_left hc₀).1 (hDj.trans_le h1.1)
    have hbf : S.bjFlat Fl hr nrmE nrmT u j Y = q₀ / q₁ := rfl
    have hbfp : 0 < S.bjFlat Fl hr nrmE nrmT u j Y := by rw [hbf]; exact div_pos hq0p hq1p
    have hlog : |Real.log (S.bjFlat Fl hr nrmE nrmT u j Y) - Real.log (S.bj Fl hr u j Y)| ≤
        |Real.log (c₀ ^ 2)| := by
      have a1 := Real.log_le_log hD0 h0.1
      have a2 := Real.log_le_log hq0p h0.2
      have a3 := Real.log_le_log hDj h1.1
      have a4 := Real.log_le_log hq1p h1.2
      rw [Real.log_mul hc₀.ne' hq0p.ne'] at a1
      rw [Real.log_mul hc₀.ne' hD0.ne'] at a2
      rw [Real.log_mul hc₀.ne' hq1p.ne'] at a3
      rw [Real.log_mul hc₀.ne' hDj.ne'] at a4
      rw [hbf, bj, Real.log_div hq0p.ne' hq1p.ne', Real.log_div hD0.ne' hDj.ne', Real.log_pow]
      push_cast
      refine (abs_le.2 ⟨?_, ?_⟩).trans (le_abs_self _) <;> linarith
    refine ⟨hbfp, ?_⟩
    have h5 := abs_sub_le (Real.log (S.bjFlat Fl hr nrmE nrmT u j Y)) (Real.log (S.bj Fl hr u j Y))
      (S.lam (r + 1) * j)
    linarith
  have hto : ∀ (s : ℕ → Set S.Base) (ε : ℝ), 0 < ε → (∀ᶠ j : ℕ in atTop, s j ⊆ {Y | Y ∈ KT ∧
      SL2.aSL (-(j : ℝ)) • Y ∈ KE ∧ ¬ (0 < S.bjFlat Fl hr nrmE nrmT u j Y ∧
        |Real.log (S.bjFlat Fl hr nrmE nrmT u j Y) - S.lam (r + 1) * j| ≤ ε * j)}) →
      Tendsto (fun j => ν.map (τB S.FI) (s j)) atTop (𝓝 0) := by
    intro s ε hε hs
    obtain ⟨C, c, hc, hb⟩ := hkey ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim (C := C) hc)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hb, hs] with j h1 h2 using (measure_mono h2).trans h1
  have hlam := abs_lt.1 (S.abs_lam_lt_one (k := r + 1) (by omega) hr)
  refine ⟨fun ε hε => hto _ ε hε (Eventually.of_forall fun j Y ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun h4 => absurd h3 (not_lt.2 h4.2)⟩), fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨ε, hεd⟩ : ∃ ε, ε = (1 - S.lam (r + 1)) / 2 := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεd]; linarith
    refine hto _ ε hε ?_
    have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε).eventually_ge_atTop
      (-Real.log δ)
    filter_upwards [hev] with j hj
    rintro Y ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ⟨hp, h4⟩ => absurd h3 (not_lt.2 ?_)⟩
    have h5 := (abs_le.1 h4).2
    rw [← Real.exp_log hp, ← Real.exp_add, ← Real.le_log_iff_exp_le hδ]
    have : ε * j = (1 - S.lam (r + 1)) * j - ε * j := by rw [hεd]; ring
    linarith
  · obtain ⟨ε, hεd⟩ : ∃ ε, ε = (1 + S.lam (r + 1)) / 2 := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεd]; linarith
    refine hto _ ε hε ?_
    have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε).eventually_ge_atTop
      (-Real.log δ)
    filter_upwards [hev] with j hj
    rintro Y ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun ⟨hp, h4⟩ => absurd h3 (not_lt.2 ?_)⟩
    have h5 := (abs_le.1 h4).1
    rw [← Real.exp_log hp, ← Real.exp_sub, ← Real.le_log_iff_exp_le hδ]
    have : ε * j = (1 + S.lam (r + 1)) * j - ε * j := by rw [hεd]; ring
    linarith

end Setting

end Sat21
end RationalBilliards
