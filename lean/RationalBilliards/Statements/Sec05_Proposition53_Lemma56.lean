/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma58_Corollary59
import RationalBilliards.Sec08_Matching.ExceptionalSources

/-!
# Section 5 for the points of a stratum: Proposition 5.3 (ii) and Lemma 5.6

* `Setting.prop_5_3_ii` (tex 1709–1713): the backward volume and the backward operator norm on the
  planes `F_i` of the canonical flag, almost surely and with exponentially small exceptional
  probabilities, uniformly over the earlier measures;
* `Setting.lemma_5_6` (tex 1853–1864): the contraction on `y^⊥`, uniformly in `j`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) the earlier law `ν_s = (a_{-s})_* ν`, `s ∈ ℕ`, on `M` -/
noncomputable abbrev lawAt (ν : Measure (unitAreaLocus S.P.A)) (s : ℕ) :
    Measure (unitAreaLocus S.P.A) := ν.map fun y => SL2.aSL (-(s : ℝ)) • y

variable {S} in
/-- the lift of the earlier law is the earlier law of the lift -/
theorem Initial.map_τB_lawAt {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) (s : ℕ) :
    (S.lawAt ν s).map (τB S.FI) = (ν.map (τB S.FI)).map fun x => SL2.aSL (-(s : ℝ)) • x := by
  have hX : Measurable fun x : unitAreaLocus S.P.A => SL2.aSL (-(s : ℝ)) • x :=
    (continuous_const_smul _).measurable
  have hZ : Measurable fun x : S.Base => SL2.aSL (-(s : ℝ)) • x :=
    (continuous_const_smul _).measurable
  rw [lawAt, Measure.map_map (measurable_τB S.FI) hX, Measure.map_map hZ (measurable_τB S.FI)]
  exact Measure.map_congr (h.ae_good.mono fun x hx => τB_smul S.FI _ hx)

/-- **Proposition 5.3 (ii)** (tex 1709–1713).  `ν` satisfies the hypotheses of Theorem 1.10, `F_•`
is the canonical flag of `ν` and all earlier laws (`Initial.exists_flag`), `1 ≤ i ≤ 2n`, and
`ρ_s = (a_{-s})_* ρ`, `ρ` the lift of `ν` to `M̃ / Γ`.  `A = A(a_{-j}, Y)|_B`.

1. For every `s` and `ρ_s`-almost every `Y`: `j⁻¹ log Jac(A|_{F_i(Y)}) → -Λ_i`, and for every
   `ε > 0`, `‖A|_{F_i(Y)}‖ ≤ e^{j(-λ_i + ε)}` for all large `j`.
2. For every `ε > 0` there are `C` and `c > 0` such that for **all** `s` and `j` the inequalities
   `|log Jac(A|_{F_i(Y)}) + j Λ_i| ≤ ε j` and `‖A|_{F_i(Y)}‖ ≤ e^{j(-λ_i + ε)}` hold outside
   `ρ_s`-mass `C e^{-cj}`.

`‖A|_F‖ ≤ e^{…}` is written out for the vectors `F v` of the plane, `F` its frame. -/
theorem prop_5_3_ii {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν j) Fl) {i : ℕ} (hi : 0 < i)
    (hin : i ≤ S.dimB) :
    (∀ s : ℕ, ∀ᵐ Y ∂((S.lawAt ν s).map (τB S.FI)),
      Tendsto (fun j : ℕ => S.logJacB (SL2.aSL (-(j : ℝ))) (Fl i hin Y) / j) atTop
        (𝓝 (-S.Λ i)) ∧
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ v : Fin i → ℝ,
        eucl (Abw S.FI j Y *ᵥ (frS S.FI i (Fl i hin Y).1 *ᵥ v)) ≤
          Real.exp (j * (-S.lam i + ε)) * eucl (frS S.FI i (Fl i hin Y).1 *ᵥ v)) ∧
    ∀ ε > 0, ∃ C c : ℝ, 0 < c ∧ ∀ s j : ℕ,
      ((S.lawAt ν s).map (τB S.FI)).real
        {Y | ε * j < |S.logJacB (SL2.aSL (-(j : ℝ))) (Fl i hin Y) + j * S.Λ i|} ≤
          C * Real.exp (-c * j) ∧
      ((S.lawAt ν s).map (τB S.FI)).real {Y | ∃ v : Fin i → ℝ,
        Real.exp (j * (-S.lam i + ε)) * eucl (frS S.FI i (Fl i hin Y).1 *ᵥ v) <
          eucl (Abw S.FI j Y *ᵥ (frS S.FI i (Fl i hin Y).1 *ᵥ v))} ≤ C * Real.exp (-c * j) := by
  have := S.coverFacts
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  obtain ⟨Cb, hCb, hL⟩ := h.exists_law
  have hLs : ∀ s : ℕ, S.Law Cb ((S.lawAt ν s).map (τB S.FI)) := fun s => by
    rw [h.map_τB_lawAt s]; exact hL.earlier s
  have hlam : S.lam i = S.I.Λ i - S.I.Λ (i - 1) := rfl
  have key : ∀ ε > 0, ∃ C c : ℝ, 0 < c ∧ ∀ s j : ℕ,
      ((S.lawAt ν s).map (τB S.FI)).real
        {Y | ε * j < |S.logJacB (SL2.aSL (-(j : ℝ))) (Fl i hin Y) + j * S.Λ i|} ≤
          C * Real.exp (-c * j) ∧
      ((S.lawAt ν s).map (τB S.FI)).real {Y | ∃ v : Fin i → ℝ,
        Real.exp (j * (-S.lam i + ε)) * eucl (frS S.FI i (Fl i hin Y).1 *ᵥ v) <
          eucl (Abw S.FI j Y *ᵥ (frS S.FI i (Fl i hin Y).1 *ᵥ v))} ≤ C * Real.exp (-c * j) := by
    intro ε hε
    obtain ⟨C₁, c₁, hc₁, h₁⟩ := growth_jac_stratum S.FI i (fun a : S.Loci => a.1) S.ht S.ht_reg
      S.loc₀ hin (S.Λ i) (S.hrate i hin) hε Cb hCb
    obtain ⟨C₂, c₂, hc₂, h₂⟩ := backward_opNorm_of_oseledets S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine
      S.hμ.ergodic S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel i hi hin Cb hCb
      hε
    have hmono : ∀ {C' c' : ℝ} (N : ℕ), C' ≤ max (max C₁ C₂) 0 → min c₁ c₂ ≤ c' →
        C' * Real.exp (-c' * N) ≤ max (max C₁ C₂) 0 * Real.exp (-(min c₁ c₂) * N) := by
      intro C' c' N h1 h2
      refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_right _ _)
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    refine ⟨max (max C₁ C₂) 0, min c₁ c₂, lt_min hc₁ hc₂, fun s j => ?_⟩
    have hρ := hLs s
    set ρ := (S.lawAt ν s).map (τB S.FI) with hρdef
    have := hρ.prob
    obtain ⟨hm, hπ, hFU, -, -, -⟩ := hFl s
    have hσ : IsProbabilityMeasure (ρ.map (Fl i hin)) :=
      (Measure.isProbabilityMeasure_map_iff (hm i hin).aemeasurable).2 inferInstance
    have hbase : (ρ.map (Fl i hin)).map (fun z => piB S.FI i z.1) = ρ := by
      have hπm : Measurable fun z : S.Planes i => piB S.FI i z.1 :=
        (continuous_piB S.FI i).measurable.comp measurable_subtypeVal
      rw [Measure.map_map hπm (hm i hin)]
      have e : (fun z : S.Planes i => piB S.FI i z.1) ∘ Fl i hin = id := funext (hπ i hin)
      rw [e, Measure.map_id]
    have hpre : ∀ T : Set (S.Planes i), ρ.real (Fl i hin ⁻¹' T) ≤ (ρ.map (Fl i hin)).real T :=
      fun T => ENNReal.toReal_mono (measure_ne_top _ _)
        (Measure.le_map_apply (hm i hin).aemeasurable T)
    constructor
    · refine le_trans ?_ (hmono j ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _))
      exact (hpre {z | ε * j < |S.logJacB (SL2.aSL (-(j : ℝ))) z + j * S.Λ i|}).trans
        (h₁ j ρ hρ.prob hρ.height _ hσ (hFU i hin) hbase)
    · refine le_trans ?_ (hmono j ((le_max_right _ _).trans (le_max_left _ _)) (min_le_right _ _))
      refine le_trans ?_ (h₂ j ρ hρ.prob hρ.uInv hρ.height _ hσ (hFU i hin) hbase)
      refine le_trans (measureReal_mono ?_) (hpre _)
      rintro Y ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have h3 := pow_lt_pow_left₀ hv (mul_nonneg (Real.exp_pos _).le (eucl_nonneg _)) two_ne_zero
      rw [mul_pow, eucl_sq, eucl_sq, ← Real.exp_natCast_mul] at h3
      change _ < (cocB S.FI (SL2.aSL (-(j : ℝ))) (piB S.FI i (Fl i hin Y).1) *ᵥ _) ⬝ᵥ _
      rw [hπ i hin Y]
      refine lt_of_eq_of_lt (congrArg (· * _) (congrArg Real.exp ?_)) h3
      rw [hlam]; push_cast; ring
  refine ⟨fun s => ?_, key⟩
  have := (hLs s).prob
  have hae : ∀ n : ℕ, ∀ᵐ Y ∂((S.lawAt ν s).map (τB S.FI)), ∀ᶠ j : ℕ in atTop,
      |S.logJacB (SL2.aSL (-(j : ℝ))) (Fl i hin Y) + j * S.Λ i| ≤ 1 / ((n : ℝ) + 1) * j ∧
      ∀ v : Fin i → ℝ, eucl (Abw S.FI j Y *ᵥ (frS S.FI i (Fl i hin Y).1 *ᵥ v)) ≤
          Real.exp (j * (-S.lam i + 1 / ((n : ℝ) + 1))) *
            eucl (frS S.FI i (Fl i hin Y).1 *ᵥ v) := by
    intro n
    obtain ⟨C, c, hc, H⟩ := key (1 / ((n : ℝ) + 1)) (by positivity)
    filter_upwards [L57R.ae_eventually_notMem_of_exp _ hc fun j => (H s j).1,
      L57R.ae_eventually_notMem_of_exp _ hc fun j => (H s j).2] with Y h1 h2
    filter_upwards [h1, h2] with j hj1 hj2
    refine ⟨not_lt.1 hj1, fun v => ?_⟩
    by_contra hcon
    exact hj2 ⟨v, not_le.1 hcon⟩
  filter_upwards [ae_all_iff.2 hae] with Y hY
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hY n).and (eventually_gt_atTop 0))
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨⟨h1, -⟩, h0⟩ := hN j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast h0
    rw [Real.dist_eq, sub_neg_eq_add, show S.logJacB (SL2.aSL (-(j : ℝ))) (Fl i hin Y) / j + S.Λ i =
      (S.logJacB (SL2.aSL (-(j : ℝ))) (Fl i hin Y) + j * S.Λ i) / j by field_simp, abs_div,
      abs_of_pos hj0]
    exact ((div_le_iff₀ hj0).2 h1).trans_lt hn
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [hY n] with j hj v
    refine (hj.2 v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (eucl_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-! ### Lemma 5.6 -/

/-- (D) **(5.3) for one time `l`** (tex 1856–1860): at every center `p = (x, y)` of the marked cover
above `Z`, `e^{-l} ‖A(a_{-l}, p)|_{y^⊥}‖ ≤ C e^{-δ l}` in the ambient harmonic norms at `p` and
`a_{-l} p`.  `y^⊥ = {w ∈ V : Ω(w, y) = 0}`, `harmQ` is the square of the harmonic norm, and in the
marked cover flat transport is the identity of `V`.
The kernel coordinate of `harmQ` is in the tangent kernel `K`, so on `π⁻¹ B` this is the `J` norm;
for the ambient norm, with the coordinate in the full labelled kernel, see
`Setting.lemma_5_6_ambient` (`Statements/Sec05_Lemma55_56_FullKernel.lean`). -/
def YperpAt (C δ : ℝ) (l : ℕ) (Z : unitAreaLocus S.P.A) : Prop :=
  ∀ p : S.I.G.Mt, S.I.G.pr p = Z → ∀ w : Fin S.I.G.V.dV → ℝ, S.I.G.V.Ωf w (S.I.G.dev p).2 = 0 →
    Real.exp (-(l : ℝ)) * √(S.I.G.harmQ (SL2.aSL (-(l : ℝ)) • p) w) ≤
      C * Real.exp (-(δ * l)) * √(S.I.G.harmQ p w)

/-- `w = t y + w'` with `t = Ω(x, w)`, `w' ∈ π⁻¹ B`, is a harmonic-orthogonal decomposition of a
vector of `y^⊥`: `|w|² = t² + |w'|²` -/
theorem yperp_split (p : S.I.G.Mt) (w : Fin S.I.G.V.dV → ℝ)
    (hw : S.I.G.V.Ωf w (S.I.G.dev p).2 = 0) :
    ∃ (t : ℝ) (w' : Fin S.I.G.V.dV → ℝ), w = t • (S.I.G.dev p).2 + w' ∧
      S.I.G.inB p (S.I.G.V.absP w') ∧ S.I.G.harmQ p w = t ^ 2 + S.I.G.harmQ p w' := by
  have hRS : L57R.RowSplit S.I.G := S.T.hRS
  set x' := (S.I.G.dev p).1
  set y := (S.I.G.dev p).2
  set t := S.I.G.V.Ωf x' w
  set w' := w - t • y
  have hΩanti : ∀ u v, S.I.G.V.Ωf u v = -S.I.G.V.Ωf v u := by
    intro u v
    have h := S.I.G.V.Ωf_self (u + v)
    simp only [map_add, LinearMap.add_apply, S.I.G.V.Ωf_self, zero_add, add_zero] at h
    linarith
  have hxy : S.I.G.V.Ωf x' y = 1 := S.I.G.dev_area p
  have hB : S.I.G.inB p (S.I.G.V.absP w') := by
    refine ⟨?_, ?_⟩
    · have : S.I.G.V.Ωf x' w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, hxy, t]
        ring
      exact this
    · have : S.I.G.V.Ωf y w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, S.I.G.V.Ωf_self, mul_zero, sub_zero]
        rw [hΩanti]
        have : S.I.G.V.Ωf w y = 0 := hw
        simp [this]
      exact this
  have hwdec : w = t • y + w' := by simp only [w']; abel
  refine ⟨t, w', hwdec, hB, ?_⟩
  -- the row `y` is its own harmonic lift, of norm one, and orthogonal to `B`
  have hy0 : (S.I.G.V.adapt y).2 - S.I.G.hs p *ᵥ S.I.G.V.absP y = 0 :=
    L57R.defect_eq_zero (hRS.hodge_y p) (hRS.harm_y p)
  have hy1 : (S.I.G.hL p *ᵥ S.I.G.V.absP y) ⬝ᵥ (S.I.G.hL p *ᵥ S.I.G.V.absP y) = 1 := by
    rw [← L57R.dot_hodgeG]; exact hRS.hodge_y p
  have hperp : (S.I.G.hL p *ᵥ S.I.G.V.absP y) ⬝ᵥ (S.I.G.hL p *ᵥ S.I.G.V.absP w') = 0 := by
    rw [← L57R.dot_hodgeG]
    have h1 := hRS.perp_y p (((S.I.G.bframe p).transpose * S.I.G.hodgeG p) *ᵥ S.I.G.V.absP w')
    rwa [S.I.G.bframe_proj hB] at h1
  have e1 : S.I.G.hL p *ᵥ S.I.G.V.absP w =
      t • (S.I.G.hL p *ᵥ S.I.G.V.absP y) + S.I.G.hL p *ᵥ S.I.G.V.absP w' := by
    rw [hwdec, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  have e2 : (S.I.G.V.adapt w).2 - S.I.G.hs p *ᵥ S.I.G.V.absP w =
      (S.I.G.V.adapt w').2 - S.I.G.hs p *ᵥ S.I.G.V.absP w' := by
    have h1 : (S.I.G.V.adapt w).2 - S.I.G.hs p *ᵥ S.I.G.V.absP w =
        t • ((S.I.G.V.adapt y).2 - S.I.G.hs p *ᵥ S.I.G.V.absP y) +
          ((S.I.G.V.adapt w').2 - S.I.G.hs p *ᵥ S.I.G.V.absP w') := by
      rw [hwdec, map_add, map_add, map_smul, map_smul, Prod.snd_add, Prod.smul_snd,
        Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
      abel
    rw [h1, hy0, smul_zero, zero_add]
  rw [S.I.G.harmQ_eq, S.I.G.harmQ_eq p w', e1, e2]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hy1,
    hperp, dotProduct_comm (S.I.G.hL p *ᵥ S.I.G.V.absP w') (S.I.G.hL p *ᵥ S.I.G.V.absP y)]
  ring

/-- **(5.3) at one time from the contraction of the relative cocycle at that time**, with the
constant `2` (proof of Lemma 5.6, tex 1866–1870) -/
theorem yperpAt_of_contraction {Z : unitAreaLocus S.P.A} (hZ : Z ∈ S.I.G.good) {δ : ℝ}
    (hδ1 : δ ≤ 1) {l : ℕ}
    (hl : √(extNormSq 1 (S.I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) Z)) ≤ Real.exp ((1 - δ) * l)) :
    S.YperpAt 2 δ l Z := by
  have hRS : L57R.RowSplit S.I.G := S.T.hRS
  -- at the center `s(Z)`
  have hsec : ∀ w : Fin S.I.G.V.dV → ℝ, S.I.G.V.Ωf w (S.I.G.dev (S.I.G.sec Z)).2 = 0 →
      Real.exp (-(2 * (l : ℝ))) * S.I.G.harmQ (SL2.aSL (-(l : ℝ)) • S.I.G.sec Z) w ≤
        2 * Real.exp (-(2 * (δ * l))) * S.I.G.harmQ (S.I.G.sec Z) w := by
    intro w hw
    obtain ⟨t, w', hdec, hB, hQ⟩ := S.yperp_split _ w hw
    set p := S.I.G.sec Z
    set y := (S.I.G.dev p).2
    set q := SL2.aSL (-(l : ℝ)) • p
    have hdev : (S.I.G.dev q).2 = Real.exp l • y := by
      change (S.I.G.dev (SL2.aSL (-(l : ℝ)) • p)).2 = _
      rw [S.I.G.dev_aSL]; simp [y]
    have hyl : S.I.G.harmQ q y = Real.exp (-(2 * (l : ℝ))) := by
      have h1 : y = Real.exp (-(l : ℝ)) • (S.I.G.dev q).2 := by
        rw [hdev, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      rw [h1, S.I.G.harmQ_smul, hRS.harm_y q, mul_one, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    set E := extNormSq 1 (S.I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) Z)
    have hE0 : 0 ≤ E := extNormSq_nonneg _
    have hE : E ≤ Real.exp (2 * ((1 - δ) * l)) := by
      rw [← Real.sq_sqrt hE0, two_mul, Real.exp_add, sq]
      exact mul_le_mul hl hl (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have hw'l : S.I.G.harmQ q w' ≤ E * S.I.G.harmQ p w' := S.I.G.harmQ_smul_le _ hZ hB
    have hsplit := S.I.G.harmQ_add_le q (t • y) w'
    rw [← hdec, S.I.G.harmQ_smul, hyl] at hsplit
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hexp1 : Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ))) ≤
        Real.exp (-(2 * (δ * l))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hexp2 : Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l)) =
        Real.exp (-(2 * (δ * l))) := by
      rw [← Real.exp_add]; ring_nf
    have hW0 := S.I.G.harmQ_nonneg p w'
    have hepos := Real.exp_pos (-(2 * (l : ℝ)))
    calc Real.exp (-(2 * (l : ℝ))) * S.I.G.harmQ q w
        ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * Real.exp (-(2 * (l : ℝ)))) +
            2 * (Real.exp (2 * ((1 - δ) * l)) * S.I.G.harmQ p w')) := by
          refine mul_le_mul_of_nonneg_left (hsplit.trans ?_) hepos.le
          have := hw'l.trans (mul_le_mul_of_nonneg_right hE hW0)
          linarith
      _ = 2 * t ^ 2 * (Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ)))) +
            2 * (Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l))) *
              S.I.G.harmQ p w' := by ring
      _ ≤ 2 * t ^ 2 * Real.exp (-(2 * (δ * l))) +
            2 * Real.exp (-(2 * (δ * l))) * S.I.G.harmQ p w' := by
          rw [hexp2]
          have := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ 2 * t ^ 2)
          linarith
      _ = 2 * Real.exp (-(2 * (δ * l))) * S.I.G.harmQ p w := by rw [hQ]; ring
  -- all centers above `Z`
  intro p hp w hw
  obtain ⟨γ, hγ⟩ := S.I.G.fiber (S.I.G.sec Z) p (by rw [S.I.G.pr_sec Z hZ.2, hp])
    (by rw [S.I.G.pr_sec Z hZ.2]; exact hZ.1)
  have e : S.I.G.ρ γ (S.I.G.ρ γ⁻¹ w) = w := by simp
  have hw0 : S.I.G.V.Ωf (S.I.G.ρ γ⁻¹ w) (S.I.G.dev (S.I.G.sec Z)).2 = 0 := by
    rw [← S.I.G.ρ_symp γ, e, ← hw, ← hγ, S.I.G.dev_deck]
  have h1 := hsec _ hw0
  rw [← S.I.G.harmQ_deck γ, ← S.I.G.harmQ_deck γ (S.I.G.sec Z), e, S.I.G.deck_comm, hγ] at h1
  have h2 := S.I.G.harmQ_nonneg p w
  have h3 := S.I.G.harmQ_nonneg (SL2.aSL (-(l : ℝ)) • p) w
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2, Real.sq_sqrt h3, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul]
  calc _ = Real.exp (-(2 * (l : ℝ))) * S.I.G.harmQ (SL2.aSL (-(l : ℝ)) • p) w := by
        congr 2; push_cast; ring
    _ ≤ 2 * Real.exp (-(2 * (δ * l))) * S.I.G.harmQ p w := h1
    _ ≤ 2 ^ 2 * Real.exp (-(2 * (δ * l))) * S.I.G.harmQ p w := by
        gcongr; norm_num
    _ = _ := by congr 3; push_cast; ring

/-- **Lemma 5.6 (Contraction on `y^⊥`)** (tex 1853–1864).  Let `ν` satisfy the hypotheses of
Theorem 1.10.  There are constants `C, c, δ > 0` such that for **all** `j` and `l`, with
`Z_j = a_{-j} Y`, `Y ∼ ν`:

1. outside mass `C e^{-cl}`, (5.3) holds: `e^{-l} ‖A(a_{-l}, Z_j)|_{y^⊥}‖ ≤ C e^{-δl}` in the
   ambient harmonic norm (`YperpAt`), at every center above `Z_j`;
2. for every `j`, almost surely (5.3) holds simultaneously for all sufficiently large `l`;
3. uniform control after arbitrarily small loss: for `η > 0` there is one `L` such that for every
   `j` the inequalities (5.3) for all `l ≥ L` hold simultaneously outside mass `η`.

The kernel coordinate of `harmQ` is in the tangent kernel `K`, so on `π⁻¹ B` (5.3)
is here in the `J` norm; for the ambient norm, with the coordinate in the full labelled kernel, see
`Setting.lemma_5_6_ambient` (`Statements/Sec05_Lemma55_56_FullKernel.lean`). -/
theorem lemma_5_6 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧
      (∀ j l : ℕ, S.lawAt ν j {Z | ¬ S.YperpAt C δ l Z} ≤ ENNReal.ofReal (C * Real.exp (-c * l))) ∧
      (∀ j : ℕ, ∀ᵐ Z ∂(S.lawAt ν j), ∀ᶠ l : ℕ in atTop, S.YperpAt C δ l Z) ∧
      ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℕ, ∀ j : ℕ,
        S.lawAt ν j {Z | ∃ l : ℕ, L ≤ l ∧ ¬ S.YperpAt C δ l Z} ≤ η := by
  have := S.coverFacts
  have := h.prob
  obtain ⟨⟨δ, hδ⟩, ⟨c, hc⟩, C₁, hT⟩ := Sat14Disc.exists_yperp_tail S.I S.hg S.hκ S.x₀ S.hμ.affine
    S.hμ.ergodic S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.FI S.osel ν h.carried
    h.uInv h.sys h.height
  have hY : ∀ {δ₁ δ₂ C C' : ℝ} {l : ℕ} {Z}, C ≤ C' → S.YperpAt C δ₁ l Z → δ₂ ≤ δ₁ → 0 ≤ C →
      S.YperpAt C' δ₂ l Z := by
    intro δ₁ δ₂ C C' l Z hC h1 h2 hC0 p hp w hw
    refine (h1 p hp w hw).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine mul_le_mul hC (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC0.trans hC)
    have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) l)
    linarith
  have hmain : ∀ j l : ℕ, S.lawAt ν j {Z | ¬ S.YperpAt (max C₁ 2) (min δ 1) l Z} ≤
      ENNReal.ofReal (max C₁ 2 * Real.exp (-c * l)) := by
    intro j l
    have hm : Measurable fun x : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • x :=
      (continuous_const_smul _).measurable
    set Bad : Set (unitAreaLocus S.P.A) := {Z | Real.exp ((1 - δ) * l) <
      √(extNormSq 1 (S.I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) Z))}
    have hsub : {Z | ¬ S.YperpAt (max C₁ 2) (min δ 1) l Z} ≤ᵐ[S.lawAt ν j] Bad := by
      filter_upwards [(h.earlier j).ae_good] with Z hZ hbad
      by_contra hcon
      refine hbad ?_
      have h1 : √(extNormSq 1 (S.I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) Z)) ≤
          Real.exp ((1 - δ) * l) := not_lt.1 hcon
      refine hY (le_max_right _ _) (S.yperpAt_of_contraction hZ (min_le_right δ 1)
        (h1.trans (Real.exp_le_exp.2 ?_))) le_rfl zero_le_two
      exact mul_le_mul_of_nonneg_right (by linarith [min_le_left δ 1]) (Nat.cast_nonneg _)
    refine (measure_mono_ae hsub).trans ?_
    have hBadm : MeasurableSet Bad :=
      measurableSet_lt measurable_const (((CocyclePinS.measurable_extNormSq _ 1).comp
        (measurable_relM' S.I.G _)).sqrt)
    rw [lawAt, Measure.map_apply hm hBadm]
    refine (hT j l).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hC0 : (0 : ℝ) < max (C₁ : ℝ) 2 := lt_max_of_lt_right two_pos
  have hgeo : Summable fun l : ℕ => max (C₁ : ℝ) 2 * Real.exp (-c * l) := by
    have h1 : Summable fun l : ℕ => Real.exp (-c) ^ l :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
    refine (h1.mul_left (max (C₁ : ℝ) 2)).congr fun l => ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  have htsum : ∑' l : ℕ, ENNReal.ofReal (max (C₁ : ℝ) 2 * Real.exp (-c * l)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hgeo]
    exact ENNReal.ofReal_ne_top
  refine ⟨max C₁ 2, c, min δ 1, hC0, hc, lt_min hδ one_pos, hmain, fun j => ?_, fun η hη => ?_⟩
  · filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top htsum
      (tsum_le_tsum (hmain j)))] with Z hZ
    filter_upwards [hZ] with l hl
    exact not_not.1 hl
  · obtain ⟨L, hL⟩ := ((ENNReal.tendsto_sum_nat_add _ htsum).eventually (ge_mem_nhds hη)).exists
    refine ⟨L, fun j => ?_⟩
    have hsub : {Z | ∃ l : ℕ, L ≤ l ∧ ¬ S.YperpAt (max C₁ 2) (min δ 1) l Z} ⊆
        ⋃ l : ℕ, {Z | ¬ S.YperpAt (max C₁ 2) (min δ 1) (l + L) Z} := by
      rintro Z ⟨l, hl, hZ⟩
      exact mem_iUnion.2 ⟨l - L, by rwa [mem_ofPred_eq, Nat.sub_add_cancel hl]⟩
    exact ((measure_mono hsub).trans (measure_iUnion_le _)).trans
      ((tsum_le_tsum fun l => hmain j (l + L)).trans hL)

end Setting

end Sat21
end RationalBilliards
