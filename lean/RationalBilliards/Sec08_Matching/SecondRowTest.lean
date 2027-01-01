/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.MatchedPairBounds
import RationalBilliards.Sec08_Matching.StripStage

/-!
# Testing the second row at `k = 2n`

Paper, tex 3480–3491: "If (eq:rowtest) fails, the linear functional on `D`
`x ↦ Ω(x, y') - e^{-r_*} Ω(x, y)` has norm bounded below in terms of `τ` on late visits.  Indeed,
`y' ∈ D'` is within `o(1)` of `D` by the graph meshes.  Here `D = span(x, y, S)` has radical `S`,
with the induced form uniformly nondegenerate on `D/S`."

* `row_split`: `D = span(x, y, S)`, from the count `dim (D ∩ K) + 2 = dim D` and `Ω(x, y) = 1`.
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Disc

open StratumDisc StageTestsV4 Thm18 MixedCase

/-! ## The linear algebra -/

section Lin

variable {V : VModel} {k : ℕ}

/-- **`D = span(x, y, S)`** (tex 3484–3485): in a plane `D = range F` with `x, y ∈ D`, `Ω(x, y) = 1`
and `dim (D ∩ K) + 2 = dim D`, every `v ∈ D` is `Ω(v, y) x + Ω(x, v) y` plus a vector of `D ∩ K` -/
theorem row_split (F : Matrix (Fin V.dV) (Fin k) ℝ) {cx cy : Fin k → ℝ}
    (hxy : V.Ωf (F *ᵥ cx) (F *ᵥ cy) = 1)
    (hrk : Module.finrank ℝ (LinearMap.ker (V.absP ∘ₗ F.mulVecLin)) + 2 = k) (c : Fin k → ℝ) :
    V.absP (F *ᵥ (c - V.Ωf (F *ᵥ c) (F *ᵥ cy) • cx - V.Ωf (F *ᵥ cx) (F *ᵥ c) • cy)) = 0 := by
  set f : (Fin k → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    ((V.Ωf.flip (F *ᵥ cy)) ∘ₗ F.mulVecLin).prod ((V.Ωf (F *ᵥ cx)) ∘ₗ F.mulVecLin) with hf
  have hfa : ∀ u, f u = (V.Ωf (F *ᵥ u) (F *ᵥ cy), V.Ωf (F *ᵥ cx) (F *ᵥ u)) := fun u => rfl
  have h1 : f cx = (1, 0) := by rw [hfa, hxy, V.Ωf_self]
  have h2 : f cy = (0, 1) := by rw [hfa, hxy, V.Ωf_self]
  have hsurj : Function.Surjective f := fun ⟨a, b⟩ => ⟨a • cx + b • cy, by
    rw [map_add, map_smul, map_smul, h1, h2]; simp⟩
  have h3 : Module.finrank ℝ (LinearMap.ker f) + 2 = k := by
    have h4 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at h4
    omega
  have hle : LinearMap.ker (V.absP ∘ₗ F.mulVecLin) ≤ LinearMap.ker f := fun u hu => by
    have h0 : V.absP (F *ᵥ u) = 0 := hu
    rw [LinearMap.mem_ker, hfa, VModel.Ωf_apply, VModel.Ωf_apply, h0]
    simp
  have he := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have h5 : c - V.Ωf (F *ᵥ c) (F *ᵥ cy) • cx - V.Ωf (F *ᵥ cx) (F *ᵥ c) • cy ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_sub, map_smul, map_smul, h1, h2, hfa]; simp
  rw [← he] at h5
  exact h5

end Lin

/-! ## The uniform row core -/

section Core

/-- the constant of the nondegeneracy on `D/S` -/
noncomputable def kapR (R : ℝ) : ℝ := 1 / (2 * R ^ 2)

/-- the admissible distance of `y'` from `D` -/
noncomputable def delR (R Om t : ℝ) : ℝ := kapR R * t / (2 * (kapR R + Om))

/-- the lower bound of the functional -/
noncomputable def dR (R t : ℝ) : ℝ := kapR R * t / 2

/-- the bound of the coefficients of the approximants of `y'` in `ℝy + S` (tex 3814–3815); `M` the
bound of the coefficients of the plane in its frame -/
noncomputable def cBrow (n : ℕ) (R R' Om M : ℝ) : ℝ :=
  Om * R * (R' + 1) + Real.sqrt n * (R' + 1 + Om * R * (R' + 1) * R) * M

/-- the bound of the frame pairings -/
noncomputable def CwR (p : ℕ) (R R' Om Mc L : ℝ) : ℝ :=
  p * (Om * Mc * R' + Real.exp (L + 1) * (Om * Mc * R))

lemma kapR_pos {R : ℝ} (hR : 1 ≤ R) : 0 < kapR R := by unfold kapR; positivity

lemma delR_pos {R Om t : ℝ} (hR : 1 ≤ R) (hO : 0 ≤ Om) (ht : 0 < t) : 0 < delR R Om t := by
  have := kapR_pos hR; unfold delR; positivity

lemma dR_pos {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) : 0 < dR R t := by
  have := kapR_pos hR; unfold dR; positivity

variable {V : VModel} {k n p : ℕ}

/-- **the row core of tex 3480–3490, proved** (`StripStage.RowCore` with its objects spelled out):
`x = F cx`, `y = F cy` bounded by `R`, `y'` bounded by `R'` and within `δ₀` of `D = range F`, the
cube
frame bounded by `Mc` with basis constant `Cb`, the coefficients of the plane bounded by `M` -/
theorem rowCore_lin (Ω : (Fin V.dV → ℝ) →L[ℝ] (Fin V.dV → ℝ) →L[ℝ] ℝ)
    (hΩ : ∀ u v, Ω u v = V.Ωf u v) {F : Matrix (Fin V.dV) (Fin k) ℝ} {cx cy : Fin k → ℝ}
    {y' : Fin V.dV → ℝ} {R R' Mc M Cb τr Brow Lκ : ℝ} (hR : 1 ≤ R) (hR' : 0 ≤ R')
    (hxy : V.Ωf (F *ᵥ cx) (F *ᵥ cy) = 1)
    (hrk : Module.finrank ℝ (LinearMap.ker (V.absP ∘ₗ F.mulVecLin)) + 2 = k)
    (hx : eucl (F *ᵥ cx) ≤ R) (hy : eucl (F *ᵥ cy) ≤ R) (hy' : eucl y' ≤ R')
    (hτ : 0 < τr) (hτ1 : τr ≤ 1) (hd : 0 < V.dV)
    (hdist : distTo (LinearMap.range F.mulVecLin) y' ≤
      delR R ‖Ω‖ (τr / Real.sqrt V.dV))
    {c₀ : Fin k → ℝ} {cw : Fin p → Fin k → ℝ} (h0 : ∀ i, eucl (F *ᵥ cw i) ≤ Mc)
    (hCb : 0 < Cb)
    (hbas : ∀ c, eucl (F *ᵥ c) ≤ 1 → ∃ (a₀ : ℝ) (al : Fin p → ℝ),
      c = a₀ • c₀ + ∑ i, al i • cw i ∧ |a₀| + ∑ i, |al i| ≤ Cb)
    (hM0 : 0 ≤ M) (hM : ∀ c, eucl (F *ᵥ c) ≤ 1 → ‖c‖ ≤ M)
    (hB : cBrow V.dV R R' ‖Ω‖ M ≤ Brow) :
    ∃ (u e : Fin V.dV → ℝ) (κ δ CbR : ℝ),
    F *ᵥ cy ∈ LinearMap.range F.mulVecLin ∧ u ∈ LinearMap.range F.mulVecLin ∧
    y' = u + e ∧ 0 ≤ κ ∧ ‖e‖ ≤ δ ∧
    (∀ v ∈ LinearMap.range F.mulVecLin, ∃ x ∈ LinearMap.range F.mulVecLin,
      ‖x‖ ≤ 1 ∧ κ * infDist v ((LinearMap.range F.mulVecLin ⊓ LinearMap.ker V.absP :
        Submodule ℝ (Fin V.dV → ℝ)) : Set (Fin V.dV → ℝ)) ≤ |Ω x v|) ∧
    0 < CbR ∧
    (∀ x ∈ LinearMap.range F.mulVecLin, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (al : Fin p → ℝ),
      x = a₀ • (F *ᵥ c₀) + ∑ i, al i • (F *ᵥ cw i) ∧ |a₀| + ∑ i, |al i| ≤ CbR) ∧
    0 < κ * (τr / Real.sqrt V.dV - δ) - ‖Ω‖ * δ ∧
    (∀ v ∈ (Submodule.span ℝ {F *ᵥ cy} ⊔ (LinearMap.range F.mulVecLin ⊓
        LinearMap.ker V.absP) : Submodule ℝ (Fin V.dV → ℝ)),
      ‖y' - v‖ < τr / Real.sqrt V.dV → ∃ (s : ℝ) (c : Fin k → ℝ), |s| ≤ Brow ∧
        ‖c‖ ≤ Brow ∧ V.absP (F *ᵥ c) = 0 ∧ v = s • (F *ᵥ cy) + F *ᵥ c) ∧
    CbR ≤ Real.sqrt V.dV * Cb ∧
    dR R (τr / Real.sqrt V.dV) ≤ κ * (τr / Real.sqrt V.dV - δ) - ‖Ω‖ * δ ∧
    ∀ r : ℝ, |r| ≤ Lκ + 1 →
      ∑ i, ‖Ω (F *ᵥ cw i) y' - Real.exp (-r) * Ω (F *ᵥ cw i) (F *ᵥ cy)‖ ≤
        CwR p R R' ‖Ω‖ Mc Lκ := by
  set t := τr / Real.sqrt V.dV with ht
  have hd1 : (1 : ℝ) ≤ V.dV := by exact_mod_cast hd
  have hsq : 1 ≤ Real.sqrt V.dV := Real.one_le_sqrt.2 hd1
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (hτ1.trans hsq)
  have hO := norm_nonneg Ω
  have hκ := kapR_pos hR
  have hR0 : 0 < R := by linarith
  have nE : ∀ v : Fin V.dV → ℝ, ‖v‖ ≤ eucl v := norm_le_eucl
  obtain ⟨u, hu, hue⟩ := Sat15Disc.exists_eucl_sub_eq (LinearMap.range F.mulVecLin) y'
  have hap : ∀ u v : Fin V.dV → ℝ, |Ω u v| ≤ ‖Ω‖ * ‖u‖ * ‖v‖ := fun u v => by
    rw [← Real.norm_eq_abs]; exact Ω.le_opNorm₂ u v
  -- the slope
  have key : dR R t ≤ kapR R * (t - delR R ‖Ω‖ t) - ‖Ω‖ * delR R ‖Ω‖ t := by
    have h1 : (kapR R + ‖Ω‖) * delR R ‖Ω‖ t = kapR R * t / 2 := by
      unfold delR; field_simp
    unfold dR; nlinarith
  refine ⟨u, y' - u, kapR R, delR R ‖Ω‖ t, Real.sqrt V.dV * Cb, ⟨cy, rfl⟩, hu, by abel, hκ.le,
    (nE _).trans (hue.le.trans hdist), ?_, by positivity, ?_, (dR_pos hR ht0).trans_le key, ?_,
    le_rfl, key, ?_⟩
  · -- nondegeneracy on `D/S`
    rintro _ ⟨c, rfl⟩
    set a := V.Ωf (F *ᵥ c) (F *ᵥ cy) with ha
    set b := V.Ωf (F *ᵥ cx) (F *ᵥ c) with hb
    have hs := row_split F hxy hrk c
    rw [← ha, ← hb] at hs
    have h1 : infDist (F *ᵥ c) ((LinearMap.range F.mulVecLin ⊓ LinearMap.ker V.absP :
        Submodule ℝ (Fin V.dV → ℝ)) : Set (Fin V.dV → ℝ)) ≤ (|a| + |b|) * R := by
      have hm : F *ᵥ (c - a • cx - b • cy) ∈ ((LinearMap.range F.mulVecLin ⊓
          LinearMap.ker V.absP : Submodule ℝ (Fin V.dV → ℝ)) : Set (Fin V.dV → ℝ)) :=
        ⟨⟨_, rfl⟩, hs⟩
      refine (infDist_le_dist_of_mem hm).trans ?_
      have e : F *ᵥ c - F *ᵥ (c - a • cx - b • cy) = a • (F *ᵥ cx) + b • (F *ᵥ cy) := by
        rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul]; abel
      rw [dist_eq_norm, e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg a, abs_nonneg b, (nE _).trans hx, (nE _).trans hy]
    have hk2 : kapR R * (2 * R) = 1 / R := by unfold kapR; field_simp
    rcases le_total |a| |b| with hab | hab
    · refine ⟨F *ᵥ (R⁻¹ • cx), ⟨_, rfl⟩, ?_, ?_⟩
      · rw [mulVec_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR0,
          inv_mul_le_one₀ hR0]
        exact (nE _).trans hx
      · rw [hΩ, mulVec_smul, map_smul, LinearMap.smul_apply, mulVecLin_apply, ← hb, smul_eq_mul,
          abs_mul, abs_of_pos (inv_pos.2 hR0)]
        calc _ ≤ kapR R * ((|a| + |b|) * R) := mul_le_mul_of_nonneg_left h1 hκ.le
          _ ≤ kapR R * ((2 * |b|) * R) := by gcongr; linarith
          _ = kapR R * (2 * R) * |b| := by ring
          _ = _ := by rw [hk2, one_div]
    · refine ⟨F *ᵥ (R⁻¹ • cy), ⟨_, rfl⟩, ?_, ?_⟩
      · rw [mulVec_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR0,
          inv_mul_le_one₀ hR0]
        exact (nE _).trans hy
      · have h3 : |V.Ωf (F *ᵥ cy) (F *ᵥ c)| = |a| := by
          have h4 := V.Ωf_self (F *ᵥ cy + F *ᵥ c)
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, V.Ωf_self,
            V.Ωf_self] at h4
          have : V.Ωf (F *ᵥ cy) (F *ᵥ c) = -a := by rw [ha]; linarith
          rw [this, abs_neg]
        rw [hΩ, mulVec_smul, map_smul, LinearMap.smul_apply, mulVecLin_apply, smul_eq_mul,
          abs_mul, h3, abs_of_pos (inv_pos.2 hR0)]
        calc _ ≤ kapR R * ((|a| + |b|) * R) := mul_le_mul_of_nonneg_left h1 hκ.le
          _ ≤ kapR R * ((2 * |a|) * R) := by gcongr; linarith
          _ = kapR R * (2 * R) * |a| := by ring
          _ = _ := by rw [hk2, one_div]
  · -- the cube basis
    rintro _ ⟨c, rfl⟩ hc
    set s := Real.sqrt V.dV
    have hs0 : 0 < s := by linarith
    have h1 : eucl (F *ᵥ (s⁻¹ • c)) ≤ 1 := by
      rw [mulVec_smul, MixedCase.eucl_smul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_one₀ hs0]
      refine (eucl_le_sqrt_mul_norm _).trans ?_
      rw [mulVecLin_apply] at hc
      nlinarith
    obtain ⟨a₀, al, hcl, hab⟩ := hbas _ h1
    refine ⟨s * a₀, fun i => s * al i, ?_, ?_⟩
    · have h2 : c = s • (s⁻¹ • c) := by rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
      rw [mulVecLin_apply]
      conv_lhs => rw [h2, hcl]
      rw [mulVec_smul, mulVec_add, mulVec_smul, mulVec_sum, smul_add, smul_smul, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, smul_smul]
    · simp only [abs_mul, abs_of_pos hs0]
      rw [← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left hab hs0.le
  · -- the coefficients of the approximants
    intro v hv hlt
    obtain ⟨v₁, h1, _, ⟨⟨c, rfl⟩, hs⟩, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h1
    have hs' : V.absP (F *ᵥ c) = 0 := hs
    rw [mulVecLin_apply] at hlt ⊢
    have hv1 : ‖s • (F *ᵥ cy) + F *ᵥ c‖ ≤ R' + 1 := by
      have h2 := norm_sub_norm_le (s • (F *ᵥ cy) + F *ᵥ c) y'
      rw [norm_sub_rev] at h2
      have := (nE y').trans hy'
      linarith
    have hsv : Ω (F *ᵥ cx) (s • (F *ᵥ cy) + F *ᵥ c) = s := by
      rw [hΩ, map_add, map_smul, hxy]
      have : V.Ωf (F *ᵥ cx) (F *ᵥ c) = 0 := by
        rw [VModel.Ωf_apply, hs', mulVec_zero, dotProduct_zero]
      rw [this]; simp
    have hsb : |s| ≤ ‖Ω‖ * R * (R' + 1) := by
      have h3 := hap (F *ᵥ cx) (s • (F *ᵥ cy) + F *ᵥ c)
      rw [hsv] at h3
      refine h3.trans ?_
      gcongr
      exact (nE _).trans hx
    set N := Real.sqrt V.dV * (R' + 1 + ‖Ω‖ * R * (R' + 1) * R) with hN
    have hNp : 0 < N := by positivity
    have hFc : eucl (F *ᵥ c) ≤ N := by
      refine (eucl_le_sqrt_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have e : F *ᵥ c = (s • (F *ᵥ cy) + F *ᵥ c) - s • (F *ᵥ cy) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add hv1 ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hsb ((nE _).trans hy) (norm_nonneg _) (by positivity)
    have hcb : ‖c‖ ≤ N * M := by
      have h5 := hM (N⁻¹ • c) (by
        rw [mulVec_smul, MixedCase.eucl_smul, abs_of_pos (inv_pos.2 hNp), inv_mul_le_one₀ hNp]
        exact hFc)
      rwa [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hNp, inv_mul_le_iff₀ hNp] at h5
    have hB' : ‖Ω‖ * R * (R' + 1) + N * M ≤ Brow := hB
    have p1 : 0 ≤ ‖Ω‖ * R * (R' + 1) := by positivity
    have p2 : 0 ≤ N * M := by positivity
    exact ⟨s, c, by linarith, by linarith, hs', rfl⟩
  · -- the frame pairings
    intro r hr
    have hMc : ∀ i, 0 ≤ Mc := fun i => (eucl_nonneg _).trans (h0 i)
    have hterm : ∀ i, ‖Ω (F *ᵥ cw i) y' - Real.exp (-r) * Ω (F *ᵥ cw i) (F *ᵥ cy)‖ ≤
        ‖Ω‖ * Mc * R' + Real.exp (Lκ + 1) * (‖Ω‖ * Mc * R) := fun i => by
      have h1 : |Ω (F *ᵥ cw i) y'| ≤ ‖Ω‖ * Mc * R' := (hap _ _).trans (by
        gcongr
        · exact mul_nonneg hO (hMc i)
        · exact (nE _).trans (h0 i)
        · exact (nE _).trans hy')
      have h2 : |Ω (F *ᵥ cw i) (F *ᵥ cy)| ≤ ‖Ω‖ * Mc * R := (hap _ _).trans (by
        gcongr
        · exact mul_nonneg hO (hMc i)
        · exact (nE _).trans (h0 i)
        · exact (nE _).trans hy)
      have h3 : Real.exp (-r) ≤ Real.exp (Lκ + 1) := Real.exp_le_exp.2 (by
        linarith [neg_le_abs r])
      refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul h3 h2 (abs_nonneg _) (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

end Core

/-! ## At the matched pairs of a stage -/

section Stage

open ExperimentCore DiscreteAssembly StageIncV3 StageDiscV7 Disc38AbsTest Sat10Len Sat13Disc
  Sat12Disc Sat15Disc
open Dynamics Moduli StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts
  ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p} {K : DiscreteConstants} {hd : K.d = G.V.dV}
  {𝒢 : Set (ℕ × P.𝒜)} {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
  {T : Measure (unitAreaLocus A) → Submodule ℝ (Fin G.V.dV → ℝ)} {Rb κ₂ ρ : ℝ} {pG : P.𝒜 → ℕ}
  {pix : ℕ × P.𝒜 → ℕ} {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
  {hlbl : Measurable lbl} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr}
  {hδ : 0 < δ}

/-- the meshes `s = c e`, `s' = c_r e` are small for small `e` ("on late visits", tex 3482) -/
theorem ev_mesh (A₁ c k cr A₂ : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), A₁ * (c * e + k * (cr * e)) * A₂ ≤ D := by
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  have h2 : Continuous fun e : ℝ => A₁ * (c * e + k * (cr * e)) * A₂ := by fun_prop
  have h3 : A₁ * (c * 0 + k * (cr * 0)) * A₂ < D := by simpa using hD
  exact (h2.tendsto 0 |>.eventually_lt_const h3).mono fun _ h => h.le

/-- the bound of the partner's second row on one patch -/
noncomputable def Ryp (V : VModel) (Rb ρ : ℝ) : ℝ := Rb + V.dV * |ρ|

/-- **the second row of a partner in the matching cell is near the plane of the source** (tex 3483:
"`y' ∈ D'` is within `o(1)` of `D` by the graph meshes") -/
theorem distTo_row (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a)
    {a a' : ℕ × P.𝒜} (ha : SrcOK G P 𝒢 lbl T Rb κ₂ a) (hp : pix a = pix a') {s s' : ℝ}
    (hs0 : 0 ≤ s) (hs0' : 0 ≤ s')
    (h : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a' k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a k| ≤ s)
    (h' : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a' k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a k| ≤ s') :
    eucl (labRow G P a') ≤ Ryp G.V Rb ρ ∧
      distTo (LinearMap.range (labFrame G P a).mulVecLin) (labRow G P a') ≤
        Ldd K * (s + κQ q * s') * Ryp G.V Rb ρ := by
  obtain ⟨h1, -, -, h4⟩ := hP.hcl a a' hp ha.mem ha.row
  have hR : eucl (labRow G P a') ≤ Ryp G.V Rb ρ := by
    have e : labRow G P a' = labRow G P a - (labRow G P a - labRow G P a') := by abel
    rw [e]
    refine (eucl_sub_le' _ _).trans (add_le_add ha.row ?_)
    exact eucl_le_card fun k => (h4 k).trans (le_abs_self ρ)
  refine ⟨hR, ?_⟩
  obtain ⟨c', hc'⟩ := (hG a' h1).2.2.2
  have h3 := near_D G P hd (hG a ha.mem).1 (hG a' h1).1 (std_F (hd := hd) (LC := LC)
    (hlbl := hlbl) (hpix := hpix) (hc := hc) (hcr := hcr) (hδ := hδ) hs0 hs0'
    (fun k => by rw [abs_sub_comm]; exact h k) fun k => by rw [abs_sub_comm]; exact h' k) c'
  rw [hc'] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hR (mul_nonneg (Ldd_nonneg K)
    (add_nonneg hs0 (mul_nonneg (κQ_nonneg q) hs0'))))

/-- the bound of the row test for a frame with coefficient bound `M` -/
noncomputable def cBst (G : Cover (g := g) (κ := κ) μ) (Rb ρ : ℝ) (M : ℝ) : ℝ :=
  cBrow G.V.dV (max 1 Rb) (Ryp G.V Rb ρ) ‖ΩL G‖ M

/-- **the row core at a matched pair** (tex 3480–3490): `RowCore` for the objects of the stage, from
the rank of the absolute plane (`k = 2n`), the bounds of the rows of the source and the frame of the
cube -/
theorem std_rowCore {ρm : Measure (unitAreaLocus A)} [IsFiniteMeasure ρm]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {hρM : ρm (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρm, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC} {R : ChartRestV2 P ρm W Bst}
    {gq : ℕ} {Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ} {hCg : Measurable Cg}
    (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a)
    {a a' : ℕ × P.𝒜} (ha : SrcOK G P 𝒢 lbl T Rb κ₂ a) (hp : pix a = pix a')
    {s s' : ℝ} (hs0 : 0 ≤ s) (hs0' : 0 ≤ s')
    (h : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a' k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a k| ≤ s)
    (h' : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a' k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a k| ≤ s')
    {cx : Fin (p + 1) → ℝ} (hcx : cx 0 = 1) (hx : eucl (labFrame G P a *ᵥ cx) ≤ Rb)
    (hrk : Module.finrank ℝ (LinearMap.ker (G.V.absP ∘ₗ (labFrame G P a).mulVecLin)) + 2 = p + 1)
    {τr : ℝ} (hτ : 0 < τr) (hτ1 : τr ≤ 1)
    (hsm : Ldd K * (s + κQ q * s') * Ryp G.V Rb ρ ≤
      delR (max 1 Rb) ‖ΩL G‖ (τr / Real.sqrt G.V.dV))
    {dP : ℕ} {c₀ : Fin (p + 1) → ℝ} {cw : Fin dP → Fin (p + 1) → ℝ} {Mc Cb M Brow L : ℝ}
    (h0 : ∀ i, eucl (labFrame G P a *ᵥ cw i) ≤ Mc) (hCb : 0 < Cb)
    (hbas : ∀ e, eucl (labFrame G P a *ᵥ e) ≤ 1 → ∃ (a₀ : ℝ) (al : Fin dP → ℝ),
      e = a₀ • c₀ + ∑ i, al i • cw i ∧ |a₀| + ∑ i, |al i| ≤ Cb)
    (hM0 : 0 ≤ M) (hMf : ‖c₀‖ ≤ M ∧ ∀ i, ‖cw i‖ ≤ M) (hB : cBst G Rb ρ (Cb * M) ≤ Brow) :
    StripStage.RowCore (stratumTestObjN G P hρM hρC R Cg hCg) Brow τr L
      (Real.sqrt G.V.dV * Cb) (dR (max 1 Rb) (τr / Real.sqrt G.V.dV))
      (CwR dP (max 1 Rb) (Ryp G.V Rb ρ) ‖ΩL G‖ Mc L) dP c₀ cw a a' := by
  have hca := (hG a ha.mem).1
  obtain ⟨cy, hcy⟩ := (hG a ha.mem).2.2.2
  obtain ⟨hR', hD⟩ := distTo_row hP hG ha hp hs0 hs0' h h'
  have hxy : G.V.Ωf (labFrame G P a *ᵥ cx) (labFrame G P a *ᵥ cy) = 1 := by
    rw [hcy, pair_labFrame hca, hcx]
  have hdV : 0 < G.V.dV := by
    rcases Nat.eq_zero_or_pos G.V.dV with h0 | h0
    · exfalso
      have : IsEmpty (Fin G.V.dV) := by rw [h0]; infer_instance
      have e : labFrame G P a *ᵥ cx = 0 := Subsingleton.elim _ _
      rw [e, map_zero, LinearMap.zero_apply] at hxy
      exact zero_ne_one hxy
    · exact h0
  have key := rowCore_lin (p := dP) (Lκ := L) (Ω := ΩL G) (fun u v => ΩL_apply G u v)
    (y' := labRow G P a') (le_max_left 1 Rb) ((eucl_nonneg _).trans hR') hxy hrk
    (hx.trans (le_max_right _ _)) (hcy ▸ ha.row.trans (le_max_right _ _)) hR' hτ hτ1 hdV
    (hD.trans hsm) h0 hCb hbas (mul_nonneg hCb.le hM0) (fun e he => by
      obtain ⟨a₀, al, rfl, hab⟩ := hbas e he
      refine (norm_add_le _ _).trans ((add_le_add (norm_smul_le _ _)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_smul_le _ _))).trans ?_)
      calc _ ≤ |a₀| * M + ∑ i, |al i| * M := by
            simp only [Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left hMf.1 (abs_nonneg _))
              (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMf.2 i) (abs_nonneg _))
        _ = (|a₀| + ∑ i, |al i|) * M := by rw [add_mul, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hab hM0) hB
  rw [hcy] at key
  exact key

end Stage

end Sat16Disc
end RationalBilliards
