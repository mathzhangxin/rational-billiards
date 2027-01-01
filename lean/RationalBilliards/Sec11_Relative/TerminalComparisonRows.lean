/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.TerminalComparisonCover
import RationalBilliards.Sec11_Relative.TerminalErrors
import RationalBilliards.Sec11_Relative.ForecastRankOne

/-!
# The terminal comparison for the rows of a matched pair

`row_terminal` (tex 4785–4815): let `Q₀` be a compact set of complete points of the cover, `B` a
compact set of parameters `(q, z)` and `N` a neighbourhood of the diagonal. From some visit on, for
a matched pair whose terminal source is in `Q₀` and whose earlier partner is the matched point
("project `x` to `D'` along `C_j ⊕ Q` and divide by the pairing with `y'`"), `a_q R_z` of the
terminal source and the terminal partner are `N`-close, with `(q, z) = (-log Ω(x, y'), Γ_j(Hx/d))`.
-/

open MeasureTheory Set Filter Matrix Metric
open scoped MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 StageCodingV3 StageIncV3 StageGraphObjs StageRelV6 DiscreteAssembly
  StageDiscV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}

variable (G) in
/-- the coordinates of the builder on `V` -/
noncomputable def cst {K : DiscreteConstants} (hd : K.d = G.V.dV) :
    (Fin G.V.dV → ℝ) ≃ₗ[ℝ] En K.d := (rowCastL G hd).trans (toE K.d)

lemma cst_apply {K : DiscreteConstants} (hd : K.d = G.V.dV) (v : Fin G.V.dV → ℝ) :
    cst G hd v = WithLp.toLp 2 (rowCast G hd v) := rfl

lemma norm_le_cst {K : DiscreteConstants} (hd : K.d = G.V.dV) (v : Fin G.V.dV → ℝ) :
    ‖v‖ ≤ ‖cst G hd v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have h := PiLp.norm_apply_le (cst G hd v) ((finCongr hd).symm i)
  have e : cst G hd v ((finCongr hd).symm i) = v i := by
    change v (finCongr hd ((finCongr hd).symm i)) = v i
    rw [Equiv.apply_symm_apply]
  rwa [e] at h

lemma abs_Ωf_le {K : DiscreteConstants} (hd : K.d = G.V.dV) (u v : Fin G.V.dV → ℝ) :
    |G.V.Ωf u v| ≤ ‖Sat6RelRankOne.formCLM (omK G hd)‖ * ‖cst G hd u‖ * ‖cst G hd v‖ := by
  have h := (Sat6RelRankOne.formCLM (omK G hd)).le_opNorm₂ (cst G hd u) (cst G hd v)
  rw [Sat6RelRankOne.formCLM_apply, Real.norm_eq_abs] at h
  have e : WithLp.ofLp (cst G hd u) ⬝ᵥ omK G hd *ᵥ WithLp.ofLp (cst G hd v) = G.V.Ωf u v :=
    omK_apply G hd u v
  rwa [e] at h

/-- **What the terminal comparison uses of one matched row** at the visit `j`, see `row_terminal`.
`p` marked point of the earlier source, `γ` the deck element of the terminal chart, `D` the plane,
`H = H/d`, `Sp`, `Γ` the parts along `C_j` and `Q`, `w = v_C + v_Q` the correction, `zV` the second
component of the parameter, `σ` the box, `y'` the second row of the partner -/
structure MatchRow (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (Q₀ : Set G.Mt) (B : Set (ℝ × (Fin G.V.dV → ℝ))) (r CSp CΓ CH Cx CY CC a δG : ℝ) (j : ℕ)
    (p : G.Mt) (γ : G.Γ) (D : Submodule ℝ (En K.d)) (Sp Γ : En K.d →ₗ[ℝ] En K.d)
    (H : En K.d →L[ℝ] En K.d) (w : En K.d) (zV y' : Fin G.V.dV → ℝ)
    (σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt) : Prop where
  hpc : G.comp p ∈ G.completeC
  hγ : γ • SL2.aSL (j : ℝ) • p ∈ Q₀
  hSD : ∀ v ∈ D, Sp v = 0
  hΓD : ∀ v ∈ D, Γ v = 0
  hSn : ∀ v, ‖Sp v‖ ≤ CSp * ‖v‖
  hΓn : ∀ v, ‖Γ v‖ ≤ CΓ * ‖v‖
  hΓK : ∀ v, ∃ k ∈ G.V.K, Γ v = cst G hd k
  hH : ∀ v ∈ D, ‖H v‖ ≤ CH * ‖v‖
  hxD : cst G hd (G.dev p).1 ∈ D
  hxn : ‖cst G hd (G.dev p).1‖ ≤ Cx
  hyn : ‖cst G hd (G.dev p).2‖ ≤ CY
  hyn' : ‖cst G hd y'‖ ≤ CY
  hw : w = Sp w + Γ w
  hD' : ∃ u ∈ D, cst G hd (G.dev p).1 + w = u + Real.exp (-(j : ℝ)) • H u
  hz : Γ (H (cst G hd (G.dev p).1)) = cst G hd zV
  hpos : 0 < G.V.Ωf (G.dev p).1 y'
  hB : (-Real.log (G.V.Ωf (G.dev p).1 y'), zV) ∈ B
  hbox : ConeBox G p r σ
  hqr : |G.V.Ωf (G.dev p).1 y' - 1| * ‖(G.dev p).2‖ < r
  hu : (G.dev p).1 + (cst G hd).symm w ∈ ball (G.dev p).1 r
  hy : y' ∈ ball (G.dev p).2 r
  /-- `T` on `C_j` (tex 4532, 4796) -/
  hSp : ∃ v, Sp w = cst G hd v ∧ ‖G.ρ γ v‖ ≤ CC * (Real.exp (a * j) * ‖w‖)
  /-- `T` on `𝓑` (tex 4807) -/
  hgr : ∀ v, G.V.Ωf (G.dev p).1 v = 0 → G.V.Ωf (G.dev p).2 v = 0 →
    ‖G.ρ γ v‖ ≤ CC * (Real.exp ((1 - δG) * j) * ‖cst G hd v‖)

lemma tendsto_exp_nat {a : ℝ} (ha : a < 0) (C : ℝ) :
    Tendsto (fun j : ℕ => C * Real.exp (a * j)) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => Real.exp (a * j)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg ha)
  simpa using h.const_mul C

/-- **The terminal comparison for a matched row**, see the module docstring -/
theorem row_terminal {K : DiscreteConstants} (hd : K.d = G.V.dV) {Q₀ : Set G.Mt}
    (hQ₀ : IsCompact Q₀) (hQc : ∀ p ∈ Q₀, G.comp p ∈ G.completeC)
    {B : Set (ℝ × (Fin G.V.dV → ℝ))} (hB : IsCompact B) (hBK : ∀ b ∈ B, b.2 ∈ G.V.K)
    {N : Set (G.Mt × G.Mt)} (hN : IsOpen N) (hNd : ∀ p, (p, p) ∈ N)
    {r CSp CΓ CH Cx CY CC a δG : ℝ} (hr : 0 < r) (hCSp : 0 ≤ CSp) (hCΓ : 0 ≤ CΓ) (hCH : 0 ≤ CH)
    (hCx : 0 ≤ Cx) (hCY : 0 ≤ CY) (hCC : 0 ≤ CC) (ha : a < 0) (hδG : 0 < δG) :
    ∃ j₁ : ℕ, ∀ j : ℕ, j₁ ≤ j → ∀ (p : G.Mt) (γ : G.Γ) (D : Submodule ℝ (En K.d))
      (Sp Γ : En K.d →ₗ[ℝ] En K.d) (H : En K.d →L[ℝ] En K.d) (w : En K.d)
      (zV y' : Fin G.V.dV → ℝ) (σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt),
      MatchRow G hd Q₀ B r CSp CΓ CH Cx CY CC a δG j p γ D Sp Γ H w zV y' σ →
      (SL2.aSL (-Real.log (G.V.Ωf (G.dev p).1 y')) • G.Rw zV (γ • SL2.aSL (j : ℝ) • p),
        γ • SL2.aSL (j : ℝ) • σ ((G.dev p).1 + (cst G hd).symm w, y')) ∈ N := by
  obtain ⟨δ, hδ, hnear⟩ := terminal_near G hQ₀ hQc hB hBK hN hNd
  obtain ⟨CB, hCB⟩ := (hB.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨CX, hCX⟩ := (hQ₀.image (continuous_fst.comp G.dev_cont)).isBounded.exists_norm_le
  set ω := ‖Sat6RelRankOne.formCLM (omK G hd)‖ with hω
  have hω0 : 0 ≤ ω := ContinuousLinearMap.opNorm_nonneg _
  set R := CY + ω * Cx * CY * CY + ω * CY * CY * Cx with hR
  have hR0 : 0 ≤ R := by positivity
  set A1 := CC * (2 * (CSp + CΓ) * CH * Cx) with hA1
  set A2 := 2 * CΓ * (CSp + CΓ + 1) * CH ^ 2 * Cx with hA2
  set A3 := ω * CY * CY * max CX 0 with hA3
  set A4 := CC * R with hA4
  have hm1 : (-1 : ℝ) < 0 := by norm_num
  have t1 : Tendsto (fun j : ℕ => A1 * Real.exp (a * j) + A2 * Real.exp (-1 * j)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_nat ha A1).add (tendsto_exp_nat hm1 A2)
  have t2 : Tendsto (fun j : ℕ => A3 * Real.exp (-1 * j) + A4 * Real.exp (-δG * j)) atTop
      (𝓝 0) := by
    simpa using (tendsto_exp_nat hm1 A3).add (tendsto_exp_nat (neg_lt_zero.2 hδG) A4)
  have t3 := tendsto_exp_nat hm1 (max CB 0)
  have t4 := tendsto_exp_nat hm1 ((CSp + CΓ + 1) * CH)
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 ((t1.eventually_lt_const hδ).and
    ((t2.eventually_lt_const hδ).and ((t3.eventually_lt_const hr).and
      (t4.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)))))
  refine ⟨j₁, fun j hj p γ D Sp Γ H w zV y' σ M => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hj₁ j hj
  simp only [neg_one_mul] at e1 e2 e3 e4
  set x := (G.dev p).1 with hx
  set y := (G.dev p).2 with hy
  set lam := G.V.Ωf x y' with hlam
  have hexp : Real.exp (-(-Real.log lam)) = lam := by rw [neg_neg, Real.exp_log M.hpos]
  have hE : 0 < Real.exp (-(j : ℝ)) := Real.exp_pos _
  have hEE : Real.exp (j : ℝ) * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hzK : zV ∈ G.V.K := hBK _ M.hB
  -- the flat estimates
  obtain ⟨u, huD, hue⟩ := M.hD'
  obtain ⟨-, -, hwn, hΓw⟩ := match_bounds (H := Real.exp (-(j : ℝ)) • H) (β := Real.exp (-(j : ℝ))
    * CH)
    M.hSD M.hΓD hCSp hCΓ (by positivity) M.hSn M.hΓn (fun v hv => by
      change ‖Real.exp (-(j : ℝ)) • H v‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hE, mul_assoc]
      exact mul_le_mul_of_nonneg_left (M.hH v hv) hE.le)
    (by nlinarith [e4]) M.hxD huD M.hw hue
  have hwn' : ‖w‖ ≤ Real.exp (-(j : ℝ)) * (2 * (CSp + CΓ) * CH * Cx) := by
    refine hwn.trans ?_
    calc 2 * (CSp + CΓ) * (Real.exp (-(j : ℝ)) * CH) * ‖cst G hd x‖
        ≤ 2 * (CSp + CΓ) * (Real.exp (-(j : ℝ)) * CH) * Cx :=
          mul_le_mul_of_nonneg_left M.hxn (by positivity)
      _ = _ := by ring
  -- the first row
  obtain ⟨vS, hvS, hvSn⟩ := M.hSp
  obtain ⟨k₁, hk₁, hΓ1⟩ := M.hΓK w
  set k := k₁ - Real.exp (-(j : ℝ)) • zV with hk
  have hkK : k ∈ G.V.K := G.V.K.sub_mem hk₁ (G.V.K.smul_mem _ hzK)
  have hkn : ‖cst G hd k‖ ≤ Real.exp (-(j : ℝ)) * (Real.exp (-(j : ℝ)) * A2) := by
    have h1 : cst G hd k = Γ w - Γ ((Real.exp (-(j : ℝ)) • H) (cst G hd x)) := by
      change _ = Γ w - Γ (Real.exp (-(j : ℝ)) • H (cst G hd x))
      rw [map_smul, M.hz, hk, map_sub, map_smul, hΓ1]
    rw [h1]
    refine hΓw.trans ?_
    calc 2 * CΓ * (CSp + CΓ + 1) * (Real.exp (-(j : ℝ)) * CH) ^ 2 * ‖cst G hd x‖
        ≤ 2 * CΓ * (CSp + CΓ + 1) * (Real.exp (-(j : ℝ)) * CH) ^ 2 * Cx :=
          mul_le_mul_of_nonneg_left M.hxn (by positivity)
      _ = _ := by rw [hA2]; ring
  have hfirst : (x + (cst G hd).symm w) - (x + Real.exp (-(j : ℝ)) • zV) = vS + k := by
    have h1 : (cst G hd).symm w = vS + k₁ := by
      rw [LinearEquiv.symm_apply_eq, map_add, ← hvS, ← hΓ1]; exact M.hw
    rw [h1, hk]; abel
  have hE1 : ‖Real.exp (j : ℝ) • G.ρ γ ((x + (cst G hd).symm w) -
      (x + Real.exp (-(j : ℝ)) • zV))‖ ≤ δ := by
    rw [hfirst, map_add, G.ρ_K γ k hkK, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖G.ρ γ vS + k‖ ≤ Real.exp (-(j : ℝ)) * (A1 * Real.exp (a * j) +
        A2 * Real.exp (-(j : ℝ))) := by
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖G.ρ γ vS‖ ≤ Real.exp (-(j : ℝ)) * (A1 * Real.exp (a * j)) := by
        refine hvSn.trans ?_
        calc CC * (Real.exp (a * j) * ‖w‖) ≤ CC * (Real.exp (a * j) *
              (Real.exp (-(j : ℝ)) * (2 * (CSp + CΓ) * CH * Cx))) := by gcongr
          _ = _ := by rw [hA1]; ring
      have h3 := (norm_le_cst hd k).trans hkn
      calc _ ≤ Real.exp (-(j : ℝ)) * (A1 * Real.exp (a * j)) +
            Real.exp (-(j : ℝ)) * (Real.exp (-(j : ℝ)) * A2) := add_le_add h2 h3
        _ = _ := by ring
    calc Real.exp (j : ℝ) * ‖G.ρ γ vS + k‖ ≤ Real.exp (j : ℝ) * (Real.exp (-(j : ℝ)) *
          (A1 * Real.exp (a * j) + A2 * Real.exp (-(j : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = A1 * Real.exp (a * j) + A2 * Real.exp (-(j : ℝ)) := by rw [← mul_assoc, hEE, one_mul]
      _ ≤ δ := e1.le
  -- the second row
  have hΩs : ∀ u v, G.V.Ωf u v = -G.V.Ωf v u := fun u v => by
    have h := G.V.Ωf_self (u + v)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self] at h
    linarith
  set b := G.V.Ωf y' y with hb
  set ρr := y' - lam • y - b • x with hρr
  have hxy : G.V.Ωf x y = 1 := G.dev_area p
  have hr1 : G.V.Ωf x ρr = 0 := by
    rw [hρr, map_sub, map_sub, map_smul, map_smul, hxy, G.V.Ωf_self, smul_eq_mul, smul_eq_mul,
      ← hlam]
    ring
  have hr2 : G.V.Ωf y ρr = 0 := by
    rw [hρr, map_sub, map_sub, map_smul, map_smul, G.V.Ωf_self, hΩs y y', hΩs y x, hxy,
      smul_eq_mul, smul_eq_mul, ← hb]
    ring
  have hlb : |lam| ≤ ω * Cx * CY := (abs_Ωf_le hd x y').trans (by
    gcongr; exacts [M.hxn, M.hyn'])
  have hbb : |b| ≤ ω * CY * CY := (abs_Ωf_le hd y' y).trans (by
    gcongr; exacts [M.hyn', M.hyn])
  have hrn : ‖cst G hd ρr‖ ≤ R := by
    rw [hρr, map_sub, map_sub, map_smul, map_smul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add M.hyn' ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hlb M.hyn (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hbb M.hxn (norm_nonneg _) (by positivity)
  have hXt : ‖Real.exp (j : ℝ) • G.ρ γ x‖ ≤ max CX 0 := by
    have h1 : (G.dev (γ • SL2.aSL (j : ℝ) • p)).1 = Real.exp (j : ℝ) • G.ρ γ x := by
      rw [G.dev_deck, G.dev_aSL]; exact map_smul _ _ _
    rw [← h1]
    exact (hCX _ ⟨_, M.hγ, rfl⟩).trans (le_max_left _ _)
  have hE2 : ‖Real.exp (-(j : ℝ)) • G.ρ γ (y' - lam • y)‖ ≤ δ := by
    have h0 : Real.exp (-(j : ℝ)) • G.ρ γ (y' - lam • y) =
        (Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ)) * b) • (Real.exp (j : ℝ) • G.ρ γ x) +
          Real.exp (-(j : ℝ)) • G.ρ γ ρr := by
      have h1 : y' - lam • y = b • x + ρr := by rw [hρr]; abel
      rw [h1, map_add, map_smul, smul_add, smul_smul, smul_smul]
      congr 2
      rw [show Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ)) * b * Real.exp (j : ℝ) =
        Real.exp (-(j : ℝ)) * b * (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) by ring, hEE, mul_one]
    rw [h0]
    have hE1' : Real.exp (-(j : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    refine ((norm_add_le _ _).trans (add_le_add (b := A3 * Real.exp (-(j : ℝ)))
      (d := A4 * Real.exp (-δG * j)) ?_ ?_)).trans e2.le
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hE hE)]
      calc Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ)) * |b| * ‖Real.exp (j : ℝ) • G.ρ γ x‖
          ≤ Real.exp (-(j : ℝ)) * 1 * (ω * CY * CY) * max CX 0 := by gcongr
        _ = _ := by rw [hA3]; ring
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hE]
      calc Real.exp (-(j : ℝ)) * ‖G.ρ γ ρr‖ ≤ Real.exp (-(j : ℝ)) *
            (CC * (Real.exp ((1 - δG) * j) * R)) := by
            refine mul_le_mul_of_nonneg_left ((M.hgr ρr hr1 hr2).trans ?_) hE.le
            gcongr
        _ = CC * R * (Real.exp (-(j : ℝ)) * Real.exp ((1 - δG) * j)) := by ring
        _ = _ := by rw [← Real.exp_add, hA4]; congr 2; ring
  have h := hnear (j : ℝ) p r σ γ (-Real.log lam) zV (x + (cst G hd).symm w) y' M.hbox M.hpc M.hγ
    M.hB (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hE]
      refine lt_of_le_of_lt ?_ e3
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hCB _ ⟨_, M.hB, rfl⟩).trans (le_max_left _ _)) hE.le)
    (by rw [hexp]; exact M.hqr) M.hu M.hy hE1 (by rw [hexp]; exact hE2)
  exact h

end Sat10Rel
end RationalBilliards
