/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.RayScales

/-!
# The pieces of the assembly of the terminal pairs

Paper, tex 3366–3413.

* `pairMass_of`: `Sat16Disc.PairMass` of one patch from the vanishing mass of a family of
  exceptional pairs and, at almost every other retained pair, the lifts, the scales and `ξ`;
* `thL`: the ray of (8.scales) as a function of the integer and of the plaque label, and
  `ray_eq_thL`: `ray Θ(sec ω) = 𝒟_γ θ` (tex 3366–3396);
* `abs_gam`: `|γ| = e^{W_j - m + t_F} / |Ω(π e, v_Y)|`, `gam_mem_band`: the scales are bounded
  above and below (tex 3395–3396);
* `exists_box`: `ξ` is bounded on the pairs that are close to the limiting position.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom
  Sat8Limit StratumCharts StageTestsV4 StageCodingV3 Sat8Depth Sat13Disc Sat8OrigLimit Sat16Disc
  DiscreteBuilder21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Patch

variable {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]

/-- **`PairMass` from an exceptional family of vanishing mass** (tex 3404–3413) -/
theorem pairMass_of {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
    {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    {Λ : Type} [MetricSpace Λ] {cd : I.G.Mt → Λ} {T Gd : Set I.G.Mt}
    {tz : ℕ → D.𝒜 × D.Xs → unitAreaLocus A} {Bad : Set (D.𝒜 × D.Xs)}
    {O : TestObj D} {srcC : ℕ → unitAreaLocus A → Fin O.k → ℝ}
    {H : ℕ → Set (unitAreaLocus A)} {v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {Φ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → D.𝒜 × D.Xs}
    {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {hv : ∀ N j, Measurable (v N j)}
    {κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}
    {ιQ : (ℤ × 𝒜p) × D.𝒜 → (Fin dq → ℝ) →L[ℝ] (Fin O.n → ℝ)}
    {ξ₂ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → ℝ}
    {B g₀ Cι : ℝ} (hB : 0 ≤ B) (hg₀ : 0 < g₀) (hg₁ : g₀ ≤ 1) (hCι : 1 ≤ Cι)
    (θ₁ θ₂ : (ℤ × 𝒜p) × D.𝒜 → RayQ (Fin dq → ℝ))
    (Exc : ℝ → ℕ → ℕ → Set (unitAreaLocus A × D.𝒜))
    (hsm : ∀ e : ℝ, 0 < e → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
        hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j (Exc e N j) ≤ ENNReal.ofReal (ε * N))
    (hw : ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ N j, 1 ≤ j → D.j₀ ≤ j →
      ∀ᵐ q ∂(hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j), Φ N j q ∉ Bad → q ∉ Exc e N j →
        ∃ q₁ ∈ T, ∃ q₂ ∈ Gd, ∃ (g₁ g₂ : ℝ) (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0)
          (ξ : ℝ × ℝ × (Fin dq → ℝ)), g₁ ∈ scalarBand g₀ ∧ g₂ ∈ scalarBand g₀ ∧ ‖ξ‖ ≤ B ∧
          I.G.pr q₁ = q.1 ∧ I.G.pr q₂ = tz j (Φ N j q) ∧
          ray (theta77 φ (PsiCL Dl lab q₁) (lc (lab (I.G.pr q₁)) (qcP Pf q₁))) =
            (dG g₁ h₁ : GPar (Fin dq → ℝ)) • θ₁ (wq v N j q) ∧
          ray (theta77 φ (PsiCL Dl lab q₂) (lc (lab (I.G.pr q₂)) (qcP Pf q₂))) =
            (dG g₂ h₂ : GPar (Fin dq → ℝ)) • θ₂ (wq v N j q) ∧
          (ξ.1, ξ.2.1, cutL Cι (ιQ (wq v N j q)) ξ.2.2) = xiOf O srcC ξ₂ N j q ∧
          dist (cd q₁) (cd q₂) + dist (relC (coordsN (Dl (lab (I.G.pr q₁))) q₁).1
            (coordsN (Dl (lab (I.G.pr q₂))) q₂).1) (dScale g₁ 1 ξ) ≤ e) :
    PairMass Pf Dl lab φ lc cd T Gd tz Bad O srcC H v Φ Ret hv κ' ιQ ξ₂ := by
  refine ⟨B, g₀, 1, Cι, hg₀, hB, hg₁, one_pos, le_rfl, hCι, θ₁, θ₂, fun e he ε hε => ?_⟩
  have he' : 0 < min e 1 := lt_min he one_pos
  filter_upwards [hsm (min e 1) he' ε hε] with N hN
  refine (Finset.sum_le_sum fun j hj => ?_).trans hN
  obtain ⟨hj1, hj0⟩ := Finset.mem_filter.1 hj
  refine measure_mono_ae ?_
  filter_upwards [hw (min e 1) he' (min_le_right _ _) N j (Finset.mem_Icc.1 hj1).1 hj0] with q hq h
  obtain ⟨hb, hn⟩ := h
  by_contra hx
  refine hn ?_
  obtain ⟨q₁, hq₁, q₂, hq₂, g₁, g₂, h₁, h₂, ξ, b1, b2, b3, a1, a2, a3, a4, a5, a6⟩ := hq hb hx
  have h1 : (1 : ℝ) ∈ scalarBand (1 : ℝ) :=
    ⟨by rw [mem_ofPred_eq, abs_one], by norm_num, by norm_num⟩
  refine ⟨q₁, hq₁, q₂, hq₂, ⟨(ξ, g₁, g₂, 1), by rwa [mem_closedBall_zero_iff], b1, b2, h1⟩,
    a1, a2, a3, a4, a5, ?_⟩
  have h2 : |(1 : ℝ) - 1| = 0 := by norm_num
  show _ + _ + |(1 : ℝ) - 1| ≤ e
  rw [h2, add_zero]
  exact a6.trans (min_le_left _ _)

end Patch

section Scales

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
  {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
  {FI : FlatInputs I.G} {r : ℕ}
  {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI r}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- the factor `γ` of the source `ω` at the visit `j` with its own label -/
noncomputable abbrev gamS (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (DL : FlagLabelIn I FI Fg Fk P Kr) (mm : ℤ)
    (j : ℕ) (ω : unitAreaLocus A) : ℝ :=
  gam I FI Fg Fk Pc lab mm j ω (DL.ln (PlaqueAtlasT.earlyPt P j ω).1)

open Classical in
/-- **the prescaled ray `θ(m, a)`** (D; tex 3366–3375, 3382–3392): `𝒟_γ⁻¹ Θ` at any genuine source
with the plaque label `a` (the visit is part of the label) -/
noncomputable def thL (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (DL : FlagLabelIn I FI Fg Fk P Kr) (SP : Set (unitAreaLocus A)) (mm : ℤ) (a : ℕ × P.𝒜) :
    RayQ (Fin dq → ℝ) :=
  if h : ∃ ω, ω ∈ SP ∧ (PlaqueAtlasT.earlyPt P a.1 ω).1 = a ∧ gamS Pc lab DL mm a.1 ω ≠ 0 then
    (dG _ h.choose_spec.2.2 : GPar (Fin dq → ℝ))⁻¹ •
      ray (Th Pf Pc.D lab φ lc (I.G.sec h.choose))
  else ray 0

/-- **`ray Θ(sec ω) = 𝒟_γ θ(m, a)`** (tex 3366–3396) -/
theorem ray_eq_thL (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1) (DL : FlagLabelIn I FI Fg Fk P Kr)
    (hbg : ∀ ω, Cover.FlatBundle.piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, Cover.FlatBundle.piB FI (r + 1) (Fk ω).1 = ω) {SP : Set (unitAreaLocus A)}
    (hSP : ∀ ω ∈ SP, SrcPt Pf Pc lab φ lc DL ω) {lb : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
    (hlb : ∀ ω ∈ SP, ∀ j, lb (PlaqueAtlasT.earlyPt P j ω).1 = lab ω) {ω : unitAreaLocus A}
    (hω : ω ∈ SP) (j : ℕ) (mm : ℤ) :
    ∃ h : gamS Pc lab DL mm j ω ≠ 0, ray (Th Pf Pc.D lab φ lc (I.G.sec ω)) =
      (dG _ h : GPar (Fin dq → ℝ)) •
        thL Pf Pc lab φ lc DL SP mm (PlaqueAtlasT.earlyPt P j ω).1 := by
  obtain ⟨g₁, -, -⟩ := scale_law I7 hdeck hPc hφ hφ1 DL hbg hbk (hSP ω hω) (hSP ω hω) rfl
    (j := j) rfl mm
  refine ⟨g₁, ?_⟩
  have hex : ∃ ω', ω' ∈ SP ∧ (PlaqueAtlasT.earlyPt P (PlaqueAtlasT.earlyPt P j ω).1.1 ω').1 =
      (PlaqueAtlasT.earlyPt P j ω).1 ∧
        gamS Pc lab DL mm (PlaqueAtlasT.earlyPt P j ω).1.1 ω' ≠ 0 := ⟨ω, hω, rfl, g₁⟩
  rw [thL, dite_eq_left hex]
  obtain ⟨c1, c2, c3⟩ := hex.choose_spec
  have hl : lab hex.choose = lab ω := by
    have h1 := hlb _ c1 (PlaqueAtlasT.earlyPt P j ω).1.1
    rw [c2, hlb ω hω j] at h1
    exact h1.symm
  obtain ⟨g₁', g₂', h2⟩ := scale_law I7 hdeck hPc hφ hφ1 DL hbg hbk (hSP ω hω) (hSP _ c1) hl
    (j := j) c2 mm
  have h3 := h2.symm
  rw [inv_smul_eq_iff] at h3
  exact h3

/-- the size of `γ` in terms of the depth (tex 1948–1957, 3388–3392) -/
theorem abs_gam {DL : FlagLabelIn I FI Fg Fk P Kr} {W : ℕ → unitAreaLocus A → ℝ} {j : ℕ}
    {ω : unitAreaLocus A}
    (hW : W j ω = (j : ℝ) - DL.tF ω + Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ
      flatRep I FI Fg Fk j ω|) {mm : ℤ} (h : gamS Pc lab DL mm j ω ≠ 0) :
    |gamS Pc lab DL mm j ω| =
      Real.exp (W j ω - mm + DL.tF ω) / |pairE I FI Fg Fk Pc lab ω| := by
  have h1 : DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ flatRep I FI Fg Fk j ω ≠ 0 := fun h0 =>
    h (by simp only [gamS, gam, h0, mul_zero, zero_div])
  rw [gamS, gam, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
  congr 1
  rw [hW, show (j : ℝ) - DL.tF ω + Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ
    flatRep I FI Fg Fk j ω| - mm + DL.tF ω = ((j : ℝ) - mm) + Real.log |DL.ln
      (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ flatRep I FI Fg Fk j ω| by ring, Real.exp_add,
    Real.exp_log (abs_pos.2 h1)]

/-- **the scales and their inverses are bounded** (tex 3395–3396) -/
theorem gam_mem_band {DL : FlagLabelIn I FI Fg Fk P Kr} {W : ℕ → unitAreaLocus A → ℝ} {j : ℕ}
    {ω : unitAreaLocus A}
    (hW : W j ω = (j : ℝ) - DL.tF ω + Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ
      flatRep I FI Fg Fk j ω|) {mm : ℤ} (h : gamS Pc lab DL mm j ω ≠ 0) {M : ℝ} (hM : 1 ≤ M)
    (ht : |DL.tF ω| ≤ M) (hp1 : M⁻¹ ≤ |pairE I FI Fg Fk Pc lab ω|)
    (hp2 : |pairE I FI Fg Fk Pc lab ω| ≤ M) (hW1 : |W j ω - mm| ≤ 3) :
    gamS Pc lab DL mm j ω ∈ scalarBand (Real.exp (-(3 + M)) / M) := by
  have hM0 : 0 < M := by linarith
  have hpp : 0 < |pairE I FI Fg Fk Pc lab ω| := lt_of_lt_of_le (inv_pos.2 hM0) hp1
  have h1 := abs_le.1 ht
  have h2 := abs_le.1 hW1
  have lo : Real.exp (-(3 + M)) / M ≤ |gamS Pc lab DL mm j ω| := by
    rw [abs_gam hW h]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) hpp hp2
  have hi : |gamS Pc lab DL mm j ω| ≤ (Real.exp (-(3 + M)) / M)⁻¹ := by
    rw [abs_gam hW h, inv_div, Real.exp_neg, div_inv_eq_mul, div_le_iff₀ hpp]
    calc Real.exp (W j ω - mm + DL.tF ω) ≤ Real.exp (3 + M) := Real.exp_le_exp.2 (by linarith)
      _ = M * Real.exp (3 + M) * M⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)
  exact ⟨lo, abs_le.1 hi⟩

end Scales

section Bdd

/-- **the displacement is bounded at the pairs close to the limiting position** (tex 3398–3403,
3416–3418): `𝒟_γ ξ` is within `1` of the relative coordinates of two centres of a compact set -/
theorem exists_box {Z : Type*} [TopologicalSpace Z] {dq : ℕ} {T : Set Z} (hT : IsCompact T)
    {c : Z → ℝ × ℝ × (Fin dq → ℝ)} (hc : ContinuousOn c T) {g₀ : ℝ} (hg₀ : 0 < g₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q₁ ∈ T, ∀ q₂ ∈ T, ∀ γ : ℝ, g₀ ≤ |γ| → ∀ ξ : ℝ × ℝ × (Fin dq → ℝ),
      dist (relC (c q₁) (c q₂)) (dScale γ 1 ξ) ≤ 1 → ‖ξ‖ ≤ B := by
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn hc
  set R := max M 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  set N := Real.exp R * (2 * R) + 2 * R + 1 with hN
  have hE : 1 ≤ Real.exp R := Real.one_le_exp hR0
  have hN0 : 0 ≤ N := by positivity
  refine ⟨max N (g₀⁻¹ * N), le_max_of_le_left hN0, fun q₁ h₁ q₂ h₂ γ hγ ξ h => ?_⟩
  have b : ∀ q ∈ T, |(c q).1| ≤ R ∧ |(c q).2.1| ≤ R ∧ ‖(c q).2.2‖ ≤ R := fun q hq => by
    have h3 := (hM q hq).trans (le_max_left M 0)
    exact ⟨(norm_fst_le _).trans h3, ((norm_fst_le _).trans (norm_snd_le _)).trans h3,
      ((norm_snd_le _).trans (norm_snd_le _)).trans h3⟩
  obtain ⟨a1, a2, a3⟩ := b q₁ h₁
  obtain ⟨b1, b2, b3⟩ := b q₂ h₂
  have he : Real.exp (c q₁).1 ≤ Real.exp R := Real.exp_le_exp.2 ((le_abs_self _).trans a1)
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [relC, dScale, one_smul, dist_eq_norm] at h1 h2 h3
  have t1 : |ξ.1| ≤ N := by
    have := abs_le.1 h1; have := abs_le.1 a1; have := abs_le.1 b1
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (Real.exp_pos R).le hR0]
  have t2 : |γ * ξ.2.1| ≤ N := by
    have e1 : |Real.exp (c q₁).1 * ((c q₂).2.1 - (c q₁).2.1)| ≤ Real.exp R * (2 * R) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul he ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (Real.exp_pos _).le
    have := abs_le.1 h2; have := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith
  have t3 : ‖ξ.2.2‖ ≤ N := by
    have e1 : ‖Real.exp (c q₁).1 • ((c q₂).2.2 - (c q₁).2.2)‖ ≤ Real.exp R * (2 * R) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul he ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
        (Real.exp_pos _).le
    have e2 := norm_sub_norm_le ξ.2.2 (Real.exp (c q₁).1 • ((c q₂).2.2 - (c q₁).2.2))
    rw [norm_sub_rev] at e2
    linarith
  have t2' : |ξ.2.1| ≤ g₀⁻¹ * N := by
    rw [abs_mul] at t2
    rw [inv_mul_eq_div, le_div_iff₀ hg₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right hγ (abs_nonneg _)).trans t2
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  exact ⟨t1.trans (le_max_left _ _), t2'.trans (le_max_right _ _), t3.trans (le_max_left _ _)⟩

end Bdd

end Sat17Disc
end RationalBilliards
