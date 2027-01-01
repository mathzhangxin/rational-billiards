/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.ForecastAssertion

/-!
# The assertion of Lemma 8.8 from the averaged loss of the constructed patches

* `Setting.forecast_tail`: the last clause of `Setting.Forecast` from the averaged loss of the
  success density.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth StageChartsV2
  StratumSkel StratumDisc PatchCharts DiscreteBuilder21 DiscreteBuilder24 Sat15Disc Sat15Com
  ChartRestStage Sat14Disc DiscreteBuilder22 DiscreteBuilder23 StageTestsV4 Sat10Len DiscreteLoss

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

section Tail

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

variable {At : AtlasData S.I.G lab Wst p} [IsFiniteMeasure ν] {hνM : ν (S.μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : S.I.G.Mt, S.I.G.pr q = x → S.I.G.comp q ∈ S.I.G.completeC}
  {T : Set (Measure (unitAreaLocus S.P.A))} [Fact (ν (lab ⁻¹' T) ≠ 0)]
  {W : ℕ → unitAreaLocus S.P.A → ℝ} {Bst : ℝ} {pix : ℕ × (atlT At).𝒜 → ℕ} {q : Bool}
  {K : DiscreteAssembly.DiscreteConstants} {hd : K.d = S.I.G.V.dV}
  {LC : LabelCode (unitAreaLocus S.P.A)} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c}
  {hcr : 0 < cr} {hδ : 0 < δ}
  {CI : ChartRestIn (atlT At) (stageMeas ν lab T) W Bst
    (stdCode S.I.G (atlT At) hd q LC (measurable_lblR_of_atlas At.toLabelAtlasL)
      hpix hc hcr hδ)}
  {Kr : Set ((ℕ × (atlT At).𝒜) × (Fin p → ℝ))}
  {Ln : FlatLineIn (unitAreaLocus S.P.A) (ℕ × (atlT At).𝒜) S.I.G.V.N}
  {hod : ℕ → unitAreaLocus S.P.A → ℝ} {hWD : FlatDepth Ln hod W}
  {hLnl : ∀ j, ∀ x ∈ Ln.H j, Ln.lbl j x = (PlaqueAtlasT.earlyPt (atlT At) j x).1}

private lemma nearRank1_mono' {n k g : ℕ} {Ω : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
    {B B' ε ε' : ℝ} {F : Matrix (Fin n) (Fin k) ℝ} {y : Fin n → ℝ} {M : Matrix (Fin n) (Fin k) ℝ}
    {Cg : Matrix (Fin n) (Fin g) ℝ} (h : NearRank1 Ω B ε F y M Cg) (hB : B ≤ B') (hε : ε ≤ ε') :
    NearRank1 Ω B' ε' F y M Cg := by
  obtain ⟨a, ha, h⟩ := nearRank1_mono h hε
  exact ⟨a, ha.trans hB, h⟩

/-- **the tests with the parameters of a builder give the tests of (eq:tests), (eq:rowtest)** -/
theorem testsOK_of_okd {R : ChartRestV2 (atlT At) (stageMeas ν lab T) W Bst}
    {rF : ℕ} {Fg : FlatBundle S.FI 0 → bSub S.FI rF} {Fk : FlatBundle S.FI 0 → bSub S.FI (rF + 1)}
    (DL : FlagLabelIn S.I S.FI Fg Fk (atlT At) Kr) {Tp : TestPar} {τ : ℝ} {top : Prop}
    (hc : 0 ≤ c) (hcr : 0 ≤ cr)
    (hτ : Tp.τ ≤ τ) (hTc : Tp.c = c) (hTcr : Tp.cr = Sat12Disc.κQ q * cr)
    (htop : top → Tp.top = true) (hτr : top → Tp.τr ≤ τ) {j : ℕ} {Y : unitAreaLocus S.P.A}
    {a' : ℕ × (atlT At).𝒜}
    (h : OKd (objN S.I (atlT At) ν hνM hνC lab T R (CgA DL) (measurable_CgA DL)) Tp j Y a') :
    TestsOK At W DL.ln (q = true) top c cr τ (max Tp.B Tp.Brow) j Y a' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨nearRank1_mono' h1 (le_max_left _ _) ?_,
    fun hq => nearRank1_mono' h2 (le_max_left _ _) ?_, fun ht => ?_⟩
  · rw [hTc]
    gcongr
  · rw [hTcr, hq]
    simp only [Sat12Disc.κQ, ite_true, one_mul]
    gcongr
  · obtain ⟨s, e, a1, a2, a3, a4⟩ := h3 (htop ht)
    exact ⟨s, e, a1.trans (le_max_right _ _), a2.trans (le_max_right _ _), a3, a4.trans (hτr ht)⟩

set_option maxHeartbeats 1600000 in
/-- **the last clause of `Forecast`** from the averaged loss of the success density of the
constructed patches -/
theorem forecast_tail (Fm : PatchFam (atlT At) ν hνM hνC lab T CI Kr hWD hLnl)
    {rF : ℕ} {Fg : FlatBundle S.FI 0 → bSub S.FI rF} {Fk : FlatBundle S.FI 0 → bSub S.FI (rF + 1)}
    (DL : FlagLabelIn S.I S.FI Fg Fk (atlT At) Kr) (hW : ∀ j, Measurable (W j)) {Tp : TestPar}
    {τ : ℝ} {top : Prop} (hτ : Tp.τ ≤ τ) (hTc : Tp.c = c) (hTcr : Tp.cr = Sat12Disc.κQ q * cr)
    (htop : top → Tp.top = true) (hτr : top → Tp.τr ≤ τ)
    {G : ℕ → ℕ → Set (unitAreaLocus S.P.A)} (hG : ∀ N j, MeasurableSet (G N j))
    {Bad : Set ((ℕ × (atlT At).𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad) {ε : ℝ}
    (hloss : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ∫⁻ Y, ENNReal.ofReal
      (1 - (stageMsg ν hνM hνC lab T CI Fm.L).sP G (sucDN S.I (atlT At) ν hνM hνC lab T CI.toV2
        (CgA DL) (measurable_CgA DL) Tp) Bad N j Y) ∂(stageMeas ν lab T) ≤ N * ENNReal.ofReal ε)
    {Kp n : ℕ} {Ap : Fin Kp → Set (Code S.I.G)} {pix' : ℕ × (atlT At).𝒜 → ℕ} {pt : Code S.I.G → ℕ}
    (e : Fm.L.Kp = Kp)
    -- the experiments of the patches of the record
    (E : Fin Fm.L.Kp → PartnerExp At q (stageMeas ν lab T))
    (hE : ∀ i, (E i).IsOn n (Ap (Fin.cast e i)) pix' pt c cr)
    (hhit : ∀ i j, (E i).hit j = patchHs (Fm.L.ιp i) (Fm.L.Hcp i) j)
    (hex : ∀ i N j u (hv : Measurable ((stageMsg ν hνM hνC lab T CI Fm.L).v i N j)),
      (E i).exper Bst hW N j u = DiscreteLoss.experiment (stageMeas ν lab T) u
        ((stageMsg ν hνM hνC lab T CI Fm.L).v i N j) hv
        ((stageMsg ν hνM hνC lab T CI Fm.L).κp i N j)) :
    ∃ (E : Fin Kp → PartnerExp At q (stageMeas ν lab T)) (B : ℝ)
      (u : Fin Kp → ℕ → ℕ → unitAreaLocus S.P.A → ℝ),
      (∀ i, (E i).IsOn n (Ap i) pix' pt c cr) ∧
      (∀ i N j, Measurable (u i N j) ∧ ∀ Y, 0 ≤ u i N j Y ∧ (Y ∉ (E i).hit j → u i N j Y = 0)) ∧
      (∀ N j Y, ∑ i, u i N j Y ≤ 1) ∧
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        (∫⁻ Y, ENNReal.ofReal (1 - ∑ i, u i N j Y) ∂(stageMeas ν lab T) +
          ∑ i, (E i).exper Bst hW N j (u i N j)
            {q' | ¬ TestsOK At W DL.ln (q = true) top c cr τ B j q'.1 q'.2}) ≤
              N * ENNReal.ofReal ε := by
  subst e
  set M := stageMsg ν hνM hνC lab T CI Fm.L with hM
  have hSuc := measurableSet_sucDN S.I (atlT At) ν hνM hνC lab T CI.toV2 (CgA DL)
    (measurable_CgA DL) Tp
  refine ⟨E, max Tp.B Tp.Brow, fun i N j => selInd (M.A j) (G N j) i,
    hE, fun i N j => ⟨measurable_selInd
      (M.measurableSet_A j) (hG N j) i, fun Y => ⟨(selInd_mem_Icc _ _ i Y).1, fun hY => ?_⟩⟩,
    fun N j Y => sum_selInd_le_one (M.A j) (G N j) Y, ?_⟩
  · rw [hhit] at hY
    refine indicator_of_notMem (fun h => hY ?_) _
    exact (mem_inter_iff _ _ _).1 ((mem_inter_iff _ _ _).1 h).1 |>.2
  · filter_upwards [hloss] with N hN
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hN
    have hv : ∀ i, Measurable (M.v i N j) := fun i => M.measurable_v hW i N j
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
      (loss_split M hW (stageMeas ν lab T) hG hSuc hBad N j hv)
    rw [hex i N j _ (hv i)]
    exact measure_mono fun q' hq' h2 =>
      hq' (testsOK_of_okd DL hc.le hcr.le hτ hTc hTcr htop hτr h2)

omit [IsFiniteMeasure ν] in
theorem Forecast.congr_meas {D : S.StageData ν} {ρ ρ' : Measure (unitAreaLocus S.P.A)}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] {r : ℕ} {hr : r + 1 ≤ S.dimB}
    {q : Bool} {top : Prop} (h : Forecast D ρ hr At q top) (e : ρ = ρ') :
    Forecast D ρ' hr At q top := by
  subst e
  exact h

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' T) ≠ 0)] in
/-- the law conditioned on the labels in `T` does not see a null set of labels -/
theorem stageMeas_congr {T' : Set (Measure (unitAreaLocus S.P.A))}
    (h : ∀ᵐ z ∂ν, (lab z ∈ T' ↔ lab z ∈ T)) : stageMeas ν lab T' = stageMeas ν lab T := by
  have h1 : (lab ⁻¹' T' : Set _) =ᵐ[ν] lab ⁻¹' T := eventuallyEqSet_iff.2 h
  rw [stageMeas, stageMeas, measure_congr h1, Measure.restrict_congr_set h1]

end Tail

end Setting

end Sat21
end RationalBilliards
