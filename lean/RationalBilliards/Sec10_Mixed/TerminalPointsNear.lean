/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LimitOfTwoCentres

/-!
# The terminal points of a pair are near, by compactness

Paper, tex 4263–4271, 4339–4344: the terminal end of the corrected partner has the developed
rows
`((X + w)/ω, Y')` with `w = d⁻¹ T v₀` within `o(1)` of a vector `z ∈ Q ⊂ K`, `ω = Ω(x + v₀, y')`
within
`o(1)` of `k = Ω(x, y')` and `Y' = d T y' = k Y + o(1)`, and it is the end of the lifted segment
from the
source ("Chart continuation gives the common matrix").  Then it is within `e` of `a_{-log k} R_z` of
the
source.

* `exists_near_term`: the statement, uniformly over a compact set of marked terminal points over
good
  points; the proof is by contradiction and passes to the limit of the lifted segments
  (`Sat17Com.liftSeg_lim`); no position of the points relative to the Borel section is used.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat18Mix

open Dynamics Moduli Thm18 GeomAtlas Sat11Com GeomIn717 Sat17Com Sat10Rel
open Thm18.StratumInputs Thm18.GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

/-- on a complete component the shift by a relative vector is the relative translation -/
lemma shift_eq_Rw {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) {w : Fin I.G.V.dV → ℝ}
    (hw : w ∈ I.G.V.K) : shift I q w = I.G.Rw w q := by
  obtain ⟨h1, h2⟩ := I.G.Rw_spec hq hw
  refine I.G.eq_of_dev_fst_eq ?_ ?_ ?_
  · rw [h1]; exact hq
  · rw [h1, comp_shift hq]
  · rw [h2, dev_shift hq ((I.G.V.mem_K_iff w).1 hw _)]

set_option maxHeartbeats 1000000 in
/-- **the terminal points of a pair are near** (tex 4263–4271, 4339–4344).  `L` a compact set of
marked
points, `Cg` a compact set of good points, on complete components; `C_w` a bound of the
displacement.
For `e > 0` there is `δ > 0` such that for `q₁, q₂ ∈ L`, `q₁` over `Cg`, joined by a lifted segment,
with
`dev q₂ = ((X + w)/ω, Y')`, `k ∈ [1/2, 2]`, `|ω - k| ≤ δ`, `‖Y' - k Y‖ ≤ δ`, `‖w - z‖ ≤ δ`, `z ∈ K`,
the
point under `q₂` is within `e` of `a_{-log k} R_z` of the point under `q₁` -/
theorem exists_near_term (Fm : I.RelModelIn) {L : Set I.G.Mt} (hL : IsCompact L)
    {Cg : Set (unitAreaLocus A)} (hCg : IsCompact Cg) (hg : Cg ⊆ I.G.good)
    (hc : ∀ q : I.G.Mt, I.G.pr q ∈ Cg → I.G.comp q ∈ I.G.completeC) (Cw : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ q₁ ∈ L, ∀ q₂ ∈ L, I.G.pr q₁ ∈ Cg → LiftSeg q₁ q₂ →
      ∀ (k ω : ℝ) (w : Fin I.G.V.dV → ℝ) (z : EuclideanSpace ℝ (Fin Fm.dk)),
        k ∈ Icc (1 / 2 : ℝ) 2 → |ω - k| ≤ δ → ‖w‖ ≤ Cw →
        (I.G.dev q₂).1 = ω⁻¹ • ((I.G.dev q₁).1 + w) → ‖(I.G.dev q₂).2 - k • (I.G.dev q₁).2‖ ≤ δ →
        ‖w - (Fm.eK z : I.G.V.K)‖ ≤ δ →
        dU (g := g) (κ := κ) A (SL2.aSL (-Real.log k) • Fm.J.map (Fm.eK z, I.G.pr q₁))
          (I.G.pr q₂) ≤ e := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose a ha b hb hp hS k ω w z hk hω hw hd1 hd2 hwz hbad using fun n : ℕ => hcon _ (hpos n)
  have hLg : IsCompact {q | q ∈ L ∧ I.G.pr q ∈ Cg} :=
    hL.inter_right (hCg.isClosed.preimage I.G.pr_cont)
  obtain ⟨⟨⟨q, q'⟩, k₀, w₀⟩, hlim, φ, hφ, ht⟩ := ((hLg.prod hL).prod ((isCompact_Icc
    (a := (1 / 2 : ℝ)) (b := 2)).prod (isCompact_closedBall (0 : Fin I.G.V.dV → ℝ) Cw))
    ).tendsto_subseq
    (x := fun n => ((a n, b n), k n, w n)) fun n => ⟨⟨⟨ha n, hp n⟩, hb n⟩, hk n, by
      rw [mem_closedBall_zero_iff]; exact hw n⟩
  obtain ⟨⟨⟨-, hq⟩, -⟩, hk₀, -⟩ := hlim
  simp only at hq hk₀
  have t1 : Tendsto (fun n => a (φ n)) atTop (𝓝 q) := (continuous_fst.tendsto _).comp
    ((continuous_fst.tendsto _).comp ht)
  have t2 : Tendsto (fun n => b (φ n)) atTop (𝓝 q') := (continuous_snd.tendsto _).comp
    ((continuous_fst.tendsto _).comp ht)
  have t3 : Tendsto (fun n => k (φ n)) atTop (𝓝 k₀) := (continuous_fst.tendsto _).comp
    ((continuous_snd.tendsto _).comp ht)
  have t4 : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) := (continuous_snd.tendsto _).comp
    ((continuous_snd.tendsto _).comp ht)
  have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hk0 : 0 < k₀ := lt_of_lt_of_le (by norm_num) hk₀.1
  have hqc := hc q hq
  -- the relative vector converges
  have t5 : Tendsto (fun n => ((Fm.eK (z (φ n)) : I.G.V.K) : Fin I.G.V.dV → ℝ)) atTop (𝓝 w₀) := by
    have h1 : Tendsto (fun n => w (φ n) - ((Fm.eK (z (φ n)) : I.G.V.K) : Fin I.G.V.dV → ℝ)) atTop
        (𝓝 0) := squeeze_zero_norm (fun n => hwz (φ n)) h0
    simpa using t4.sub h1
  have hwK : w₀ ∈ I.G.V.K := I.G.V.K.isClosed_of_finiteDimensional.mem_of_tendsto t5
    (Eventually.of_forall fun n => (Fm.eK (z (φ n))).2)
  have t6 : Tendsto (fun n => Fm.eK (z (φ n))) atTop (𝓝 ⟨w₀, hwK⟩) := tendsto_subtype_rng.2 t5
  have hwy : I.G.V.Ωf w₀ (I.G.dev q).2 = 0 := (I.G.V.mem_K_iff w₀).1 hwK _
  -- the limit of the partner
  have hω0 : Tendsto (fun n => ω (φ n)) atTop (𝓝 k₀) := by
    have h1 : Tendsto (fun n => ω (φ n) - k (φ n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hω (φ n)) h0
    simpa using h1.add t3
  have hdev : I.G.dev (SL2.aSL (-Real.log k₀) • shift I q w₀) = I.G.dev q' := by
    rw [dev_aShift hqc hk0 hwy]
    have d1 := (I.G.dev_cont.tendsto _).comp t1
    have d2 := (I.G.dev_cont.tendsto _).comp t2
    refine Prod.ext ?_ ?_
    · refine tendsto_nhds_unique (((hω0.inv₀ hk0.ne').smul (((continuous_fst.tendsto _).comp
        d1).add t4)).congr fun n => ?_) ((continuous_fst.tendsto _).comp d2)
      exact (hd1 (φ n)).symm
    · have h1 : Tendsto (fun n => (I.G.dev (b (φ n))).2 - k (φ n) • (I.G.dev (a (φ n))).2) atTop
          (𝓝 0) := squeeze_zero_norm (fun n => hd2 (φ n)) h0
      have h2 := h1.add (t3.smul ((continuous_snd.tendsto _).comp d1))
      rw [zero_add] at h2
      refine tendsto_nhds_unique (h2.congr fun n => ?_) ((continuous_snd.tendsto _).comp d2)
      simp
  have hqq := liftSeg_lim t1 t2 (fun n => hS (φ n)) (liftSeg_shift Fm.I7 hqc hk0 hwy) hdev
  -- the two points downstairs converge to the same point
  have hD : ((⟨w₀, hwK⟩ : I.G.V.K), I.G.pr q) ∈ Fm.J.D := Fm.J.mem_D _ _ hqc (hg hq).1
  have s1 : Tendsto (fun n => Fm.J.map (Fm.eK (z (φ n)), I.G.pr (a (φ n)))) atTop
      (𝓝 (Fm.J.map (⟨w₀, hwK⟩, I.G.pr q))) :=
    (Fm.J.continuousAt_map hD).tendsto.comp (t6.prodMk_nhds ((I.G.pr_cont.tendsto _).comp t1))
  have s2 : Tendsto (fun n => SL2.aSL (-Real.log (k (φ n)))) atTop (𝓝 (SL2.aSL (-Real.log k₀))) :=
    (SL2.continuous_aSL.tendsto _).comp (t3.log hk0.ne').neg
  have s3 := s2.smul s1
  have s4 := ((continuous_dU (g := g) (κ := κ) (A := A)).tendsto _).comp
    (s3.prodMk_nhds ((I.G.pr_cont.tendsto _).comp t2))
  have e1 : SL2.aSL (-Real.log k₀) • Fm.J.map (⟨w₀, hwK⟩, I.G.pr q) = I.G.pr q' := by
    rw [← hqq, I.G.pr_smul, shift_eq_Rw hqc hwK]
    exact congrArg _ (Fm.J.descend ⟨w₀, hwK⟩ q hqc (hg hq).1)
  rw [e1, dU_self] at s4
  obtain ⟨n, hn⟩ := ((tendsto_order.1 s4).2 e he).exists
  exact absurd (hbad (φ n)) (not_lt.2 (le_of_lt hn))

end Sat18Mix
end RationalBilliards
