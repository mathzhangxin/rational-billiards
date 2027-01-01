/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.GoodVisits
import RationalBilliards.Sec10_Mixed.ExperimentObjects

/-!
# Covers of the retained rows by bounded lists, and the loss of the good visits

`CoverList`: a cover of the retained rows of a pair of labels by finitely many balls of
displacements, from Lemma 7.6; `gb7_loss`: the loss of the good visits is small, by Lemma 4.2.
Paper: tex 4408–4428.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageMixRelV9

open StageChartsV2 StageForecastV3

/-! ## The bounded lists from a displacement model (Lemma 7.6 through Lemma 7.17 retention) -/

section CoverList

/-- **A cover of the retained rows of one pair of labels by a bounded list of alternatives**
(the conclusion of Lemma 7.6 at one pair, in the form used by Lemmas 10.2 and 11.6): at most
`M₀` alternatives, each with a **center that is the displacement of an actual retained row**
(`hctr`: "by choosing centers from actual displacements", tex 4373; "The approximating list may
consist of actual sampled displacements", tex 2347), assigned measurable sets of rows (`hAs`,
`hAsR`) covering the retained rows (`hRet`), on which the displacement is within `2ζ` of the
center (`hclose`). -/
structure CoverList {pc k : ℕ} (Ret : Set (Fin (pc + 1) → ℝ))
    (dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)) (M₀ : ℕ) (ζ : ℝ) where
  alts : Finset (ℝ × ℝ × (Fin k → ℝ))
  hM₀ : alts.card ≤ M₀
  ctr : ℝ × ℝ × (Fin k → ℝ) → ℝ × ℝ × (Fin k → ℝ)
  hctr : ∀ c ∈ alts, ∃ t ∈ Ret, ctr c = dsp t
  As : ℝ × ℝ × (Fin k → ℝ) → Set (Fin (pc + 1) → ℝ)
  hAs : ∀ c ∈ alts, MeasurableSet (As c)
  hAsR : ∀ c ∈ alts, As c ⊆ Ret
  hRet : Ret ⊆ ⋃ c ∈ alts, As c
  hclose : ∀ c ∈ alts, ∀ t ∈ As c, dist (dsp t) (ctr c) < 2 * ζ

/-- **A cover list from a finite cover by `ζ`-balls** (centers replaced by actual
displacements, no measurable choice needed: "Taking one ball per occupied piece proves the
claim, with no measurable choice of centers required", tex 3465–3467) -/
theorem exists_coverList {pc k : ℕ} {Ret : Set (Fin (pc + 1) → ℝ)} (hRm : MeasurableSet Ret)
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)} (hd : Measurable dsp) {M₀ : ℕ} {ζ : ℝ}
    (Sc : Finset (ℝ × ℝ × (Fin k → ℝ))) (hS : Sc.card ≤ M₀)
    (hcov : ∀ t ∈ Ret, ∃ c ∈ Sc, dist (dsp t) c < ζ) : Nonempty (CoverList Ret dsp M₀ ζ) := by
  classical
  let good : (ℝ × ℝ × (Fin k → ℝ)) → Prop := fun c => ∃ t ∈ Ret, dist (dsp t) c < ζ
  refine ⟨{ alts := Sc.filter good
            hM₀ := (Finset.card_filter_le _ _).trans hS
            ctr := fun c => if h : good c then dsp h.choose else c
            hctr := ?_
            As := fun c => Ret ∩ dsp ⁻¹' ball c ζ
            hAs := fun c _ => hRm.inter (hd measurableSet_ball)
            hAsR := fun c _ => inter_subset_left
            hRet := ?_
            hclose := ?_ }⟩
  · intro c hc
    have hg : good c := (Finset.mem_filter.1 hc).2
    exact ⟨hg.choose, hg.choose_spec.1, by simp only [hg, dite_true]⟩
  · intro t ht
    obtain ⟨c, hc, hdc⟩ := hcov t ht
    exact mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨hc, t, ht, hdc⟩, ht, hdc⟩
  · intro c hc t ht
    have hg : good c := (Finset.mem_filter.1 hc).2
    simp only [hg, dite_true]
    have h1 : dist (dsp t) c < ζ := ht.2
    have h2 : dist c (dsp hg.choose) < ζ := by rw [dist_comm]; exact hg.choose_spec.2
    calc dist (dsp t) (dsp hg.choose) ≤ dist (dsp t) c + dist c (dsp hg.choose) :=
          dist_triangle _ _ _
      _ < ζ + ζ := add_lt_add h1 h2
      _ = 2 * ζ := by ring

/-- the components of a displacement are within the distance -/
lemma dist_parts_le {k : ℕ} (u v : ℝ × ℝ × (Fin k → ℝ)) :
    |u.2.1 - v.2.1| ≤ dist u v ∧ ‖u.2.2 - v.2.2‖ ≤ dist u v := by
  have h1 : dist u.2 v.2 ≤ dist u v := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist u.2.1 v.2.1 ≤ dist u.2 v.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h3 : dist u.2.2 v.2.2 ≤ dist u.2 v.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
  refine ⟨?_, ?_⟩
  · rw [← Real.dist_eq]; exact h2.trans h1
  · rw [← dist_eq_norm]; exact h3.trans h1

end CoverList

/-! ## The Jacobian data of the mixed and relative packings at the defined good blocks -/

section ReducedJac

open ExperimentCore StratumDisc DiscreteAssembly StratumMixed MixedAssembly

/-- **`MixedPlaneData` with the Jacobian bound replaced by a frame comparison** (tex 4408–4431):
the same data as `StratumMixed.MixedPlaneData` (same classification and quotes), except that the
Jacobian bound `Jac(A_i|_{D̃_i}) ≤ K_J e^{(-λ_J+γ)h}` is replaced by the comparison (G)
`Jac(A_i|_{P_i}) ≤ e^{C_m} bj_j(ω)` with the Jacobian `bj` of the block on the plaque plane: "On
compact endpoint patches the volume of `T` on `D̃` is comparable to its volume on `Ê_ℓ` … The same
frame determinant as above at a backward block, now with both ends in earlier patches, gives
`Jac(A_i|_{D̃_i}) ≪ e^{(-Λ_ℓ+ε)h}` on good blocks … Changing the reference plane as in Remark 9.5
costs a bounded factor" (tex 4408–4428). -/
def MixedPlaneDataR {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}
    (Mo : MixedObjects S h) (Cm : ℝ) (bj : ℕ → S.X → ℝ) : Prop :=
  ∀ N ζ j m (T : Finset S.X),
    (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    Set.InjOn (fun ω => (S.A (S.out N j (j + h) ω), Mo.rowBin (S.msgOf (S.out N j (j + h) ω)))) T →
    ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (Mo.binned = true → T.Nonempty → ∃ ω₀ ∈ T, b = S.y N j ω₀) ∧
        ∀ ω ∈ T,
          (Mo.binned = true → b ∈ LinearMap.range Q.mulVecLin ∧
            ∃ (Dt : Submodule ℝ (Fin K.d → ℝ)) (g Cg Cy r t : ℝ), 0 ≤ Cg ∧ 0 ≤ Cy ∧
              Cg * Cy < K.C₀ ∧ S.y N j ω ∈ Dt ∧
              (∀ v ∈ Dt, distTo (LinearMap.range Q.mulVecLin) v ≤ g * eucl v) ∧
              g ≤ Cg * (r + t) ∧ eucl (S.y N j ω) ≤ Cy ∧ 0 ≤ r + t ∧
              r + t ≤ Mo.ρb * Real.exp (-(4 * (h : ℝ)))) ∧
          (Mo.binned = false → nsq (S.y N j ω - b) ≤ (K.C₀ * Mo.ρb) ^ 2 ∧
            ∃ w : Fin K.m → ℝ, nsq (b + Q *ᵥ w - S.y N j ω) ≤
              (K.C₀ * Mo.ρb * Real.exp (-(4 * (h : ℝ)))) ^ 2) ∧
          ∃ (Pi Ni : Matrix (Fin K.d) (Fin K.m) ℝ) (Gm : Matrix (Fin K.m) (Fin K.m) ℝ)
            (an bn η : ℝ), Pi.transpose * Pi = 1 ∧ Pi.transpose * Ni = 0 ∧ 0 ≤ an ∧ 0 ≤ bn ∧
            0 ≤ η ∧
            (∀ v : Fin K.d → ℝ, nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ an ^ 2 * nsq v) ∧
            (∀ v : Fin K.d → ℝ, nsq v ≤ bn ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)) ∧
            (∀ w : Fin K.m → ℝ, nsq (Ni *ᵥ w) ≤ η ^ 2 * nsq w) ∧
            an * bn * η ≤ 1 ∧ Pi + Ni = Q * Gm ∧
            Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pi)) ≤ Real.exp Cm * bj j ω

/-- **`MixedPlaneData` at the good blocks** (the Jacobian bound from the comparison and the
definition of the good blocks: `bj ≤ K_J e^{-C_m} e^{(-λ+γ)h}` at retained visits) -/
theorem MixedPlaneDataR.toData {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}
    {Mo : MixedObjects S h} {Cm : ℝ} {bj : ℕ → S.X → ℝ} (H : MixedPlaneDataR Mo Cm bj)
    {lamJ γ : ℝ}
    (hb : ∀ N j ω, ω ∈ S.Ret N j → bj j ω ≤ K.KJ * Real.exp (-Cm) * Real.exp ((-lamJ + γ) * h)) :
    MixedPlaneData Mo lamJ γ := by
  intro N ζ j m T hT hinj
  filter_upwards [H N ζ j m T hT hinj] with a ha
  intro hsuc
  obtain ⟨Q, b, h1, h2, h3⟩ := ha hsuc
  refine ⟨Q, b, h1, h2, fun ω hω => ?_⟩
  obtain ⟨hA, hB, Pi, Ni, Gm, an, bn, η, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, cj⟩ := h3 ω hω
  refine ⟨hA, hB, Pi, Ni, Gm, an, bn, η, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, ?_⟩
  have hr : ω ∈ S.Ret N j := (hT ω hω).1.1.2
  calc _ ≤ Real.exp Cm * bj j ω := cj
    _ ≤ Real.exp Cm * (K.KJ * Real.exp (-Cm) * Real.exp ((-lamJ + γ) * h)) :=
        mul_le_mul_of_nonneg_left (hb N j ω hr) (Real.exp_pos _).le
    _ = K.KJ * Real.exp ((-lamJ + γ) * h) := by
        rw [show Real.exp Cm * (K.KJ * Real.exp (-Cm) * Real.exp ((-lamJ + γ) * h)) =
          K.KJ * Real.exp ((-lamJ + γ) * h) * (Real.exp Cm * Real.exp (-Cm)) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

variable {K : DiscreteConstants} {p₀ : ℝ}

end ReducedJac

/-! ## The loss of the defined good visits -/

section Loss

open Dynamics Moduli StratumCharts Thm18 StageGoodBlocks StageDiscV7 LabelMeas StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The loss of the good visits `Gb7` from the geometric bridge** (Lemma 4.2 at the blocks and
at the returns, `GoodBridge.eventually_loss`, with an arbitrary positive block constant `K_J`;
the good locus is conull for the stage measure, `stageMeas_goodAt_compl`): for every share
`ε_b > 2δ_K` there are `h₀, j₀` such that for `h ≥ h₀` and late starts `j_l ≥ j₀` every visit
loses at most `ε_b`. -/
theorem gb7_loss {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {Rs : RateSetting I FI}
    [𝔐.CoverFacts]
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteAssembly.DiscreteConstants} {hd : K.d = I.G.V.dV}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    (B : GoodBridge Rs P hd (stageMeas ν lab S)) {KJ γ εI : ℝ} (hKJ : 0 < KJ) (hγ : 0 < γ)
    (hεI : 0 < εI) {εb : ℝ≥0∞} (hεb : 2 * B.δK < εb) :
    ∃ h₀ j₀ : ℕ, ∀ h ≥ h₀, ∀ jl ≥ j₀, ∀ j, stageMeas ν lab S
      (Gb7 I.G P hd KJ (I.Λ B.kb) γ (I.Λ B.kr) εI (Real.exp B.Cr) h jl j)ᶜ ≤ εb := by
  obtain ⟨h₀, j₀, hl⟩ := B.eventually_loss hKJ hγ hεI hεb
  refine ⟨h₀, j₀, fun h hh jl hjl j => ?_⟩
  have h2 := stageMeas_goodAt_compl I.G P ν hνM hνC lab S j
  calc stageMeas ν lab S (Gb7 I.G P hd KJ (I.Λ B.kb) γ (I.Λ B.kr) εI (Real.exp B.Cr) h jl j)ᶜ
      ≤ stageMeas ν lab S (GbS I.G P hd KJ (I.Λ B.kb) γ (I.Λ B.kr) εI (Real.exp B.Cr) h jl j)ᶜ
        + stageMeas ν lab S (goodAt I.G j)ᶜ := by
        rw [Gb7, compl_inter]; exact measure_union_le _ _
    _ ≤ εb := by rw [h2, add_zero]; exact hl h hh jl hjl j

end Loss

end StageMixRelV9

end RationalBilliards
