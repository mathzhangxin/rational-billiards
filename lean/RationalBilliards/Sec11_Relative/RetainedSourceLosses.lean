/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscreteAtlasPatches
import RationalBilliards.Sec11_Relative.SourceRestrictions

/-!
# The two losses of the retained sources of the relative patches

Paper, tex 2943–2952, 3211–3212, 4745–4751, 4785–4787.

* `margin_loss_le`: **at every visit** the hits of a set of labels of whole cubes whose cube
  coordinate is not in `[η, 1 - η]^p` have mass at most `2 p η` times the mass of the hits ("Given
  the label at a hit, `z` is uniform on `I`", tex 2945).  So the loss of a margin tends to zero with
  `η`, uniformly in the visit and in the number of patches.  The paper has no such loss, because its
  partner lies in a larger outer section; here source and partner have the same cubes, and the
  sources outside the margin are discarded ("impose the compact, margin and operator bounds used for
  the correction above", tex 3211–3212).
* `TailLo`, `tailLo_of`: constants `C_S, C_l` for every terminal bound and every loss, **uniform
in the visit** (tex 4747–4749: "A uniform moment controls its norm at the earlier center").
-/

open MeasureTheory Set Filter Matrix Metric ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Rel

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StratumDisc StratumDisc2 StratumSkel DiscreteAssembly LabelMeas PatchCharts DiscreteBuilder21
  GeomAtlas GeomCharts Sat10Inc Sat11Com PlaqueLabel MixedCase RelPrefix58

/-- the points of the unit cube with margin `η` -/
def marSet (p : ℕ) (η : ℝ) : Set (Fin p → ℝ) := {z | ∀ k, η ≤ z k ∧ z k ≤ 1 - η}

lemma measurableSet_marSet (p : ℕ) (η : ℝ) : MeasurableSet (marSet p η) := by
  have e : marSet p η = ⋂ k, {z : Fin p → ℝ | η ≤ z k} ∩ {z | z k ≤ 1 - η} := by
    ext z; simp [marSet]
  rw [e]
  exact MeasurableSet.iInter fun k => (measurableSet_le measurable_const
    (measurable_pi_apply k)).inter (measurableSet_le (measurable_pi_apply k) measurable_const)

/-- a slab of the unit cube -/
lemma vol_slab {p : ℕ} (k : Fin p) (T : Set ℝ) :
    volume ({z : Fin p → ℝ | z k ∈ T} ∩ Icc 0 1) ≤ volume (T ∩ Icc (0 : ℝ) 1) := by
  classical
  have h : {z : Fin p → ℝ | z k ∈ T} ∩ Icc 0 1 ⊆
      Set.pi univ (fun i => if i = k then T ∩ Icc (0 : ℝ) 1 else Icc 0 1) := by
    rintro z ⟨hz, h0, h1⟩ i -
    by_cases e : i = k
    · subst e; simp only [↓reduceIte]; exact ⟨hz, h0 i, h1 i⟩
    · simp only [e, ↓reduceIte]; exact ⟨h0 i, h1 i⟩
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [volume_pi_pi, Finset.prod_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- the unit cube without its margin -/
lemma vol_marSet {p : ℕ} (η : ℝ) :
    volume ((marSet p η)ᶜ ∩ Icc 0 1) ≤ ENNReal.ofReal (2 * p * η) := by
  have h : (marSet p η)ᶜ ∩ Icc 0 1 ⊆ ⋃ k : Fin p,
      (({z : Fin p → ℝ | z k ∈ Iio η} ∩ Icc 0 1) ∪ ({z | z k ∈ Ioi (1 - η)} ∩ Icc 0 1)) := by
    rintro z ⟨hz, h01⟩
    simp only [marSet, mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, not_le] at hz
    obtain ⟨k, h1 | h1⟩ := hz
    · exact mem_iUnion.2 ⟨k, Or.inl ⟨h1, h01⟩⟩
    · exact mem_iUnion.2 ⟨k, Or.inr ⟨h1, h01⟩⟩
  have h1 : ∀ k : Fin p, volume (({z : Fin p → ℝ | z k ∈ Iio η} ∩ Icc 0 1) ∪
      ({z | z k ∈ Ioi (1 - η)} ∩ Icc 0 1)) ≤ 2 * ENNReal.ofReal η := fun k => by
    refine (measure_union_le _ _).trans ?_
    rw [two_mul]
    refine add_le_add ((vol_slab k _).trans ?_) ((vol_slab k _).trans ?_)
    · refine (measure_mono (t := Ico 0 η) (by rintro x ⟨h1, h2⟩; exact ⟨h2.1, h1⟩)).trans ?_
      rw [Real.volume_Ico, sub_zero]
    · refine (measure_mono (t := Ioc (1 - η) 1) (by rintro x ⟨h1, h2⟩; exact ⟨h1, h2.2⟩)).trans ?_
      rw [Real.volume_Ioc, sub_sub_cancel]
  refine (measure_mono h).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (2 : ℝ),
    mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul two_pos.le,
    ENNReal.ofReal_natCast]
  norm_num

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the loss of the margin at one visit** (tex 2945), see the module docstring -/
theorem margin_loss_le (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (I7 : Sec7Inputs I.G) {Ap : Set (Code I.G)} {Gd : ℕ → Set (unitAreaLocus A)}
    (hAp : MeasurableSet Ap) (hfull : Ap ⊆ (cubeReadD D).full)
    (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j) (hGd : ∀ j, MeasurableSet (Gd j))
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))) (η : ℝ) (j : ℕ) :
    stageMeas ν lab S {ω | PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitD D Wf Ap Gd j ∧
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 ∉ marSet p η} ≤ ENNReal.ofReal (2 * p * η) := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  have hfl := flat_hitD D Wf (ν := ν) (S := S) (Gd := Gd) I7 hAp hfull hGd1 hL hSm hfacts j
  have hH : MeasurableSet (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j)
      (hitD D Wf Ap Gd) j) := hι (measurableSet_hitD D Wf hAp hGd j)
  have hst := (measurableSet_marSet p η).compl
  have h1 := congrArg (fun M => M (univ ×ˢ (marSet p η)ᶜ)) hfl
  simp only at h1
  have hm2 : Measurable fun ω => ((PlaqueAtlasT.earlyPt (atl D Wf) j ω).1,
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2) := hι
  have hm1 : Measurable fun ω => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := measurable_fst.comp hι
  rw [Measure.map_apply hm2 (MeasurableSet.univ.prod hst), Measure.prod_prod,
    Measure.map_apply hm1 MeasurableSet.univ, Measure.restrict_apply hst, preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply (hm2 (MeasurableSet.univ.prod hst))] at h1
  calc _ ≤ stageMeas ν lab S ((fun ω => ((PlaqueAtlasT.earlyPt (atl D Wf) j ω).1,
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2)) ⁻¹' (univ ×ˢ (marSet p η)ᶜ) ∩
          patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) j) :=
        measure_mono (by rintro ω ⟨h1, h2⟩; exact ⟨⟨mem_univ _, h2⟩, h1⟩)
    _ = _ := h1
    _ ≤ 1 * ENNReal.ofReal (2 * p * η) := mul_le_mul' prob_le_one (vol_marSet η)
    _ = _ := one_mul _

/-! ## The constants of the tails -/

/-- **the constants `C_S, C_l` for every bound of the terminal choice and every loss, uniform in
the visit** (tex 4747–4749, 4861); a theorem (`tailLo_of`) -/
def TailLo (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (ρ : Measure (unitAreaLocus A)) :
    Prop :=
  ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C : ℝ × ℝ, 0 ≤ C.1 ∧ 0 ≤ C.2 ∧
    ∀ (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ),
      (∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G PS 0 Y b ∧
        eucl (Kc Y *ᵥ b) ≤ M * qY G PS 0 Y b) →
      ∀ J : ℕ, ρ (SrcBd G PS Hc Kc C.1 C.2 J)ᶜ ≤ ε

/-- **such constants exist** for a law dominated by a multiple of the law of the tails -/
theorem tailLo_of {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ ρ₀ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ₀] {χ : ℝ} (HS : RelPrefixTail G PS ρ₀ χ) (HI : Sat8Rel.InvTail G ρ₀)
    (LT : Sat8Rel.LiftTail G ρ₀ PS) {Cd : ℝ≥0∞} (hCd : Cd ≠ ⊤) (hρ : ρ ≤ Cd • ρ₀) :
    TailLo G PS ρ := by
  intro M hM ε hε
  have h1 : ε / (Cd + 1) ≠ 0 := (ENNReal.div_pos hε (ENNReal.add_ne_top.2
    ⟨hCd, ENNReal.one_ne_top⟩)).ne'
  obtain ⟨CS, Cl, h2, h3, h4⟩ := Sat11Com.exists_srcBd HS HI LT hM h1
  refine ⟨(CS, Cl), h2, h3, fun Hc Kc hc J => (hρ _).trans ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  calc _ ≤ (Cd + 1) * (ε / (Cd + 1)) := mul_le_mul' le_self_add (h4 Hc Kc hc J)
    _ ≤ ε := ENNReal.mul_div_le

open Classical in
/-- the pair `(C_S, C_l)` for the terminal bound `M` and the loss `ε` -/
noncomputable def TailLo.C {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ : Measure (unitAreaLocus A)}
    (h : TailLo G PS ρ) (M : ℝ) (ε : ℝ≥0∞) : ℝ × ℝ :=
  if h' : 0 ≤ M ∧ ε ≠ 0 then (h M h'.1 ε h'.2).choose else 0

lemma TailLo.C_spec {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ : Measure (unitAreaLocus A)}
    (h : TailLo G PS ρ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    0 ≤ (h.C M ε).1 ∧ 0 ≤ (h.C M ε).2 ∧
    ∀ (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ),
      (∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G PS 0 Y b ∧
        eucl (Kc Y *ᵥ b) ≤ M * qY G PS 0 Y b) →
      ∀ J : ℕ, ρ (SrcBd G PS Hc Kc (h.C M ε).1 (h.C M ε).2 J)ᶜ ≤ ε := by
  have e : h.C M ε = (h M hM ε hε).choose := by
    rw [TailLo.C, dite_eq_left_of_eq_true (eq_true ⟨hM, hε⟩)]
  rw [e]; exact (h M hM ε hε).choose_spec

end Sat15Rel
end RationalBilliards
