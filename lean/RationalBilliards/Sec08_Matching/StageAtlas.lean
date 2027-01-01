/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec02_Criterion.LabellingOfEarlierLaws
import RationalBilliards.Sec08_Matching.FrameWithFirstVector
import RationalBilliards.Sec07_Leaves.NoAtomsStage
import RationalBilliards.Sec11_Relative.GlobalCharts

/-!
# The plaque atlas of a stage

`stageAtlas`: the plaque atlas of Definition 8.1 over the planes `(S(η) + ℝy + E_ℓ) ∩ y^⊥`
(`stgPlane`), with a frame that is Borel in the label and the component; the planes contain the
direction of the second row (`ae_vy_mem_stgPlane`), and the section laws have no atoms
(`secNoAtom_stageAtlas`). Paper: tex 2942–2945, 2894–2905, 2295–2305, 2889–2890, 2942.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Rel

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
  CanonData CanonFr FlatGr GeomCoords CanonPlanes StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## 1. One law dominating all the earlier laws -/

section Mix

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]
  [ContinuousConstSMul SL(2, ℝ) Y]

/-- the mixture `∑_j 2^{-j-1} (a_{-j})_* ν` of the earlier laws -/
noncomputable def mixEarlier (ν : Measure Y) : Measure Y :=
  Measure.sum fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ (j + 1) • ν.map fun y => SL2.aSL (-(j : ℝ)) • y

omit [TopologicalSpace Y] [BorelSpace Y] [ContinuousConstSMul SL(2, ℝ) Y] in
theorem ae_mixEarlier_iff {ν : Measure Y} {P : Y → Prop} :
    (∀ᵐ x ∂(mixEarlier ν), P x) ↔
      ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), P x := by
  rw [mixEarlier, Measure.ae_sum_iff]
  refine forall_congr' fun j => ?_
  rw [Measure.ae_ennreal_smul_measure_iff (ne_of_gt (ENNReal.pow_pos (by simp) _))]

instance isFiniteMeasure_mixEarlier (ν : Measure Y) [IsFiniteMeasure ν] :
    IsFiniteMeasure (mixEarlier ν) := by
  refine ⟨?_⟩
  rw [mixEarlier, Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ j : ℕ, ((2⁻¹ : ℝ≥0∞) ^ (j + 1) • ν.map fun y : Y => SL2.aSL (-(j : ℝ)) • y) univ =
        (2⁻¹ : ℝ≥0∞) ^ (j + 1) * ν univ := fun j => by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ, preimage_univ]
  simp only [h]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one]
  refine ENNReal.mul_lt_top ?_ (measure_lt_top ν univ)
  rw [ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_lt_top (by simp) (by simp)

end Mix

/-! ## 2. The canonical planes and the atlas -/

section Atlas

variable {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (s ℓ : ℕ)

/-- the field of projections onto `S(η) + ℝy + E_ℓ`, for the law of the labels at all times -/
noncomputable def stgProj : Measure (unitAreaLocus A) × I.G.Cmp →
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  PposSec I7 ((mixEarlier ν).map fun z => codeL I (lab z)) GD FI Fl s ℓ

/-- **the canonical stage plane** `(S(η) + ℝy + E_ℓ) ∩ y^⊥` of the component `b`, in section
coordinates (tex 2457-2482) -/
noncomputable def stgPlane : Measure (unitAreaLocus A) → I.G.Cmp →
    Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ) :=
  secPlane (1 + s + ℓ) (stgProj I7 GD FI Fl ν lab s ℓ)

variable {Fl} {lab}

theorem measurable_stgProj (hFl : ∀ k hk, Measurable (Fl k hk)) :
    Measurable (stgProj I7 GD FI Fl ν lab s ℓ) :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  measurable_PposSec I7 _ GD FI Fl hFl s ℓ

/-- the second row of the components in section coordinates, Borel in the component -/
noncomputable def vyB (b : I.G.Cmp) : Fin (I.G.V.dV - 1) → ℝ :=
  secInv I b *ᵥ (I.G.dev (I.G.Φ b 0)).2

include GD in
theorem measurable_vyB : Measurable (vyB (I := I)) :=
  StratumInputs.CoordData.measurable_mulVec_gen (measurable_secInv GD) (measurable_snd.comp
    (I.G.dev_cont.measurable.comp (GD.jointΦ.comp (measurable_id.prodMk measurable_const))))

/-- **the plaque atlas of a stage** (Definition 8.1; tex 2885-2890, 2936-2956), constructed: the
frame is Borel and exact. Data: an incomplete component `b₀` and the side `L` of the cubes. the
frame is turned towards the second row `y` (`Sat14Rel.StageFrame.toward`), so that the first cube
direction is that of `y` ("Slice this set by chords parallel to `y`", tex 4865; the first direction
of the cubes: see below). -/
noncomputable def stageAtlas (hFl : ∀ k hk, Measurable (Fl k hk)) (hlab : Measurable lab)
    (hp : 1 + s + ℓ ≤ I.G.V.dV - 1) (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ)
    (hL : 0 < L) : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ) :=
  GD.atlasData b₀ hb₀ (labelCode_unitAreaLocus (g := g) (κ := κ)) hlab
    ((stageFrameSec GD (1 + s + ℓ) hp _ (measurable_stgProj I7 GD FI ν s ℓ hFl)).toward
      ⟨0, by omega⟩ (measurable_vyB GD)) L hL

/-- the planes of the atlas have dimension `1 + s + ℓ` at every label and every component -/
theorem finrank_stgPlane (hp : 1 + s + ℓ ≤ I.G.V.dV - 1) (η : Measure (unitAreaLocus A))
    (b : I.G.Cmp) : Module.finrank ℝ (stgPlane I7 GD FI Fl ν lab s ℓ η b) = 1 + s + ℓ := by
  have hli : LinearIndependent ℝ (secFr (1 + s + ℓ) b (stgProj I7 GD FI Fl ν lab s ℓ (η, b))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h1 := congrArg (fun v => secFr (1 + s + ℓ) b (stgProj I7 GD FI Fl ν lab s ℓ (η, b)) k ⬝ᵥ v)
      hc
    simpa [dotProduct_sum, dotProduct_smul, secFr, onFr_orth hp] using h1
  rw [stgPlane, secPlane, finrank_span_eq_card hli, Fintype.card_fin]

end Atlas

/-- **the dimension of the sections at a stage of positive mass**: `s = dim S(η) ≤ dim K = r` on
the stage set and `dim V = 2n + 2 + r` (tex 2295-2305, 2939) -/
theorem stage_dim_le (I : StratumInputs 𝔐 μ) {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    (h0 : ν (lab ⁻¹' S) ≠ 0) {s : ℕ}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) {ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    1 + s + ℓ ≤ I.G.V.dV - 1 := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h0
  have h1 : s ≤ I.G.V.r := by
    rw [← hSs _ hx, ← I.finrank_K]
    exact Submodule.finrank_mono (I.relStab_le_K _)
  have h2 := I.two_le_N (I.G.sec x)
  have h3 := I.dV_eq
  omega

/-! ## 3. The planes of the atlas are the stage planes of the paper at every visit -/

section Transfer

variable {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

omit [IsProbabilityMeasure ν] in
/-- almost every point of every earlier law lies in complete components only -/
theorem ae_complete_earlier
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) (j : ℕ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), ∀ q : I.G.Mt, I.G.pr q = x →
      I.G.comp q ∈ I.G.completeC := by
  have hm : MeasurableEmbedding fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y :=
    (Homeomorph.smul (SL2.aSL (-(j : ℝ)))).measurableEmbedding
  rw [hm.ae_map_iff]
  filter_upwards [hνC] with x hxC q hq
  have h1 : I.G.comp (SL2.aSL (j : ℝ) • q) ∈ I.G.completeC := hxC _ (by
    rw [I.G.pr_smul, hq, smul_smul, SL2.aSL_mul]; simp [SL2.aSL_zero])
  have h2 := I.G.complete_τa (-(j : ℝ)) _ h1
  rw [← I.G.comp_a, smul_smul, SL2.aSL_mul] at h2
  simpa [SL2.aSL_zero] using h2

/-- **The planes of the constructed atlas are the stage planes `gWpos` at every visit**: for every
`j`, at almost every label of `(a_{-j})_* ν` with `dim S(η) = s`, at the component of almost every
point of the lifted label.  Hypotheses: `hRd` (G, Lemma 5.7: diagonal return charts), `hgap`
(Theorem 5.1), `hlabE` (D, Definition 2.4), `hRν` (Proposition 5.3 and Lemma 5.7 at the earlier
laws, third part of `FlagE`), `hνC` (Lemma 7.2). -/
theorem ae_stgPlane_eq_gWpos (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (j : ℕ) :
    ∀ᵐ z ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), Module.finrank ℝ (I.relStab (lab z)) = s →
      ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC →
        stgPlane I7 GD FI Fl ν lab s ℓ (lab z) (I.G.comp p) =
          I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z) (I.G.comp p) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hbind : ∀ i : ℕ, (ν.map fun y => SL2.aSL (-(i : ℝ)) • y) =
      (ν.map fun y => SL2.aSL (-(i : ℝ)) • y).bind lab := fun i => by
    have : IsProbabilityMeasure (ν.map fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y) :=
      ⟨by rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    exact (labelData_of_isLabelling _ (fun s => BackwardMoments.map_uSL_bwd ν hU i s) lab
      (hlabE i)).bind
  have h := ae_secPlane_PposSec I7 ((mixEarlier ν).map fun z => codeL I (lab z)) GD FI Fl hFl
    Kc Γm Γp hRd hgap (ν := mixEarlier ν) (hlabE 0).1 rfl
    (ae_mixEarlier_iff.2 fun i => (hlabE i).2.mono fun z hz => hz.1)
    (ae_mixEarlier_iff.2 fun i => ae_ae_of_bind _ lab (hlabE i).1 (hbind i) (hRν i))
    (ae_mixEarlier_iff.2 fun i => ae_ae_of_bind _ lab (hlabE i).1 (hbind i)
      (ae_complete_earlier ν hνC i)) (s := s) hℓ
  have he : s + ℓ + 1 = 1 + s + ℓ := by omega
  rw [he] at h
  exact ae_mixEarlier_iff.1 h j

/-- the second row in section coordinates, Borel in the component -/
theorem vy_eq_secInv {b : I.G.Cmp} (hb : b ∈ I.G.completeC) :
    I.G.vy b = secInv I b *ᵥ (I.G.dev (I.G.Φ b 0)).2 := by
  have h1 : (I.G.dev (I.G.Φ b 0)).2 = I.G.secY b := congrArg Prod.snd ((I.G.sec_spec hb).2.2.2 0)
  rw [h1]
  apply (I.G.sec_spec hb).1
  rw [I.G.secι_vy hb, ← secMat_mulVec hb, secMat_secInv hb (I.G.V.Ωf_self _)]

/-- the marked points of complete components at which the plane of the atlas misses `y` -/
def badVy (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (s ℓ : ℕ) : Set I.G.Mt :=
  {q | I.G.comp q ∈ I.G.completeC ∧
    I.G.vy (I.G.comp q) ∉ stgPlane I7 GD FI Fl ν lab s ℓ (lab (I.G.pr q)) (I.G.comp q)}

theorem measurable_dotP {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {f v : Ω → Fin n → ℝ}
    (hf : Measurable f) (hv : Measurable v) : Measurable fun q => f q ⬝ᵥ v q := by
  simp only [dotProduct]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hv)

/-- membership of a measurable vector in the span of a measurable orthonormal frame -/
theorem measurableSet_mem_span {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {f : Ω → Fin p → Fin n → ℝ} (hf : Measurable f)
    (ho : ∀ q k l, f q k ⬝ᵥ f q l = if k = l then 1 else 0) {v : Ω → Fin n → ℝ}
    (hv : Measurable v) : MeasurableSet {q | v q ∈ Submodule.span ℝ (range (f q))} := by
  have he : {q | v q ∈ Submodule.span ℝ (range (f q))} =
      {q | ∑ k, (f q k ⬝ᵥ v q) • f q k = v q} := by
    ext q
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
      rw [← hc]
      exact Finset.sum_congr rfl fun k _ => by rw [dot_lincomb _ (ho q) c k]
    · intro h
      rw [← h]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self k))
  rw [he]
  have h1 : Measurable fun q => ∑ k, (f q k ⬝ᵥ v q) • f q k := by
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have hk : Measurable fun q => f q k := (measurable_pi_apply k).comp hf
    exact (measurable_dotP hk hv).smul hk
  exact measurableSet_eq_fun h1 hv

/-- the frame of the atlas at the label and the component of a marked point -/
noncomputable def frAt (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
      Cover.FlatBundle.bSub FI k) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (s ℓ : ℕ) (q : I.G.Mt) :
    Fin (1 + s + ℓ) → Fin (I.G.V.dV - 1) → ℝ :=
  secFr (1 + s + ℓ) (I.G.comp q) (stgProj I7 GD FI Fl ν lab s ℓ (lab (I.G.pr q), I.G.comp q))

theorem measurable_frAt (hFl : ∀ k hk, Measurable (Fl k hk)) (hlab : Measurable lab) (s ℓ : ℕ) :
    Measurable (frAt I7 GD FI Fl ν lab s ℓ) := by
  have h1 : Measurable fun q : I.G.Mt => (lab (I.G.pr q), I.G.comp q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk I.G.measurable_comp
  have h2 : Measurable fun q : I.G.Mt =>
      (I.G.comp q, stgProj I7 GD FI Fl ν lab s ℓ (lab (I.G.pr q), I.G.comp q)) :=
    I.G.measurable_comp.prodMk ((measurable_stgProj I7 GD FI ν (lab := lab) s ℓ hFl).comp h1)
  have h3 := measurable_secFr GD (1 + s + ℓ)
  have h4 := h3.comp h2
  exact h4

theorem measurableSet_badVy (hFl : ∀ k hk, Measurable (Fl k hk)) (hlab : Measurable lab) {s ℓ : ℕ}
    (hp : 1 + s + ℓ ≤ I.G.V.dV - 1) : MeasurableSet (badVy I7 GD FI Fl ν lab s ℓ) := by
  have hm : MeasurableSet {q : I.G.Mt | vyB (I.G.comp q) ∈
      Submodule.span ℝ (range (frAt I7 GD FI Fl ν lab s ℓ q))} :=
    measurableSet_mem_span (measurable_frAt I7 GD FI ν hFl hlab s ℓ)
      (fun q k l => onFr_orth hp _ k l) ((measurable_vyB GD).comp I.G.measurable_comp)
  have he : badVy I7 GD FI Fl ν lab s ℓ = (I.G.comp ⁻¹' I.G.completeC) ∩
      {q : I.G.Mt | vyB (I.G.comp q) ∈
        Submodule.span ℝ (range (frAt I7 GD FI Fl ν lab s ℓ q))}ᶜ := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => h2 ?_⟩
      rw [vy_eq_secInv h1]
      exact h3
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => h2 ?_⟩
      rw [vy_eq_secInv h1] at h3
      exact h3
  rw [he]
  exact (I.G.measurable_comp I.G.measurableSet_completeC).inter hm.compl

open LabelNullMeas LabelNullMeasS in
include I7 in
/-- the projection of a Borel set of the marked cover is Borel (countable fibres) -/
theorem measurableSet_image_pr {B : Set I.G.Mt} (hB : MeasurableSet B) :
    MeasurableSet {x | ∃ q ∈ B, I.G.pr q = x} := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨V, hVm, hVc, hVi⟩ := exists_injCover I I7
  have hc := measurable_encard_fiber (Λ := Unit) I.G.pr_cont.measurable V hVm hVc hVi
    (measurable_snd hB)
  have h1 : Measurable fun x : unitAreaLocus A => ((), x) := measurable_const.prodMk measurable_id
  convert ((hc.comp h1) (measurableSet_singleton 0)).compl using 1
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, Function.comp_apply, mem_singleton_iff,
    ENat.toENNReal_eq_zero, encard_eq_zero, eq_empty_iff_forall_notMem, not_forall, not_not]
  exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩⟩

open LabelNullMeas LabelNullMeasS in
include I7 in
/-- a null set of the counting lift projects to a null set -/
theorem ae_forall_fiber_of_lift {η : Measure (unitAreaLocus A)} {B : Set I.G.Mt}
    (hB : MeasurableSet B) (h0 : I.G.lift η B = 0) :
    η {x | ∃ q ∈ B, I.G.pr q = x} = 0 := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  rw [lift_eq_lintegral I η hB] at h0
  obtain ⟨V, hVm, hVc, hVi⟩ := exists_injCover I I7
  have hc := measurable_encard_fiber (Λ := Unit) I.G.pr_cont.measurable V hVm hVc hVi
    (measurable_snd hB)
  have h1 : Measurable fun x : unitAreaLocus A => ((), x) := measurable_const.prodMk measurable_id
  have h2 := (lintegral_eq_zero_iff (hc.comp h1)).1 h0
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h2] with x hx
  rintro ⟨q, hq, hqx⟩
  have h3 := ENat.toENNReal_eq_zero.1 hx
  rw [encard_eq_zero] at h3
  exact (eq_empty_iff_forall_notMem.1 h3) q ⟨hqx, hq⟩

/-- **The planes of the atlas contain the direction of the second row at every visit** ("we
include `y`", tex 2471-2472): for every `j`, for almost every point `x` of `(a_{-j})_* ν` whose
label has `dim S = s`, at every marked point over `x` in a complete component. -/
theorem ae_vy_mem_stgPlane (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (hp : 1 + s + ℓ ≤ I.G.V.dV - 1) (j : ℕ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), Module.finrank ℝ (I.relStab (lab x)) = s →
      ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC →
        I.G.vy (I.G.comp q) ∈ stgPlane I7 GD FI Fl ν lab s ℓ (lab x) (I.G.comp q) := by
  set ρ := ν.map fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y with hρ
  have hρp : IsProbabilityMeasure ρ :=
    ⟨by rw [hρ, Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hlab : Measurable lab := (hlabE j).1
  have hLD : LabelData ρ lab := labelData_of_isLabelling ρ
    (fun s => BackwardMoments.map_uSL_bwd ν hU j s) lab (hlabE j)
  have hB := measurableSet_badVy I7 GD FI ν hFl hlab (s := s) (ℓ := ℓ) hp
  set B := badVy I7 GD FI Fl ν lab s ℓ with hBdef
  set N : Set (unitAreaLocus A) := {x | ∃ q ∈ B, I.G.pr q = x} with hNdef
  have hN : MeasurableSet N := measurableSet_image_pr I7 hB
  have h1 : ∀ᵐ z ∂ρ, Module.finrank ℝ (I.relStab (lab z)) = s → lab z N = 0 := by
    filter_upwards [ae_stgPlane_eq_gWpos I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC
      (s := s) hℓ j, hLD.atom] with z hz hat hs
    refine ae_forall_fiber_of_lift I7 hB (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hz hs, I.ae_lift_of_ae (lab z) (hat.mono fun x hx p hp => hp ▸ hx)]
      with p hp1 hp2 hpB
    refine hpB.2 ?_
    rw [hp2, hp1 hpB.1]
    exact Sat6Charts.vy_mem_gWpos I FI Fl _ ℓ _ _
  have hM : MeasurableSet {x | lab x N = 0} :=
    ((Measure.measurable_coe hN).comp hlab) (measurableSet_singleton 0)
  have h2 : ρ (N ∩ {x | lab x N = 0}) = 0 := by
    conv_lhs => rw [hLD.bind]
    rw [Measure.bind_apply (hN.inter hM) hlab.aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hLD.atom] with z hz
    by_cases h : lab z N = 0
    · exact measure_mono_null inter_subset_left h
    · refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hz] with w hw hwN
      exact h (by have := hwN.2; rwa [mem_ofPred_eq, hw] at this)
  filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h2] with x hx1 hx2 hs q hq hqC
  by_contra hno
  refine hx2 ⟨⟨q, ⟨hqC, ?_⟩, hq⟩, hx1 hs⟩
  rw [hq]
  exact hno

/-- **`SecNoAtom` for the constructed atlas** (the premise of the relative builder) -/
theorem secNoAtom_stageAtlas (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hlab : IsLabelling ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) (b₀ : I.G.Cmp)
    (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    Sat7Rel.SecNoAtom ((stageAtlas I7 GD FI ν s ℓ hFl hlab.1 hp b₀ hb₀ L
      hL).toLabelAtlasL.toPlaqueAtlas Wf) (stageMeas ν lab S) := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  refine Sat6Charts.hna_stage _ Wf ν hU hlab hlabE hνg hνC hSm fun j => ?_
  have hm : Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y :=
    (continuous_const_smul _).measurable
  filter_upwards [ae_stageMeas_of_ae ν (ae_of_ae_map hm.aemeasurable
      (ae_vy_mem_stgPlane I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC hℓ hp j)),
    ae_stageMeas_of_ae ν (ae_of_ae_map hm.aemeasurable (ae_complete_earlier ν hνC j)),
    ae_stageMeas_of_ae ν (MixedLeaf.ae_hlab_all hlab hlabE), ae_stageMeas_lab_mem ν hlab.1 hSm]
    with x h1 h2 h3 h4 q hq
  refine ⟨finrank_stgPlane I7 GD FI ν s ℓ hp _ _, ?_⟩
  have h5 := hSs _ h4
  rw [← h3 j, FlagFlow.relStab_map_aSL] at h5
  rw [hq]
  exact h1 h5 q hq (h2 q hq)

end Transfer

end Sat8Rel
end RationalBilliards
