/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchHits
import RationalBilliards.Sec08_Matching.SegmentAtOlderVisit

/-!
# The history of the replacement trajectory

Tex 3018–3029: for two genuine sources ("both endpoints are genuine samples in the conull set", tex
3027) with one plaque label at the visit `j`, the segment between the older points is in one plaque
and contracts. Almost every source is genuine (`ae_gen`); the hits of a patch of cubes over a
compact set lie over this set (`ae_hit_cpt`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4 MixedCase

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section Point

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))

/-- **a genuine source** (tex 3027, 3687-3689): over the single-branch locus, with complete visits,
transported planes, and the labels of the visits those of the source -/
structure Gen (ω : unitAreaLocus A) : Prop where
  good : ω ∈ I.G.good
  at_ : ∀ j, ω ∈ goodAt I.G j
  moves : ω ∈ Sat13Disc.PlaneMoves I.G (atl D Wf)
  lbl : ∀ j : ℕ, lab (SL2.aSL (-(j : ℝ)) • ω) = bwd j (lab ω)
  prob : ∀ j : ℕ, lab (SL2.aSL (-(j : ℝ)) • ω) univ = 1

lemma bwd_injective (j : ℕ) :
    Function.Injective (bwd j : Measure (unitAreaLocus A) → Measure (unitAreaLocus A)) := by
  intro η η' h
  have hm : ∀ t : ℝ, Measurable fun y : unitAreaLocus A => SL2.aSL t • y := fun t =>
    (continuous_const_smul _).measurable
  have e : ∀ η : Measure (unitAreaLocus A), (bwd j η).map (fun y => SL2.aSL (j : ℝ) • y) = η := by
    intro η
    rw [bwd, Measure.map_map (hm _) (hm _)]
    have : ((fun y : unitAreaLocus A => SL2.aSL (j : ℝ) • y) ∘ fun y => SL2.aSL (-(j : ℝ)) • y) =
        id := by
      funext y
      simp only [Function.comp_apply, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
        one_smul, id_eq]
    rw [this, Measure.map_id]
  rw [← e η, h, e]

variable {D Wf} {ω ω' : unitAreaLocus A} {j l : ℕ}

lemma earlyPt_eq (h : ω ∈ goodAt I.G j) : PlaqueAtlasT.earlyPt (atl D Wf) j ω =
    ((j, D.codeOf (secAtJ I.G j ω)), D.zq (secAtJ I.G j ω)) := by
  classical
  have h1 : (atl D Wf).earlyPt j ω = D.rd (secAtJ I.G j ω) := by
    show ite _ _ _ = _
    rw [ite_eq_left h]; rfl
  show ((j, ((atl D Wf).earlyPt j ω).1), ((atl D Wf).earlyPt j ω).2) = _
  rw [h1, D.rd_of_complete (cq h)]
  rfl

lemma pr_secAtJ (h : ω ∈ goodAt I.G j) : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω :=
  I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 h.1)

/-- two points with one plaque label: components, section coordinates -/
lemma same_plaque {q q₁ : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (hq₁ : I.G.comp q₁ ∈ I.G.completeC) (h : D.codeOf q₁ = D.codeOf q) :
    I.G.comp q₁ = I.G.comp q ∧ D.wq q₁ - D.wq q = D.Lsec (D.codeOf q) (D.zq q₁ - D.zq q) := by
  refine ⟨by rw [← D.cmpOf_codeOf q₁, h, D.cmpOf_codeOf], ?_⟩
  have h1 : D.w0q q₁ = D.w0q q := congrArg (fun a : Code I.G => a.2.1) h
  have h2 : D.frq q₁ = D.frq q := by rw [← D.frm_codeOf hq₁, h, D.frm_codeOf hq]
  rw [← D.w0q_add (q := q₁), ← D.w0q_add (q := q), h1, h2, add_sub_add_left_eq_sub, map_sub,
    D.Lsec_apply, D.Lsec_apply, D.frm_codeOf hq]

/-- **the replacement at an older hit of the source** (tex 3018-3029): at two genuine sources with
one plaque label at the visit `j`, if the older point has coordinates in the older cube and is a
marked lift, then at the visit `j + l` the second source has the old label of the first, the
coordinate `oldZ`, and the same matrix between the visits -/
theorem transport_older (hdeck : I.G.DeckPermutesComponents) (h : Gen D Wf ω) (h' : Gen D Wf ω')
    (hc : D.codeOf (secAtJ I.G j ω') = D.codeOf (secAtJ I.G j ω))
    (hz : ∀ k, oldZ D j l ω (secAtJ I.G j ω') k ∈ Ico (0 : ℝ) 1)
    (hf : oldPt j l ω (secAtJ I.G j ω') ∈ fdom I.G) :
    PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω' =
      ((PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω).1, oldZ D j l ω (secAtJ I.G j ω')) ∧
    Sat8Depth.flatTr I.G (j + l) j ω' = Sat8Depth.flatTr I.G (j + l) j ω := by
  obtain ⟨h1, h2⟩ := same_plaque (D := D) (cq (h.at_ j)) (cq (h'.at_ j)) hc
  have hlab : lab ω' = lab ω := by
    refine bwd_injective (g := g) (κ := κ) (A := A) j ?_
    rw [← h.lbl j, ← h'.lbl j, ← pr_secAtJ (h.at_ j), ← pr_secAtJ (h'.at_ j),
      ← D.lbl_codeOf (cq (h.at_ j)), ← D.lbl_codeOf (cq (h'.at_ j)), hc]
  have he := oldPt_eq (D := D) (Wf := Wf) (l := l) hdeck h.good (h.at_ j) (h.at_ (j + l)) h.moves
    _ h1 h2
  have e0 : SL2.aSL (-(l : ℝ)) • SL2.aSL (-(j : ℝ)) • ω' = SL2.aSL (-((j + l : ℕ) : ℝ)) • ω' :=
    (γint_eq_inv I.G h'.good j l).1
  have hpr : I.G.pr (oldPt j l ω (secAtJ I.G j ω')) = SL2.aSL (-((j + l : ℕ) : ℝ)) • ω' := by
    rw [oldPt, I.G.pr_deck, I.G.pr_smul, pr_secAtJ (h'.at_ j), e0]
  have hsec : secAtJ I.G (j + l) ω' = oldPt j l ω (secAtJ I.G j ω') := by
    rw [secAtJ, ← hpr]; exact hf
  have hrd := D.rd_plaque (q := secAtJ I.G (j + l) ω) (cq (h.at_ _))
    (by rw [pr_secAtJ (h.at_ _)]; exact h.prob _) hz (by
      rw [← he, hpr, pr_secAtJ (h.at_ _), h'.lbl, h.lbl, hlab])
  rw [← he, ← hsec, D.rd_of_complete (cq (h'.at_ _))] at hrd
  refine ⟨?_, ?_⟩
  · rw [earlyPt_eq (h'.at_ _), earlyPt_eq (h.at_ _)]
    rw [Prod.mk.injEq] at hrd
    rw [hrd.1, hrd.2]
    rfl
  · have hg : γint I.G j (j + l) ω' = γint I.G j (j + l) ω := by
      have h3 := (γint_eq_inv I.G h'.good j l).2
      rw [← _root_.inv_inj, ← h3]
      refine I.G.deckElt_unique ((I.G.smul_mem_good_iff _ _).2 h'.good) ?_
      rw [e0]
      show _ • secAtJ I.G (j + l) ω' = _
      rw [hsec, oldPt, inv_smul_smul]
      rfl
    show I.G.ρabs (γint I.G j (j + l) ω')⁻¹ = I.G.ρabs (γint I.G j (j + l) ω)⁻¹
    rw [hg]

end Point

section Meas

variable (D : AtlasData I.G lab Wst p)

lemma measurable_oldPt (j l : ℕ) {Y : Type*} [MeasurableSpace Y] {f : Y → unitAreaLocus A}
    (hf : Measurable f) {q : Y → I.G.Mt} (hq : Measurable q) :
    Measurable fun y => oldPt (I := I) j l (f y) (q y) := by
  let mΓ : MeasurableSpace I.G.Γ := ⊤
  have : DiscreteMeasurableSpace I.G.Γ := ⟨fun _ => trivial⟩
  have := I.G.countΓ
  have h1 : Measurable fun x : I.G.Γ × I.G.Mt => x.1 • x.2 :=
    measurable_from_prod_countable_right fun γ => (I.G.deck_cont γ).measurable
  have h2 : Measurable fun y => γint I.G j (j + l) (f y) :=
    (I.G.measurable_deckElt _).comp ((continuous_const_smul _).measurable.comp hf)
  have h3 : Continuous fun q : I.G.Mt => SL2.aSL (-(l : ℝ)) • q :=
    I.G.act_cont.comp (continuous_const.prodMk continuous_id)
  exact h1.comp (h2.prodMk (h3.measurable.comp hq))

lemma measurable_oldZ (j l : ℕ) {Y : Type*} [MeasurableSpace Y] {f : Y → unitAreaLocus A}
    (hf : Measurable f) {q : Y → I.G.Mt} (hq : Measurable q) :
    Measurable fun y => oldZ D j l (f y) (q y) := by
  have hQ : Measurable fun y => secAtJ I.G (j + l) (f y) := (measurable_secAtJ I.G _).comp hf
  have hw := (D.measurable_wq.comp (measurable_oldPt (I := I) j l hf hq)).sub
    (D.measurable_wq.comp hQ)
  refine measurable_pi_iff.2 fun k => ?_
  have hdot : Continuous fun x : (Fin (I.G.V.dV - 1) → ℝ) × (Fin (I.G.V.dV - 1) → ℝ) =>
      x.1 ⬝ᵥ x.2 := continuous_fst.dotProduct continuous_snd
  exact (((measurable_pi_apply k).comp D.measurable_zq).comp hQ).add
    ((hdot.measurable.comp ((((measurable_pi_apply k).comp D.measurable_frq).comp hQ).prodMk
      hw)).div_const _)

/-- an injective affine map of `ℝ^p` pulls null sets back to null sets -/
lemma null_affine (T : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (hT : Function.Injective T)
    (b c : Fin p → ℝ) {N : Set (Fin p → ℝ)} (hN : volume N = 0) :
    volume {z | c + T (z - b) ∈ N} = 0 := by
  set e := LinearEquiv.ofInjectiveEndo T hT
  have h1 : volume ((fun x => c + x) ⁻¹' N) = 0 := by rw [measure_preimage_add]; exact hN
  have h2 : volume (e ⁻¹' ((fun x => c + x) ⁻¹' N)) = 0 := by
    rw [Measure.addHaar_preimage_linearEquiv, h1, mul_zero]
  have h3 : volume ((fun z => z - b) ⁻¹' (e ⁻¹' ((fun x => c + x) ⁻¹' N))) = 0 := by
    simp only [sub_eq_add_neg]
    rw [measure_preimage_add_right]; exact h2
  exact h3

/-- the points of the closed cube on its faces, or at which the plaque is not the marked lift, are
null for the labels of the full cubes -/
lemma null_cube {a : Code I.G} (ha : a ∈ (cubeReadD D).full) :
    volume {z : Fin p → ℝ | z ∈ Icc (0 : Fin p → ℝ) 1 ∧
      ¬ ((∀ k, z k ∈ Ico (0 : ℝ) 1) ∧ (cubeReadD D).ev (a, z) ∈ fdom I.G)} = 0 := by
  have h1 : volume (Icc (0 : Fin p → ℝ) 1 \ univ.pi fun _ => Ico (0 : ℝ) 1) = 0 :=
    measure_mono_null (t := {z : Fin p → ℝ | ¬ (z ∈ (univ.pi fun _ => Ico (0 : ℝ) 1) ↔
      z ∈ Icc (0 : Fin p → ℝ) 1)}) (fun _ hz he => hz.2 (he.2 hz.1)) (ae_iff.1
      (Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : Fin p → ℝ)) (g := 1)).mem_iff)
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h1 ha.2)
  by_cases hI : ∀ k, z k ∈ Ico (0 : ℝ) 1
  · exact Or.inr ⟨fun k _ => hI k, fun h => hz.2 ⟨hI, h⟩⟩
  · exact Or.inl ⟨hz.1, fun h => hI fun k => h k (mem_univ _)⟩

variable (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))

/-- **for almost every pair of trajectories the older coordinate avoids the exceptional points of
the older cube** (tex 2937-2945, 3024-3027): given the source, the replacement coordinate is uniform
and the older coordinate an injective affine function of it -/
theorem ae_oldZ_cube (hdeck : I.G.DeckPermutesComponents) {ρ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ] {F : Set (Code I.G)} (hF : FlatOn (atl D Wf) ρ F) {Ap : Set (Code I.G)}
    {Gd : ℕ → Set (unitAreaLocus A)} (hAp : MeasurableSet Ap) (hAF : Ap ⊆ F)
    (hAfull : Ap ⊆ (cubeReadD D).full) (hGd : ∀ j, MeasurableSet (Gd j))
    (hGd1 : ∀ j, ∀ᵐ ω ∂ρ, ω ∈ Gd j) (hgen : ∀ᵐ ω ∂ρ, Gen D Wf ω) (j l : ℕ) :
    ∀ᵐ y ∂(resampleMeasure ρ (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)
        (hitP (atl D Wf) Ap Gd j)),
      y.1 ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP (atl D Wf) Ap Gd) (j + l) →
      oldZ D j l y.1 (secAtJ I.G j (PlaqueAtlasT.toZero (atl D Wf) j
        ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))) ∈ Icc (0 : Fin p → ℝ) 1 →
      (∀ k, oldZ D j l y.1 (secAtJ I.G j (PlaqueAtlasT.toZero (atl D Wf) j
        ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))) k ∈ Ico (0 : ℝ) 1) ∧
      oldPt (I := I) j l y.1 (secAtJ I.G j (PlaqueAtlasT.toZero (atl D Wf) j
        ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))) ∈ fdom I.G := by
  set P := atl D Wf with hP
  have hι := PlaqueAtlasT.measurable_earlyPt P
  have hHc := fun j => measurableSet_hitP (P := P) hAp hGd j
  set q : unitAreaLocus A × (Fin p → ℝ) → I.G.Mt := fun y => secAtJ I.G j
    (PlaqueAtlasT.toZero P j ((PlaqueAtlasT.earlyPt P j y.1).1, y.2)) with hqd
  have hq : Measurable q := (measurable_secAtJ I.G j).comp
    ((PlaqueAtlasT.measurable_toZero P j).comp
      ((measurable_fst.comp ((hι j).comp measurable_fst)).prodMk measurable_snd))
  have hZ := measurable_oldZ D j l (measurable_fst (α := unitAreaLocus A) (β := Fin p → ℝ)) hq
  have hO := measurable_oldPt (I := I) j l (measurable_fst (α := unitAreaLocus A)
    (β := Fin p → ℝ)) hq
  have hms : MeasurableSet {y : unitAreaLocus A × (Fin p → ℝ) |
      y.1 ∈ patchHs (fun j => PlaqueAtlasT.earlyPt P j) (hitP P Ap Gd) (j + l) →
      oldZ D j l y.1 (q y) ∈ Icc (0 : Fin p → ℝ) 1 →
      (∀ k, oldZ D j l y.1 (q y) k ∈ Ico (0 : ℝ) 1) ∧ oldPt (I := I) j l y.1 (q y) ∈ fdom I.G} := by
    have m1 : MeasurableSet {y : unitAreaLocus A × (Fin p → ℝ) |
        y.1 ∈ patchHs (fun j => PlaqueAtlasT.earlyPt P j) (hitP P Ap Gd) (j + l)} :=
      measurable_fst (hι (j + l) (hHc (j + l)))
    have m2 : MeasurableSet {y : unitAreaLocus A × (Fin p → ℝ) |
        oldZ D j l y.1 (q y) ∈ Icc (0 : Fin p → ℝ) 1} := hZ measurableSet_Icc
    have m3 : MeasurableSet {y : unitAreaLocus A × (Fin p → ℝ) |
        ∀ k, oldZ D j l y.1 (q y) k ∈ Ico (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun k => (measurable_pi_iff.1 hZ k) measurableSet_Ico
    have m4 : MeasurableSet {y : unitAreaLocus A × (Fin p → ℝ) |
        oldPt (I := I) j l y.1 (q y) ∈ fdom I.G} := hO measurableSet_fdom
    have e := ((m1.inter m2).inter (m3.inter m4).compl).compl
    convert e using 1
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]
    tauto
  refine Measure.ae_compProd_of_ae_ae hms ?_
  have hres := Measure.ae_ae_of_ae_compProd (ae_resample_mem ρ (hι j) (hHc j))
  have huni := (patchOfP (ρ := ρ) (F := F) (P := P) (d := p) hAp hAF hGd1 rfl).huni hF hι hHc j
  have huni2 : ∀ᵐ ω ∂(ρ.restrict (PlaqueAtlasT.earlyPt P j ⁻¹' hitP P Ap Gd j)),
      (hitLaw ρ (PlaqueAtlasT.earlyPt P j) (hitP P Ap Gd j)).condKernel
        (PlaqueAtlasT.earlyPt P j ω).1 = volume.restrict (Icc (0 : Fin p → ℝ) 1) := by
    have h1 : (hitLaw ρ (PlaqueAtlasT.earlyPt P j) (hitP P Ap Gd j)).fst =
        (ρ.restrict (PlaqueAtlasT.earlyPt P j ⁻¹' hitP P Ap Gd j)).map fun ω =>
          (PlaqueAtlasT.earlyPt P j ω).1 := by
      rw [hitLaw, Measure.fst, Measure.map_map measurable_fst (hι j)]; rfl
    rw [h1] at huni
    filter_upwards [ae_of_ae_map (measurable_fst.comp (hι j)).aemeasurable huni] with ω h
    have e : (patchOfP (ρ := ρ) (F := F) (P := P) (d := p) hAp hAF hGd1 rfl).zc = id := rfl
    rw [e, Measure.map_id] at h
    exact h
  filter_upwards [hres, huni2, ae_restrict_of_ae hgen, ae_restrict_mem (hι j (hHc j))]
    with ω hω1 hω2 hg hhit
  rw [Kernel.comap_apply] at hω1 ⊢
  have hK := hω2
  rw [hK] at hω1 ⊢
  by_cases hH : ω ∈ patchHs (fun j => PlaqueAtlasT.earlyPt P j) (hitP P Ap Gd) (j + l)
  swap
  · exact Eventually.of_forall fun z h => absurd h hH
  have ha : D.codeOf (secAtJ I.G (j + l) ω) ∈ (cubeReadD D).full := by
    have h1 := ((mem_patchHs_hitP (j + l) ω).1 hH).1.2
    exact hAfull (Set.mem_of_eq_of_mem (congrArg (fun x : (ℕ × Code I.G) × (Fin p → ℝ) => x.1.2)
      (earlyPt_eq (Wf := Wf) (hg.at_ (j + l)))).symm h1)
  have hn := null_affine (oldT D j l ω) (injective_oldT (D := D) (Wf := Wf) hdeck hg.good (hg.at_ j)
    (hg.at_ (j + l)) hg.moves) (D.zq (secAtJ I.G j ω)) (D.zq (secAtJ I.G (j + l) ω))
    (null_cube (D := D) ha)
  have hn2 := ae_restrict_of_ae (s := Icc (0 : Fin p → ℝ) 1) (measure_eq_zero_iff_ae_notMem.1 hn)
  filter_upwards [hω1, hn2] with z hz1 hz2 _ hz3
  have hr : PlaqueAtlasT.earlyPt P j (PlaqueAtlasT.toZero P j ((PlaqueAtlasT.earlyPt P j ω).1, z)) =
      ((PlaqueAtlasT.earlyPt P j ω).1, z) := hz1.2.2.1
  set ω' := PlaqueAtlasT.toZero P j ((PlaqueAtlasT.earlyPt P j ω).1, z) with hω'
  have hg' : ω' ∈ goodAt I.G j := by
    refine ((atl D Wf).earlyPt_mem_iff j ω').1 ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω').1 ?_)
    have := hz1.1
    rw [← hr] at this
    exact this
  replace hr := (earlyPt_eq (D := D) (Wf := Wf) hg').symm.trans hr
  have hr1 := congrArg (fun x : (ℕ × Code I.G) × (Fin p → ℝ) => x.1.2) hr
  have hr2 : D.zq (secAtJ I.G j ω') = z := congrArg (fun x => x.2) hr
  have hc : D.codeOf (secAtJ I.G j ω') = D.codeOf (secAtJ I.G j ω) := by
    exact hr1.trans (congrArg (fun x : (ℕ × Code I.G) × (Fin p → ℝ) => x.1.2)
      (earlyPt_eq (Wf := Wf) (hg.at_ j)))
  obtain ⟨h1, h2⟩ := same_plaque (D := D) (cq (hg.at_ j)) (cq hg') hc
  rw [hr2] at h2
  have e1 := oldZ_affine (D := D) (l := l) hdeck hg.good (hg.at_ j) (hg.at_ (j + l)) _ h1 h2
  have e2 := oldPt_eq (D := D) (Wf := Wf) (l := l) hdeck hg.good (hg.at_ j) (hg.at_ (j + l))
    hg.moves _ h1 h2
  have h3 : ¬ (oldZ D j l ω (secAtJ I.G j ω') ∈ Icc (0 : Fin p → ℝ) 1 ∧
      ¬ ((∀ k, oldZ D j l ω (secAtJ I.G j ω') k ∈ Ico (0 : ℝ) 1) ∧ (cubeReadD D).ev
        (D.codeOf (secAtJ I.G (j + l) ω), oldZ D j l ω (secAtJ I.G j ω')) ∈ fdom I.G)) := by
    rw [e1]; exact hz2
  have h4 := not_not.1 fun h => h3 ⟨hz3, h⟩
  refine ⟨h4.1, ?_⟩
  have h5 := h4.2
  have e3 : (cubeReadD D).ev (D.codeOf (secAtJ I.G (j + l) ω), oldZ D j l ω (secAtJ I.G j ω')) =
      oldPt j l ω (secAtJ I.G j ω') := by
    rw [e2]
    show I.G.Φ (D.cmpOf (D.codeOf _)) ((D.codeOf _).2.1 + D.Lsec (D.codeOf _) _) = _
    rw [D.cmpOf_codeOf, D.Lsec_apply, D.frm_codeOf (cq (hg.at_ _))]
    rfl
  rw [e3] at h5
  exact h5

end Meas

section Stage

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν] {S : Set (Measure (unitAreaLocus A))}

omit [IsProbabilityMeasure ν] in
/-- **almost every source of the stage is genuine** (tex 3027, 3687-3689) -/
theorem ae_gen (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hm : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Sat13Disc.PlaneMoves I.G (atl D Wf)) (hSm : MeasurableSet S) :
    ∀ᵐ ω ∂(stageMeas ν lab S), Gen D Wf ω := by
  have h2 : ∀ᵐ ω ∂ν, ∀ j : ℕ, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j := ae_all_iff.2 fun j => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j)] with ω h using not_not.1 h
  have h3 : ∀ᵐ ω ∂ν, ∀ j : ℕ, lab (SL2.aSL (-(j : ℝ)) • ω) univ = 1 := ae_all_iff.2 fun j => by
    filter_upwards [ae_of_ae_map (measurable_aSL j).aemeasurable (hE j).2] with ω h
    exact h.1.measure_univ
  filter_upwards [ae_stageMeas_of_ae ν hgood, ae_stageMeas_of_ae ν h2, ae_stageMeas_of_ae ν h3,
    ae_stageMeas_of_ae ν hm, ae_stageMeas_lab_mem ν h₀.1 hSm,
    ae_stageMeas_of_ae ν (label_at_visit h₀ hE)] with ω a1 a2 a3 a4 a5 a6
  exact ⟨a1, fun j => ((atl D Wf).earlyPt_mem_iff j ω).1 (a2 j).2, a4 a5, a6, a3⟩

/-- a set of the product that is null in the cube for every label is not visited under a flat law -/
lemma flatLaw_null {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {r : Measure Ω}
    [IsFiniteMeasure r] {V : Ω → E} {Z : Ω → Fin p → ℝ} (hV : Measurable V) (hZ : Measurable Z)
    (h : FlatLaw r V Z) {N : Set (E × (Fin p → ℝ))} (hN : MeasurableSet N)
    (h0 : ∀ a, volume.restrict (Icc (0 : Fin p → ℝ) 1) (Prod.mk a ⁻¹' N) = 0) :
    r ((fun ω => (V ω, Z ω)) ⁻¹' N) = 0 := by
  unfold FlatLaw at h
  rw [← Measure.map_apply (hV.prodMk hZ) hN, h, Measure.measure_prod_null hN]
  exact Eventually.of_forall h0

/-- **the hits of a patch of cubes over a compact set are over this set** (tex 2952-2955): at almost
every source, by the uniform law on the cubes -/
theorem ae_hit_cpt {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {F : Set (Code I.G)}
    (hF : FlatOn (atl D Wf) ρ F) {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap) (hAF : Ap ⊆ F)
    {Kb : Set I.G.Mt} (hKb : MeasurableSet Kb) (hAK : Ap ⊆ cubesIn D Kb)
    {Gd : ℕ → Set (unitAreaLocus A)} :
    ∀ᵐ ω ∂ρ, ∀ j, ω ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j)
      (hitP (atl D Wf) Ap Gd) j → secAtJ I.G j ω ∈ Kb := by
  refine ae_all_iff.2 fun j => ?_
  have hm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  have hV : Measurable fun ω => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := measurable_fst.comp hm
  have hZ : Measurable fun ω => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 := measurable_snd.comp hm
  set E : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) :=
    {x | x.1.2 ∈ Ap ∧ (cubeReadD D).ev (x.1.2, x.2) ∉ Kb} with hEd
  have hE : MeasurableSet E :=
    ((measurable_snd.comp measurable_fst) hAp).inter (((cubeReadD D).hev.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hKb.compl)
  have h2 := flatLaw_null hV hZ (hF j) hE fun a => by
    by_cases ha : a.2 ∈ Ap
    · rw [Measure.restrict_apply (measurable_prodMk_left hE)]
      have h3 : volume (Icc (0 : Fin p → ℝ) 1 \ univ.pi fun _ => Ico (0 : ℝ) 1) = 0 :=
        measure_mono_null (t := {z : Fin p → ℝ | ¬ (z ∈ (univ.pi fun _ => Ico (0 : ℝ) 1) ↔
          z ∈ Icc (0 : Fin p → ℝ) 1)}) (fun _ hz he => hz.2 (he.2 hz.1)) (ae_iff.1
          (Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : Fin p → ℝ)) (g := 1)).mem_iff)
      refine measure_mono_null (fun z hz => ?_) (measure_union_null h3 (hAK ha).2)
      by_cases hI : z ∈ Ib p
      · exact Or.inr ⟨hI, hz.1.2⟩
      · exact Or.inl ⟨hz.2, hI⟩
    · have : Prod.mk a ⁻¹' E = ∅ := eq_empty_of_forall_notMem fun z hz => ha hz.1
      rw [this, measure_empty]
  have h4 : ρ {ω | (PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ Ap) ∧ secAtJ I.G j ω ∉ Kb} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (nonpos_iff_eq_zero.1
      ((Measure.le_restrict_apply _ _).trans h2.le))
    obtain ⟨⟨a1, a2⟩, a3⟩ := hω
    refine ⟨⟨a2, ?_⟩, a1, hAF a2⟩
    have hg : ω ∈ goodAt I.G j := ((atl D Wf).earlyPt_mem_iff j ω).1
      ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 a1)
    have e : (cubeReadD D).ev ((PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2,
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2) = secAtJ I.G j ω := by
      rw [earlyPt_eq hg]
      exact D.ev_codeOf (cq hg)
    exact fun h => a3 (e ▸ h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with ω h hω
  by_contra hc
  exact h ⟨((mem_patchHs_hitP j ω).1 hω).1, hc⟩

/-- the exchange of the two trajectories (tex 3009-3012), for the readings of an atlas -/
lemma measurePreserving_swapP {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {P : PlaqueAtlas G Wf p}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {Ap : Set P.𝒜}
    {Gd : ℕ → Set (unitAreaLocus A)} (hAp : MeasurableSet Ap) (hGd : ∀ j, MeasurableSet (Gd j))
    (j : ℕ) : MeasurePreserving
      (Sat10Res.swapT (PlaqueAtlasT.earlyPt P j) (PlaqueAtlasT.toZero P j))
      (resampleMeasure ρ (PlaqueAtlasT.measurable_earlyPt P j) (hitP P Ap Gd j))
      (resampleMeasure ρ (PlaqueAtlasT.measurable_earlyPt P j) (hitP P Ap Gd j)) :=
  Sat10Res.measurePreserving_swap ρ (PlaqueAtlasT.measurable_earlyPt P j)
    (measurableSet_hitP hAp hGd j) (PlaqueAtlasT.measurable_toZero P j)
    fun ω h => PlaqueAtlasT.toZero_earlyPt P j ω h.1

/-- the constants of a compact set of marked points for Lemma `yperp` (tex 812) -/
lemma exists_yB (G : Cover (g := g) (κ := κ) μ) {Lc : Set G.Mt} (hLc : IsCompact Lc) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ q ∈ Lc, ∀ w, G.harmQ q w ≤ B * (w ⬝ᵥ w)) ∧
      (∀ q ∈ Lc, ∀ w, w ⬝ᵥ w ≤ B * G.harmQ q w) ∧
      ∀ q ∈ Lc, ∀ w, G.V.Ωf (G.dev q).1 w ^ 2 ≤ B * G.harmQ q w := by
  obtain ⟨B₁, h₁⟩ := exists_cptB G hLc
  obtain ⟨C, hC, hcmp⟩ := G.harmQ_comparable_on_compact Lc hLc
  have h1 : 1 ≤ B₁ := h₁.one
  have hB6 : B₁ ^ 2 ≤ B₁ ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
  have hlo : ∀ q ∈ Lc, ∀ w, w ⬝ᵥ w ≤ B₁ ^ 2 * G.harmQ q w := fun q hq w => by
    rw [← eucl_sq]; exact h₁.Q q hq w
  have hC0 : 0 ≤ C := by linarith
  refine ⟨B₁ ^ 6 + C, by positivity, fun q hq w => ?_, fun q hq w => ?_, fun q hq w => ?_⟩
  · have hw : ‖w‖ ^ 2 ≤ w ⬝ᵥ w := by
      rw [← eucl_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_eucl w) 2
    have h0 : 0 ≤ w ⬝ᵥ w := (sq_nonneg _).trans hw
    refine (hcmp q hq w).2.trans ((mul_le_mul_of_nonneg_left hw hC0).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h0
  · refine (hlo q hq w).trans (mul_le_mul_of_nonneg_right ?_ (G.harmQ_nonneg q w))
    linarith
  · have h2 := h₁.Ω (G.dev q).1 w
    have h3 : |G.V.Ωf (G.dev q).1 w| ≤ B₁ ^ 2 * eucl w := by
      refine h2.trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.x q hq) (by linarith))
        (eucl_nonneg _)
    calc G.V.Ωf (G.dev q).1 w ^ 2 = |G.V.Ωf (G.dev q).1 w| ^ 2 := (sq_abs _).symm
      _ ≤ (B₁ ^ 2 * eucl w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = B₁ ^ 4 * (w ⬝ᵥ w) := by rw [mul_pow, eucl_sq]; ring
      _ ≤ B₁ ^ 4 * (B₁ ^ 2 * G.harmQ q w) :=
          mul_le_mul_of_nonneg_left (hlo q hq w) (by positivity)
      _ = B₁ ^ 6 * G.harmQ q w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (G.harmQ_nonneg q w)

end Stage

end Sat14Com
end RationalBilliards
