/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.EnlargedPlaneVolume
import RationalBilliards.Sec10_Mixed.LineSlope
import RationalBilliards.Sec10_Mixed.GraphTestObjects

/-!
# The mixed line as a measurable function of the label and the larger coset

"This line depends only on `b`" (tex 2592–2595), "with an orientation fixed measurably by `η`" (tex
4111–4112): the vector `q` with `(1, q)` on the line is a measurable function of the line
(`vecSlope`), the vector `v̂ + z₀` of a plaque label is measurable (`measurable_mvU`), and the line
has a nonzero component in `Q` at almost every complete centre (`ae_relQ_ne_zero`).
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat10Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 StratumCharts
  CaseParam

/-! ## 1. The vector of a line `ℝ(1, q)` -/

section Vec

variable {n : ℕ}

/-- the vectors `q` with `(1, q)` in a set of `ℝ × ℝⁿ` -/
def vecSet (L : Set (ℝ × (Fin n → ℝ))) : Set (Fin n → ℝ) := {q | ((1 : ℝ), q) ∈ L}

open Classical in
/-- **the vector of a line `ℝ(1, q)`**: the unique `q` with `(1, q) ∈ L` if there is exactly one,
`0` otherwise -/
noncomputable def vecSlope (L : Set (ℝ × (Fin n → ℝ))) : Fin n → ℝ :=
  if h : ∃! q, q ∈ vecSet L then h.exists.choose else 0

lemma vecSlope_eq_of_unique {L : Set (ℝ × (Fin n → ℝ))} {t : Fin n → ℝ} (ht : t ∈ vecSet L)
    (h : ∀ x ∈ vecSet L, x = t) : vecSlope L = t := by
  have hu : ∃! x, x ∈ vecSet L := ⟨t, ht, h⟩
  rw [vecSlope, dite_eq_left_of_eq_true (eq_true hu)]
  exact h _ hu.exists.choose_spec

lemma vecSlope_of_not_unique {L : Set (ℝ × (Fin n → ℝ))} (h : ¬ ∃! q, q ∈ vecSet L) :
    vecSlope L = 0 := by
  rw [vecSlope, dite_eq_right_of_eq_false (eq_false h)]

theorem vecSlope_span (q : Fin n → ℝ) :
    vecSlope (Submodule.span ℝ {((1 : ℝ), q)} : Set (ℝ × (Fin n → ℝ))) = q := by
  refine vecSlope_eq_of_unique (Submodule.mem_span_singleton_self _) fun x hx => ?_
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (show ((1 : ℝ), x) ∈ Submodule.span ℝ _ from hx)
  rw [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, mul_one] at hs
  rw [← hs.2, hs.1, one_smul]

/-- a nonempty set of vectors is a singleton iff no coordinate separates two of its points by two
rational thresholds -/
lemma existsUnique_iff_coord (S : Set (Fin n → ℝ)) : (∃! x, x ∈ S) ↔ S.Nonempty ∧
    ∀ (i : Fin n) (r r' : ℚ), (r : ℝ) < r' →
      ¬ ((S ∩ {q | q i ≤ (r : ℝ)}).Nonempty ∧ (S ∩ {q | (r' : ℝ) ≤ q i}).Nonempty) := by
  constructor
  · rintro ⟨x, hx, hu⟩
    refine ⟨⟨x, hx⟩, fun i r r' hrr ⟨⟨a, ha, har⟩, ⟨c, hc, hcr⟩⟩ => ?_⟩
    rw [hu a ha] at har
    rw [hu c hc] at hcr
    simp only [mem_ofPred_eq] at har hcr
    linarith
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    funext i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      obtain ⟨r', hr1', hr2'⟩ := exists_rat_btwn hr2
      exact h i r r' hr1' ⟨⟨y, hy, le_of_lt hr1⟩, ⟨x, hx, le_of_lt hr2'⟩⟩
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      obtain ⟨r', hr1', hr2'⟩ := exists_rat_btwn hr2
      exact h i r r' hr1' ⟨⟨x, hx, le_of_lt hr1⟩, ⟨y, hy, le_of_lt hr2'⟩⟩

/-- **Measurability of the vector of a line** for an Effros measurable family of sets -/
theorem measurable_vecSlope {Lb : Type*} [MeasurableSpace Lb] (L : Lb → Set (ℝ × (Fin n → ℝ)))
    (hL : ∀ F : Set (ℝ × (Fin n → ℝ)), IsClosed F → MeasurableSet {b | (L b ∩ F).Nonempty}) :
    Measurable fun b => vecSlope (L b) := by
  have hE : ∀ C : Set (Fin n → ℝ), IsClosed C →
      MeasurableSet {b | (vecSet (L b) ∩ C).Nonempty} := by
    intro C hC
    have e : {b | (vecSet (L b) ∩ C).Nonempty} =
        {b | (L b ∩ (({(1 : ℝ)} : Set ℝ) ×ˢ C)).Nonempty} := by
      ext b
      constructor
      · rintro ⟨q, hq, hqC⟩
        exact ⟨((1 : ℝ), q), hq, rfl, hqC⟩
      · rintro ⟨⟨a, v⟩, hv, ha, hvC⟩
        rw [mem_singleton_iff] at ha
        subst ha
        exact ⟨v, hv, hvC⟩
    rw [e]
    exact hL _ (isClosed_singleton.prod hC)
  have hle : ∀ (i : Fin n) (r : ℝ), IsClosed {q : Fin n → ℝ | q i ≤ r} := fun i r =>
    isClosed_le (continuous_apply i) continuous_const
  have hge : ∀ (i : Fin n) (r : ℝ), IsClosed {q : Fin n → ℝ | r ≤ q i} := fun i r =>
    isClosed_le continuous_const (continuous_apply i)
  set U := {b | ∃! x, x ∈ vecSet (L b)} with hUdef
  have hU : MeasurableSet U := by
    have e : U = {b | (vecSet (L b) ∩ univ).Nonempty} ∩ ⋂ i : Fin n, ⋂ r : ℚ, ⋂ r' : ℚ,
        {b | (r : ℝ) < r' → ¬ ((vecSet (L b) ∩ {q | q i ≤ (r : ℝ)}).Nonempty ∧
          (vecSet (L b) ∩ {q | (r' : ℝ) ≤ q i}).Nonempty)} := by
      ext b
      simp only [hUdef, mem_ofPred_eq, existsUnique_iff_coord, inter_univ, mem_inter_iff,
        mem_iInter]
    rw [e]
    refine (hE _ isClosed_univ).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun r' => ?_)
    by_cases hrr : (r : ℝ) < r'
    · have e2 : {b | (r : ℝ) < r' → ¬ ((vecSet (L b) ∩ {q | q i ≤ (r : ℝ)}).Nonempty ∧
          (vecSet (L b) ∩ {q | (r' : ℝ) ≤ q i}).Nonempty)} =
          ({b | (vecSet (L b) ∩ {q | q i ≤ (r : ℝ)}).Nonempty} ∩
            {b | (vecSet (L b) ∩ {q | (r' : ℝ) ≤ q i}).Nonempty})ᶜ := by
        ext b
        simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]
        exact ⟨fun h => h hrr, fun h _ => h⟩
      rw [e2]
      exact ((hE _ (hle i r)).inter (hE _ (hge i r'))).compl
    · have e2 : {b | (r : ℝ) < r' → ¬ ((vecSet (L b) ∩ {q | q i ≤ (r : ℝ)}).Nonempty ∧
          (vecSet (L b) ∩ {q | (r' : ℝ) ≤ q i}).Nonempty)} = univ := by
        ext b
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun h => absurd h hrr
      rw [e2]
      exact MeasurableSet.univ
  refine measurable_pi_iff.2 fun i => measurable_of_Iic fun r => ?_
  have e : (fun b => vecSlope (L b) i) ⁻¹' Iic r =
      (U ∩ {b | (vecSet (L b) ∩ {q | q i ≤ r}).Nonempty}) ∪ (Uᶜ ∩ {_b | (0 : ℝ) ≤ r}) := by
    ext b
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases hb : b ∈ U
    · obtain ⟨x, hx, hu⟩ := hb
      rw [vecSlope_eq_of_unique hx hu]
      constructor
      · intro hxr
        exact Or.inl ⟨⟨x, hx, hu⟩, ⟨x, hx, hxr⟩⟩
      · rintro (⟨-, ⟨y, hy, hyr⟩⟩ | ⟨hn, -⟩)
        · rw [hu y hy] at hyr
          exact hyr
        · exact absurd ⟨x, hx, hu⟩ hn
    · rw [vecSlope_of_not_unique hb]
      constructor
      · intro h0
        exact Or.inr ⟨hb, h0⟩
      · rintro (⟨hn, -⟩ | ⟨-, h0⟩)
        · exact absurd hn hb
        · exact h0
  rw [e]
  exact (hU.inter (hE _ (hle i r))).union (hU.compl.inter (MeasurableSet.const _))

end Vec

/-! ## 2. The line, jointly measurable -/

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- the points of the base locus as indices of the coordinate data -/
abbrev Lbl (_ : StratumInputs 𝔐 μ) := Measure (unitAreaLocus A)

section Joint

variable (Pc : PCoord I (Lbl I) dw dq) (I7 : Sec7Inputs I.G) (GD : GeomData I)

/-- the kernel of the larger-coset leaves of all labels (`CaseParam.lK`) -/
noncomputable def leafJ : Kernel (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) I.G.Mt :=
  haveI := CanonData.countablyGenerated_cmp GD
  lK Pc I7 measurable_id

/-- the leaf of the larger coset `b` of the label `η` in the coordinates (7.3), with no centre
(`CoordData.cosetLeaf`, for the common kernel) -/
noncomputable def cosetLeafJ (x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) :
    Measure (Ew dw × Tq dq) :=
  (leafJ Pc I7 GD x).map (Pc.D x.1).absCoord

omit Pc in
/-- the coordinates of a point are jointly measurable in the label and the point -/
lemma measurable_absCoordJ (Pc : PCoord I (Lbl I) dw dq) :
    Measurable fun z : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) × I.G.Mt =>
      (Pc.D z.1.1).absCoord z.2 := by
  have h1 : Measurable fun z : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) × I.G.Mt =>
      (z.1.1, z.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun z : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) × I.G.Mt =>
      (I.G.dev z.2).1 := measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_snd)
  have h3 := Pc.measurable_Lm.comp h1
  exact (continuous_convL dw dq).measurable.comp (CoordData.measurable_mulVec_gen h3 h2)

lemma measurable_cosetLeafJ : Measurable (cosetLeafJ Pc I7 GD) := by
  have := CanonData.countablyGenerated_cmp GD
  have : IsSFiniteKernel (leafJ Pc I7 GD) := isSFiniteKernel_lK Pc I7 measurable_id
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h : ∀ x, cosetLeafJ Pc I7 GD x E = leafJ Pc I7 GD x (Prod.mk x ⁻¹'
      ((fun z : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) × I.G.Mt =>
        (Pc.D z.1.1).absCoord z.2) ⁻¹' E)) := fun x => by
    rw [cosetLeafJ, Measure.map_apply (Pc.D x.1).measurable_absCoord hE]
    rfl
  simp_rw [h]
  exact Kernel.measurable_kernel_prodMk_left (measurable_absCoordJ Pc hE)

/-- the normalized measure on `W⁺/W` of the larger coset -/
noncomputable def cosetQuotJ (x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) : Measure (Tq dq) :=
  normalize (quotMeas (volume : Measure (Ew dw)) (cosetLeafJ Pc I7 GD x))

lemma measurable_cosetQuotJ : Measurable (cosetQuotJ Pc I7 GD) :=
  measurable_normalize.comp ((Measure.measurable_map _ measurable_snd).comp
    (CoordData.measurable_withDensity_family (measurable_cosetLeafJ Pc I7 GD)
      ((measurable_bump _).comp measurable_fst)))

/-- the indices whose normalized coset measure is finite on balls -/
def cosetFinJ : Set (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) :=
  {x | ∀ n : ℕ, cosetQuotJ Pc I7 GD x (Metric.closedBall 0 n) < ∞}

lemma measurableSet_cosetFinJ : MeasurableSet (cosetFinJ Pc I7 GD) := by
  have e : cosetFinJ Pc I7 GD =
      ⋂ n : ℕ, {x | cosetQuotJ Pc I7 GD x (Metric.closedBall 0 n) < ∞} := by
    ext b; simp only [cosetFinJ, mem_iInter, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_lt
    ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
      (measurable_cosetQuotJ Pc I7 GD)) measurable_const

/-- **the coset measure of the label `η` and the coset `b`**, jointly measurable: `cosetQuotJ` where
it is finite on balls, the point mass at `0` elsewhere -/
noncomputable def cosetMeasJ : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → Measure (Tq dq) :=
  haveI := Classical.decPred (· ∈ cosetFinJ Pc I7 GD)
  (cosetFinJ Pc I7 GD).piecewise (cosetQuotJ Pc I7 GD) fun _ => Measure.dirac 0

lemma measurable_cosetMeasJ : Measurable (cosetMeasJ Pc I7 GD) :=
  Measurable.piecewise (measurableSet_cosetFinJ Pc I7 GD) (measurable_cosetQuotJ Pc I7 GD)
    measurable_const

lemma isFiniteMeasureOnCompacts_cosetMeasJ (x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) :
    IsFiniteMeasureOnCompacts (cosetMeasJ Pc I7 GD x) := by
  classical
  by_cases hx : x ∈ cosetFinJ Pc I7 GD
  · rw [cosetMeasJ, Set.piecewise_eq_of_mem _ _ _ hx]
    refine ⟨fun K hK => ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hx n)
  · rw [cosetMeasJ, Set.piecewise_eq_of_notMem _ _ _ hx]
    infer_instance

/-- **the vector `q(η, b)` of the mixed line `ℝ(1, q)` of the label `η` and the larger coset `b`**
(tex 2592–2595, 4111–4115), from the identity component of the translation group of the coset
measure -/
noncomputable def lineJ (η : Lbl I) (b : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Fin dq → ℝ :=
  vecSlope (lineal (rayStab (Tq dq) (cosetMeasJ Pc I7 GD (η, b))) : Set (Tq dq))

/-- **the line is jointly measurable in the label and the larger coset** -/
theorem measurable_lineJ :
    Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lineJ Pc I7 GD x.1 x.2 := by
  have hT : ∀ x, Testable (cosetMeasJ Pc I7 GD x) := fun x =>
    Or.inr ⟨inferInstance, isFiniteMeasureOnCompacts_cosetMeasJ Pc I7 GD x⟩
  have hZ := (zeroRep_rayStab (K := Tq dq) (measurable_cosetMeasJ Pc I7 GD) hT).lineal
  exact measurable_vecSlope _ fun F hF => hZ.measurableSet_inter_nonempty_of_isClosed hF

/-- **the common kernel gives the translation groups of every label**: at almost every centre of a
finite label the coset measure of `lineJ` and the coset measure `CoordData.cosetMeas` have the same
translations up to scale -/
theorem ae_rayStab_cosetMeasJ (η : Lbl I) [IsFiniteMeasure η] :
    ∀ᵐ p ∂(I.G.lift η), rayStab (Tq dq) (cosetMeasJ Pc I7 GD (η, (Pc.D η).qc p)) =
      rayStab (Tq dq) ((Pc.D η).cosetMeas η ((Pc.D η).qc p)) := by
  classical
  have := CanonData.countablyGenerated_cmp GD
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite (I.G.lift η)
    (one_ne_zero (α := ℝ≥0∞))
  have : IsFiniteMeasure (id η : Lbl I) := ‹IsFiniteMeasure η›
  have hsm := CaseMeas.ae_eq_smul_pos (isFiberDisintegration_lK Pc I7 measurable_id η)
    ((Pc.D η).dis_spec η I7) (w := fun x => (gw x : ℝ≥0∞))
    hgwm.coe_nnreal_ennreal (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  filter_upwards [hsm] with p ⟨r, hr0, hrt, hr⟩
  set b := (Pc.D η).qc p
  have h1 : cosetLeafJ Pc I7 GD (η, b) = r • (Pc.D η).cosetLeaf η b := by
    rw [cosetLeafJ, CoordData.cosetLeaf, ← Measure.map_smul _
      (Pc.D η).measurable_absCoord.aemeasurable]
    congr 1
  obtain ⟨a, ha0, hat, ha⟩ := normalize_smul
    (quotMeas (volume : Measure (Ew dw)) ((Pc.D η).cosetLeaf η b)) hr0 hrt
  have h2 : cosetQuotJ Pc I7 GD (η, b) = a • (Pc.D η).cosetQuot η b := by
    rw [cosetQuotJ, h1, quotMeas_smul, ha]; rfl
  have h3 : (η, b) ∈ cosetFinJ Pc I7 GD ↔ b ∈ (Pc.D η).cosetFin η := by
    refine forall_congr' fun n => ?_
    rw [h2, smul_apply, smul_eq_mul]
    exact ⟨fun h => by
      rcases ENNReal.mul_lt_top_iff.1 h with h' | h' | h'
      · exact h'.2
      · exact absurd h' ha0
      · rw [h']; exact ENNReal.zero_lt_top, fun h => ENNReal.mul_lt_top hat.lt_top h⟩
  by_cases hb : b ∈ (Pc.D η).cosetFin η
  · rw [cosetMeasJ, Set.piecewise_eq_of_mem _ _ _ (h3.2 hb), CoordData.cosetMeas,
      Set.piecewise_eq_of_mem _ _ _ hb, h2, MixedVscQ.rayStab_smul _ ha0 hat]
  · rw [cosetMeasJ, Set.piecewise_eq_of_notMem _ _ _ (fun h => hb (h3.1 h)), CoordData.cosetMeas,
      Set.piecewise_eq_of_notMem _ _ _ hb]

/-- **The line of the translation group** (tex 2592–2626, 4111–4115): at almost every centre `p` of
a finite label, in the mixed case the identity component of the translation group of the centred
measure at `p` is `ℝ(1, lineJ η (qc p))`. -/
theorem ae_line_of_mixC (η : Lbl I) [IsFiniteMeasure η] :
    ∀ᵐ p ∂(I.G.lift η), I.MixC ((Pc.D η).zetaU η) p →
      lineal (rayStab (ℝ × (Fin dq → ℝ)) ((Pc.D η).zetaU η p)) =
        Submodule.span ℝ {((1 : ℝ), lineJ Pc I7 GD η ((Pc.D η).qc p))} := by
  filter_upwards [ae_rayStab_cosetMeasJ Pc I7 GD η] with p hp hmix
  obtain ⟨q, -, hq⟩ := hmix
  have hG : p ∈ (Pc.D η).GsetU η := by
    by_contra hG
    rw [(Pc.D η).zetaU_of_not_mem η hG] at hq
    exact not_mixC_dirac hq
  have h1 : lineJ Pc I7 GD η ((Pc.D η).qc p) = q := by
    unfold lineJ
    rw [hp, ← (Pc.D η).rayStab_zetaU_eq_cosetMeas η I7 hG, hq, vecSlope_span]
  rw [h1, hq]

end Joint

/-! ## 3. The enlarged data of a stage -/

/-- **The enlarged data of a stage, for every label** (D): the frame of `W⁺` of the label with the
vector `lq η b` of the mixed line of the larger coset and the frame `Bq η` of `Q'` (tex 4111–4115,
4155) -/
noncomputable def DmL (Dl : Lbl I → I.CoordData dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (η : Lbl I) :
    CDQ.CoordDataQ (Dl η) (dq - 1) where
  lq := lq η
  measurable_lq := hlq.comp measurable_prodMk_left
  B := Bq η

/-- **`LineAt` for the enlarged data with the line `lineJ`**, at every finite label of the mixed
case -/
theorem lineAt_lineJ (Pc : PCoord I (Lbl I) dw dq) (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (η : Lbl I) [IsFiniteMeasure η]
    (hmix : I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η) :
    I.CaseAt (Sat9Leaves.LineAt (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) η)
      η := by
  unfold StratumInputs.CaseAt at hmix ⊢
  filter_upwards [ae_line_of_mixC Pc I7 GD η, hmix] with p h1 h2 hc
  exact h1 (h2 hc)

section Meas

variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {n : ℕ} (P : PlaqueAtlas I.G Wf n)
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
  (Pc : PCoord I (Lbl I) dw dq)
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteAssembly.DiscreteConstants}
  (hd : K.d = I.G.V.dV)

/-- **the vector `v̂ + z₀` of a plaque label is measurable in the plaque label** (tex 4111–4112),
in the unit `|z₀| = 1` and read at the stored label -/
theorem measurable_mvU {lbl : P.𝒜 → Lbl I} (hlbl : Measurable lbl) :
    Measurable (Sat11Mix.mvU I P lbl Pc.D (DmL Pc.D lq hlq Bq) hd) := by
  have hl : Measurable fun a : ℕ × P.𝒜 => lbl a.2 := hlbl.comp measurable_snd
  have hp : Measurable fun a : ℕ × P.𝒜 => P.plaqueEv (a.2, (0 : Fin n → ℝ)) :=
    P.measurable_plaqueEv.comp (measurable_snd.prodMk measurable_const)
  have h1 : Measurable fun a : ℕ × P.𝒜 => (lbl a.2, P.plaqueEv (a.2, (0 : Fin n → ℝ))) :=
    hl.prodMk hp
  have h2 : Measurable fun a : ℕ × P.𝒜 => (Pc.D (lbl a.2)).ιQ *ᵥ
      lq (lbl a.2) ((Pc.D (lbl a.2)).qc (P.plaqueEv (a.2, (0 : Fin n → ℝ)))) :=
    CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp hl)
      (hlq.comp (hl.prodMk (Pc.measurable_qcP.comp h1)))
  exact (StageGraphObjs.measurable_rowCast I.G hd).comp
    ((Sat11Mix.measurable_unitS.comp h2).smul ((Pc.measurable_e.comp h1).add h2))

/-- **At almost every complete centre of the mixed case the line has a nonzero projection to `Q`**
(tex 4104–4105, 4110), so the `Q`-part of `v̂ + z₀` is a unit vector (`Sat11Mix.eucl_relU`).  `hF`
(D): the frame of the coordinate data is direct (`Sat10Inc.ae_frameAt_posQ`). -/
theorem ae_relQ_ne_zero (Pc : PCoord I (Lbl I) dw dq) (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (η : Lbl I) [IsFiniteMeasure η]
    (hF : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → (Pc.D η).Full p)
    (hmix : I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      Sat11Mix.relQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η)
        ((Pc.D η).qc p) ≠ 0 := by
  unfold StratumInputs.CaseAt at hmix
  filter_upwards [ae_line_of_mixC Pc I7 GD η, hmix, hF] with p h1 h2 h3 hc
  exact Sat11Mix.relQ_ne_zero_of_mixC _ (h3 hc) (h2 hc) (h1 (h2 hc))

end Meas

end Sat10Mix
end RationalBilliards
