/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.WholeCubes
import RationalBilliards.Sec08_Matching.ChangeOfVariables
import RationalBilliards.Sec08_Matching.MatchingCells

/-!
# Patches of a reading by labels and cubes

Paper, tex 2894–2910, 2937–2957, 3597–3606, 3677–3691, 4176, 4279.

* `rdP`, `zrP`: the timed reading of the earlier point in a patch and the transport back;
* `outP`, `lawP`: the outer sections of a patch and its outer label measure (tex 2894, 3684);
* `GdP`, `hitP`: the hit regions, from which the null set of labels whose conditional law is not
  carried by their bin is removed (tex 3687–3689);
* `flat_outP`, `flat_hitP`: the cube coordinate is uniform given the label (tex 2937–2945), from
  Lemma 7.4 for the labels of every visit;
* `fibre_hitP`: at a hit almost every partner is in the bin of the hit (tex 2903–2904);
* `compl_hitP`: the outer law does not charge the complement of the hit region.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Mix

open Sat10Inc Sat12Rel PatchCharts GeomCharts GeomAtlas GeomPatches Dynamics Moduli StratumCharts
open StratumDisc StratumDisc2 StratumSkel Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {𝒱 : Type} [MeasurableSpace 𝒱] {q : ℕ}
  (R : CubeRead G 𝒱 q)

/-- the timed reading of the earlier point of a source in a patch (D; tex 2939–2945) -/
noncomputable def rdP (Ap : Set 𝒱) (j : ℕ) (ω : unitAreaLocus A) : (ℕ × 𝒱) × (Fin q → ℝ) :=
  ((j, (R.rdS Ap j ω).1), (R.rdS Ap j ω).2)

/-- the transport back to the source of a point of a cube (D; tex 2905–2906) -/
noncomputable def zrP (j : ℕ) (y : (ℕ × 𝒱) × (Fin q → ℝ)) : unitAreaLocus A :=
  SL2.aSL (j : ℝ) • G.pr (R.ev (y.1.2, y.2))

lemma measurable_rdP {Ap : Set 𝒱} (hAp : MeasurableSet Ap) (j : ℕ) : Measurable (rdP R Ap j) := by
  have h := R.measurable_rdS hAp j
  exact (measurable_const.prodMk h.fst).prodMk h.snd

lemma measurable_zrP (j : ℕ) : Measurable (zrP R j) := by
  have h : Measurable fun y : (ℕ × 𝒱) × (Fin q → ℝ) => G.pr (R.ev (y.1.2, y.2)) :=
    G.pr_cont.measurable.comp (R.hev.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))
  exact (continuous_const_smul _).measurable.comp h

lemma aSL_cancel (j : ℕ) (ω : unitAreaLocus A) :
    SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • ω = ω := by
  rw [smul_smul, SL2.aSL_mul]
  simp [SL2.aSL_zero]

/-- at a hit the transport back gives the source -/
lemma zrP_rdP {Ap : Set 𝒱} {j : ℕ} {ω : unitAreaLocus A}
    (h : SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap) : zrP R j (rdP R Ap j ω) = ω := by
  have h1 : rdP R Ap j ω = ((j, (R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω))).1),
      (R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω))).2) := by
    rw [rdP, R.rdS_of_hit h]
  rw [h1, zrP]
  show SL2.aSL (j : ℝ) • G.pr (R.ev (R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω)))) = ω
  rw [R.ev_r _ h.2.1, G.pr_sec _ h.1, aSL_cancel]

/-- the section of a patch over the set `Gd` of sources (D; tex 2894, 2944).  the last clause says
that the point is read as `y` ("pulling the conull sets back to the sources before selecting
witnesses", tex 3687–3689).  Without it the section contains, for a label `v`, also the points of
the cube of `v` whose own label is another one; they are a null set of the cube, but Lemma 8.5 is
asked at every point of the section, and at such a point the plane of the source is not that of `v`
-/
def outP (Ap : Set 𝒱) (Gd : Set (unitAreaLocus A)) (j : ℕ) : Set ((ℕ × 𝒱) × (Fin q → ℝ)) :=
  {y | y.1.2 ∈ Ap ∧ y.2 ∈ Ib q ∧ zrP R j y ∈ Gd ∧ rdP R Ap j (zrP R j y) = y}

lemma measurableSet_outP [StandardBorelSpace 𝒱] {Ap : Set 𝒱} (hAp : MeasurableSet Ap)
    {Gd : Set (unitAreaLocus A)}
    (hGd : MeasurableSet Gd) (j : ℕ) : MeasurableSet (outP R Ap Gd j) :=
  ((measurable_snd.comp measurable_fst) hAp).inter
    ((measurable_snd measurableSet_Ib).inter ((measurable_zrP R j hGd).inter
      (measurableSet_eq_fun ((measurable_rdP R hAp j).comp (measurable_zrP R j)) measurable_id)))

/-- **the hits** (tex 2944): the marked earlier point is complete, its label is in the patch, and
the source is in `Gd` -/
theorem rdP_mem {Ap : Set 𝒱} (hfull : Ap ⊆ R.full) {Gd : Set (unitAreaLocus A)} (j : ℕ)
    (ω : unitAreaLocus A) :
    rdP R Ap j ω ∈ outP R Ap Gd j ↔ SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap ∧ ω ∈ Gd := by
  have h1 : rdP R Ap j ω ∈ outP R Ap Gd j →
      SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap := fun h => by
    have h2 : ω ∈ patchHs (R.rdS Ap) (R.hcS Ap) j := ⟨h.1, h.2.1⟩
    rwa [R.patchHs_rdS hfull] at h2
  constructor
  · intro h
    refine ⟨h1 h, ?_⟩
    have h3 := h.2.2.1
    rwa [zrP_rdP R (h1 h)] at h3
  · rintro ⟨h, h'⟩
    have h2 : ω ∈ patchHs (R.rdS Ap) (R.hcS Ap) j := by rw [R.patchHs_rdS hfull]; exact h
    exact ⟨h2.1, h2.2, by rw [zrP_rdP R h]; exact h', by rw [zrP_rdP R h]⟩

section Law

variable (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- a measurable function of the label keeps the uniform law -/
lemma flatLaw_comp {Ω 𝒰 𝒰' : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒰']
    {d : ℕ} {ρ : Measure Ω} [IsFiniteMeasure ρ] {V : Ω → 𝒰} {Z : Ω → Fin d → ℝ}
    (h : FlatLaw ρ V Z) (hV : Measurable V) (hZ : Measurable Z) {f : 𝒰 → 𝒰'} (hf : Measurable f) :
    FlatLaw ρ (fun ω => f (V ω)) Z := by
  have h1 := congrArg (Measure.map (Prod.map f id)) h
  rw [Measure.map_map (hf.prodMap measurable_id) (hV.prodMk hZ)] at h1
  have : IsFiniteMeasure (ρ.map V) := inferInstance
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, Measure.map_map hf hV] at h1
  exact h1

/-- **the uniform law of the cube coordinate given the label** (tex 2936–2955, 4279), for the
section over a conull set -/
theorem flat_outP (hL : LabelData ν lab) (hSm : MeasurableSet S) {Ap : Set 𝒱}
    (hAm : MeasurableSet Ap) (hfull : Ap ⊆ R.full)
    (hrect : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, RectS (liftC G (bwd j (lab ζ))) R.r)
    {Gd : Set (unitAreaLocus A)} (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd) (j : ℕ) :
    FlatLaw ((stageMeas ν lab S).restrict (rdP R Ap j ⁻¹' outP R Ap Gd j))
      (fun ω => (rdP R Ap j ω).1) (fun ω => (rdP R Ap j ω).2) := by
  have h := R.flat_sec hAm hfull hL hSm hrect j
  have e : (rdP R Ap j ⁻¹' outP R Ap Gd j : Set (unitAreaLocus A))
      =ᵐ[stageMeas ν lab S] patchHs (R.rdS Ap) (R.hcS Ap) j := by
    rw [R.patchHs_rdS hfull]
    filter_upwards [hG1] with ω hω
    exact ⟨fun h => ((rdP_mem R hfull j ω).1 h).1, fun h =>
      (rdP_mem R hfull j ω).2 ⟨h, hω⟩⟩
  rw [Measure.restrict_congr_set e]
  have hr := R.measurable_rdS hAm j
  exact flatLaw_comp h hr.fst hr.snd (f := fun v : 𝒱 => ((j, v) : ℕ × 𝒱)) measurable_prodMk_left

/-- **the outer label measure of a patch** (D; tex 2894, 3684) -/
noncomputable def lawP (Ap : Set 𝒱) (Gd : Set (unitAreaLocus A)) (j : ℕ) : Measure (ℕ × 𝒱) :=
  (outerLaw (stageMeas ν lab S) (rdP R Ap j) (outP R Ap Gd j)).fst

instance (Ap : Set 𝒱) (Gd : Set (unitAreaLocus A)) (j : ℕ) :
    IsFiniteMeasure (lawP R ν (lab := lab) S Ap Gd j) := by
  unfold lawP; infer_instance

variable {ν S} in
omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
lemma ae_of_lawP [StandardBorelSpace 𝒱] {Ap : Set 𝒱} (hAm : MeasurableSet Ap)
    {Gd : Set (unitAreaLocus A)}
    (hGd : MeasurableSet Gd) {j : ℕ} {P : ℕ × 𝒱 → Prop}
    (h : ∀ᵐ a ∂(lawP R ν (lab := lab) S Ap Gd j), P a) :
    ∀ᵐ ω ∂(stageMeas ν lab S), rdP R Ap j ω ∈ outP R Ap Gd j → P (rdP R Ap j ω).1 := by
  have hι := measurable_rdP R hAm j
  have hO := measurableSet_outP R hAm hGd j
  have e : lawP R ν (lab := lab) S Ap Gd j = ((stageMeas ν lab S).restrict
      (rdP R Ap j ⁻¹' outP R Ap Gd j)).map fun ω => (rdP R Ap j ω).1 := by
    rw [lawP, outerLaw, Measure.restrict_map hι hO, Measure.fst, Measure.map_map measurable_fst hι]
    rfl
  rw [e] at h
  exact (ae_restrict_iff' (hι hO)).1 (ae_of_ae_map (measurable_fst.comp hι).aemeasurable h)

/-- the bins of a patch at an integer: the code of the ergodic label, the integer, the cell (D; tex
2897–2899) -/
def psiP (b : ℕ × 𝒱 → ℝ × ℕ) (m : ℤ) (a : ℕ × 𝒱) : ℝ × ℤ × ℕ := ((b a).1, m, (b a).2)

lemma measurable_psiP {b : ℕ × 𝒱 → ℝ × ℕ} (hb : Measurable b) (m : ℤ) :
    Measurable (psiP b m) := hb.fst.prodMk (measurable_const.prodMk hb.snd)

variable [StandardBorelSpace 𝒱] [Nonempty 𝒱] {b : ℕ × 𝒱 → ℝ × ℕ} (hb : Measurable b)

/-- the labels at which the kernel of the patch is not carried by the bin (a null set) -/
noncomputable def badP (Ap : Set 𝒱) (Gd : Set (unitAreaLocus A)) (j : ℕ) : Set (ℕ × 𝒱) :=
  toMeasurable (lawP R ν (lab := lab) S Ap Gd j) {a | ¬ ∀ m, ∀ᵐ a' ∂(expKernel
    (lawP R ν (lab := lab) S Ap Gd j) (psiP b) (measurable_psiP hb) (m, a)),
      psiP b m a' = psiP b m a}

lemma lawP_badP (Ap : Set 𝒱) (Gd : Set (unitAreaLocus A)) (j : ℕ) :
    lawP R ν (lab := lab) S Ap Gd j (badP R ν (lab := lab) S hb Ap Gd j) = 0 := by
  rw [badP, measure_toMeasurable]
  exact Sat6Cell.ae_expKernel_fiber _ _ (measurable_psiP hb)

variable {Kp : ℕ} (Ap : Fin Kp → Set 𝒱) (Gd : Set (unitAreaLocus A))

/-- **the conull set of sources of the patches** at the visit `j` ("pulling the conull sets back to
the sources before selecting witnesses", tex 3687–3689) -/
noncomputable def GdP (j : ℕ) : Set (unitAreaLocus A) :=
  Gd ∩ ⋂ i, {ω | rdP R (Ap i) j ω ∈ outP R (Ap i) Gd j →
    (rdP R (Ap i) j ω).1 ∉ badP R ν (lab := lab) S hb (Ap i) Gd j}

/-- the hit region of the patch `i` (D; tex 2944) -/
noncomputable def hitP (i : Fin Kp) (j : ℕ) : Set ((ℕ × 𝒱) × (Fin q → ℝ)) :=
  outP R (Ap i) (GdP R ν (lab := lab) S hb Ap Gd j) j

lemma hitP_sub (i : Fin Kp) (j : ℕ) :
    hitP R ν (lab := lab) S hb Ap Gd i j ⊆ outP R (Ap i) Gd j :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2⟩

variable {Ap Gd} (hAp : ∀ i, MeasurableSet (Ap i)) (hGd : MeasurableSet Gd)

include hAp hGd in
lemma measurableSet_GdP (j : ℕ) : MeasurableSet (GdP R ν (lab := lab) S hb Ap Gd j) := by
  refine hGd.inter (MeasurableSet.iInter fun i => ?_)
  have hι := measurable_rdP R (hAp i) j
  have h1 := hι (measurableSet_outP R (hAp i) hGd j)
  have h2 : MeasurableSet {ω | (rdP R (Ap i) j ω).1 ∈ badP R ν (lab := lab) S hb (Ap i) Gd j} :=
    hι.fst (measurableSet_toMeasurable _ _)
  exact h1.compl.union h2.compl |>.congr (by
    ext ω
    simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, imp_iff_not_or])

include hAp hGd in
lemma measurableSet_hitP (i : Fin Kp) (j : ℕ) :
    MeasurableSet (hitP R ν (lab := lab) S hb Ap Gd i j) :=
  measurableSet_outP R (hAp i) (measurableSet_GdP R ν S hb hAp hGd j) j

include hAp hGd in
lemma ae_GdP (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd) (j : ℕ) :
    ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ GdP R ν (lab := lab) S hb Ap Gd j := by
  have h1 : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ i, rdP R (Ap i) j ω ∈ outP R (Ap i) Gd j →
      (rdP R (Ap i) j ω).1 ∉ badP R ν (lab := lab) S hb (Ap i) Gd j :=
    ae_all_iff.2 fun i => ae_of_lawP R (hAp i) hGd
      (measure_eq_zero_iff_ae_notMem.1 (lawP_badP R ν S hb (Ap i) Gd j))
  filter_upwards [hG1, h1] with ω a c
  exact ⟨a, mem_iInter.2 c⟩

/-- the hits of a patch -/
theorem mem_hitP (hfull : ∀ i, Ap i ⊆ R.full) (i : Fin Kp) (j : ℕ) (ω : unitAreaLocus A) :
    ω ∈ patchHs (rdP R (Ap i)) (hitP R ν (lab := lab) S hb Ap Gd i) j ↔
      SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS (Ap i) ∧ ω ∈ GdP R ν (lab := lab) S hb Ap Gd j :=
  rdP_mem R (hfull i) j ω

/-- **the conditional support on the exact fibre at every hit** (tex 2903–2904, 3687–3689) -/
theorem fibre_hitP (hfull : ∀ i, Ap i ⊆ R.full) (i : Fin Kp) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP R (Ap i)) (hitP R ν (lab := lab) S hb Ap Gd i) j) (m : ℤ) :
    ∀ᵐ a' ∂(expKernel (lawP R ν (lab := lab) S (Ap i) Gd j) (psiP b) (measurable_psiP hb)
      (m, (rdP R (Ap i) j ω).1)), b a' = b (rdP R (Ap i) j ω).1 := by
  have h1 := ((mem_hitP R ν S hb hfull i j ω).1 h).2
  have h2 := mem_iInter.1 h1.2 i (hitP_sub R ν S hb Ap Gd i j h)
  have h3 := not_not.1 fun h3 => h2 (subset_toMeasurable _ _ h3)
  filter_upwards [h3 m] with a' ha
  exact Prod.ext (congrArg (fun x : ℝ × ℤ × ℕ => x.1) ha)
    (congrArg (fun x : ℝ × ℤ × ℕ => x.2.2) ha)

include hAp hGd in
/-- **the exceptional null set of the partners** (tex 3687–3689): almost every point of the outer
sections is a point of the hit region -/
theorem compl_hitP (hfull : ∀ i, Ap i ⊆ R.full) (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd)
    (i : Fin Kp) (j : ℕ) :
    outerLaw (stageMeas ν lab S) (rdP R (Ap i) j) (outP R (Ap i) Gd j)
      (hitP R ν (lab := lab) S hb Ap Gd i j)ᶜ = 0 := by
  have hι := measurable_rdP R (hAp i) j
  have hO := measurableSet_outP R (hAp i) hGd j
  have hH := measurableSet_hitP R ν (lab := lab) S hb hAp hGd i j
  have h0 := ae_iff.1 (ae_GdP R ν (lab := lab) S hb hAp hGd hG1 j)
  rw [outerLaw, Measure.restrict_apply hH.compl, Measure.map_apply hι (hH.compl.inter hO)]
  refine measure_mono_null (t := {ω | ω ∉ GdP R ν (lab := lab) S hb Ap Gd j}) ?_ h0
  intro ω h h3
  refine h.1 ?_
  exact (rdP_mem R (hfull i) j ω).2 ⟨((rdP_mem R (hfull i) j ω).1 h.2).1, h3⟩

/-- **the uniform law at the hits** (field `hflatU`; tex 2937–2945, 4279) -/
theorem flat_hitP (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hAp : ∀ i, MeasurableSet (Ap i)) (hGd : MeasurableSet Gd) (hfull : ∀ i, Ap i ⊆ R.full)
    (hrect : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, RectS (liftC G (bwd j (lab ζ))) R.r)
    (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd) (i : Fin Kp) (j : ℕ) :
    FlatLaw ((stageMeas ν lab S).restrict
        (patchHs (rdP R (Ap i)) (hitP R ν (lab := lab) S hb Ap Gd i) j))
      (fun ω => (rdP R (Ap i) j ω).1) (fun ω => (rdP R (Ap i) j ω).2) :=
  flat_outP R ν S hL hSm (hAp i) (hfull i) hrect (ae_GdP R ν S hb hAp hGd hG1 j) j

/-- the kernel of the patch: "the associated outer label measure in each one" (tex 3684) as a kernel
of the bin -/
noncomputable def kcP (Ap : Set 𝒱) (Gd : Set (unitAreaLocus A)) (b : ℕ × 𝒱 → ℝ × ℕ) (j : ℕ) :
    Kernel (ℝ × ℤ × ℕ) (ℕ × 𝒱) :=
  cellKernel (lawP R ν (lab := lab) S Ap Gd j) (psiP b)

instance (Ap : Set 𝒱) (Gd : Set (unitAreaLocus A)) (b : ℕ × 𝒱 → ℝ × ℕ) (j : ℕ) :
    IsMarkovKernel (kcP R ν (lab := lab) S Ap Gd b j) := by
  unfold kcP; infer_instance

end Law

end Sat15Mix
end RationalBilliards
