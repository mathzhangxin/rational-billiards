/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PartnerUniqueAE
import RationalBilliards.MarkedCover.SegmentPairsOpen

/-!
# The pairs of a source and a partner label at which the partner is on the same sheet

Paper, tex 3224–3246 (Lemma 8.5), 4247–4273.

`prSet`: the pairs `(ω, a)` for which the marked point `q'` of the corrected partner, which lies in
the enlarged section of the label `a`, is the canonical lift of its projection, has the same matrix
to the time zero as the source ("Chart continuation gives the common matrix", tex 4270–4271), and
pairs positively with the source ("The radial factor is close to one", tex 4268).  These are parts
of the conclusion of Lemma 8.5 at almost every pair of the kernel of a patch; the matching cell of
the labels alone does not give them (it determines neither the component nor the patch).  The
condition that the second row `y'` of the partner label lies in the enlarged plane `D̃'` of that
label (tex 4100, 4350), holds at the genuine labels, hence at almost every label of the law.  The
partner point has the ergodic measure of its source (tex 2322–2324, 4281–4283): proved for almost
every pair in `Sec10_Mixed/PatchesOrderOfChoices.lean`, by the uniform law of the cube coordinate.
Last condition
(`Sat17Com.prU`): the partner equation has one solution, that of the explicit formula (tex
4247–4258).

* `measurableSet_prSet`; `prP` the terminal point of the partner;
* `earlyPt_prP` : its earlier point is `Φ_p(ω, a)`; `row_prSet`: the second row of the label of that
  point is the second row of `a`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 StageGraphObjs LabelMeas MixedForecast MixedCase StratumMixed Dynamics Moduli
  StratumCharts StageCodingV3 StageIncV3 StratumSkel StratumDisc StratumDisc2 DiscreteAssembly
  Thm18 Thm18.StratumInputs StageTestsV4 StageGoodBlocks StageDiscV7 StageMixRelV9 Sat9Mix
  Sat10Mix Sat11Mix Sat14Mix Sat15Mix Sat10Inc GeomAtlas GeomCoords CoordData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {UseFr : Prop} {ρb cz ct : ℝ} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  (Q : MixPatchIn D Wf GD hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀)

variable (Pc hlq Bq) in
/-- the labels whose second row lies in their enlarged plane form a Borel set -/
lemma measurableSet_planeY : MeasurableSet {a : ℕ × (atl D Wf).𝒜 |
    StageMixedV7.projM (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq)
        hd) a) *ᵥ
      rowCast I.G hd (labRow I.G (atl D Wf) a) = rowCast I.G hd (labRow I.G (atl D Wf) a)} := by
  have hF := Sat15Mix.measurable_Ft D Wf Pc hlq Bq hd
  have hy : Measurable fun a : ℕ × (atl D Wf).𝒜 => rowCast I.G hd (labRow I.G (atl D Wf) a) :=
    (measurable_rowCast I.G hd).comp (measurable_labRow I.G (atl D Wf))
  exact measurableSet_eq_fun (Sat6.measurable_mulVec_joint
    (StageGraphObjs.measurable_projM.comp hF) hy) hy

/-- the marked point of the corrected partner (D; tex 4247–4252) -/
noncomputable def prQ (i : Fin Q.Kp) (N j : ℕ) (z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) :
    I.G.Mt := evB D Wf Pc.D (DmL Pc.D lq hlq Bq) z.2 (Q.Φg i N j z)

/-- the terminal point of the corrected partner -/
noncomputable def prP (i : Fin Q.Kp) (N j : ℕ) (z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) :
    unitAreaLocus A := SL2.aSL (j : ℝ) • I.G.pr (prQ Q i N j z)

/-- **the pairs whose partner is on the sheet of the source** (D), see the head of the file -/
def prSet (i : Fin Q.Kp) (N j : ℕ) : Set (unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) :=
  {z | D.cmpOf z.2.2 ∈ I.G.completeC ∧
    I.G.sec (I.G.pr (prQ Q i N j z)) = prQ Q i N j z ∧
    Sat13Rel.trMat I.G j (prQ Q i N j z) = Sat13Rel.trMat I.G j (secAtJ I.G j z.1) ∧
    0 < I.G.V.Ωf (rows I.G j z.1).1 (I.G.dev (prQ Q i N j z)).2 ∧
    StageMixedV7.projM (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq)
        hd) z.2) *ᵥ
      rowCast I.G hd (labRow I.G (atl D Wf) z.2) = rowCast I.G hd (labRow I.G (atl D Wf) z.2) ∧
    (lab (prP Q i N j z) univ = 1 ∧ D.LC.code (lab (prP Q i N j z)) = D.LC.code (lab z.1)) ∧
    (∀ hp1 : p + 1 ≤ I.G.V.dV - 1, z ∈ Sat17Com.prU D Wf GD Pc hlq Bq hp1 Q.hLq j) ∧
    |I.G.V.Ωf (rows I.G j z.1).1 (I.G.dev (prQ Q i N j z)).2 - 1| ≤ 1 / 2 ∧
    lcE D Wf Pc hlq Bq hd UseFr ρb cz ct z.2 =
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (Sat17Com.bSr D Wf GD Pc hlq Bq Q.hLq j z.1) ∧
    Sat17Com.LiftSeg (I.G.sec z.1) (I.G.sec (prP Q i N j z))}

lemma measurable_prQ (i : Fin Q.Kp) (N j : ℕ) : Measurable (prQ Q i N j) :=
  (measurable_evB D Wf Pc hlq Bq GD).comp (measurable_snd.prodMk (Q.hΦg i N j))

lemma measurable_prP (i : Fin Q.Kp) (N j : ℕ) : Measurable (prP Q i N j) :=
  (continuous_const_smul _).measurable.comp (I.G.pr_cont.measurable.comp (measurable_prQ Q i N j))

/-- the marking of the points of the cover is Borel -/
lemma measurable_mk [MeasurableSpace I.G.Γ] : Measurable fun p : I.G.Mt => Sat10Rel.mk I.G p := by
  classical
  have hE : ∀ γ : I.G.Γ, MeasurableSet {p : I.G.Mt | γ • I.G.sec (I.G.pr p) = p} := fun γ =>
    measurableSet_eq_fun ((I.G.deck_cont γ).measurable.comp
      (I.G.sec_meas.comp I.G.pr_cont.measurable)) measurable_id
  refine measurable_to_countable' fun γ => ?_
  have e : (fun p : I.G.Mt => Sat10Rel.mk I.G p) ⁻¹' {γ} = {p | γ • I.G.sec (I.G.pr p) = p} ∪
      (if γ = 1 then (⋃ γ' : I.G.Γ, {p : I.G.Mt | γ' • I.G.sec (I.G.pr p) = p})ᶜ else ∅) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq]
    by_cases h : ∃ γ' : I.G.Γ, γ' • I.G.sec (I.G.pr p) = p
    · have h1 : Sat10Rel.mk I.G p • I.G.sec (I.G.pr p) = p := by
        simp only [Sat10Rel.mk, h, ↓reduceDIte]; exact h.choose_spec
      constructor
      · rintro rfl; exact Or.inl h1
      · rintro (h2 | h2)
        · exact Sat15Com.mk_unique' h2
        · split_ifs at h2
          · exact absurd (mem_iUnion.2 h) h2
          · exact h2.elim
    · have h1 : Sat10Rel.mk I.G p = 1 := by simp only [Sat10Rel.mk, h, ↓reduceDIte]
      rw [h1]
      constructor
      · rintro rfl
        refine Or.inr ?_
        rw [ite_eq_left rfl]
        exact fun h2 => h (mem_iUnion.1 h2)
      · rintro (h2 | h2)
        · exact absurd ⟨γ, h2⟩ h
        · split_ifs at h2 with h3
          · exact h3.symm
          · exact h2.elim
  rw [e]
  refine (hE γ).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hE).compl
  · exact MeasurableSet.empty

theorem measurableSet_prSet (i : Fin Q.Kp) (N j : ℕ) : MeasurableSet (prSet Q i N j) := by
  have hq := measurable_prQ Q i N j
  have h1 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      D.cmpOf z.2.2 ∈ I.G.completeC} :=
    (D.measurable_cmpOf.comp (measurable_snd.comp measurable_snd)) I.G.measurableSet_completeC
  have h3 : MeasurableSet {z | I.G.sec (I.G.pr (prQ Q i N j z)) = prQ Q i N j z} :=
    measurableSet_eq_fun (I.G.sec_meas.comp (I.G.pr_cont.measurable.comp hq)) hq
  have h4 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      Sat13Rel.trMat I.G j (prQ Q i N j z) = Sat13Rel.trMat I.G j (secAtJ I.G j z.1)} := by
    let _ : MeasurableSpace I.G.Γ := ⊤
    have : DiscreteMeasurableSpace I.G.Γ := ⟨fun _ => trivial⟩
    have hγ : Measurable fun p : I.G.Mt => Sat13Rel.trMat I.G j p :=
      measurable_mk.comp ((I.G.act_cont.comp (continuous_const.prodMk continuous_id)).measurable)
    have hs : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) => secAtJ I.G j z.1 :=
      (measurable_secAtJ I.G j).comp measurable_fst
    have e : {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
        Sat13Rel.trMat I.G j (prQ Q i N j z) = Sat13Rel.trMat I.G j (secAtJ I.G j z.1)} =
        ⋃ γ : I.G.Γ, (fun z => Sat13Rel.trMat I.G j (prQ Q i N j z)) ⁻¹' {γ} ∩
          (fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
            Sat13Rel.trMat I.G j (secAtJ I.G j z.1)) ⁻¹' {γ} := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨γ, h, h'⟩ => h.trans h'.symm⟩
    rw [e]
    exact MeasurableSet.iUnion fun γ => ((hγ.comp hq) (measurableSet_singleton _)).inter
      ((hγ.comp hs) (measurableSet_singleton _))
  have h5 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      0 < I.G.V.Ωf (rows I.G j z.1).1 (I.G.dev (prQ Q i N j z)).2} := by
    have hA : Continuous I.G.V.absP := I.G.V.absP.continuous_of_finiteDimensional
    have hc : Continuous fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) => I.G.V.Ωf q.1 q.2 :=
      (hA.comp continuous_fst).dotProduct (continuous_const.matrix_mulVec (hA.comp continuous_snd))
    refine measurableSet_lt measurable_const (hc.measurable.comp (Measurable.prodMk
      (I.G.dev_cont.measurable.comp ((measurable_secAtJ I.G j).comp measurable_fst)).fst
      (I.G.dev_cont.measurable.comp hq).snd))
  have h6 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      StageMixedV7.projM (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq)
          hd) z.2) *ᵥ
        rowCast I.G hd (labRow I.G (atl D Wf) z.2) = rowCast I.G hd (labRow I.G (atl D Wf) z.2)} :=
    measurable_snd (measurableSet_planeY Pc hlq Bq)
  have h7 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      lab (prP Q i N j z) univ = 1 ∧ D.LC.code (lab (prP Q i N j z)) = D.LC.code (lab z.1)} :=
    (((Measure.measurable_coe MeasurableSet.univ).comp (D.hlab.comp (measurable_prP Q i N j)))
      (measurableSet_singleton 1)).inter
    (measurableSet_eq_fun (D.LC.hcode.comp (D.hlab.comp (measurable_prP Q i N j)))
      (D.LC.hcode.comp (D.hlab.comp measurable_fst)))
  have h8 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      ∀ hp1 : p + 1 ≤ I.G.V.dV - 1, z ∈ Sat17Com.prU D Wf GD Pc hlq Bq hp1 Q.hLq j} := by
    by_cases hp1 : p + 1 ≤ I.G.V.dV - 1
    · have h9 := Sat17Com.measurableSet_prU (D := D) (Wf := Wf) (GD := GD) (Pc := Pc) (hlq := hlq)
        (Bq := Bq) (hp1 := hp1) (hLq := Q.hLq) j
      convert h9 using 1
      ext z
      exact ⟨fun h => h hp1, fun h _ => h⟩
    · convert MeasurableSet.univ using 1
      ext z
      exact ⟨fun _ => trivial, fun _ h => absurd h hp1⟩
  have hΩm : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
      I.G.V.Ωf (rows I.G j z.1).1 (I.G.dev (prQ Q i N j z)).2 := by
    have h := (Sat9Top.cont_Ω I.G.V).measurable.comp (Measurable.prodMk
      (I.G.dev_cont.measurable.comp ((measurable_secAtJ I.G j).comp measurable_fst)).fst
      (I.G.dev_cont.measurable.comp hq).snd)
    rw [Function.comp_def] at h
    exact h
  have h9 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      |I.G.V.Ωf (rows I.G j z.1).1 (I.G.dev (prQ Q i N j z)).2 - 1| ≤ 1 / 2} :=
    measurableSet_le (continuous_abs.measurable.comp (hΩm.sub_const 1)) measurable_const
  have h10 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct z.2 =
        lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (Sat17Com.bSr D Wf GD Pc hlq Bq Q.hLq j z.1)} := by
    have hl := measurable_lcE D Wf GD Pc hlq Bq hd UseFr ρb cz ct
    have hr : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
        (RdE D GD D.hlab Pc hlq Bq Q.hLq).r (secAtJ I.G j z.1) :=
      (RdE D GD D.hlab Pc hlq Bq Q.hLq).hr.comp ((measurable_secAtJ I.G j).comp measurable_fst)
    have hb : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
        Sat17Com.bSr D Wf GD Pc hlq Bq Q.hLq j z.1 :=
      measurable_const.prodMk (Sat10Inc.EnlIn.measurable_alC.comp hr.fst)
    exact measurableSet_eq_fun (hl.comp measurable_snd) (hl.comp hb)
  have h11 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) |
      Sat17Com.LiftSeg (I.G.sec z.1) (I.G.sec (prP Q i N j z))} :=
    ((I.G.sec_meas.comp measurable_fst).prodMk (I.G.sec_meas.comp (measurable_prP Q i N j)))
      (Sat18Mix.isOpen_liftSeg I.G).measurableSet
  exact h1.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter
    (h9.inter (h10.inter h11))))))))

variable {Q}

/-- **the second row of the label of the partner lies in the plane `D̃` of that label** (tex 4100,
4350) -/
lemma plane_prSet {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : z ∈ prSet Q i N j) : toEn I.G hd (labRow I.G (atl D Wf) z.2) ∈
      colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) z.2) := by
  have h1 := projM_mem (mixFt I.G (atl D Wf) hd
    (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd) z.2) (rowCast I.G hd
      (labRow I.G (atl D Wf) z.2))
  rw [h.2.2.2.2.1] at h1
  exact h1

/-- **the partner point and its source have the same ergodic measure** (tex 2322–2324: "paired
points
have the same label") -/
lemma lab_prSet {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : z ∈ prSet Q i N j) (h2 : IsProbabilityMeasure (lab z.1)) : lab (prP Q i N j z) = lab z.1 :=
        by
  have h1 : IsProbabilityMeasure (lab (prP Q i N j z)) := ⟨h.2.2.2.2.2.1.1⟩
  have h3 := congrArg D.LC.dec h.2.2.2.2.2.1.2
  rwa [D.LC.dec_code _ h1, D.LC.dec_code _ h2] at h3

/-- the marked earlier point of the terminal point of the partner is the partner -/
lemma secAtJ_prP {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : z ∈ prSet Q i N j) : secAtJ I.G j (prP Q i N j z) = prQ Q i N j z := by
  show I.G.sec (SL2.aSL (-(j : ℝ)) • SL2.aSL (j : ℝ) • _) = _
  rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  exact h.2.1

/-- **the earlier point of the terminal point of the partner** is the partner in the plaque data -/
lemma earlyPt_prP {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : z ∈ prSet Q i N j) :
    PlaqueAtlasT.earlyPt (atl D Wf) j (prP Q i N j z) = Q.Φp i N j z := by
  classical
  rw [MixPatchIn.Φp, ite_eq_left (show Q.LiftP i N j z from ⟨h.1, h.2.1⟩)]; rfl

/-- the component of the partner is that of its label -/
lemma comp_prQ {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : z ∈ prSet Q i N j) : I.G.comp (prQ Q i N j z) = D.cmpOf z.2.2 := I.G.comp_Φ _ h.1 _

/-- **the second row of the label of the partner** is that of its marked point -/
lemma labRow_eq_prQ {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : z ∈ prSet Q i N j) : labRow I.G (atl D Wf) z.2 = (I.G.dev (prQ Q i N j z)).2 :=
  I.G.comp_fiber _ _ ((comp_lbase h.1).trans (comp_prQ h).symm)

/-- **the second row of the plaque label of the partner point is that of the partner label** -/
theorem row_prSet {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : z ∈ prSet Q i N j) :
    labRow I.G (atl D Wf) (Q.Φp i N j z).1 = labRow I.G (atl D Wf) z.2 := by
  have hs := secAtJ_prP h
  have hg : prP Q i N j z ∈ goodAt I.G j := by
    refine ⟨(I.G.smul_mem_support_iff _ _).2 (I.G.pr_mem _), ?_⟩
    show I.G.comp (secAtJ I.G j _) ∈ _
    rw [hs, comp_prQ h]; exact h.1
  rw [← earlyPt_prP h, MixRel22.labRow_earlyPt_of_good I.G (atl D Wf) hg, labRow_eq_prQ h]
  show (I.G.dev (secAtJ I.G j _)).2 = _
  rw [hs]

/-- **off the junk value the second row of the partner point is that of the partner label**, for
every pair: the bound of the second rows on the complement of `Bad` bounds the second rows of all
labels that count for the success (tex 4343–4354, 4430–4436) -/
theorem row_Φp {i : Fin Q.Kp} {N j : ℕ} {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)}
    (h : D.cmpOf (Q.Φp i N j z).1.2 ∈ I.G.completeC) :
    labRow I.G (atl D Wf) (Q.Φp i N j z).1 = labRow I.G (atl D Wf) z.2 := by
  classical
  have hl : Q.LiftP i N j z := by
    by_contra hn
    rw [MixPatchIn.Φp, ite_eq_right hn] at h
    have h2 : D.cmpOf D.out.1 ∈ I.G.completeC := h
    rw [D.cmpOf_out] at h2
    exact D.hb₀ h2
  have hs : secAtJ I.G j (prP Q i N j z) = prQ Q i N j z := by
    show I.G.sec (SL2.aSL (-(j : ℝ)) • SL2.aSL (j : ℝ) • _) = _
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
    exact hl.2
  have hc : I.G.comp (prQ Q i N j z) = D.cmpOf z.2.2 := I.G.comp_Φ _ hl.1 _
  have hg : prP Q i N j z ∈ goodAt I.G j := by
    refine ⟨(I.G.smul_mem_support_iff _ _).2 (I.G.pr_mem _), ?_⟩
    show I.G.comp (secAtJ I.G j _) ∈ _
    rw [hs, hc]; exact hl.1
  have e : Q.Φp i N j z = PlaqueAtlasT.earlyPt (atl D Wf) j (prP Q i N j z) := by
    rw [MixPatchIn.Φp, ite_eq_left hl]; rfl
  have e2 : labRow I.G (atl D Wf) z.2 = (I.G.dev (prQ Q i N j z)).2 :=
    I.G.comp_fiber _ _ ((comp_lbase hl.1).trans hc.symm)
  rw [e, MixRel22.labRow_earlyPt_of_good I.G (atl D Wf) hg, e2]
  show (I.G.dev (secAtJ I.G j _)).2 = _
  rw [hs]

end Sat17Mix
end RationalBilliards
