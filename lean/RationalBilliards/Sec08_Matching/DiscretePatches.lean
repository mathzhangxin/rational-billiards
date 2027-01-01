/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.SectionBetweenVisits
import RationalBilliards.Sec08_Matching.AlignedCubes
import RationalBilliards.Sec08_Matching.ExceptionalSources
import RationalBilliards.Sec09_Counting.PatchOfMessage

/-!
# The patches of a discrete stage, constructed from the plaque atlas

From finitely many Borel sets of labels of fine cubes inside the chart that cover the compact
restriction: the matching cells (`cellQ`, tex 2866–2877, 2897–2899), the corrected partner in the
cube coordinate and the branches of Lemma 8.5 (`DiscPatchIn.branch`, tex 2894–2900, 3224–3260), and
the covering of the retained sources (`DiscPatchIn.cov`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Disc

open Sat10Inc Sat11Com ChartRestStage Sat12Rel Sat7DiscMsg DiscreteBuilder24
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StratumSkel PatchCharts StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

local instance stdBorelLab (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) : StandardBorelSpace (atl D Wf).𝒜 :=
  inferInstanceAs (StandardBorelSpace (Code I.G))

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
  (C : CodeIn (atl D Wf)) (HL : ℕ → Set (unitAreaLocus A)) (n : ℕ)

/-- the labels of the fine cubes, timed -/
abbrev Lb : Type := ℕ × (atl (sub D n) Wf).𝒜

/-- the reading of the patches: the earlier point in the fine cubes -/
noncomputable abbrev rdQ (j : ℕ) : unitAreaLocus A → Lb D Wf n × (Fin p → ℝ) :=
  PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j

/-- the sources whose plaque datum carries the label of the source, with a genuine flag at the visit
-/
noncomputable def Gd0 (j : ℕ) : Set (unitAreaLocus A) := lblG0 ν (atl D Wf) C lab ∩ HL j

/-- the outer sections of the patch `Ap` (tex 2894) -/
noncomputable def outQ (Ap : Set (Code I.G)) (j : ℕ) : Set (Lb D Wf n × (Fin p → ℝ)) :=
  hitD (sub D n) Wf Ap (Gd0 D Wf ν C HL) j

/-- the outer label measure of the patch -/
noncomputable def lawQ (Ap : Set (Code I.G)) (j : ℕ) : Measure (Lb D Wf n) :=
  (outerLaw (stageMeas ν lab S) (rdQ D Wf n j) (outQ D Wf ν C HL n Ap j)).fst

instance (Ap : Set (Code I.G)) (j : ℕ) : IsFiniteMeasure (lawQ D Wf ν S C HL n Ap j) := by
  unfold lawQ; infer_instance

variable (pt : Code I.G → ℕ)

/-- **the matching cell of a patch** (D; tex 2866–2877, 2897–2899): a finer index of the patch, and
the cells of the message code of the global datum at the integers `m-1, m, m+1` ("the integers (8.4)
computed from the hits of the patch and from all hits differ by at most one") -/
noncomputable def cellQ (j : ℕ) (q : ℤ × Lb D Wf n) : ℕ :=
  Encodable.encode ((pt q.2.2, C.pidx (glT D Wf n q.2)),
    (fun s : Fin 3 => cellZ (C.c * Real.exp (-((q.1 + ((s : ℕ) : ℤ) - 1 : ℤ) : ℝ)))
      (C.pc (glT D Wf n q.2))), cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (glT D Wf n q.2)))

lemma measurable_enc3 {Y : Type*} [MeasurableSpace Y] {r r' : ℕ} {f₁ f₂ : Y → ℕ}
    {f₃ : Fin 3 → Y → Fin r → ℤ} {f₄ : Y → Fin r' → ℤ} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : ∀ s, Measurable (f₃ s)) (h₄ : Measurable f₄) :
    Measurable fun y => Encodable.encode ((f₁ y, f₂ y), (fun s => f₃ s y), f₄ y) :=
  (Measurable.of_discrete (f := fun q : (ℕ × ℕ) × (Fin 3 → Fin r → ℤ) × (Fin r' → ℤ) =>
    Encodable.encode q)).comp ((h₁.prodMk h₂).prodMk ((measurable_pi_iff.2 h₃).prodMk h₄))

variable {pt} in
lemma measurable_cellQ (hpt : Measurable pt) (j : ℕ) : Measurable (cellQ D Wf C n pt j) := by
  have hg := measurable_glT D Wf n
  have h1 : Measurable fun a : Lb D Wf n => pt a.2 := hpt.comp measurable_snd
  have h2 : Measurable fun a : Lb D Wf n => C.pidx (glT D Wf n a) := C.hpidx.comp hg
  have h3 : Measurable fun a : Lb D Wf n => C.pc (glT D Wf n a) := C.hpc.comp hg
  have h4 : Measurable fun a : Lb D Wf n => C.gc (glT D Wf n a) := C.hgc.comp hg
  refine measurable_from_prod_countable_right fun m => ?_
  exact measurable_enc3 h1 h2 (fun s => measurable_cellZ (C.c * Real.exp
    (-((m + ((s : ℕ) : ℤ) - 1 : ℤ) : ℝ))) h3) (measurable_cellZ (C.cr * Real.exp (-(j : ℝ))) h4)

/-- **the matching bins of a patch at the integer `m`** (D; tex 2897–2899): the code of the exact
label, the integer, the cell -/
noncomputable def binQ (j : ℕ) (m : ℤ) (a : Lb D Wf n) : ℝ × ℤ × ℕ :=
  (C.LC.code (C.lblR (glT D Wf n a)), m, cellQ D Wf C n pt j (m, a))

variable {pt} in
lemma measurable_binQ (hpt : Measurable pt) (j : ℕ) (m : ℤ) :
    Measurable (binQ D Wf C n pt j m) :=
  ((C.LC.hcode.comp C.hlblR).comp (measurable_glT D Wf n)).prodMk (measurable_const.prodMk
    ((measurable_cellQ D Wf C n hpt j).comp measurable_prodMk_left))

/-- the bins of a patch refine those of the message code at the integers within one -/
theorem ψS_of_binQ (N j : ℕ) {m₁ m₂ : ℤ} {a a' : Lb D Wf n} (hm : |m₂ - m₁| ≤ 1)
    (h : binQ D Wf C n pt j m₁ a' = binQ D Wf C n pt j m₁ a) :
    C.ψS N j m₂ (glT D Wf n a') = C.ψS N j m₂ (glT D Wf n a) := by
  have h1 : C.LC.code (C.lblR (glT D Wf n a')) = C.LC.code (C.lblR (glT D Wf n a)) :=
    congrArg Prod.fst h
  have h2 : cellQ D Wf C n pt j (m₁, a') = cellQ D Wf C n pt j (m₁, a) :=
    congrArg (fun x : ℝ × ℤ × ℕ => x.2.2) h
  have h3 := Encodable.encode_injective h2
  have h4 := congrArg (fun x : (ℕ × ℕ) × (Fin 3 → Fin C.r → ℤ) × (Fin C.r' → ℤ) => x.1.2) h3
  have h5 := congrArg (fun x : (ℕ × ℕ) × (Fin 3 → Fin C.r → ℤ) × (Fin C.r' → ℤ) => x.2.1) h3
  have h6 := congrArg (fun x : (ℕ × ℕ) × (Fin 3 → Fin C.r → ℤ) × (Fin C.r' → ℤ) => x.2.2) h3
  have h7 : ∃ s : Fin 3, m₁ + ((s : ℕ) : ℤ) - 1 = m₂ := by
    rw [abs_le] at hm
    refine ⟨⟨(m₂ - m₁ + 1).toNat, by omega⟩, ?_⟩
    show m₁ + (((m₂ - m₁ + 1).toNat : ℕ) : ℤ) - 1 = m₂
    omega
  obtain ⟨s, hs⟩ := h7
  have h8 := congrFun h5 s
  simp only [hs] at h8
  exact Prod.ext h1 (Prod.ext h4 (Prod.ext h8 h6))

variable {pt} (hpt : Measurable pt)

/-- the labels at which the kernel of the patch is not carried by the exact fibre (a null set) -/
noncomputable def badQ (Ap : Set (Code I.G)) (j : ℕ) : Set (Lb D Wf n) :=
  toMeasurable (lawQ D Wf ν S C HL n Ap j) {a | ¬ ∀ m, ∀ᵐ a' ∂(expKernel
    (lawQ D Wf ν S C HL n Ap j) (binQ D Wf C n pt j) (measurable_binQ D Wf C n hpt j) (m, a)),
      binQ D Wf C n pt j m a' = binQ D Wf C n pt j m a}

lemma lawQ_badQ (Ap : Set (Code I.G)) (j : ℕ) :
    lawQ D Wf ν S C HL n Ap j (badQ D Wf ν S C HL n hpt Ap j) = 0 := by
  rw [badQ, measure_toMeasurable]
  exact Sat6Cell.ae_expKernel_fiber _ _ (measurable_binQ D Wf C n hpt j)

variable {Kp : ℕ} (Ap : Fin Kp → Set (Code I.G))

/-- **the conull set of sources of the patches** at the visit `j` ("pulling the conull sets back to
the
sources before selecting witnesses", tex 3687–3689) -/
noncomputable def GdQ (j : ℕ) : Set (unitAreaLocus A) :=
  Gd0 D Wf ν C HL j ∩ ⋂ i, {ω | rdQ D Wf n j ω ∈ outQ D Wf ν C HL n (Ap i) j →
    (rdQ D Wf n j ω).1 ∉ badQ D Wf ν S C HL n hpt (Ap i) j}

/-- the hit region of the patch `i` -/
noncomputable def hitQ (i : Fin Kp) (j : ℕ) : Set (Lb D Wf n × (Fin p → ℝ)) :=
  hitD (sub D n) Wf (Ap i) (GdQ D Wf ν S C HL n hpt Ap) j

lemma hitQ_sub (i : Fin Kp) (j : ℕ) :
    hitQ D Wf ν S C HL n hpt Ap i j ⊆ outQ D Wf ν C HL n (Ap i) j :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

variable {HL} (hHL : ∀ j, MeasurableSet (HL j))

include hHL in
omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
lemma measurableSet_Gd0 (j : ℕ) : MeasurableSet (Gd0 D Wf ν C HL j) :=
  (measurableSet_lblG0 ν _ C lab).inter (hHL j)

include hHL in
omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
lemma measurableSet_outQ {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap) (j : ℕ) :
    MeasurableSet (outQ D Wf ν C HL n Ap j) :=
  measurableSet_hitD (sub D n) Wf hAp (measurableSet_Gd0 D Wf ν C hHL) j

variable {Ap} (hAp : ∀ i, MeasurableSet (Ap i))

include hHL hAp in
lemma measurableSet_GdQ (j : ℕ) : MeasurableSet (GdQ D Wf ν S C HL n hpt Ap j) := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl (sub D n) Wf) j
  refine (measurableSet_Gd0 D Wf ν C hHL j).inter (MeasurableSet.iInter fun i => ?_)
  have h1 := hι (measurableSet_outQ D Wf ν C n hHL (hAp i) j)
  have h2 := (measurable_fst.comp hι)
    (measurableSet_toMeasurable (lawQ D Wf ν S C HL n (Ap i) j) {a | ¬ ∀ m, ∀ᵐ a' ∂(expKernel
      (lawQ D Wf ν S C HL n (Ap i) j) (binQ D Wf C n pt j) (measurable_binQ D Wf C n hpt j) (m, a)),
        binQ D Wf C n pt j m a' = binQ D Wf C n pt j m a})
  exact h1.compl.union h2.compl |>.congr (by
    ext ω
    simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, imp_iff_not_or]
    rfl)

include hHL hAp in
lemma ae_GdQ (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) C lab)
    (hHL1 : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ω ∈ HL j) (j : ℕ) :
    ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ GdQ D Wf ν S C HL n hpt Ap j := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl (sub D n) Wf) j
  have h1 : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ i, rdQ D Wf n j ω ∈ outQ D Wf ν C HL n (Ap i) j →
      (rdQ D Wf n j ω).1 ∉ badQ D Wf ν S C HL n hpt (Ap i) j := by
    refine ae_all_iff.2 fun i => ?_
    have hO := measurableSet_outQ D Wf ν C n hHL (hAp i) j
    have h2 := measure_eq_zero_iff_ae_notMem.1 (lawQ_badQ D Wf ν S C HL n hpt (Ap i) j)
    have e : lawQ D Wf ν S C HL n (Ap i) j = ((stageMeas ν lab S).restrict
        (rdQ D Wf n j ⁻¹' outQ D Wf ν C HL n (Ap i) j)).map fun ω => (rdQ D Wf n j ω).1 := by
      rw [lawQ, outerLaw, Measure.restrict_map hι hO, Measure.fst, Measure.map_map measurable_fst
          hι]
      rfl
    rw [e] at h2
    exact (ae_restrict_iff' (hι hO)).1 (ae_of_ae_map (measurable_fst.comp hι).aemeasurable h2)
  filter_upwards [hG1, hHL1, h1] with ω a b c
  exact ⟨⟨a, b j⟩, mem_iInter.2 c⟩

/-! ## The record -/

variable (Φg : Fin Kp → ℕ → ℕ → ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) × (ℕ × (atl D Wf).𝒜) →
  Fin p → ℝ)

/-- the corrected partner in the cube coordinate of its fine label -/
noncomputable def PhiC (i : Fin Kp) (N j : ℕ) (q : (Lb D Wf n × (Fin p → ℝ)) × Lb D Wf n) :
    Fin p → ℝ :=
  fromZ D Wf n q.2 (Φg i N j ((glT D Wf n q.1.1, toZ D Wf n q.1.1 q.1.2), glT D Wf n q.2))

/-- measurability of a map of a matched pair, in fine and global coordinates -/
lemma measurable_change {L₁ L₂ Z : Type*} [MeasurableSpace L₁] [MeasurableSpace L₂]
    [MeasurableSpace Z] {t : L₁ → L₂} {u : L₁ → Z → Z} {w : L₁ → Z → Z}
    {F : (L₂ × Z) × L₂ → Z} (ht : Measurable t) (hu : Measurable fun y : L₁ × Z => u y.1 y.2)
    (hw : Measurable fun y : L₁ × Z => w y.1 y.2) (hF : Measurable F) :
    Measurable fun q : (L₁ × Z) × L₁ => w q.2 (F ((t q.1.1, u q.1.1 q.1.2), t q.2)) :=
  hw.comp (measurable_snd.prodMk (hF.comp (((ht.comp (measurable_fst.comp measurable_fst)).prodMk
    (hu.comp measurable_fst)).prodMk (ht.comp measurable_snd))))

variable {Φg} in
lemma measurable_PhiC (hΦ : ∀ i N j, Measurable (Φg i N j)) (i : Fin Kp) (N j : ℕ) :
    Measurable (PhiC D Wf n Φg i N j) :=
  measurable_change (measurable_glT D Wf n) (measurable_toZ D Wf n) (measurable_fromZ D Wf n)
    (hΦ i N j)

variable {nN : ℕ} (Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) nN)
  (hod : ℕ → unitAreaLocus A → ℝ) (W : ℕ → unitAreaLocus A → ℝ) (Bst : ℝ)
  (Rs : ℕ → Set (unitAreaLocus A)) (j₀ : ℕ) (Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)))
  {d : ℕ} (hdp : d = p) (δy cy : {c : ℝ // 0 < c})

/-- the visits with a genuine flag there and at the present, of the sources of `Gs` (a conull set
of sources: labels in the stage, transported planes, …), taken out of the hit regions ("pulling the
conull sets back to the sources before selecting witnesses", tex 3687–3689). the set `Gs`. -/
def HLn {𝒜 : Type} [MeasurableSpace 𝒜] {nN : ℕ}
  (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s})
    (Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) 𝒜 nN) (j : ℕ) : Set (unitAreaLocus A) :=
  Ln.H j ∩ Ln.H 0 ∩ Gs.1

lemma measurableSet_HLn {𝒜 : Type} [MeasurableSpace 𝒜] {nN : ℕ}
    (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s})
    (Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) 𝒜 nN) (j : ℕ) : MeasurableSet (HLn Gs Ln j) :=
  ((Ln.hH j).inter (Ln.hH 0)).inter Gs.2

/-- the mass bound of Lemma `yperp` with a rate at most one -/
theorem YTail.exists_le_one {ρ : Measure (unitAreaLocus A)} {δ c : {c : ℝ // 0 < c}} {C₀ : ℝ≥0}
    (h : YTail I ρ δ c C₀) : ∃ δ' : {c : ℝ // 0 < c}, δ'.1 ≤ 1 ∧ YTail I ρ δ' c C₀ := by
  refine ⟨⟨min δ.1 1, lt_min δ.2 one_pos⟩, min_le_right _ _, fun j l =>
    (measure_mono fun ω hω => ?_).trans (h j l)⟩
  have h1 : Real.exp ((1 - δ.1) * l) ≤ Real.exp ((1 - min δ.1 1) * l) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ.1 1])
      (Nat.cast_nonneg l))
  exact h1.trans_lt hω

/-- **Data for the patches of a discrete stage**, see the head of the file.  `Ln`: the flat line
data (visits with a genuine flag, transports), `hod`: the Hodge norms, `W`: the depth, `Rs j`: the
retained sources, `Kc`: the compact restriction, `Gs`: the conull set of the sources of the hits.
-/
structure DiscPatchIn (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}) where
  /-- (C) the side of the fine cubes, `L/(n+1)` (tex 2943–2950) -/
  n : ℕ
  Kp : ℕ
  Ap : Fin Kp → Set (Code I.G)
  /-- (C) the patches: finitely many Borel sets of labels of fine cubes (tex 2943–2950) -/
  hAp : ∀ i, MeasurableSet (Ap i)
  /-- (C) "the entire closed cube has a fixed margin inside the chart" (tex 2947–2948) -/
  hfull : ∀ i, Ap i ⊆ (cubeReadD (sub D n)).full
  pt : Code I.G → ℕ
  /-- (D) a finer index of the patch in the matching bins ("the common patch indices", tex 2898) -/
  hpt : Measurable pt
  Npt : ℕ
  /-- (C) it takes finitely many values ("finite patches", tex 2848; the per-step constants count
  the
  patches, tex 4062–4063) -/
  hNpt : ∀ a, pt a < Npt
  /-- (D) **the corrected partner** (tex 3101–3146) in the global cube coordinate of its label -/
  Φg : Fin Kp → ℕ → ℕ → ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) × (ℕ × (atl D Wf).𝒜) → Fin p → ℝ
  /-- (D) -/
  hΦg : ∀ i N j, Measurable (Φg i N j)
  CT : ℝ≥0
  /-- (Lemma 8.5) **the projective section map expands on its branches, and the partner lies in the
  cube of its label** ("It is one-to-one, by the displayed inverse.  The images of the retained
  domains for distinct `T` are disjoint", tex 3224–3246; the margin of the retained domain, tex
  2950–2955), for almost every matched pair of labels, on the retained sources whose selected
  integer is the prescribed one (`𝖣_{m,T}(a,a')`, "including the hit and the chosen depth", tex
  3245).  it replaces `PatchBranchPre.hbranch`; the change of variables and the constant `C_T^p`
  are proved -/
  hexp : ∀ i N j m, j₀ ≤ j → ∀ᵐ q ∂(lawQ D Wf ν S C (HLn Gs Ln) n (Ap i) j ⊗ₘ
      matchKernel (lawQ D Wf ν S C (HLn Gs Ln) n (Ap i) j) (measurable_binQ D Wf C n hpt j m)),
    ExpandsOn {x | (q.1, x) ∈ hitQ D Wf ν S C (HLn Gs Ln) n hpt Ap i j ∧
        PlaqueAtlasT.toZero (atl (sub D n) Wf) j (q.1, x) ∈ Rs j ∧
        mjOf W Bst (patchHs (fun j => rdQ D Wf n j) (hitQ D Wf ν S C (HLn Gs Ln) n hpt Ap i)) N j
          (PlaqueAtlasT.toZero (atl (sub D n) Wf) j (q.1, x)) = m}
        (fun x => PhiC D Wf n Φg i N j ((q.1, x), q.2)) 1 CT ∧
      ∀ x, (q.1, x) ∈ hitQ D Wf ν S C (HLn Gs Ln) n hpt Ap i j →
        PlaqueAtlasT.toZero (atl (sub D n) Wf) j (q.1, x) ∈ Rs j →
        mjOf W Bst (patchHs (fun j => rdQ D Wf n j) (hitQ D Wf ν S C (HLn Gs Ln) n hpt Ap i)) N j
          (PlaqueAtlasT.toZero (atl (sub D n) Wf) j (q.1, x)) = m →
        PhiC D Wf n Φg i N j ((q.1, x), q.2) ∈ Icc (0 : Fin p → ℝ) 1
  /-- (C) "A finite family suffices on the retained compact sets" (tex 2954–2955): the fine labels
  of
  the points read in the compact restriction lie in the patches -/
  hcov : ∀ j, ∀ ω ∈ goodAt I.G j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
    (rdQ D Wf n j ω).1.2 ∈ ⋃ i, Ap i
  Cb : Set (unitAreaLocus A)
  /-- (C) "using frame patches of compact closure" (tex 2955): a compact set of the base -/
  hCb : IsCompact Cb
  /-- (C) the closed fine cubes of the patches lie over it (tex 2946–2955).  it replaces the
  comparison of the flat and the Hodge norms on the patches (tex 1950–1951), which is proved
  (`Sat14Disc.exists_normBd`) -/
  hbox : ∀ i, ∀ y : (atl (sub D n) Wf).𝒜 × (Fin p → ℝ), y.1 ∈ Ap i → y.2 ∈ Icc (0 : Fin p → ℝ) 1 →
    I.G.pr ((atl (sub D n) Wf).plaqueEv y) ∈ Cb
  /-- (C) "by fixing `B_* > max(2/c, 3/δ)`" (tex 3041), `c`, `δ` the numbers of
  Lemma `yperp` (`Sat14Disc.exists_yperp_tail`), given to the prover before `B_*` -/
  hBs : max (2 / cy.1) (3 / δy.1) < Bst

/-! ## The constructed records -/

namespace DiscPatchIn

variable {D Wf ν S C Ln hod W Bst Rs j₀ Kc hdp δy cy}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}
variable (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs)

/-- the associated outer label measure of the patch as a kernel of (label code, integer, cell), its
labels read as global labels (tex 3684–3689) -/
noncomputable def kc (i : Fin Q.Kp) (j : ℕ) : Kernel (ℝ × ℤ × ℕ) (ℕ × (atl D Wf).𝒜) :=
  (cellKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j) (binQ D Wf C Q.n Q.pt j)).map
    (glT D Wf Q.n)

instance (i : Fin Q.Kp) (j : ℕ) : IsMarkovKernel (Q.kc i j) :=
  Kernel.IsMarkovKernel.map _ (measurable_glT D Wf Q.n)

/-- **the patch layer** (tex 3680–3691) -/
noncomputable def layer : PatchLayer (atl D Wf) where
  Kp := Q.Kp
  𝒜p := Lb D Wf Q.n
  ιp := fun _ j => rdQ D Wf Q.n j
  hιp := fun _ j => PlaqueAtlasT.measurable_earlyPt (atl (sub D Q.n) Wf) j
  Hcp := fun i => hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i
  hHcp := fun i j => measurableSet_hitD (sub D Q.n) Wf (Q.hAp i)
    (measurableSet_GdQ D Wf ν S C Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp) j
  glp := fun _ => glT D Wf Q.n
  hglp := fun _ => measurable_glT D Wf Q.n
  hgl := fun i j ω h => glT_earlyPt D Wf Q.n j
    (((atl (sub D Q.n) Wf).earlyPt_mem_iff j ω).1 (Q.hfull i h.2.1).1)
  cp := fun _ _ j => cellQ D Wf C Q.n Q.pt j
  hcp := fun _ _ j => measurable_cellQ D Wf C Q.n Q.hpt j
  κc := fun i _ j => Q.kc i j
  Φp := fun i N j q => (q.2, Q.Φg i N j (PlaqueAtlasT.earlyPt (atl D Wf) j q.1, q.2))
  hΦp := fun i N j => measurable_snd.prodMk ((Q.hΦg i N j).comp
    (((PlaqueAtlasT.measurable_earlyPt (atl D Wf) j).comp measurable_fst).prodMk measurable_snd))

instance : StandardBorelSpace Q.layer.𝒜p := inferInstanceAs (StandardBorelSpace (Lb D Wf Q.n))

variable (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S)
  (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
  {Cy₀ : ℝ≥0} (hY : YTail I (stageMeas ν lab S) δy cy Cy₀)
  {CN : ℝ} (hN : ∀ j, ∀ x ∈ Ln.H j, SL2.aSL (-(j : ℝ)) • x ∈ Q.Cb → |Ln.flatLog j x - hod j x| ≤ CN)
  (hHs : ∀ n, Sat14Com.HsecAll (sub D n) Wf ν S Ln δy.1)
  (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf) C lab)
  (hH1 : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ω ∈ HLn Gs Ln j)

/-- the hits of the patches lie over the compact set of the base (tex 2946–2955) -/
theorem base_mem (i : Fin Q.Kp) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (fun j => rdQ D Wf Q.n j) (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i) j) :
    SL2.aSL (-(j : ℝ)) • ω ∈ Q.Cb := by
  have hg : ω ∈ goodAt I.G j :=
    ((atl (sub D Q.n) Wf).earlyPt_mem_iff j ω).1 (Q.hfull i h.2.1).1
  have h1 : I.G.pr ((atl (sub D Q.n) Wf).plaqueEv ((atl (sub D Q.n) Wf).earlyPt j ω)) ∈ Q.Cb :=
    Q.hbox i _ h.2.1 ⟨fun k => (h.2.2.1 k trivial).1, fun k => (h.2.2.1 k trivial).2.le⟩
  rwa [(atl (sub D Q.n) Wf).plaqueEv_earlyPt hg,
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hg.1)] at h1

/-- the hits of the patches are complete visits with a genuine flag -/
theorem hit_H (i : Fin Q.Kp) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (fun j => rdQ D Wf Q.n j) (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i) j) :
    ω ∈ Ln.H j :=
  ((earlyPt_mem_hitD (sub D Q.n) Wf (Q.hfull i) j _).1 h).2.1.2.1.1

/-- their terminal points carry a genuine flag -/
theorem hit_H0 (i : Fin Q.Kp) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (fun j => rdQ D Wf Q.n j) (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i) j) :
    ω ∈ Ln.H 0 :=
  ((earlyPt_mem_hitD (sub D Q.n) Wf (Q.hfull i) j _).1 h).2.1.2.1.2

/-- the sources of the hits belong to the given conull set (tex 3687–3689) -/
theorem hit_G (i : Fin Q.Kp) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (fun j => rdQ D Wf Q.n j) (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i) j) :
    ω ∈ Gs.1 :=
  ((earlyPt_mem_hitD (sub D Q.n) Wf (Q.hfull i) j _).1 h).2.1.2.2

/-- **the first-row inputs of the patches** (tex 2905–2906, 2937–2945) -/
noncomputable def row (i : Fin Q.Kp) : Sat8Depth.PatchRowIn (stageMeas ν lab S) Bst
    (Q.layer.ιp i) (Q.layer.hιp i) (Q.layer.Hcp i) Ln hod d :=
  -- the section between two visits (tex 3018–3029; proved)
  let hs := hHs Q.n (Q.Ap i) (Q.hAp i) (Q.hfull i) Q.hCb (Q.hbox i)
    (measurableSet_GdQ D Wf ν S C Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp)
    (ae_GdQ D Wf ν S C Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp hG1 hH1) (fun _ _ h => h.1.2.1.1)
      hdp
  patchRow (sub D Q.n) Wf (Q.hfull i) (fun _ _ h => h.1.2.1.1) CN
    (fun j _ h => hN j _ (Q.hit_H i j h) (Q.base_mem i j h))
    (secContrD (sub D Q.n) Wf I7 (Q.hAp i) (Q.hfull i)
      (ae_GdQ D Wf ν S C Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp hG1 hH1) hL hSm hfacts hdp Ln.Tm
          (max Cy₀ hs.choose).2 cy.2
      δy.2 ((le_max_left _ _).trans_lt Q.hBs) ((le_max_right _ _).trans_lt Q.hBs) (yBad I δy.1)
      (fun j l _ => (hY j l).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 (le_max_left _ _)) (Real.exp_pos _).le)))
      fun j l hl => (hs.choose_spec j l hl).mono fun _ h h1 h2 =>
        let ⟨z', h3, h4⟩ := h h1 h2
        ⟨z', fun k => (h3 k).trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.2 (le_max_right _ _)) (Real.exp_pos _).le), h4⟩)

include hG1 hH1 in
/-- **the exceptional null set of the partners** (tex 3687–3689): almost every point of the outer
sections is a point of the hit region.  So the partners off this null set hit the patch at a
complete visit with a genuine flag -/
theorem law_compl_hit (i : Fin Q.Kp) (j : ℕ) :
    outerLaw (stageMeas ν lab S) (rdQ D Wf Q.n j) (outQ D Wf ν C (HLn Gs Ln) Q.n (Q.Ap i) j)
      (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j)ᶜ = 0 := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl (sub D Q.n) Wf) j
  have hO := measurableSet_outQ D Wf ν C Q.n (measurableSet_HLn Gs Ln) (Q.hAp i) j
  have hH : MeasurableSet (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j) :=
    measurableSet_hitD (sub D Q.n) Wf (Q.hAp i)
    (measurableSet_GdQ D Wf ν S C Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp) j
  have h0 := ae_iff.1 (ae_GdQ D Wf ν S C Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp hG1 hH1 j)
  rw [outerLaw, Measure.restrict_apply hH.compl, Measure.map_apply hι (hH.compl.inter hO)]
  refine measure_mono_null (t := {ω | ω ∉ GdQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap j}) ?_ h0
  intro ω h
  show ω ∉ GdQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap j
  intro h3
  refine h.1 ?_
  have h2 : rdQ D Wf Q.n j ω ∈ hitD (sub D Q.n) Wf (Q.Ap i) (Gd0 D Wf ν C (HLn Gs Ln)) j := h.2
  refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, ?_⟩
  rw [toZero_earlyPt_hitD (sub D Q.n) Wf (Q.hfull i) j h2]
  exact h3

/-- **the inputs of Lemma 8.5 on the patches** (tex 2894–2900, 3224–3260) -/
noncomputable def branch (i : Fin Q.Kp) (qd : ℕ → unitAreaLocus A → ℝ) (Cq : ℝ) :
    PatchBranchPre (stageMeas ν lab S) W Bst (Q.layer.ιp i) (Q.layer.Hcp i)
      (fun j => PlaqueAtlasT.toZero (atl (sub D Q.n) Wf) j)
      (fun N j => (Q.layer.κc i N j).comap (Q.layer.ψp C i N j) (Q.layer.measurable_ψp C i N j))
      (Q.layer.Φp i) (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) Rs qd Cq j₀ where
  Outer := outQ D Wf ν C (HLn Gs Ln) Q.n (Q.Ap i)
  hO := measurableSet_outQ D Wf ν C Q.n (measurableSet_HLn Gs Ln) (Q.hAp i)
  hHO := hitQ_sub D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i
  𝒲 := ℝ × ℤ × ℕ
  ψ := fun _ j m => binQ D Wf C Q.n Q.pt j m
  hψ := fun _ j m => measurable_binQ D Wf C Q.n Q.hpt j m
  gl := glT D Wf Q.n
  hgl := measurable_glT D Wf Q.n
  hκ := fun N j => by
    have h := comap_cellKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j)
      (measurable_binQ D Wf C Q.n Q.hpt j) (fun _ _ => rfl) (Q.layer.measurable_ψp C i N j)
      fun _ _ => rfl
    refine Eq.trans ?_ (congrArg (fun K => Kernel.map K (glT D Wf Q.n)) h)
    exact Kernel.comap_map_comm _ (Q.layer.measurable_ψp C i N j) (measurable_glT D Wf Q.n)
  Φc := fun N j => PhiC D Wf Q.n Q.Φg i N j
  hΦc := measurable_PhiC D Wf Q.n Q.hΦg i
  Γ := fun _ y => (glT D Wf Q.n y.1, toZ D Wf Q.n y.1 y.2)
  hΓ := fun _ => ((measurable_glT D Wf Q.n).comp measurable_fst).prodMk (measurable_toZ D Wf Q.n)
  hΓι := fun j ω h => by
    have hg := ((atl (sub D Q.n) Wf).earlyPt_mem_iff j ω).1 (Q.hfull i h.2.1).1
    exact Prod.ext (glT_earlyPt D Wf Q.n j hg) (toZ_earlyPt D Wf Q.n j hg)
  hΦ := fun N j ω h a' => by
    have hg := ((atl (sub D Q.n) Wf).earlyPt_mem_iff j ω).1 (Q.hfull i h.2.1).1
    refine Prod.ext rfl ?_
    refine Eq.trans ?_ (toZ_fromZ D Wf Q.n a' _).symm
    exact congrArg (fun y => Q.Φg i N j (y, glT D Wf Q.n a'))
      (Prod.ext (glT_earlyPt D Wf Q.n j hg) (toZ_earlyPt D Wf Q.n j hg)).symm
  𝒯 := Unit
  C₁ := ((1 : ℕ) : ℝ≥0∞) * (Q.CT : ℝ≥0∞) ^ p
  hbranch := fun N j m hj => by
    have hGd0 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd0 D Wf ν C (HLn Gs Ln) j := fun j => by
      filter_upwards [hG1, hH1] with ω a b
      exact ⟨a, b j⟩
    have hf := flat_hitD (sub D Q.n) Wf (ν := ν) (S := S) I7 (Q.hAp i) (Q.hfull i) hGd0 hL hSm
      hfacts j
    exact (branch_of_expandsOn (PlaqueAtlasT.measurable_earlyPt (atl (sub D Q.n) Wf) j)
      (measurableSet_outQ D Wf ν C Q.n (measurableSet_HLn Gs Ln) (Q.hAp i) j) hf
        (measurable_binQ D Wf
          C Q.n Q.hpt j m)
      (Rs := {y | y ∈ hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j ∧
        PlaqueAtlasT.toZero (atl (sub D Q.n) Wf) j y ∈ Rs j ∧
        mjOf W Bst (patchHs (fun j => rdQ D Wf Q.n j) (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap
          i)) N
            j
          (PlaqueAtlasT.toZero (atl (sub D Q.n) Wf) j y) = m})
      (measurable_PhiC D Wf Q.n Q.hΦg i N j)
      ((Q.hexp i N j m hj).mono fun q h => ⟨h.1, fun x hx => h.2 x hx.1 hx.2.1 hx.2.2⟩)).mono
      fun q ⟨Dom, Φb, Im, h1, h2, h3, h4, h5⟩ =>
        ⟨Dom, Φb, Im, h1, h2, h3, h4, fun x a b c => h5 x ⟨a, b, c⟩⟩
  Nexc := fun _ j => (hitQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j)ᶜ
  hNexc := fun _ j => Q.law_compl_hit hG1 hH1 i j

/-- the exceptional null set is out of the hit regions (tex 3687–3689; field `hfib`) -/
theorem hitFibre (i : Fin Q.Kp) (qd : ℕ → unitAreaLocus A → ℝ) (Cq : ℝ) :
    (Q.branch I7 hL hSm hfacts hG1 hH1 i qd Cq).HitFibre := fun N j ω h => by
  have h1 : ω ∈ GdQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap j :=
    ((earlyPt_mem_hitD (sub D Q.n) Wf (Q.hfull i) j ω).1 h).2
  have h2 := mem_iInter.1 h1.2 i (hitQ_sub D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j h)
  have h3 := not_not.1 fun h3 => h2 (subset_toMeasurable _ _ h3)
  exact h3 (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j ω).1

/-- the bins of the patches refine those of the stage (field `href`) -/
theorem ref (i : Fin Q.Kp) (qd : ℕ → unitAreaLocus A → ℝ) (Cq : ℝ) (N j : ℕ) (m₁ m₂ : ℤ)
    (a a' : Lb D Wf Q.n) (hm : |m₂ - m₁| ≤ 1)
    (h : (Q.branch I7 hL hSm hfacts hG1 hH1 i qd Cq).ψ N j m₁ a' =
      (Q.branch I7 hL hSm hfacts hG1 hH1 i qd Cq).ψ N j m₁ a) :
    C.ψS N j m₂ (Q.layer.glp i a') = C.ψS N j m₂ (Q.layer.glp i a) :=
  ψS_of_binQ D Wf C Q.n Q.pt N j hm h

include hG1 hH1 in
/-- **the patches cover the sources read in the compact restriction** (field `hcovP`; tex 2952–2957,
3679–3680) -/
theorem cov (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) (j : ℕ) :
    ∀ᵐ ω ∂(stageMeas ν lab S), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
      ω ∈ ⋃ i, patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j := by
  have h1 : ∀ᵐ ω ∂ν, ω ∈ goodAt I.G j := by
    have h := measure_eq_zero_iff_ae_notMem.1 (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j)
    filter_upwards [h] with ω hω
    exact ((atl D Wf).earlyPt_mem_iff j ω).1 (not_not.1 hω).2
  filter_upwards [ae_stageMeas_of_ae ν h1, ae_GdQ D Wf ν S C Q.n Q.hpt (measurableSet_HLn Gs Ln)
    Q.hAp
      hG1 hH1 j]
    with ω hg hG hK
  obtain ⟨i, hi⟩ := mem_iUnion.1 (Q.hcov j ω hg hK)
  refine mem_iUnion.2 ⟨i, (earlyPt_mem_hitD (sub D Q.n) Wf (Q.hfull i) j ω).2 ⟨⟨?_, hg.2, ?_⟩, hG⟩⟩
  · exact (I.G.smul_mem_support_iff _ _).2 hg.1
  · have h2 : (atl (sub D Q.n) Wf).earlyPt j ω =
        (sub D Q.n).rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
    have h3 : (rdQ D Wf Q.n j ω).1.2 = ((sub D Q.n).rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).1 :=
      congrArg Prod.fst h2
    rw [h3] at hi
    exact hi

end DiscPatchIn

end Sat14Disc
end RationalBilliards
