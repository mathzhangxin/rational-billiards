/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.MatchingCells
import RationalBilliards.Sec10_Mixed.EnlargedPlaqueLabels
import RationalBilliards.Sec08_Matching.PatchesByLabelsAndCubes
import RationalBilliards.Sec10_Mixed.GeneratorAndCoefficient
import RationalBilliards.Sec10_Mixed.SuccessorStageFacts

/-!
# The patches of a mixed stage, constructed from the enlarged plaques

From finitely many Borel sets of labels of full enlarged cubes: the patches with their matching
cells and the branches of Lemma 8.5 (`MixPatchIn.PB`, tex 2894–2900, 3224–3260, 4111–4132,
4170–4188), and the small mass of the sources hit by no patch (`MixPatchIn.hunc`, tex 2926–2933,
2954–2955).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open StageChartsV2 StageForecastV3 StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6 Dynamics Moduli StratumCharts
  StageCodingV3 StageIncV3 StageLossV4 StratumSkel StratumDisc StratumDisc2 ExperimentCore
  DiscreteAssembly StratumExp Thm18 Thm18.StratumInputs StageTestsV4 StageGoodBlocks StageDiscV7
  StageMixRelV9 DiscreteLoss PatchCharts DiscreteBuilder21 DiscreteBuilder24 MixRel21 Sat9Mix
  Sat10Mix Sat11Mix Sat14Mix Sat10Inc GeomAtlas GeomCoords CaseQFree CoordData Sat12Mix GeomCharts
  Sat10Inc.EnlIn Sat12Rel GeomPatches

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

instance stdBorelMix (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) : StandardBorelSpace (atl D Wf).𝒜 :=
  inferInstanceAs (StandardBorelSpace (Code I.G))

/-- **The good sources of a mixed stage and the facts of the enlarged planes** (all proved and
handed over by the clause: `Sat10Inc.label_at_visit`, `Sat10Inc.ae_enlFacts_mix`; tex 2457–2482,
4102–4124): `Gd` is Borel and conull in the stage, its points have the facts `SrcGood` at every
visit, the label of an earlier point is the transported label, the enlarged planes have section
volume (Lemmas 7.14, 7.16) at the labels of every visit -/
structure StageSrc (D : AtlasData I.G lab Wst p) (GD : GeomData I) (hlab : Measurable lab)
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (top : Prop) (ν : Measure (unitAreaLocus A))
    (S : Set (Measure (unitAreaLocus A))) (Gd : Set (unitAreaLocus A)) : Prop where
  hGdm : MeasurableSet Gd
  hGd1 : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Gd
  hGd2 : ∀ ω ∈ Gd, ∀ j : ℕ, ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j
  hvis : ∀ᵐ ω ∂ν, ∀ j : ℕ, lab (SL2.aSL (-(j : ℝ)) • ω) = bwd j (lab ω)
  hEF : ∀ (L : ℝ) (hL : 0 < L), ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
    EnlFacts (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
      (measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq) hL) (bwd j (lab ζ))

section Cells

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (GD : GeomData I) (hlab : Measurable lab)
  (Pc : CaseParam.PCoord I (Lbl I) dw dq) {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (UseFr : Prop) (ρb cz ct : ℝ)

/-- the reading by the enlarged plaques with the side `Lq` (D; tex 4117–4132, 4279) -/
noncomputable abbrev RdE {Lq : ℝ} (hLq : 0 < Lq) : CubeRead I.G (ELab I p) (p + 1) :=
  cubeReadE (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
    (measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq)

/-- the matching cell of a global plaque label (visit, sign and bin of `α`, row bin, cells of
`D̃ + Q'` and of `D̃`), without the coarse index (D; tex 4170–4179) -/
noncomputable def lcE (a : ℕ × (atl D Wf).𝒜) :
    (ℕ × (ℤ × Bool) × (Fin K.d → ℤ)) × (Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ) :=
  (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (fun _ => 0) (αS Pc lq) UseFr ρb cz ct).lcode a

/-- **the bins of the enlarged labels** (D; tex 2897–2899, 4170–4179): the code of the ergodic
label and the matching cell of the global plaque label -/
noncomputable def binE (a : ℕ × ELab I p) : ℝ × ℕ :=
  (D.LC.code (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a).2),
    Encodable.encode (lcE D Wf Pc hlq Bq hd UseFr ρb cz ct
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a)))

include GD in
lemma measurable_lcE : Measurable (lcE D Wf Pc hlq Bq hd UseFr ρb cz ct) := by
  refine CellDat.measurable_lcode _ ?_ ?_ ?_ ?_
  · exact measurable_from_prod_countable_right fun j =>
      (measurable_ofC D Wf Pc (measurable_αS Pc GD hlq j)).comp measurable_prodMk_left
  · exact (measurable_rowCast I.G hd).comp (measurable_labRow I.G (atl D Wf))
  · exact measurable_pi_iff.2 fun i =>
      (measurable_projM.comp (measurable_FZ D Wf Pc hlq Bq hd)).eval_matrix
  · exact measurable_pi_iff.2 fun i =>
      (measurable_projM.comp (measurable_Ft D Wf Pc hlq Bq hd)).eval_matrix

include GD in
lemma measurable_binE : Measurable (binE D Wf Pc hlq Bq hd UseFr ρb cz ct) := by
  have h := measurable_glE D Wf Pc hlq Bq GD
  refine (D.LC.hcode.comp (D.measurable_lbl.comp (measurable_snd.comp h))).prodMk ?_
  exact (Measurable.of_discrete (f := fun q : (ℕ × (ℤ × Bool) × (Fin K.d → ℤ)) ×
    (Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ) => Encodable.encode q)).comp
      ((measurable_lcE D Wf GD Pc hlq Bq hd UseFr ρb cz ct).comp h)

/-- the good sources at which the codes of the transported labels are those of the labels at the
earlier points -/
def GdV (Gd : Set (unitAreaLocus A)) : Set (unitAreaLocus A) :=
  Gd ∩ {ω | ∀ j : ℕ, D.LC.code (lab (SL2.aSL (-(j : ℝ)) • ω)) = D.LC.code (bwd j (lab ω))}

lemma measurable_bwd (j : ℕ) : Measurable (bwd (Z := unitAreaLocus A) j) :=
  Measure.measurable_map _ (measurable_aSL j)

include hlab in
lemma measurableSet_GdV {Gd : Set (unitAreaLocus A)} (h : MeasurableSet Gd) :
    MeasurableSet (GdV D Gd) := by
  have e : {ω : unitAreaLocus A | ∀ j : ℕ, D.LC.code (lab (SL2.aSL (-(j : ℝ)) • ω)) =
      D.LC.code (bwd j (lab ω))} = ⋂ j : ℕ, {ω | D.LC.code (lab (SL2.aSL (-(j : ℝ)) • ω)) =
        D.LC.code (bwd j (lab ω))} := by ext; simp
  refine h.inter ?_
  rw [e]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    (D.LC.hcode.comp (hlab.comp (measurable_aSL j))) (D.LC.hcode.comp ((measurable_bwd j).comp
        hlab))

variable {D GD hlab Pc hlq Bq} in
lemma StageSrc.ae_GdV {top : Prop} {ν : Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} {Gd : Set (unitAreaLocus A)}
    (H : StageSrc D GD hlab Pc lq hlq Bq top ν S Gd) (hSm : MeasurableSet S) :
    ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ GdV D Gd := by
  filter_upwards [ae_stageMeas_of_ae ν H.hGd1, ae_stageMeas_of_ae ν H.hvis,
    ae_stageMeas_lab_mem ν hlab hSm] with ω h1 h2 h3
  exact ⟨h1 h3, fun j => by rw [h2 j]⟩

end Cells

/-! ## The record -/

/-- **Data for the patches of a mixed stage**, see the head of the file.  `Rs j`: the retained
sources of the visit `j`; `j₀` the first visit -/
structure MixPatchIn (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (GD : GeomData I) (hlab : Measurable lab)
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (UseFr : Prop) (ρb cz ct : ℝ) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)] (Gd : Set (unitAreaLocus A))
    (Rs : ℕ → Set (unitAreaLocus A)) (j₀ : ℕ) where
  /-- (C) the side of the enlarged cubes (tex 2942–2950, 4279) -/
  Lq : ℝ
  /-- (C) a number -/
  hLq : 0 < Lq
  Kp : ℕ
  Ap : Fin Kp → Set (ELab I p)
  /-- (C) the patches: finitely many Borel sets of labels of enlarged cubes (tex 2943–2950, "earlier
  cubes … now on the enlarged sections", tex 4279) -/
  hAp : ∀ i, MeasurableSet (Ap i)
  /-- (C) "the entire closed cube has a fixed margin inside the chart" (tex 2947–2948), up to a null
  set of the cube -/
  hfull : ∀ i, Ap i ⊆ (RdE D GD hlab Pc hlq Bq hLq).full
  /-- (D) the finer part of the coarse index of the messages (first-row cell and patches of the
  experiment; tex 3597–3606, 4174–4175) -/
  px₀ : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ
  /-- (D) measurable choice -/
  hpx₀ : Measurable px₀
  N₀ : ℕ
  /-- (C) finitely many values (tex 4168) -/
  hN₀ : ∀ y, px₀ y < N₀
  /-- (D) **the corrected partner** (tex 4281–4288 with 3101–3146): the coordinates `(z, s)` of its
  earlier point in the enlarged section `D̃'` of its label, for a source and a partner label -/
  Φg : Fin Kp → ℕ → ℕ → unitAreaLocus A × (ℕ × (atl D Wf).𝒜) → Fin (p + 1) → ℝ
  /-- (D) -/
  hΦg : ∀ i N j, Measurable (Φg i N j)
  CT : ℝ≥0
  /-- (Lemma 8.5) **the projective section map expands on its branches, and the partner lies in the
  cube of its label** ("It is one-to-one, by the displayed inverse", tex 3224–3246; "the retained
  source domain", tex 3245, 4279–4288), for almost every matched pair of enlarged labels, on the
  retained sources; the cube coordinates of the partner are read by `czI`.  It replaces
  `PatchBranchPre.hbranch`: the change of variables and the constant `C_T^{p+1}` are proved -/
  hexp : ∀ i N j, j₀ ≤ j → ∀ m : ℤ, ∀ᵐ q ∂(lawP (RdE D GD hlab Pc hlq Bq hLq) ν (lab := lab) S
      (Ap i) (GdV D Gd) j ⊗ₘ matchKernel (lawP (RdE D GD hlab Pc hlq Bq hLq) ν (lab := lab) S
        (Ap i) (GdV D Gd) j) (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)
          m)),
    ExpandsOn {x | (q.1, x) ∈ hitP (RdE D GD hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j ∧
        zrP (RdE D GD hlab Pc hlq Bq hLq) j (q.1, x) ∈ Rs j}
      (fun x => czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
        (measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq) q.2.2
          (Φg i N j (zrP (RdE D GD hlab Pc hlq Bq hLq) j (q.1, x),
            glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2))) 1 CT ∧
    ∀ x, (q.1, x) ∈ hitP (RdE D GD hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD hlab Pc hlq Bq hLq) j (q.1, x) ∈ Rs j →
      czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
        (measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq) q.2.2
          (Φg i N j (zrP (RdE D GD hlab Pc hlq Bq hLq) j (q.1, x),
            glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2)) ∈ Icc (0 : Fin (p + 1) → ℝ) 1
  Cc : Set (unitAreaLocus A)
  /-- (C) "A finite family suffices on the retained compact sets" (tex 2954–2955): the labels of
  the enlarged cubes of the points of `Cc` lie in the patches -/
  hcov : ∀ x ∈ Cc, I.G.comp (I.G.sec x) ∈ I.G.completeC →
    ((RdE D GD hlab Pc hlq Bq hLq).r (I.G.sec x)).1 ∈ ⋃ i, Ap i
  εunc : ℝ≥0∞
  /-- The mean mass of the earlier points off `Cc` is within its share (Convention 8.1, tex
  2926–2933; `Sat10Inc.exists_regular_ret`) -/
  hCc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
    stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ Cc} ≤ N * εunc

namespace MixPatchIn

variable {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {UseFr : Prop} {ρb cz ct : ℝ} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  (Q : MixPatchIn D Wf GD hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀)

/-- the reading by the enlarged plaques of the patches -/
noncomputable abbrev R : CubeRead I.G (ELab I p) (p + 1) := RdE D GD hlab Pc hlq Bq Q.hLq

/-- the hit regions -/
noncomputable abbrev Hc (i : Fin Q.Kp) (j : ℕ) : Set ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) :=
  hitP Q.R ν (lab := lab) S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Q.Ap (GdV D Gd)
    i j

/-! ### The coarse index of the messages -/

/-- the label of the enlarged cube of the point of a plaque datum -/
noncomputable def labE (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) : ELab I p :=
  (Q.R.r ((atl D Wf).plaqueEv (y.1.2, y.2))).1

open Classical in
/-- the first patch that contains the enlarged cube of the point (`Kp` if there is none) -/
noncomputable def idx (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) : ℕ :=
  ∑ k : Fin Q.Kp, if ∀ i ≤ k, Q.labE y ∉ Q.Ap i then 1 else 0

/-- **the coarse index of the messages** (D; tex 3597–3606, 4174–4175): "the chart and frame
patches, including the choice among overlaps", and the finer index -/
noncomputable def px (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) : ℕ := Q.idx y * Q.N₀ + Q.px₀ y

lemma measurable_labE : Measurable Q.labE :=
  (Q.R.hr.comp ((atl D Wf).measurable_plaqueEv.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).fst

lemma measurable_px : Measurable Q.px := by
  classical
  refine (Measurable.mul_const ?_ _).add Q.hpx₀
  refine Finset.measurable_fun_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  have e : {y | ∀ i ≤ k, Q.labE y ∉ Q.Ap i} = ⋂ i, ⋂ _ : i ≤ k, (Q.labE ⁻¹' Q.Ap i)ᶜ := by
    ext; simp
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (Q.measurable_labE (Q.hAp i)).compl

lemma idx_le (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) : Q.idx y ≤ Q.Kp := by
  classical
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp)
  split_ifs <;> omega

/-- finitely many coarse indices (tex 4168) -/
theorem px_lt (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) : Q.px y < (Q.Kp + 1) * Q.N₀ := by
  have h1 := Q.idx_le y
  have h2 := Q.hN₀ y
  have h3 : Q.idx y * Q.N₀ ≤ Q.Kp * Q.N₀ := Nat.mul_le_mul_right _ h1
  rw [px, add_mul, one_mul]; omega

lemma px_div (y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) : Q.px y / Q.N₀ = Q.idx y := by
  have h2 := Q.hN₀ y
  rw [px, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]

lemma idx_eq {y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)} {i : Fin Q.Kp} (h : Q.labE y ∈ Q.Ap i)
    (h' : ∀ i' < i, Q.labE y ∉ Q.Ap i') : Q.idx y = i := by
  classical
  have h1 : ∀ k : Fin Q.Kp, (∀ i ≤ k, Q.labE y ∉ Q.Ap i) ↔ k < i := fun k =>
    ⟨fun hk => not_le.1 fun h2 => hk i h2 h, fun hk i' hi' => h' i' (hi'.trans_lt hk)⟩
  unfold idx
  simp only [h1]
  rw [Finset.sum_boole]
  have e : (Finset.univ.filter fun k : Fin Q.Kp => k < i) = Finset.Iio i := by ext; simp
  rw [e, Fin.card_Iio]; rfl

/-- the matching rule of the stage with the coarse index of the patches -/
noncomputable abbrev Cd : CellDat (atl D Wf).𝒜 p K.d :=
  mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) hd Q.px (αS Pc lq) UseFr ρb cz ct

/-! ### The hits -/

variable {top : Prop} {hSm : MeasurableSet S}
  (H : StageSrc D GD hlab Pc lq hlq Bq top ν S Gd)

/-- the hits of a patch -/
theorem mem_A {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A} :
    ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j ↔ SL2.aSL (-(j : ℝ)) • ω ∈ Q.R.hitS (Q.Ap i) ∧
      ω ∈ GdP Q.R ν (lab := lab) S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Q.Ap
        (GdV D Gd) j :=
  mem_hitP Q.R ν S _ Q.hfull i j ω

lemma rd_hit {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : SL2.aSL (-(j : ℝ)) • ω ∈ Q.R.hitS (Q.Ap i)) :
    (rdP Q.R (Q.Ap i) j ω).1 = (j, (Q.R.r (secAtJ I.G j ω)).1) := by
  rw [rdP, Q.R.rdS_of_hit h]; rfl

include H in
/-- the labels read over the good sources are genuine -/
theorem gen_out {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A} (hp : p = dw + 1)
    (h : rdP Q.R (Q.Ap i) j ω ∈ outP Q.R (Q.Ap i) (GdV D Gd) j) :
    (rdP Q.R (Q.Ap i) j ω).1 ∈ GenE D Wf Pc.D (DmL Pc.D lq hlq Bq) ∧
      ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j := by
  obtain ⟨h1, h2⟩ := (rdP_mem Q.R (Q.hfull i) j ω).1 h
  have h3 := H.hGd2 ω h2.1 j
  rw [Q.rd_hit h1]
  exact ⟨genE_src h3 hp, h3⟩

include H in
lemma src_hit {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j :=
  H.hGd2 ω (Q.mem_A.1 h).2.1.1 j

include H in
/-- the global label at a hit -/
lemma gl_hit (hp : p = dw + 1) {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (rdP Q.R (Q.Ap i) j ω).1 =
      (j, alC (D := D) (Q.R.r (secAtJ I.G j ω)).1) := by
  have h1 := (Q.gen_out H hp (hitP_sub Q.R ν S _ Q.Ap _ i j h)).1
  rw [glE_of h1, Q.rd_hit (Q.mem_A.1 h).1]; rfl

include H in
/-- **the global label at a hit is on the enlarged section of the source** (tex 4281–4288) -/
theorem hglS (hp : p = dw + 1) {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq)
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (rdP Q.R (Q.Ap i) j ω).1)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
  rw [Q.gl_hit H hp h]
  exact sameEnl_src (Q.src_hit H h) hp

/-- the origin of the cube of a label (tex 3470–3471) -/
noncomputable def X₀p (a : ℕ × ELab I p) : En K.d := toEn I.G hd (Q.R.org a.2)

/-- the directions of the cube of a label -/
noncomputable def Wrp (a : ℕ × ELab I p) (k : Fin (p + 1)) : En K.d := toEn I.G hd (Q.R.dirc a.2 k)

lemma measurable_toEn : Measurable (toEn I.G hd) :=
  (LinearMap.continuous_of_finiteDimensional (toEn I.G hd).toLinearMap).measurable

lemma hX₀p : Measurable Q.X₀p := measurable_toEn.comp (Q.R.measurable_org.comp measurable_snd)

lemma hWrp (k : Fin (p + 1)) : Measurable fun a => Q.Wrp a k :=
  measurable_toEn.comp ((Q.R.measurable_dirc k).comp measurable_snd)

/-- **the cube coordinate is a coordinate of the first row** (tex 2939–2945, 4279) -/
theorem hrowC {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    cubeRow (Q.X₀p (rdP Q.R (Q.Ap i) j ω).1) (Q.Wrp (rdP Q.R (Q.Ap i) j ω).1)
      (rdP Q.R (Q.Ap i) j ω).2 = WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω).1) := by
  refine Q.R.hrowC_fit hd (Q.hfull i) j ?_
  rw [Q.R.patchHs_rdS (Q.hfull i)]
  exact (Q.mem_A.1 h).1

include H in
/-- **the cube of a patch is a cube of the enlarged section** (tex 4111–4132) -/
theorem hspan (hp : p = dw + 1) {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    CubeAt D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (rdP Q.R (Q.Ap i) j ω).1)
      (Q.X₀p (rdP Q.R (Q.Ap i) j ω).1) (Q.Wrp (rdP Q.R (Q.Ap i) j ω).1) := by
  have h1 := Q.src_hit H h
  have h2 := cubeAt_src (D := D) (Wf := Wf) (hL := Q.hLq)
    (hme := measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq) hd h1 hp
  rw [Q.gl_hit H hp h, X₀p, Q.rd_hit (Q.mem_A.1 h).1]
  have hc : Q.R.cmp (Q.R.r (secAtJ I.G j ω)).1 ∈ I.G.completeC := by
    have e := Q.R.hcmp (secAtJ I.G j ω) h1.1.2
    rw [e]; exact h1.1.2
  have e1 : Q.R.org (Q.R.r (secAtJ I.G j ω)).1 = _ := Q.R.org_eq hc
  have e2 : (Q.Wrp (j, (Q.R.r (secAtJ I.G j ω)).1)) = fun k => toEn I.G hd
      (Q.R.wd (Q.R.r (secAtJ I.G j ω)).1 k) := by
    funext k; exact congrArg (toEn I.G hd) (Q.R.dirc_eq hc k)
  rw [e2]
  dsimp only
  rw [e1]
  exact h2

/-! ### The patch layer -/

/-- the marked point of the corrected partner is the canonical lift of its projection (D; tex
3224–3246: the partner lies on the sheet of the source) -/
def LiftP (i : Fin Q.Kp) (N j : ℕ) (y : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) : Prop :=
  D.cmpOf y.2.2 ∈ I.G.completeC ∧
    I.G.sec (I.G.pr (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2 (Q.Φg i N j y))) =
      evB D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2 (Q.Φg i N j y)

/-- the point of the corrected partner in the plaque data of the stage; a fixed value for labels on
no complete component and -/
noncomputable def Φp (i : Fin Q.Kp) (N j : ℕ) (y : unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) :
    (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) :=
  open Classical in
  if Q.LiftP i N j y then
    PlaqueAtlasT.earlyPt (atl D Wf) j (SL2.aSL (j : ℝ) •
      I.G.pr (evB D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2 (Q.Φg i N j y)))
  else ((0, D.out.1), 0)

lemma measurable_Φp (i : Fin Q.Kp) (N j : ℕ) : Measurable (Q.Φp i N j) := by
  classical
  have hq : Measurable fun y : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
      evB D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2 (Q.Φg i N j y) :=
    (measurable_evB D Wf Pc hlq Bq GD).comp (measurable_snd.prodMk (Q.hΦg i N j))
  refine Measurable.ite (((D.measurable_cmpOf.comp (measurable_snd.comp measurable_snd))
    I.G.measurableSet_completeC).inter (measurableSet_eq_fun (I.G.sec_meas.comp
      (I.G.pr_cont.measurable.comp hq)) hq)) ?_ measurable_const
  exact (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j).comp
    ((continuous_const_smul _).measurable.comp (I.G.pr_cont.measurable.comp hq))

/-! ### The matching cell at a hit -/

/-- the rank of a frame is that of its plane -/
lemma finrank_colS_frame {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix (Fin d) ι ℝ) :
    Module.finrank ℝ (colS F) + Module.finrank ℝ (LinearMap.ker F.mulVecLin) = Fintype.card ι := by
  have h3 : LinearMap.range F.mulVecLin =
      (colS F).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, mem_colS.2 ⟨c, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := mem_colS.1 hw
      exact ⟨c, rfl⟩
  have h5 := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
  rwa [h3, LinearEquiv.finrank_map_eq, Module.finrank_fintype_fun_eq_card] at h5

/-- a frame of the plane of an independent frame with the same number of columns is independent -/
lemma gram_of_colS {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {F F' : Matrix (Fin d) ι ℝ}
    (h : colS F = colS F') (hF' : IsUnit (F'.transpose * F').det) :
    IsUnit (F.transpose * F).det := by
  have h1 := finrank_colS_frame F
  have h2 := finrank_colS_frame F'
  have h3 : LinearMap.ker F'.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 (inj_of_gram_unit hF')
  rw [h3, finrank_bot, add_zero] at h2
  rw [h, h2] at h1
  have h4 : Module.finrank ℝ (LinearMap.ker F.mulVecLin) = 0 := by omega
  exact gram_unit (LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h4))

/-- frames of one plane have one projector -/
lemma projM_eq_colS {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {F F' : Matrix (Fin d) ι ℝ}
    (hF : IsUnit (F.transpose * F).det) (hF' : IsUnit (F'.transpose * F').det)
    (h : colS F = colS F') : projM F = projM F' := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have key : ∀ (V : Submodule ℝ (En d)) [V.HasOrthogonalProjection], V = colS F' → ∀ v,
      V.starProjection v = WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp v) := by
    rintro V _ rfl v; exact starProjection_colS hF' v
  have h1 := key _ h (WithLp.toLp 2 (Pi.single i 1))
  rw [starProjection_colS hF] at h1
  exact congrArg WithLp.ofLp h1

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- **two labels on one enlarged section have one matching cell** (tex 4170–4188, 4281–4288) -/
theorem lcE_same {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1)
    {b : ℕ × (atl D Wf).𝒜} (hj : b.1 = j)
    (hs : SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq) b (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) :
    lcE D Wf Pc hlq Bq hd UseFr ρb cz ct b =
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := sameLab hd h hp hs
  set a := (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  have hja : a.1 = j := rfl
  have hc := (labGeo_early (D := D) (Wf := Wf) h hp).2
  have eal : ofC D Wf Pc.D (αS Pc lq b.1) b = ofC D Wf Pc.D (αS Pc lq a.1) a := by
    rw [hj, hja]; exact h4 _
  have ey : labRow I.G (atl D Wf) b = labRow I.G (atl D Wf) a := hs.row hc
  have et : projM (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) b) =
      projM (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) := projM_eq_colS h1 (gram_Ft hd h hp) h2
  have eb : projM (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) b) =
      projM (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) := by
    have h5 : colS (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) b) =
        colS (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) := by
      rw [FZ, FZ, colS_fromCols, colS_fromCols, h2, h3]
    exact projM_eq_colS (gram_of_colS h5 (gram_FZ hd h hp)) (gram_FZ hd h hp) h5
  simp only [lcE, CellDat.lcode, CellDat.mb, CellDat.mt, mixDat]
  rw [eal, ey, et, eb, hj, hja]

include H in
/-- the matching cell of the global label at a hit is that of the source -/
theorem lcE_hit (hp : p = dw + 1) {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    lcE D Wf Pc hlq Bq hd UseFr ρb cz ct
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (rdP Q.R (Q.Ap i) j ω).1) =
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 :=
  lcE_same (Q.src_hit H h) hp (by rw [Q.gl_hit H hp h]) (Q.hglS H hp h)

include H in
/-- the bins of a hit are read from the visit, the label of the source and its cell -/
theorem binE_hit (hp : p = dw + 1) {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    binE D Wf Pc hlq Bq hd UseFr ρb cz ct (rdP Q.R (Q.Ap i) j ω).1 =
      (D.LC.code (bwd j (lab ω)), Encodable.encode
        (lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)) := by
  have h1 := Q.src_hit H h
  refine Prod.ext ?_ (congrArg Encodable.encode (Q.lcE_hit H hp h))
  have h2 := (Q.mem_A.1 h).2.1.2 j
  have h3 : D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (rdP Q.R (Q.Ap i) j ω).1).2 =
      lab (I.G.pr (secAtJ I.G j ω)) := by
    rw [Q.gl_hit H hp h]; exact lbl_alC _ h1.2.2.1
  have h4 : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω :=
    I.G.pr_sec _ (Q.mem_A.1 h).1.1
  show D.LC.code (D.lbl _) = _
  rw [h3, h4, h2]

/-- the first patch of a hit is read from the plaque datum of the source -/
theorem idx_hit {i : Fin Q.Kp} {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ goodAt I.G j)
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j)
    (h' : ∀ i' < i, ω ∉ patchHs (rdP Q.R (Q.Ap i')) (Q.Hc i') j) :
    Q.idx (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = i := by
  have h0 : Q.labE (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = (Q.R.r (secAtJ I.G j ω)).1 := by
    show (Q.R.r ((atl D Wf).plaqueEv ((atl D Wf).earlyPt j ω))).1 = _
    rw [(atl D Wf).plaqueEv_earlyPt hg]; rfl
  obtain ⟨h1, h2⟩ := Q.mem_A.1 h
  refine Q.idx_eq (by rw [h0]; exact h1.2.2) fun i' hi' hn => h' i' hi' (Q.mem_A.2 ⟨?_, h2⟩)
  rw [h0] at hn
  exact ⟨h1.1, h1.2.1, hn⟩

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- the matching integer at the zero depth is zero (`W_j = 0`; tex 4084–4086) -/
lemma mjOf_W0 (Bst : ℝ) (Hs : ℕ → Set (unitAreaLocus A)) (N j : ℕ) (ω : unitAreaLocus A) :
    mjOf (W0 A) Bst Hs N j ω = 0 := by simp [mjOf, matchIdx, W0]

variable {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}

/-- the decoding of the patch and its bin from the message (D; tex 3597–3606: "the chart and frame
patches, including the choice among overlaps", and the matching cell) -/
noncomputable def binP (j : ℕ) (ζ : unitAreaLocus A) (msg : ℤ × MCode K.d) :
    Option (Fin Q.Kp × (ℝ × ℤ × ℕ)) :=
  if h : msg.2.1.1 / Q.N₀ < Q.Kp then some (⟨msg.2.1.1 / Q.N₀, h⟩,
    (D.LC.code (bwd j (lab ζ)), 0, Encodable.encode ((msg.2.1.2, msg.2.2) :
      (ℕ × (ℤ × Bool) × (Fin K.d → ℤ)) × (Fin (K.d * K.d) → ℤ) × (Fin (K.d * K.d) → ℤ)))) else none

/-- **the patch layer of the messages and kernels** (tex 3680–3691, 4170–4188), constructed -/
noncomputable def M (hp : p = dw + 1) {Bst : ℝ}
    (Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Bst) :
    PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (W0 A) Bst (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) (fun _ _ _ => Q.Cd.code)) lab (p + 1)
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) where
  Kp := Q.Kp
  𝒜p := ℕ × ELab I p
  ιp := fun i j => rdP Q.R (Q.Ap i) j
  hιp := fun i j => measurable_rdP Q.R (Q.hAp i) j
  Hcp := Q.Hc
  hHcp := fun i j => measurableSet_hitP Q.R ν S _ Q.hAp (measurableSet_GdV D hlab H.hGdm) i j
  𝒲p := ℝ × ℤ × ℕ
  ψp := fun _ _ _ y => psiP (binE D Wf Pc hlq Bq hd UseFr ρb cz ct) y.1 y.2
  hψp := fun _ _ _ => measurable_from_prod_countable_right fun m =>
    measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) m
  κc := fun i _ j => (kcP Q.R ν (lab := lab) S (Q.Ap i) (GdV D Gd)
    (binE D Wf Pc hlq Bq hd UseFr ρb cz ct) j).map (glE D Wf Pc.D (DmL Pc.D lq hlq Bq))
  κcm := fun _ _ _ => Kernel.IsMarkovKernel.map _ (measurable_glE D Wf Pc hlq Bq GD)
  binP := fun _ j ζ msg => Q.binP j ζ msg
  hbinP := fun N j ζ i ω hl hH h h' => by
    have hg : ω ∈ goodAt I.G j := (Q.src_hit H h).1
    have e1 := Q.idx_hit hg h h'
    have e2 := Q.binE_hit H hp h
    have e3 : (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) (fun _ _ _ => Q.Cd.code) N j ω).2 =
      Q.Cd.code (PlaqueAtlasT.earlyPt (atl D Wf) j ω) := rfl
    have e4 : (Q.Cd.code (PlaqueAtlasT.earlyPt (atl D Wf) j ω)).1.1 / Q.N₀ = i :=
      (Q.px_div _).trans e1
    have h5 : (Q.Cd.code (PlaqueAtlasT.earlyPt (atl D Wf) j ω)).1.1 / Q.N₀ < Q.Kp := by
      rw [e4]; exact i.2
    unfold binP
    rw [e3, dite_eq_left h5]
    refine congrArg some (Prod.ext (Fin.ext e4) ?_)
    show _ = psiP _ (mjOf (W0 A) Bst _ N j ω) (rdP Q.R (Q.Ap i) j ω).1
    rw [mjOf_W0, psiP, e2, hl]
    rfl
  Φp := Q.Φp
  hΦp := Q.measurable_Φp

variable {Bst : ℝ} (Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Bst)

instance (hp : p = dw + 1) :
    StandardBorelSpace (Q.M (hνM := hνM) (hνC := hνC) H hp Rc).𝒜p :=
  inferInstanceAs (StandardBorelSpace (ℕ × ELab I p))

/-- **the kernel of a patch is the conditional outer label measure of its bin** (tex 3684–3689), the
labels read as global labels -/
theorem κp_eq (hp : p = dw + 1) (i : Fin Q.Kp) (N j : ℕ) :
    (Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j =
      (expKernel (lawP Q.R ν (lab := lab) S (Q.Ap i) (GdV D Gd) j)
        (psiP (binE D Wf Pc hlq Bq hd UseFr ρb cz ct))
          (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct))).map
        (glE D Wf Pc.D (DmL Pc.D lq hlq Bq)) := by
  have hf : Measurable fun y : ℤ × (ℕ × ELab I p) =>
      psiP (binE D Wf Pc hlq Bq hd UseFr ρb cz ct) y.1 y.2 :=
    measurable_from_prod_countable_right fun m =>
      measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) m
  have h := comap_cellKernel (lawP Q.R ν (lab := lab) S (Q.Ap i) (GdV D Gd) j)
    (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)) (fun _ _ => rfl) hf
      fun _ _ => rfl
  refine Eq.trans ?_ (congrArg (fun K => Kernel.map K (glE D Wf Pc.D (DmL Pc.D lq hlq Bq))) h)
  exact Kernel.comap_map_comm _ hf (measurable_glE D Wf Pc hlq Bq GD)

/-- almost sure statements for equal measures -/
lemma ae_of_meas_eq {Ω : Type*} [MeasurableSpace Ω] {m₁ m₂ : Measure Ω} (h : m₁ = m₂)
    {P : Ω → Prop} (h2 : ∀ᵐ a ∂m₂, P a) : ∀ᵐ a ∂m₁, P a := h ▸ h2

/-- **"Resample from the unweighted outer labels in these cells"** (tex 4184–4188): at every hit
almost every partner has the matching cell of the source -/
theorem hfib (hp : p = dw + 1) (i : Fin Q.Kp) (N j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j) :
    ∀ᵐ a ∂((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).v i N j ω)),
      Q.Cd.lcode a = Q.Cd.lcode (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
  have hgl := measurable_glE D Wf Pc hlq Bq GD
  have hlc := measurable_lcE D Wf GD Pc hlq Bq hd UseFr ρb cz ct
  refine ae_of_meas_eq ((DFunLike.congr_fun (Q.κp_eq H Rc hp i N j)
    (mjOf (W0 A) Bst (patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i)) N j ω, (rdP Q.R (Q.Ap i) j ω).1)).trans
      (Kernel.map_apply _ hgl _)) ?_
  have hm : MeasurableSet {a : ℕ × (atl D Wf).𝒜 | lcE D Wf Pc hlq Bq hd UseFr ρb cz ct a =
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1} :=
    hlc (measurableSet_singleton _)
  refine (ae_map_iff hgl.aemeasurable hm).2 ?_
  have h1 := fibre_hitP Q.R ν S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Q.hfull i j h
    (mjOf (W0 A) Bst (patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i)) N j ω)
  filter_upwards [h1] with a ha
  have h2 := Encodable.encode_injective (congrArg Prod.snd ha)
  exact h2.trans (Q.lcE_hit H hp h)

/-! ### Lemma 8.5 on the patches -/

include H in
/-- Lemma 7.4 for the enlarged labels of every visit (tex 2280–2305, 4117–4126) -/
theorem rect (I7 : Sec7Inputs I.G) :
    ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, RectS (liftC I.G (bwd j (lab ζ))) Q.R.r := by
  filter_upwards [H.hEF Q.Lq Q.hLq] with ζ h hζ j
  exact (h hζ j).rectS I7

include H in
/-- **given the label at a hit, the cube coordinate is uniform** (tex 2937–2945, 4279, 4291) -/
theorem hflatU (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S) (i : Fin Q.Kp)
    (j : ℕ) : FlatLaw ((stageMeas ν lab S).restrict (patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j))
      (fun ω => (rdP Q.R (Q.Ap i) j ω).1) (fun ω => (rdP Q.R (Q.Ap i) j ω).2) :=
  flat_hitP Q.R ν S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) hL hSm Q.hAp
    (measurableSet_GdV D hlab H.hGdm) Q.hfull (Q.rect H I7) (H.ae_GdV hSm) i j

/-- the corrected partner in the enlarged cube of its label (D) -/
noncomputable def Φc (i : Fin Q.Kp) (N j : ℕ)
    (y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p)) : Fin (p + 1) → ℝ :=
  czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq) (measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq)
    Q.hLq) y.2.2 (Q.Φg i N j (zrP Q.R j y.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2))

lemma measurable_Φc (i : Fin Q.Kp) (N j : ℕ) : Measurable (Q.Φc i N j) := by
  have h1 := measurable_czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
    (measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq) Q.hLq)
  have h2 : Measurable fun y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p) =>
      (zrP Q.R j y.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2) :=
    ((measurable_zrP Q.R j).comp measurable_fst).prodMk
      ((measurable_glE D Wf Pc hlq Bq GD).comp measurable_snd)
  have h3 : Measurable fun y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p) =>
      Q.Φg i N j (zrP Q.R j y.1, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) y.2) := (Q.hΦg i N j).comp h2
  have h4 : Measurable fun y : ((ℕ × ELab I p) × (Fin (p + 1) → ℝ)) × (ℕ × ELab I p) => y.2.2 :=
    measurable_snd.comp measurable_snd
  have h5 := h1.comp (h4.prodMk h3)
  unfold Φc
  exact h5

/-- the marked point of a point of a cube is the canonical lift of its projection -/
def LiftC (y : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) : Prop :=
  y.1 ∈ GenE D Wf Pc.D (DmL Pc.D lq hlq Bq) ∧
    I.G.sec (I.G.pr (Q.R.ev (y.1.2, y.2))) = Q.R.ev (y.1.2, y.2)

open Classical in
/-- the change of charts from a patch to the plaque data of the stage (G) -/
noncomputable def Γc (j : ℕ) (y : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) :
    (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) :=
  if Q.LiftC y then
    PlaqueAtlasT.earlyPt (atl D Wf) j (zrP Q.R j y) else ((0, D.out.1), 0)

lemma measurable_Γc (j : ℕ) : Measurable (Q.Γc j) := by
  classical
  have hq : Measurable fun y : (ℕ × ELab I p) × (Fin (p + 1) → ℝ) => Q.R.ev (y.1.2, y.2) :=
    Q.R.hev.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite ((measurable_fst (measurableSet_GenE D Wf Pc hlq Bq GD)).inter
      (measurableSet_eq_fun (I.G.sec_meas.comp (I.G.pr_cont.measurable.comp hq)) hq))
    ((PlaqueAtlasT.measurable_earlyPt (atl D Wf) j).comp (measurable_zrP Q.R j)) measurable_const

/-- **the inputs of Lemma 8.5 on the patches** (tex 2894–2900, 3224–3260, 4176–4188), constructed -/
noncomputable def PB (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hp : p = dw + 1) (i : Fin Q.Kp) :
    PatchBranchPre (stageMeas ν lab S) (W0 A) Bst
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).ιp i)
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).Hcp i) (fun j => zrP Q.R j)
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i)
      ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).Φp i)
      (stageCR (atl D Wf) ν hνM hνC lab S Rc).ι Rs (fun _ _ => 0) 0 j₀ where
  Outer := outP Q.R (Q.Ap i) (GdV D Gd)
  hO := measurableSet_outP Q.R (Q.hAp i) (measurableSet_GdV D hlab H.hGdm)
  hHO := hitP_sub Q.R ν S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Q.Ap (GdV D Gd) i
  𝒲 := ℝ × ℤ × ℕ
  ψ := fun _ _ m => psiP (binE D Wf Pc hlq Bq hd UseFr ρb cz ct) m
  hψ := fun _ _ m => measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) m
  gl := glE D Wf Pc.D (DmL Pc.D lq hlq Bq)
  hgl := measurable_glE D Wf Pc hlq Bq GD
  hκ := fun N j => Q.κp_eq H Rc hp i N j
  Φc := Q.Φc i
  hΦc := Q.measurable_Φc i
  Γ := Q.Γc
  hΓ := Q.measurable_Γc
  hΓι := fun j ω h => by
    have h1 := (Q.gen_out H hp h).1
    have h0 := ((rdP_mem Q.R (Q.hfull i) j ω).1 h).1
    have h2 : zrP Q.R j (rdP Q.R (Q.Ap i) j ω) = ω := zrP_rdP Q.R h0
    have h3 : Q.R.ev ((rdP Q.R (Q.Ap i) j ω).1.2, (rdP Q.R (Q.Ap i) j ω).2) =
        I.G.sec (SL2.aSL (-(j : ℝ)) • ω) := by
      have e : rdP Q.R (Q.Ap i) j ω = ((j, (Q.R.r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).1),
          (Q.R.r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).2) := by
        rw [rdP, Q.R.rdS_of_hit h0]
      rw [e]
      exact Q.R.ev_r _ h0.2.1
    have h4 : Q.LiftC (rdP Q.R (Q.Ap i) j ω) := ⟨h1, by rw [h3, I.G.pr_sec _ h0.1]⟩
    classical
    exact (ite_eq_left_of_eq_true _ _ (eq_true h4)).trans
      (congrArg (PlaqueAtlasT.earlyPt (atl D Wf) j) h2)
  hΦ := fun N j ω h a' => by
    have h2 : zrP Q.R j (rdP Q.R (Q.Ap i) j ω) = ω := zrP_rdP Q.R (Q.mem_A.1 h).1
    classical
    by_cases ha : a' ∈ GenE D Wf Pc.D (DmL Pc.D lq hlq Bq)
    · have h5 : Q.R.ev (a'.2, Q.Φc i N j (rdP Q.R (Q.Ap i) j ω, a')) =
          evB D Wf Pc.D (DmL Pc.D lq hlq Bq) (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a')
            (Q.Φg i N j (ω, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a')) := by
        have h3 := ev_eq_evB (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
          (measurable_eMix GD hlab Pc (DmL Pc.D lq hlq Bq) hlq) Q.hLq) ha
            (Q.Φc i N j (rdP Q.R (Q.Ap i) j ω, a'))
        refine Eq.trans h3 ?_
        rw [Φc, zcC_czI _ ha, h2, glE_of ha]
      have h6 : Q.LiftP i N j (ω, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a') ↔
          Q.LiftC (a', Q.Φc i N j (rdP Q.R (Q.Ap i) j ω, a')) := by
        refine and_congr (cmp_glE a') ?_
        exact Iff.of_eq (congrArg (fun q => I.G.sec (I.G.pr q) = q) h5.symm)
      by_cases hl : Q.LiftP i N j (ω, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a')
      · refine (ite_eq_left_of_eq_true _ _ (eq_true hl)).trans ?_
        refine Eq.trans ?_ (ite_eq_left_of_eq_true _ _ (eq_true (h6.1 hl))).symm
        exact congrArg (fun q => PlaqueAtlasT.earlyPt (atl D Wf) j (SL2.aSL (j : ℝ) • I.G.pr q))
          h5.symm
      · refine (ite_eq_right_of_eq_false _ _ (eq_false hl)).trans ?_
        exact (ite_eq_right_of_eq_false _ _ (eq_false fun hn => hl (h6.2 hn))).symm
    · refine (ite_eq_right_of_eq_false _ _ (eq_false fun hn => ha ((cmp_glE a').1 hn.1))).trans ?_
      exact (ite_eq_right_of_eq_false _ _ (eq_false fun hn => ha hn.1)).symm
  𝒯 := Unit
  C₁ := ((1 : ℕ) : ℝ≥0∞) * (Q.CT : ℝ≥0∞) ^ (p + 1)
  hbranch := fun N j m hj => by
    have hf := flat_outP Q.R ν S hL hSm (Q.hAp i) (Q.hfull i) (Q.rect H I7) (H.ae_GdV hSm) j
    exact (branch_of_expandsOn (measurable_rdP Q.R (Q.hAp i) j)
      (measurableSet_outP Q.R (Q.hAp i) (measurableSet_GdV D hlab H.hGdm) j) hf
      (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) m)
      (Rs := {y | y ∈ Q.Hc i j ∧ zrP Q.R j y ∈ Rs j}) (Q.measurable_Φc i N j)
      ((Q.hexp i N j hj m).mono fun q h => ⟨h.1, fun x hx => h.2 x hx.1 hx.2⟩)).mono
      fun q ⟨Dom, Φb, Im, h1, h2, h3, h4, h5⟩ =>
        ⟨Dom, Φb, Im, h1, h2, h3, h4, fun x a b _ => h5 x ⟨a, b⟩⟩
  Nexc := fun _ j => (Q.Hc i j)ᶜ
  hNexc := fun _ j => compl_hitP Q.R ν S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)
    Q.hAp (measurableSet_GdV D hlab H.hGdm) Q.hfull (H.ae_GdV hSm) i j

/-- the cube coordinate of a patch (tex 2939–2945, 4279) -/
noncomputable def cubeP (i : Fin Q.Kp) (j : ℕ) (ω : unitAreaLocus A) : Fin (p + 1) → ℝ :=
  (rdP Q.R (Q.Ap i) j ω).2

lemma measurable_cubeP (i : Fin Q.Kp) (j : ℕ) : Measurable (Q.cubeP i j) :=
  (measurable_rdP Q.R (Q.hAp i) j).snd

include H in
/-- **the mass hit by no patch** (tex 2926–2933, 2954–2955) -/
theorem hunc (hSm : MeasurableSet S) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
      stageMeas ν lab S (⋃ i, patchHs (rdP Q.R (Q.Ap i)) (Q.Hc i) j)ᶜ ≤ N * Q.εunc := by
  filter_upwards [Q.hCc] with N hN
  refine (Finset.sum_le_sum fun j _ => measure_mono_ae ?_).trans hN
  have h1 : ∀ᵐ ω ∂ν, ω ∈ goodAt I.G j := by
    have h := measure_eq_zero_iff_ae_notMem.1 (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j)
    filter_upwards [h] with ω hω
    exact ((atl D Wf).earlyPt_mem_iff j ω).1 (not_not.1 hω).2
  filter_upwards [ae_stageMeas_of_ae ν h1, ae_GdP Q.R ν S
    (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Q.hAp
      (measurableSet_GdV D hlab H.hGdm) (H.ae_GdV hSm) j] with ω hg hG h2 h3
  refine h2 ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (Q.hcov _ h3 hg.2)
  exact mem_iUnion.2 ⟨i, Q.mem_A.2 ⟨⟨(I.G.smul_mem_support_iff _ _).2 hg.1, hg.2, hi⟩, hG⟩⟩

end MixPatchIn

end Sat15Mix
end RationalBilliards
