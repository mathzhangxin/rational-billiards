/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.MessageCells
import RationalBilliards.Sec10_Mixed.PlanesOfSource

/-!
# The matching cells of the mixed stage

Paper, tex 4170-4179.  `mixDat`: the data of the matching rule (`Sat15Mix.CellDat`) at the
plaque labels of a stage; `measurable_mixDat`; `codeOf_skel`: the skeleton `mixSkel21` with these
cells satisfies `Sat15Mix.CodeOf`; `mixDat_Zb, mixDat_Zt`: the recorded coordinates are those of
the planes `D̃ + Q'`, `D̃` at a good source.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Mix

open StageChartsV2 StageForecastV3 StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6 Dynamics Moduli StratumCharts
  StageCodingV3 StageIncV3 StageLossV4 StratumSkel StratumDisc StratumDisc2 ExperimentCore
  DiscreteAssembly StratumExp Thm18 Thm18.StratumInputs StageTestsV4 StageGoodBlocks StageDiscV7
  StageMixRelV9 DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat9Mix Sat10Mix Sat11Mix
  Sat14Mix Sat10Inc GeomAtlas GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section Dat

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

open Classical in
/-- **the data of the matching rule of a mixed stage** (D, tex 4170-4179): `px` the coarse index
(patches, first-row cell), `αE` the coefficient `α` as a function of the visit, the ergodic label
and the larger coset, `UseFr` the case `ℓ > 0`; the second-row bin is recorded for `ℓ > 0` only,
the cell of `D̃` only if `Q' ≠ 0`; `ρb` the side of the bins, `cz, ct` the constants of the two
meshes in the units of the coordinates -/
noncomputable def mixDat (px : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ)
    (αE : ℕ → Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → ℝ) (UseFr : Prop) (ρb cz ct : ℝ) :
    CellDat (atl D Wf).𝒜 p K.d where
  px := px
  al := fun a => ofC D Wf Dl (αE a.1) a
  yv := fun a => rowCast I.G hd (labRow I.G (atl D Wf) a)
  Zb := fun a i => projM (FZ hd D Wf Dl Dq a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  Zt := fun a i => projM (Ft hd D Wf Dl Dq a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  bd := decide UseFr
  q := decide (dq - 1 ≠ 0)
  ρb := ρb
  cz := cz
  ct := ct

end Dat

section Meas

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Pc : CaseParam.PCoord I (Lbl I) dw dq) {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

lemma measurable_Ft : Measurable (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq)) := by
  have hmv := measurable_mvU (atl D Wf) (lbl := D.lbl) Pc hlq hd D.measurable_lbl (Bq := Bq)
  refine Measurable.of_eval_matrix _ fun r k => ?_
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Ft, mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_last]
    exact (measurable_pi_apply r).comp hmv
  · simp only [Ft, mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_castSucc]
    exact (measurable_coneMatK I.G (atl D Wf) hd).eval_matrix

lemma measurable_FZ : Measurable (FZ hd D Wf Pc.D (DmL Pc.D lq hlq Bq)) :=
  mfc (measurable_Ft D Wf Pc hlq Bq hd) (measurable_ZqF D Wf Pc hlq Bq hd)

/-- the cells of the messages are measurable -/
theorem measurable_mixDat {px : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ} (hpx : Measurable px)
    {αE : ℕ → Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → ℝ} (hα : ∀ j, Measurable (αE j))
    (UseFr : Prop) (ρb cz ct : ℝ) :
    Measurable (mixDat D Wf Pc.D (DmL Pc.D lq hlq Bq) hd px αE UseFr ρb cz ct).code := by
  refine CellDat.measurable_code _ hpx ?_ ?_ ?_ ?_
  · exact measurable_from_prod_countable_right fun j =>
      (measurable_ofC D Wf Pc (hα j)).comp measurable_prodMk_left
  · exact (measurable_rowCast I.G hd).comp (measurable_labRow I.G (atl D Wf))
  · exact measurable_pi_iff.2 fun i =>
      (measurable_projM.comp (measurable_FZ D Wf Pc hlq Bq hd)).eval_matrix
  · exact measurable_pi_iff.2 fun i =>
      (measurable_projM.comp (measurable_Ft D Wf Pc hlq Bq hd)).eval_matrix

end Meas

section Early

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (px : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ)
  (αE : ℕ → Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → ℝ) (UseFr : Prop) (ρb cz ct : ℝ)

/-- the recorded coordinates of `D̃ + Q'` -/
theorem mixDat_Zb {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) (i : Fin (K.d * K.d)) :
    (mixDat D Wf Dl Dq hd px αE UseFr ρb cz ct).Zb (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 i =
      projCoord rfl (Sat13Mix.dbS lab Dl Dq hd j ω) i := (projCoord_dbS hd h hp i).symm

/-- the recorded coordinates of `D̃` -/
theorem mixDat_Zt {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) (i : Fin (K.d * K.d)) :
    (mixDat D Wf Dl Dq hd px αE UseFr ρb cz ct).Zt (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 i =
      projCoord rfl (Sat13Mix.dtS lab Dl Dq hd j ω) i := (projCoord_dtS hd h hp i).symm

end Early

/-- **the skeleton of the mixed stage with the cells of the code** satisfies `CodeOf` -/
theorem codeOf_skel {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab} {hS : MeasurableSet S}
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst}
    {K : MixedConstants} {C : CellDat (atl D Wf).𝒜 p K.d}
    {hcell : ∀ _ _ : ℕ, ∀ _ : ℤ, Measurable C.code}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × MCode K.d → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) (fun _ _ _ => C.code) N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {hd : K.dc.d = I.G.V.dV} {Es : Set (unitAreaLocus A)}
    {hE : MeasurableSet Es} {d₀ : ℕ} {O : MixTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) d₀}
    {Tp : MixPar} {hOK : ∀ j, MeasurableSet {w | O.OK Tp j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {pm : ℕ} {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (StageMixedV6.W0 A) Bst
      (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) (fun _ _ _ => C.code)) lab pm
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    (hy : C.yv = fun a => rowCast I.G hd (labRow I.G (atl D Wf) a)) :
    CodeOf (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc (fun _ _ _ => C.code) hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) C Prod.snd
      (PlaqueAtlasT.earlyPt (atl D Wf)) where
  code := fun _ _ _ _ => rfl
  inj := fun N j ω N' j' ω' _ _ h => Prod.ext
    ((mj_W0 (stageCR (atl D Wf) ν hνM hνC lab S Rc) N j ω).trans
      (mj_W0 (stageCR (atl D Wf) ν hνM hνC lab S Rc) N' j' ω').symm) h
  time := fun _ _ => rfl
  row := fun N j ω hω => by
    rw [hy]
    exact congrArg (rowCast I.G hd) (MixRel22.labRow_earlyPt_of_good I.G (atl D Wf)
      (((atl D Wf).earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1
        (ret_mixSkel21 hω).1)))

end Sat15Mix
end RationalBilliards
