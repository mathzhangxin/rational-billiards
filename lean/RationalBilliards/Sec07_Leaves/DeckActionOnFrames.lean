/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.CanonicalPlanesOfStages
import RationalBilliards.Sec07_Leaves.FlagsAndUnits

/-!
# The deck action on the frames of a stage

The deck maps carry the frames of the paper's coordinate data to frames of the same spaces, at
almost every centre (`ae_frameDeck_neg` for the negative stages); the direction of a stage in
section coordinates (`dirOf`); the relation of the leaves at a deck map (`LeafDeckAt`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

namespace Top34

/-! ## 1. The data's own direction -/

section DataDir

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ}

/-- **The stage direction of coordinate data, read in section coordinates**: the frame vector
`e` of the data at the base point `Φ_b(0)` of the component, read back by the measurable left
inverse `secInv` of the section matrix. -/
noncomputable def dirOf (D : I.CoordData dw dq) (b : I.G.Cmp) : Fin (I.G.V.dV - 1) → ℝ :=
  GeomCoords.secInv I b *ᵥ D.e (I.G.Φ b 0)

/-- **The frame of `W = span(y, A)` of coordinate data at a component**, read at `Φ_b(0)`. -/
noncomputable def frameW (D : I.CoordData dw dq) (b : I.G.Cmp) :
    Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ :=
  GeomCoords.Mw D (I.G.Φ b 0)

lemma measurable_dirOf (GD : GeomData I) (D : I.CoordData dw dq) : Measurable (dirOf D) :=
  StratumInputs.CoordData.measurable_mulVec_gen (GeomCoords.measurable_secInv GD)
    (D.measurable_e.comp (GD.jointΦ.comp (measurable_id.prodMk measurable_const)))

lemma measurable_frameW (GD : GeomData I) (D : I.CoordData dw dq) : Measurable (frameW D) :=
  (GeomCoords.measurable_Mw D).comp (GD.jointΦ.comp (measurable_id.prodMk measurable_const))

/-- **(D) The frame facts of coordinate data at a complete centre**: the sum (7.3) is direct
and `W⁺ = span(y, A, e, ι_Q Q)` is `Ω`-orthogonal to `y` ("All these parallel spaces are fixed
on the component, since we include `y`", tex 2470–2471: they lie in the fiber `y^⊥` of the
section coordinates). -/
def FrameFacts (D : I.CoordData dw dq) (p : I.G.Mt) : Prop :=
  I.G.comp p ∈ I.G.completeC →
    D.Full p ∧ ∀ c, I.G.V.Ωf (D.Z p *ᵥ c) (I.G.dev p).2 = 0

/-- the scalar coordinate vector of (7.3) -/
lemma Z_cz_e (D : I.CoordData dw dq) (p : I.G.Mt) : D.Z p *ᵥ GeomCoords.cz 1 0 0 = D.e p := by
  rw [GeomCoords.Z_cz, one_smul, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero]

/-- **The data's own direction at a complete centre with the frame facts**: it develops to the
frame vector `e_p`, its scalar coordinate is `1`, and `frameW` reads `W` exactly (`WFeq`). -/
lemma dirOf_spec (D : I.CoordData dw dq) {p : I.G.Mt} (hc : I.G.comp p ∈ I.G.completeC)
    (hF : FrameFacts D p) :
    I.G.secι (I.G.comp p) (dirOf D (I.G.comp p)) = D.e p ∧ D.csc (dirOf D) p = 1 ∧
      EquivStageClass.WFeq D (frameW D) p := by
  set b := I.G.comp p with hbdef
  have hb0 : I.G.comp (I.G.Φ b 0) = I.G.comp p := I.G.comp_Φ b hc 0
  have he0 : D.e (I.G.Φ b 0) = D.e p := D.const_e _ _ hb0
  have hy0 : (I.G.dev (I.G.Φ b 0)).2 = (I.G.dev p).2 := I.G.comp_fiber _ _ hb0
  have hsecY : I.G.secY b = (I.G.dev p).2 := by
    obtain ⟨-, -, -, hd⟩ := I.G.sec_spec hc
    rw [← hy0, hd 0]
  obtain ⟨hfull, hΩ⟩ := hF hc
  have heΩ : I.G.V.Ωf (D.e p) (I.G.secY b) = 0 := by
    rw [hsecY, ← Z_cz_e D p]; exact hΩ _
  have hsec : I.G.secι b (dirOf D b) = D.e p := by
    rw [dirOf, he0, ← GeomCoords.secMat_mulVec hc, GeomCoords.secMat_secInv hc heΩ]
  have hMw : GeomCoords.Mw D (I.G.Φ b 0) = GeomCoords.Mw D p := by
    unfold GeomCoords.Mw
    rw [hy0, D.const_A _ _ hb0]
  refine ⟨hsec, ?_, fun _ => ⟨hfull, fun c => ?_, ?_, ?_⟩⟩
  · unfold CoordData.csc
    rw [hsec, ← Z_cz_e D p, D.Lm_Z_mulVec hfull]
    rfl
  · rw [frameW, hMw, GeomCoords.Mw_mulVec_eq_Z, hsecY]
    exact hΩ _
  · rw [frameW, hMw]
    exact GeomCoords.isUnit_det_gram (GeomCoords.Mw_injective D hfull)
  · rw [frameW, hMw]

/-- **(1) The per-unit facts `UnitInputs` hold for the data's own direction**: it is measurable
(`GD.jointΦ`, `secInv`), its scalar coordinate is `1` a.e., `frameW` is a measurable frame of `W`
with `WFeq` a.e.  Hypotheses: `GD` (G); `hcompl` (Lemma 7.2 a.s.); `hF` (D: the frame facts a.e.).
-/
theorem unitInputs_dirOf (GD : GeomData I) (D : I.CoordData dw dq)
    (η : Measure (unitAreaLocus A))
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hF : ∀ᵐ p ∂(I.G.lift η), FrameFacts D p) :
    (∀ᵐ p ∂(I.G.lift η), D.csc (dirOf D) p = 1) ∧
      (∀ᵐ p ∂(I.G.lift η), EquivStageClass.WFeq D (frameW D) p) ∧
      UnitInputs I D η (dirOf D) ∧ I.LinkE D η (dirOf D) := by
  have hc : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η hcompl
  have h1 : ∀ᵐ p ∂(I.G.lift η), D.csc (dirOf D) p = 1 := by
    filter_upwards [hF, hc] with p hp hpc
    exact (dirOf_spec D hpc hp).2.1
  have h2 : ∀ᵐ p ∂(I.G.lift η), EquivStageClass.WFeq D (frameW D) p := by
    filter_upwards [hF] with p hp hpc
    exact (dirOf_spec D hpc hp).2.2 hpc
  refine ⟨h1, h2, ⟨measurable_dirOf GD D, aemeasurable_const.congr (h1.mono fun _ h => h.symm),
    ⟨dw + 1, frameW D, measurable_frameW GD D, h2⟩, ?_⟩, ?_⟩
  · filter_upwards [h1] with p hp _
    rw [hp]; exact one_ne_zero
  · filter_upwards [hF] with p hp hpc
    exact ⟨GeomCoords.cz 1 0 0, fun k => rfl, (dirOf_spec D hpc hp).1.trans (Z_cz_e D p).symm⟩

end DataDir
/-! ## 2. Lemma 7.16's conclusion does not depend on the direction -/

section Invariance

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ}

/-- **Lemma 7.16's conclusion does not depend on the direction (i)**: if the multiplier per
unit of one direction `e` vanishes a.e. and `e` is nondegenerate (`csc e ≠ 0`) at a.e. complete
centre, then the centered multiplier `Λc` of the data itself (along the scalar line of (7.3))
vanishes at a.e. complete centre.  (`Mup e = |csc e| · Λc`.) -/
theorem ae_Λc_eq_zero_of_Mmes (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (hcsc : AEMeasurable (D.csc e) (I.G.lift η))
    (hM : ∀ᵐ p ∂(I.G.lift η), D.Mmes η e hcsc p = 0)
    (hnd : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.csc e p ≠ 0) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.Λc η p = 0 := by
  filter_upwards [hM, D.ae_Mmes_eq η e hcsc, hnd] with p h1 h2 h3 hc
  rw [h2] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (abs_eq_zero.1 h) (h3 hc)
  · exact h

/-- **Lemma 7.16's conclusion does not depend on the direction (ii)**: where `Λc` vanishes at
a.e. complete centre and a.e. centre is complete, the multiplier per unit of *any* direction
`e'` vanishes a.e. -/
theorem ae_Mup_eq_zero_of_Λc (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (hΛ : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.Λc η p = 0)
    (hc : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (e' : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) :
    ∀ᵐ p ∂(I.G.lift η), D.Mup η e' p = 0 := by
  filter_upwards [hΛ, hc] with p h1 h2
  rw [CoordData.Mup, h1 h2, mul_zero]

/-- **Lemma 7.16, second half, for any direction linked to the data** (`CosetData`): from the
vanishing of `Λc` (`ae_Λc_eq_zero_of_Mmes`), for every direction `e'` with the stage link `LinkE`
(D) and good centres a.e., the larger-coset data with trivial multiplier along `e'`
(`cosetData_of_M`, `boxCosM_of_good` with `M = 0`). -/
theorem cosetData_of_Λc (D : I.CoordData dw dq) (I7 : Sec7Inputs I.G)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (e' : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (hlink : I.LinkE D η e')
    (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hΛ : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.Λc η p = 0)
    (hc : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC) :
    I.CosetData η e' {p | I.ScalC (D.zetaU η) p} :=
  I.cosetData_of_M I7 η e' _ (fun _ => 0)
    (I.boxCosM_of_good D I7 η e' hlink hgood _
      ((ae_Mup_eq_zero_of_Λc D η hΛ hc e').mono fun _ h => h.symm))
    (ae_of_all _ fun _ => rfl)

end Invariance

/-! ## 2'. The frame facts of the paper's data -/

section Frames

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The frame facts of the paper's positive data** (`CanonPlanes.ae_frame_posQ`: directness,
`K` the radical of `Ω`, `y ∈ (ℝy + Ê_{ℓ+1})^{⊥_Ω}`). -/
theorem ae_frameFacts_pos {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} (hs : Module.finrank ℝ (I.relStab η) = s)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), FrameFacts D p := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  filter_upwards [CanonPlanes.ae_frame_posQ FI Fl Kc Γm Γp hℓ hs
    (CaseQFree.posDataQ_of_posData FI Fl Kc Γm Γp hs hD) hbase] with p hp _
  exact ⟨hp.1, hp.2.1⟩

/-- **The frame facts of the paper's negative data**: directness (`ae_full_neg`); `A` frames
`(ℝy + Ê_k)^{⊥_Ω}` and `e ∈ (ℝy + Ê_{k-1})^{⊥_Ω}`, both `Ω`-orthogonal to `y` since `y` lies in
`ℝy + Ê_j` (`WnegF_spec`); `Q = 0`. -/
theorem ae_frameFacts_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} {D : I.CoordData (I.dwn k) 0}
    (hD : I.NegData FI Kc Γm Γp Fl k η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), FrameFacts D p := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [I.ae_full_neg FI Fl Kc Γm Γp hk1 hkn hD hbase, hD, hbase] with p hfull hp hpb _
  obtain ⟨⟨hA1, -, -, he1, -⟩, -⟩ := hp
  refine ⟨hfull, fun c => ?_⟩
  have hd := I.le_dV_of_neg hkn p
  have hk' : k ≤ I.G.V.N - 2 := by omega
  have hk'' : k - 1 ≤ I.G.V.N - 2 := by omega
  have hm1 : I.dwn k + 1 + (k + 1) = I.G.V.dV := by unfold dwn; omega
  have hm2 : I.dwn k + 2 + (k - 1 + 1) = I.G.V.dV := by unfold dwn; omega
  have hW1 := (I.WnegF_spec FI Fl hk' hm1 hpb.1).1
  have hW2 := (I.WnegF_spec FI Fl hk'' hm2 hpb.1).1
  have hy : ∀ j, (I.G.dev p).2 ∈ LinearMap.range (I.relPl FI Fl j p).mulVecLin := fun j =>
    ⟨Fin.snoc 0 1, by
      change I.relPl FI Fl j p *ᵥ _ = _
      rw [relPl, CD2.snocCol_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
      rw [show (fun i : Fin j => (0 : Fin j → ℝ) i) = 0 from rfl, Matrix.mulVec_zero, zero_add]⟩
  have hA : ∀ v, I.G.V.Ωf (D.A p *ᵥ v) (I.G.dev p).2 = 0 := fun v => by
    have h := hA1 v
    rw [hW1] at h
    exact h _ (hy k)
  have he : I.G.V.Ωf (D.e p) (I.G.dev p).2 = 0 := by
    rw [hW2] at he1
    exact he1 _ (hy (k - 1))
  have hQ : D.ιQ *ᵥ (fun j => c (Sum.inr (Sum.inr j))) = 0 := by
    rw [Subsingleton.elim (fun j => c (Sum.inr (Sum.inr j))) 0, Matrix.mulVec_zero]
  rw [CoordData.Z_mulVec, hQ, add_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, I.G.V.Ωf_self, hA,
    he, smul_eq_mul, mul_zero, add_zero]

end Frames
/-! ## 2''. Lemma 7.16 per unit with the data's own direction -/

section PerUnitCanon

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **Lemma 7.16, second half, for almost every label, per unit, with the data's own direction**
(tex 2629–2657, 2636, 2650–2651). The per-unit argument (`EquivStageClass.ae_Mmes_eq_zero_perUnit`)
is run with the measurable direction `dirOf (DF η)` (the frame vector of the data,
`unitInputs_dirOf`), which gives `Λc = 0` at a.e. complete centre (`ae_Λc_eq_zero_of_Mmes`); this
conclusion is a property of the data, not of the direction, so it yields `CosetData` along the
stage direction `eF η` of the closing argument, whatever its representative (`cosetData_of_Λc`). Of
the frames only the facts `FrameFacts` of the data are used, almost everywhere. (D: directness of
(7.3) and `W⁺ ⊂ y^⊥`, proved for the paper's data by `ae_frameFacts_pos`/`_neg`). -/
theorem ae_cosetData_canon [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G)
    (GD : GeomData I) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlab : IsLabelling ν lab)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hyν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good) (Ex : Measure (unitAreaLocus A) → Prop) {dw dq : ℕ}
    (DF : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (eF : Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hD : ∀ᵐ z ∂ν, Ex (lab z) → (∀ᵐ p ∂(I.G.lift (lab z)), FrameFacts (DF (lab z)) p) ∧
      (∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift (lab z)), p ∈ (DF (lab z)).GsetU (lab z) →
        DeckFrameAt (DF (lab z)) (lab z) γ p) ∧
      I.LinkE (DF (lab z)) (lab z) (eF (lab z)) ∧
      (∀ᵐ p ∂(I.G.lift (lab z)), (DF (lab z)).Good (lab z) p) ∧
      I.CaseAt (I.ScalC ((DF (lab z)).zetaU (lab z))) (lab z)) :
    ∀ᵐ z ∂ν, Ex (lab z) →
      I.CosetData (lab z) (eF (lab z)) {p | I.ScalC ((DF (lab z)).zetaU (lab z)) p} := by
  have hbind := eq_bind_of_isLabel ν hU lab hlab.2
  have hy := ae_ae_of_bind ν lab hlab.1 hbind hyν
  have hc := ae_ae_of_bind ν lab hlab.1 hbind hcomplν
  have hgo := ae_ae_of_bind ν lab hlab.1 hbind hgoodν
  filter_upwards [hD, hy, hc, hgo, hlab.2,
    ae_label_subseq_tight hg hκ 𝔐 x₀ ν hU lab hlab hheight]
    with z hzD hzy hzc hzg hzl ⟨φ, hφ, hφt⟩ hEx
  have := hzl.1
  obtain ⟨hF, hfd, hlE, hGd, hcase⟩ := hzD hEx
  obtain ⟨hcsc1, hW, ⟨-, hcsc, -, hnd⟩, hlD⟩ := unitInputs_dirOf GD (DF (lab z)) (lab z) hzc hF
  have hfd' : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC →
      I.G.comp (γ • p) ∈ I.G.completeC → ∃ lam : ℝ, lam ≠ 0 ∧
        ShortDirBoxes.FrameDeck (DF (lab z)) p γ lam ∧
        ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
          (DF (lab z)).θc (lab z) (γ • p) =
            r • ((DF (lab z)).θc (lab z) p).map (fun w => (N₁ w.1 + N₂ w.2, dilS lam w.2)) := by
    intro γ
    filter_upwards [hfd γ, (DF (lab z)).ae_mem_GsetU (lab z) hGd] with p hp hpG _ _
    obtain ⟨lam, hlam, hfr, r, N₁, N₂, -, -, hθ⟩ := hp hpG
    exact ⟨lam, hlam, hfr, r, N₁, N₂, hθ⟩
  have hM := EquivStageClass.ae_Mmes_eq_zero_perUnit GD (DF (lab z)) (measurable_frameW GD _)
    (measurable_dirOf GD _) hcsc I7 hcase hzc φ hφ hφt hzy hzg hlD hGd hW hnd hfd'
  exact cosetData_of_Λc (DF (lab z)) I7 (lab z) (eF (lab z)) hlE hGd
    (ae_Λc_eq_zero_of_Mmes _ _ _ hcsc hM hnd) (I.ae_lift_of_ae (lab z) hzc)

end PerUnitCanon
/-! ## 3. `FrameDeck` for the paper's data -/

section FrameDeckProof

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ}

open Module

/-- a matrix family carried by `ρ_γ` column by column has its range carried by `ρ_γ` -/
lemma map_range_of_deck {n : ℕ} (γ : I.G.Γ) (M M' : Matrix (Fin I.G.V.dV) (Fin n) ℝ)
    (h : ∀ c, M' *ᵥ c = I.G.ρ γ (M *ᵥ c)) :
    (LinearMap.range M.mulVecLin).map (I.G.ρ γ).toLinearMap = LinearMap.range M'.mulVecLin := by
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, h c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, (h c).symm⟩

/-- the `Ω`-orthogonal is carried by the deck matrices (`ρ_symp`) -/
lemma map_omegaPerp (γ : I.G.Γ) (U : Submodule ℝ (Fin I.G.V.dV → ℝ)) :
    (I.omegaPerp U).map (I.G.ρ γ).toLinearMap = I.omegaPerp (U.map (I.G.ρ γ).toLinearMap) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩ f ⟨u, hu, rfl⟩
    change I.G.V.Ωf (I.G.ρ γ w) (I.G.ρ γ u) = 0
    rw [I.G.ρ_symp]
    exact hw u hu
  · intro hv
    refine ⟨(I.G.ρ γ).symm v, fun u hu => ?_, by simp⟩
    have h := hv (I.G.ρ γ u) ⟨u, hu, rfl⟩
    rw [← (I.G.ρ γ).apply_symm_apply v, I.G.ρ_symp] at h
    exact h

/-- **The planes of a stage at a centre** (D): the coordinate frame `(y, A)` lies in a plane `R`
of dimension at most `dim W`, `R ⊂ R'` with `dim R' ≤ dim W + 1`, and `e ∈ R' \ R`; the sum
(7.3) is direct. -/
def PlaneFacts (D : I.CoordData dw dq) (R R' : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ))
    (q : I.G.Mt) : Prop :=
  D.Full q ∧ (I.G.dev q).2 ∈ R q ∧ (∀ v, D.A q *ᵥ v ∈ R q) ∧ finrank ℝ (R q) ≤ dw + 1 ∧
    R q ≤ R' q ∧ D.e q ∈ R' q ∧ D.e q ∉ R q ∧ finrank ℝ (R' q) ≤ dw + 2

/-- under `PlaneFacts`, `W = span(y, A) = R` and `W⁺ = W + ℝ e = R'` (dimension count) -/
lemma planes_eq {D : I.CoordData dw dq} {R R' : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ)}
    {q : I.G.Mt} (h : PlaneFacts D R R' q) :
    LinearMap.range (GeomCoords.Mw D q).mulVecLin = R q ∧
      R' q = LinearMap.range (GeomCoords.Mw D q).mulVecLin ⊔ Submodule.span ℝ {D.e q} := by
  obtain ⟨hfull, hy, hA, hdR, hRR, heR', heR, hdR'⟩ := h
  have hle : LinearMap.range (GeomCoords.Mw D q).mulVecLin ≤ R q := by
    rintro _ ⟨u, rfl⟩
    change GeomCoords.Mw D q *ᵥ u ∈ R q
    rw [GeomCoords.Mw_mulVec]
    exact (R q).add_mem ((R q).smul_mem _ hy) (hA _)
  have hfr : finrank ℝ (LinearMap.range (GeomCoords.Mw D q).mulVecLin) = dw + 1 := by
    rw [LinearMap.finrank_range_of_inj (GeomCoords.Mw_injective D hfull), finrank_fin_fun]
  have h1 := Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨h1, ?_⟩
  have he0 : D.e q ≠ 0 := fun h0 => heR (h0 ▸ (R q).zero_mem)
  have hle2 : LinearMap.range (GeomCoords.Mw D q).mulVecLin ⊔ Submodule.span ℝ {D.e q} ≤ R' q :=
    sup_le (h1 ▸ hRR) (Submodule.span_le.2 (Set.singleton_subset_iff.2 heR'))
  have hinf : LinearMap.range (GeomCoords.Mw D q).mulVecLin ⊓ Submodule.span ℝ {D.e q} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' he0).2 (h1 ▸ heR))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (GeomCoords.Mw D q).mulVecLin) (Submodule.span ℝ {D.e q})
  rw [hinf, finrank_bot, finrank_span_singleton he0, hfr] at hsum
  exact (Submodule.eq_of_le_of_finrank_le hle2 (by omega)).symm

/-- **`FrameDeck` from deck-equivariant planes** (linear algebra, `frameDeck_of_subspaces`): if
the planes `R ⊂ R'` of the stage are carried by `ρ_γ` from `p` to `γ p` and `PlaneFacts` holds at
`p` and at `γ p`, the frames are deck related with a unit `λ ≠ 0`. -/
theorem frameDeck_of_planes (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ}
    {R R' : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ)} (hp : PlaneFacts D R R' p)
    (hq : PlaneFacts D R R' (γ • p)) (hd : (R p).map (I.G.ρ γ).toLinearMap = R (γ • p))
    (hd' : (R' p).map (I.G.ρ γ).toLinearMap = R' (γ • p)) :
    ∃ lam : ℝ, lam ≠ 0 ∧ ShortDirBoxes.FrameDeck D p γ lam := by
  obtain ⟨hp1, hp2⟩ := planes_eq hp
  obtain ⟨hq1, hq2⟩ := planes_eq hq
  refine ShortDirBoxes.frameDeck_of_subspaces D (by rw [hp1, hq1, hd]) ?_ (hp1 ▸ hp.2.2.2.2.2.2.1)
  rw [← hq2, ← hd']
  exact Submodule.mem_map_of_mem hp.2.2.2.2.2.1

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The lifted flags are deck equivariant** (G: `dev_deck`; `γ_{γp} = γ γ_p`, `repElt_deck`):
`Ê_j(γ p) = ρ_γ Ê_j(p)` over the good locus. -/
lemma ptLift_deck (j : ℕ) (γ : I.G.Γ) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    (u : Fin j → ℝ) : I.ptLift FI Fl j (γ • p) *ᵥ u = I.G.ρ γ (I.ptLift FI Fl j p *ᵥ u) := by
  rw [I.ptLift_mulVec, I.ptLift_mulVec, I.G.pr_deck, I.G.repElt_deck γ hp, map_mul,
    mul_apply_eq_comp]

/-- the relative planes `ℝy + Ê_j` are deck equivariant -/
lemma relPl_deck (j : ℕ) (γ : I.G.Γ) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    (c : Fin (j + 1) → ℝ) : I.relPl FI Fl j (γ • p) *ᵥ c = I.G.ρ γ (I.relPl FI Fl j p *ᵥ c) := by
  rw [relPl, relPl, CD2.snocCol_mulVec, CD2.snocCol_mulVec, map_add, map_smul,
    ptLift_deck FI Fl j γ hp, I.G.dev_deck]

/-- the positive stage frames `[S(η) | Ê_j | y]` are deck equivariant (`S(η) ⊂ K` is fixed,
`ρ_K`) -/
lemma WposF_deck {η : Measure (unitAreaLocus A)} {s : ℕ}
    (hs : finrank ℝ (I.relStab η) = s) (j : ℕ) (γ : I.G.Γ) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) (c : Fin (s + j + 1) → ℝ) :
    I.WposF FI Fl η s j (γ • p) *ᵥ c = I.G.ρ γ (I.WposF FI Fl η s j p *ᵥ c) := by
  rw [I.WposF_mulVec, I.WposF_mulVec, map_add, relPl_deck FI Fl j γ hp]
  congr 1
  refine (I.G.ρ_K γ _ (I.relStab_le_K η ?_)).symm
  rw [← I.range_Sfr hs]
  exact ⟨_, rfl⟩

/-- **(2) Deck equivariance of the frames of the paper's positive data** (`FrameDeck`, Lemma 5.7
and the deck equivariance of the lifted flag, tex 2470–2471, 2623): for `PosData` data, at almost
every centre the deck matrix carries `W(p) = span(y, A)` onto `W(γp)` and `e_p` into
`W(γp) + ℝ e_{γp}`, with a unit `λ ≠ 0`.  The planes are `W_ℓ = range [S | Ê_ℓ | y]` and `W_{ℓ+1}`;
`PlaneFacts` comes from `CoordProps`, directness (`ae_full_pos`) and the nesting at good base
points (`range_relPl_le`); the centres `γ p` are handled by deck invariance of the counting lift
(`ae_deck_of_ae`).  Hypotheses: `hℓ, hs` (D: the stage); `hD` (D: the paper's data); `hbase` (good
nested base points). -/
theorem ae_frameDeck_pos {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)}
    (hs : finrank ℝ (I.relStab η) = s) {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ ShortDirBoxes.FrameDeck D p γ lam := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hfull := I.ae_full_pos FI Fl Kc Γm Γp hℓ hs hD hbase
  set R : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ) :=
    fun q => LinearMap.range (I.WposF FI Fl η s ℓ q).mulVecLin with hRdef
  set R' : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ) :=
    fun q => LinearMap.range (I.WposF FI Fl η s (ℓ + 1) q).mulVecLin with hR'def
  have hPF : ∀ q, D.Full q → I.BaseGood FI Fl (I.G.pr q) →
      ((∀ v, D.A q *ᵥ v ∈ LinearMap.range (I.WposF FI Fl η s ℓ q).mulVecLin) ∧
        Function.Injective (D.A q).mulVec ∧ (∀ v, (I.G.dev q).2 ⬝ᵥ (D.A q *ᵥ v) = 0) ∧
        D.e q ∈ LinearMap.range (I.WposF FI Fl η s (ℓ + 1) q).mulVecLin ∧
        D.e q ∉ LinearMap.range (I.WposF FI Fl η s ℓ q).mulVecLin) →
      PlaneFacts D R R' q := by
    rintro q hf hb ⟨hA1, -, -, he1, he2⟩
    refine ⟨hf, ⟨Fin.snoc 0 1, ?_⟩, hA1, ?_, ?_, he1, he2, ?_⟩
    · change I.WposF FI Fl η s ℓ q *ᵥ _ = _
      rw [WposF, CD2.snocCol_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
      rw [show (fun i : Fin (s + ℓ) => (0 : Fin (s + ℓ) → ℝ) i) = 0 from rfl,
        Matrix.mulVec_zero, zero_add]
    · exact (LinearMap.finrank_range_le _).trans (by rw [finrank_fin_fun])
    · show LinearMap.range (I.WposF FI Fl η s ℓ q).mulVecLin ≤
        LinearMap.range (I.WposF FI Fl η s (ℓ + 1) q).mulVecLin
      rw [I.range_WposF FI Fl hs, I.range_WposF FI Fl hs]
      exact sup_le_sup_left (I.range_relPl_le FI Fl hb.2.1 hℓ) _
    · exact (LinearMap.finrank_range_le _).trans (by rw [finrank_fin_fun]; omega)
  filter_upwards [hfull, I.ae_deck_of_ae η γ hfull, hD.2, I.ae_deck_of_ae η γ hD.2, hbase]
    with p h1 h1' h2 h2' hb
  have hb' : I.BaseGood FI Fl (I.G.pr (γ • p)) := by rw [I.G.pr_deck]; exact hb
  exact frameDeck_of_planes D (hPF p h1 hb h2.1) (hPF _ h1' hb' h2'.1)
    (map_range_of_deck γ _ _ (WposF_deck FI Fl hs ℓ γ hb.1))
    (map_range_of_deck γ _ _ (WposF_deck FI Fl hs (ℓ + 1) γ hb.1))

/-- **(2) Deck equivariance of the frames of the paper's negative data** (as
`ae_frameDeck_pos`; planes `(ℝy + Ê_k)^{⊥_Ω} ⊂ (ℝy + Ê_{k-1})^{⊥_Ω}`, carried by `ρ_γ` since
`ρ_γ` preserves `Ω` and the lifted flags, `map_omegaPerp`, `relPl_deck`). -/
theorem ae_frameDeck_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} {D : I.CoordData (I.dwn k) 0}
    (hD : I.NegData FI Kc Γm Γp Fl k η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ ShortDirBoxes.FrameDeck D p γ lam := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hfull := I.ae_full_neg FI Fl Kc Γm Γp hk1 hkn hD hbase
  have hk' : k ≤ I.G.V.N - 2 := by omega
  have hk'' : k - 1 ≤ I.G.V.N - 2 := by omega
  have hspec : ∀ q, I.G.pr q ∈ I.G.good →
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) ∧
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl (k - 1) q).mulVecLin) := fun q hq => by
    have hd := I.le_dV_of_neg hkn q
    have hm1 : I.dwn k + 1 + (k + 1) = I.G.V.dV := by unfold dwn; omega
    have hm2 : I.dwn k + 2 + (k - 1 + 1) = I.G.V.dV := by unfold dwn; omega
    exact ⟨(I.WnegF_spec FI Fl hk' hm1 hq).1, (I.WnegF_spec FI Fl hk'' hm2 hq).1⟩
  set R : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ) :=
    fun q => LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin with hRdef
  set R' : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ) :=
    fun q => LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin with hR'def
  have hPF : ∀ q, D.Full q → I.BaseGood FI Fl (I.G.pr q) →
      ((∀ v, D.A q *ᵥ v ∈ LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin) ∧
        Function.Injective (D.A q).mulVec ∧ (∀ v, (I.G.dev q).2 ⬝ᵥ (D.A q *ᵥ v) = 0) ∧
        D.e q ∈ LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin ∧
        D.e q ∉ LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin) →
      PlaneFacts D R R' q := by
    rintro q hf hb ⟨hA1, -, -, he1, he2⟩
    obtain ⟨hW1, hW2⟩ := hspec q hb.1
    refine ⟨hf, ?_, hA1, ?_, ?_, he1, he2, ?_⟩
    · show (I.G.dev q).2 ∈ LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin
      rw [hW1]
      exact I.dev_snd_mem_omegaPerp FI Fl k hb.1
    · exact (LinearMap.finrank_range_le _).trans (by rw [finrank_fin_fun])
    · show LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin ≤
        LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin
      rw [hW1, hW2]
      refine I.omegaPerp_anti ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simpa using I.range_relPl_le FI Fl hb.2.1 (j := j) (by omega)
    · exact (LinearMap.finrank_range_le _).trans (by rw [finrank_fin_fun])
  filter_upwards [hfull, I.ae_deck_of_ae η γ hfull, hD, I.ae_deck_of_ae η γ hD, hbase]
    with p h1 h1' h2 h2' hb
  have hb' : I.BaseGood FI Fl (I.G.pr (γ • p)) := by rw [I.G.pr_deck]; exact hb
  obtain ⟨hW1, hW2⟩ := hspec p hb.1
  obtain ⟨hW1', hW2'⟩ := hspec (γ • p) hb'.1
  refine frameDeck_of_planes D (hPF p h1 hb h2.1) (hPF _ h1' hb' h2'.1) ?_ ?_
  · change (LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin).map _ =
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k (γ • p)).mulVecLin
    rw [hW1, hW1', map_omegaPerp, map_range_of_deck γ _ _ (relPl_deck FI Fl k γ hb.1)]
  · change (LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin).map _ =
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) (γ • p)).mulVecLin
    rw [hW2, hW2', map_omegaPerp, map_range_of_deck γ _ _ (relPl_deck FI Fl (k - 1) γ hb.1)]

end FrameDeckProof

end Top34

/-! ## 4. The leaf relation in frame units -/

section Leaf

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ}

/-- **(G/D) The leaf relation at a deck map, in frame units**: the larger-coset leaf at `γ p` is a
finite positive multiple of the leaf at `p` pushed by a change of coordinates with scalar part
`λ ≠ 0` ("equivariance of the coordinates and of the disintegrations", tex 2623, 2532–2560,
2700–2702), where `λ` is the unit by which the frame vector is transported whenever the frames at
`p` and `γ p` are deck related at all (`ShortDirBoxes.FrameDeck`).  This is the leaf half of
`DeckFrameAt`; the frame half is proved for the paper's data. -/
def LeafDeckAt (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A)) (γ : I.G.Γ)
    (p : I.G.Mt) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧
    ((∃ lam' : ℝ, ShortDirBoxes.FrameDeck D p γ lam') → ShortDirBoxes.FrameDeck D p γ lam) ∧
    ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw), r ≠ 0 ∧ r ≠ ∞ ∧
      D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2))

/-- `LeafDeckAt` and a frame relation give `DeckFrameAt` -/
theorem LeafDeckAt.deckFrameAt {D : I.CoordData dw dq} {η : Measure (unitAreaLocus A)}
    {γ : I.G.Γ} {p : I.G.Mt} (h : LeafDeckAt D η γ p)
    (hf : ∃ lam : ℝ, lam ≠ 0 ∧ ShortDirBoxes.FrameDeck D p γ lam) : DeckFrameAt D η γ p := by
  obtain ⟨lam, hlam, himp, r, N₁, N₂, h1, h2, h3⟩ := h
  obtain ⟨lam', -, hf'⟩ := hf
  exact ⟨lam, hlam, himp ⟨lam', hf'⟩, r, N₁, N₂, h1, h2, h3⟩

/-- the leaf part of `LeafDeckAt` is the hypothesis `hdeckθ` of the closing argument -/
theorem LeafDeckAt.theta {D : I.CoordData dw dq} {η : Measure (unitAreaLocus A)} {γ : I.G.Γ}
    {p : I.G.Mt} (h : LeafDeckAt D η γ p) :
    ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (c : ℝ),
      r ≠ 0 ∧ r ≠ ∞ ∧ c ≠ 0 ∧
        D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2)) := by
  obtain ⟨c, hc, -, r, N₁, N₂, h1, h2, h3⟩ := h
  exact ⟨r, N₁, N₂, c, h1, h2, hc, h3⟩

end Leaf

end Thm18
end RationalBilliards

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction
