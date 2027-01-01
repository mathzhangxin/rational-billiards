/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PartnerMapExpansion
import RationalBilliards.Sec10_Mixed.PartnerUniqueInCell

/-!
# Almost every matched pair has the unique solution

Paper, tex 3684-3689, 4170-4186, 4247-4258.

* `prU`: the pairs of a source and a partner label at which the label is genuine (`GnB`) and the
  explicit partner is the normalized unique solution (`CorrAt`); it is Borel (`measurableSet_prU`);
* `prU_mix`: almost every matched pair of enlarged labels is of this kind at every retained source,
  in the form of `Sat17Mix.prSet_mix`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageTestsV4 Sat13Disc Sat14Disc Sat14Com Sat9Box ChartRestStage StageMixedV7 StratumSkel
  Sat16Com
open Thm18.Cover Thm18.Cover.FlatBundle
open StageGraphObjs (mixFt)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ} {I : StratumInputs 𝔐 μ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

section MeasK

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the operator `T⁻¹ P_Y T h₀` is Borel -/
lemma measurable_KmH {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (j : ℕ)
    {h : Ω → Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ} {f : Ω → ℕ × P.𝒜} {x : Ω → Fin p → ℝ}
    (hh : Measurable h) (hf : Measurable f) (hx : Measurable x) :
    Measurable fun z => KmH P j (h z) (f z) (x z) := by
  have hev : Measurable fun z => P.plaqueEv ((f z).2, x z) :=
    P.measurable_plaqueEv.comp (hf.snd.prodMk hx)
  have hg : ∀ u : G.Γ → Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ,
      Measurable fun z => u (gB G j (P.plaqueEv ((f z).2, x z))) := fun u =>
    (measurable_from_top (f := u)).comp ((G.measurable_deckElt _).comp
      (G.pr_cont.measurable.comp hev))
  exact meas_mul (hg fun γ => flatHom G γ) (meas_mul (measurable_PYB (hg fun γ => flatHom G γ⁻¹)
    ((measurable_labFrame G P).comp hf) ((measurable_labRow G P).comp hf))
      (meas_mul (hg fun γ => flatHom G γ⁻¹) hh))

/-- the first row of a point of a section is Borel -/
lemma measurable_rowX' {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {f : Ω → ℕ × P.𝒜} {x : Ω → Fin p → ℝ} (hf : Measurable f) (hx : Measurable x) :
    Measurable fun z => rowX P (f z).2 (x z) :=
  measurable_fst.comp (G.dev_cont.measurable.comp
    (P.measurable_plaqueEv.comp (hf.snd.prodMk hx)))

/-- the pairing of two Borel vectors is Borel -/
lemma measurable_pair {V : VModel} {u v : Ω → Fin V.dV → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun z => V.Ωf (u z) (v z) := by
  have h := (Sat7.continuous_Ωf V).measurable.comp (hu.prodMk hv)
  exact h

/-- the set of the points at which two Borel vectors are related by the radial division -/
lemma measurableSet_radial {V : VModel} {u v w : Ω → Fin V.dV → ℝ} (hu : Measurable u)
    (hv : Measurable v) (hw : Measurable w) :
    MeasurableSet {z | w z = (V.Ωf (u z) (v z))⁻¹ • u z} :=
  measurableSet_eq_fun hw ((measurable_pair hu hv).inv.smul hu)

/-- a determinant that is not zero: a Borel condition -/
lemma measurableSet_det_ne {k : ℕ} {M : Ω → Matrix (Fin k) (Fin k) ℝ} (hM : Measurable M) :
    MeasurableSet {z | (M z).det ≠ 0} :=
  (((continuous_id.matrix_det (A := fun N : Matrix (Fin k) (Fin k) ℝ => N)).measurable.comp hM)
    (measurableSet_singleton (0 : ℝ))).compl

/-- **`CorrSol` is a Borel condition** -/
lemma measurableSet_corrSol {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (j : ℕ)
    {h : Ω → Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ} {f f' : Ω → ℕ × P.𝒜} {x : Ω → Fin p → ℝ}
    (hh : Measurable h) (hf : Measurable f) (hf' : Measurable f') (hx : Measurable x) :
    MeasurableSet {z | CorrSol P j (h z) (f z) (f' z) (x z)} := by
  have hK := meas_oneSub (measurable_KmH P j hh hf hx)
  have hX := measurable_rowX' P hf hx
  have hv : Measurable fun z => vXH P j (h z) (f z) (x z) :=
    meas_mulVec (measurable_matrix_inv hK) hX
  have hy := (measurable_labRow G P).comp hf'
  have h1 := measurableSet_det_ne hK
  have h2 := measurableSet_radial (V := G.V) hv hy
    (measurable_rowX' P hf' (measurable_PhiH P j hh hf hf' hx))
  refine (h1.inter h2).congr ?_
  exact Set.ext fun z => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.unit, h.row⟩⟩

end MeasK

section Pair

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1}
  {Lq : ℝ} {hLq : 0 < Lq} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {top : Prop} {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {ℓ : ℕ}

include GD in
/-- the genuine plaque labels form a Borel set -/
theorem measurableSet_GnB : MeasurableSet (GnB D Wf Pc hlq Bq) := by
  have ha0 : Measurable fun b : ℕ × (atl D Wf).𝒜 => (((0 : ℕ), b.2) : ℕ × (atl D Wf).𝒜) :=
    measurable_const.prodMk measurable_snd
  have hsm : Measurable fun b : ℕ × (atl D Wf).𝒜 => secMat I (D.cmpOf b.2) :=
    (measurable_secMat GD).comp ((measurable_cmpDec I.G D.hstd D.b₀).comp
      (measurable_fst.comp measurable_snd))
  have he : Measurable fun b : ℕ × (atl D Wf).𝒜 => eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, b.2) :=
    (measurable_eB0 D Wf GD Pc hlq Bq).comp measurable_snd
  exact (measurable_snd (measurableSet_GsB D Wf GD Pc hlq Bq)).inter (measurableSet_eq_fun
    (StratumInputs.CoordData.measurable_mulVec_gen hsm he)
    ((measurable_vecU_lbl D Wf Pc hlq Bq).comp ha0))

variable (D Wf GD Pc hlq Bq hp1 hLq) in
/-- the plaque label of the earlier point of a source at the visit `j` -/
noncomputable def bSr (j : ℕ) (ω : unitAreaLocus A) : ℕ × (atl D Wf).𝒜 :=
  (j, alC (D := D) ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1)

variable (D Wf GD Pc hlq Bq hp1 hLq) in
/-- the coordinate of the earlier point of a source in the enlarged section -/
noncomputable def tSr (j : ℕ) (ω : unitAreaLocus A) : Fin (p + 1) → ℝ :=
  toS D GD Pc hlq Bq hLq ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1
    ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2

variable (D Wf GD Pc hlq Bq hp1 hLq) in
/-- **the pairs of a source and a partner label with the unique solution** (D; tex 4247-4258) -/
def prU (j : ℕ) : Set (unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) :=
  {z | z.2 ∈ GnB D Wf Pc hlq Bq ∧
    CorrAt D Wf GD Pc hlq Bq hp1 j (bSr D Wf GD Pc hlq Bq hLq j z.1) z.2
      (tSr D GD Pc hlq Bq hLq j z.1)}

/-- `prU` is Borel -/
theorem measurableSet_prU (j : ℕ) : MeasurableSet (prU D Wf GD Pc hlq Bq hp1 hLq j) := by
  have h1 : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
      (RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j z.1) :=
    (RdE D GD D.hlab Pc hlq Bq hLq).hr.comp ((I.G.sec_meas.comp
      (measurable_aSL j)).comp measurable_fst)
  have k1 : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
      bSr D Wf GD Pc hlq Bq hLq j z.1 := measurable_const.prodMk (measurable_alC.comp h1.fst)
  have k3 : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
      tSr D GD Pc hlq Bq hLq j z.1 := by
    have h2 := Measurable.comp (measurable_zcC (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
      (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq)) h1
    exact h2
  have f1 : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
      ((((bSr D Wf GD Pc hlq Bq hLq j z.1).1, trL (I := I) (bSr D Wf GD Pc hlq Bq hLq j z.1).2)) :
        ℕ × (atlB D Wf GD Pc hlq Bq hp1).𝒜) := k1.fst.prodMk (measurable_trL.comp k1.snd)
  have f2 : Measurable fun z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) =>
      ((z.2.1, trL (I := I) z.2.2) : ℕ × (atlB D Wf GD Pc hlq Bq hp1).𝒜) :=
    measurable_snd.fst.prodMk (measurable_trL.comp measurable_snd.snd)
  have g1 := (measurable_labFrame I.G (atlB D Wf GD Pc hlq Bq hp1)).comp f1
  have g2 := (measurable_labFrame I.G (atlB D Wf GD Pc hlq Bq hp1)).comp f2
  have g3 := measurable_relZ g1 ((measurable_QfM D Wf Pc hlq Bq).comp k1)
  have g4 := measurableSet_det_ne (meas_mul (measurable_coN g1 g3) g2)
  have g5 := measurableSet_corrSol (atlB D Wf GD Pc hlq Bq hp1) j (measurable_hN g1 g2 g3) f1 f2 k3
  have g6 : MeasurableSet {z : unitAreaLocus A × (ℕ × (atl D Wf).𝒜) | z.2 ∈ GnB D Wf Pc hlq Bq} :=
    measurable_snd (measurableSet_GnB (GD := GD))
  refine (g6.inter (g4.inter g5)).congr ?_
  exact Set.ext fun z => ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.graph, h.2.sol⟩⟩

set_option maxHeartbeats 1000000 in
/-- **almost every matched pair has the unique solution at every retained source** (tex 4170-4186,
4247-4258); the assumptions are those of `Sat17Mix.prSet_mix` that are used -/
theorem prU_mix {UseFr : Prop} {ρb cz ct : ℝ} (hcz : 0 < cz) (hct : 0 < ct)
    (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hp : p = dw + 1)
    {Kp : ℕ} {Ap : Fin Kp → Set (ELab I p)} (hAp : ∀ i, MeasurableSet (Ap i))
    (hfull : ∀ i, Ap i ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full)
    {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
    {Kb L : Set I.G.Mt} {Cq c₀ Cα Cs : ℝ} {Bad : ℕ → Set (unitAreaLocus A)}
    {C₈ Cσ δ r₁ θ₁ : ℝ} (hC₈ : 0 ≤ C₈) (hCσ : 0 ≤ Cσ) (hCα : 0 ≤ Cα) (hCs : 0 ≤ Cs)
    (hSu : SupplyU I FI Fl hr1 ℓ Kb L Cq c₀ Bad C₈ Cσ δ r₁ θ₁)
    {ρs δm c₁ C₂ : ℝ}
    {rp : ℝ} (hrp1 : rp ≤ r₁)
    (hPB : ∀ i, ∀ v ∈ Ap i ∩ GsE D Wf Pc hlq Bq, ∀ v' ∈ Ap i ∩ GsE D Wf Pc hlq Bq,
      PairBd (atlE D Wf GD Pc hlq Bq hp1 hLq) Kb ρs rp δm c₁ C₂ (trL (I := I) v) (trL (I := I) v'))
    (hHit : ∀ i j, j₀ ≤ j → ∀ v x, (((j, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
        hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
          (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD D.hlab Pc hlq Bq hLq) j ((j, v), x) ∈ Rs j →
        MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ Kb L Cq c₀ Cα Cs Bad hLq j v x ∧
        ∀ k, δm ≤ x k ∧ x k ≤ 1 - δm)
    (k₀ : (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2)
    (k₁ : ∀ j, j₀ ≤ j →
      Cσ * Real.exp (-(δ * j)) * (cMix I.G.V Cs C₈ Cα * (cz + ct)) ≤ θ₁)
    (i : Fin Kp) (j : ℕ) (hj : j₀ ≤ j) (m : ℤ) :
    ∀ᵐ q ∂(lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
      (Ap i) (GdV D Gd) j ⊗ₘ matchKernel (lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (Ap i) (GdV D Gd) j) (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)
          m)),
    ∀ x, (q.1, x) ∈ hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      ∀ ω, zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x) = ω → ω ∈ Rs j →
      (ω, glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2) ∈ prU D Wf GD Pc hlq Bq hp1 hLq j := by
  have hb := measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct
  have hc := ae_lawP_label (hd := hd) (hLq := hLq) (Wf := Wf) H hp (hAp i) (hfull i) j
  filter_upwards [Rel24.PatchIn.ae_fst_compProd hc,
    Rel24.PatchIn.ae_snd_match (measurable_psiP hb m) hc,
    ae_matchKernel_fiber _ (measurable_psiP hb m)] with q h1 h2 h3
  obtain ⟨⟨j₁, v⟩, ⟨j₂, v'⟩⟩ := q
  obtain ⟨hv, e1, hvA⟩ := h1
  obtain ⟨hv', e2, hvA'⟩ := h2
  dsimp only at e1 e2 hvA hvA' h3 ⊢
  subst e1 e2
  have hg : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (j₂, v) = (j₂, alC (D := D) v) := glE_of hv.1
  have hg' : glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (j₂, v') = (j₂, alC (D := D) v') := glE_of hv'.1
  have hcell : lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (j₂, alC (D := D) v') =
      lcE D Wf Pc hlq Bq hd UseFr ρb cz ct (j₂, alC (D := D) v) := by
    have h4 := congrArg (fun z : ℝ × ℤ × ℕ => z.2.2) h3
    have h5 := Encodable.encode_injective h4
    rw [hg, hg'] at h5
    exact h5
  set Dom : Set (Fin (p + 1) → ℝ) :=
    {x | (((j₂, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
      hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j₂ ∧
        zrP (RdE D GD D.hlab Pc hlq Bq hLq) j₂ ((j₂, v), x) ∈ Rs j₂} with hDom
  rintro x hx ω rfl hω
  have hxD : x ∈ Dom := ⟨hx, hω⟩
  have h4 := (read_outP (hfull i) (hitP_sub _ ν S _ Ap _ i j₂ hx)).2
  have key := mix_corrAt (GD := GD) (hp1 := hp1) (hLq := hLq) (Dom := Dom) hC₈ hCσ hCα hCs
    hSu hv hv' hrp1
    (hPB i v ⟨hvA, hv.1⟩ v' ⟨hvA', hv'.1⟩) hcz hct hcell (fun x hx => (hHit i j₂ hj v x
    hx.1 hx.2).1) k₀ (k₁ j₂ hj) x hxD
  refine ⟨?_, ?_⟩
  · rw [hg']; exact ⟨GsB_of_GsE hv'.1, hv'.2.1⟩
  · show CorrAt D Wf GD Pc hlq Bq hp1 j₂ (bSr D Wf GD Pc hlq Bq hLq j₂ _) (glE _ _ _ _ (j₂, v')) _
    rw [bSr, tSr, h4, hg']; exact key

end Pair

end Sat17Com
end RationalBilliards
