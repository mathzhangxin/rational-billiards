/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ExpansionEnlargedLabels

/-!
# The expansion of the partner map on the patches of a mixed stage

Lemma 8.5 (tex 3204–3260) at the enlarged labels of the mixed case (tex 4247–4288): `hexp_mix`, for
the explicit partner. A Borel property of the labels read at the sources holds for almost every
label of the outer law (`mem_lawP`), so almost every label of a patch is genuine (`ae_lawP_label`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageMixedV7 StratumSkel
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section Law

variable {G : Cover (g := g) (κ := κ) μ} {𝒱 : Type} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
  {q : ℕ} (R : CubeRead G 𝒱 q) {ν : Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))}

/-- **labels of the outer law** (tex 2894, 3684): a Borel property of the labels that are read at
the sources of the section holds for almost every label -/
theorem mem_lawP {Ap : Set 𝒱} (hAm : MeasurableSet Ap) {Gd : Set (unitAreaLocus A)}
    (hGd : MeasurableSet Gd) {j : ℕ} {M : Set (ℕ × 𝒱)} (hM : MeasurableSet M)
    (h : ∀ ω, rdP R Ap j ω ∈ outP R Ap Gd j → (rdP R Ap j ω).1 ∈ M) :
    ∀ᵐ a ∂(lawP R ν (lab := lab) S Ap Gd j), a ∈ M := by
  have hι := measurable_rdP R hAm j
  have hO := measurableSet_outP R hAm hGd j
  rw [ae_iff]
  show lawP R ν (lab := lab) S Ap Gd j Mᶜ = 0
  rw [lawP, outerLaw, Measure.fst_apply hM.compl, Measure.restrict_apply
    (measurable_fst hM.compl), Measure.map_apply hι ((measurable_fst hM.compl).inter hO)]
  convert measure_empty (μ := stageMeas ν lab S)
  exact eq_empty_iff_forall_notMem.2 fun ω hω => hω.1 (h ω hω.2)

end Law

section Lab

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1}
  {Lq : ℝ} {hLq : 0 < Lq} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}

include GD in
/-- the genuine labels form a Borel set -/
theorem measurableSet_GsL : MeasurableSet (GsL (p := p) D Wf Pc hlq Bq hd) := by
  have ha : Measurable fun a : ℕ × ELab I p => alC (D := D) a.2 :=
    measurable_alC.comp measurable_snd
  have ha0 : Measurable fun a : ℕ × ELab I p => ((0 : ℕ), alC (D := D) a.2) :=
    measurable_const.prodMk ha
  have ha1 : Measurable fun a : ℕ × ELab I p => (a.1, alC (D := D) a.2) :=
    measurable_fst.prodMk ha
  have hsm : Measurable fun a : ℕ × ELab I p => secMat I (D.cmpOf (alC (D := D) a.2)) :=
    (measurable_secMat GD).comp ((measurable_cmpDec I.G D.hstd D.b₀).comp (measurable_fst.comp ha))
  have he : Measurable fun a : ℕ × ELab I p =>
      eB D Wf Pc.D (DmL Pc.D lq hlq Bq) (0, alC (D := D) a.2) :=
    (measurable_eB0 D Wf GD Pc hlq Bq).comp ha
  have hF := (measurable_Ft D Wf Pc hlq Bq hd).comp ha1
  have hZ := (measurable_FZ D Wf Pc hlq Bq hd).comp ha1
  have hdet : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {F : ℕ × ELab I p → Matrix (Fin K.d) ι ℝ},
      Measurable F → MeasurableSet {a | IsUnit ((F a).transpose * F a).det} :=
    fun {ι} _ _ {F} h => by
    have h1 : Continuous fun M : Matrix (Fin K.d) ι ℝ => (M.transpose * M).det :=
      (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
    have h2 := (h1.measurable.comp h) (measurableSet_singleton (0 : ℝ)).compl
    convert h2 using 1
    ext a; simp [isUnit_iff_ne_zero]
  refine (measurableSet_GenE D Wf Pc hlq Bq GD).inter ((measurableSet_eq_fun ?_ ?_).inter
    ((hdet hF).inter (hdet hZ)))
  · exact StratumInputs.CoordData.measurable_mulVec_gen hsm he
  · exact (measurable_vecU_lbl D Wf Pc hlq Bq).comp ha0

variable {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {top : Prop}

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- **almost every label of a patch is genuine** (tex 4111–4132): in the patch, of the visit `j`,
with a genuine plane -/
theorem ae_lawP_label (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hp : p = dw + 1)
    {Ap : Set (ELab I p)} (hAm : MeasurableSet Ap)
    (hfull : Ap ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full) (j : ℕ) :
    ∀ᵐ a ∂(lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S Ap (GdV D Gd) j),
      a ∈ GsL D Wf Pc hlq Bq hd ∧ a.1 = j ∧ a.2 ∈ Ap := by
  refine mem_lawP (M := GsL D Wf Pc hlq Bq hd ∩ ({a | a.1 = j} ∩ {a | a.2 ∈ Ap})) _ hAm
    (measurableSet_GdV D D.hlab H.hGdm) ((measurableSet_GsL (GD := GD) (hlq := hlq)).inter
      ((measurable_fst (measurableSet_singleton j)).inter (measurable_snd hAm))) fun ω hω => ?_
  obtain ⟨h1, h2⟩ := (rdP_mem _ hfull j ω).1 hω
  have e : (rdP (RdE D GD D.hlab Pc hlq Bq hLq) Ap j ω).1 =
      (j, ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1) := by
    rw [rdP, (RdE D GD D.hlab Pc hlq Bq hLq).rdS_of_hit h1]; rfl
  refine ⟨?_, ?_, hω.1⟩
  · rw [e]; exact gsL_src (H.hGd2 ω h2.1 j) hp
  · show (rdP (RdE D GD D.hlab Pc hlq Bq hLq) Ap j ω).1.1 = j
    rw [e]

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- at a point of a section over the good sources the reading of the source is the point (tex
3687–3689) -/
lemma read_outP {Ap : Set (ELab I p)} (hfull : Ap ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full) {j : ℕ}
    {G₀ : Set (unitAreaLocus A)} {y : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)}
    (hy : y ∈ outP (RdE D GD D.hlab Pc hlq Bq hLq) Ap G₀ j) :
    y.1.1 = j ∧ (RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j
      (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y)) = (y.1.2, y.2) := by
  have h1 := hy.2.2.2
  have h2 : rdP (RdE D GD D.hlab Pc hlq Bq hLq) Ap j (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y) ∈
      outP (RdE D GD D.hlab Pc hlq Bq hLq) Ap G₀ j := by rw [h1]; exact hy
  have h3 := ((rdP_mem _ hfull j _).1 h2).1
  have e : rdP (RdE D GD D.hlab Pc hlq Bq hLq) Ap j (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y) =
      ((j, ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j
        (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y))).1),
      ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j
        (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y))).2) := by
    rw [rdP, (RdE D GD D.hlab Pc hlq Bq hLq).rdS_of_hit h3]; rfl
  rw [e] at h1
  exact ⟨(congrArg (fun z => z.1.1) h1).symm, Prod.ext (congrArg (fun z => z.1.2) h1)
    (congrArg (fun z => z.2) h1)⟩

end Lab

section Congr

/-- an expanding map may be replaced on a Borel source by an equal one -/
lemma expandsOn_congr_mix {q n : ℕ} {R : Set (Fin q → ℝ)} (hR : MeasurableSet R)
    {Φ Φ' : (Fin q → ℝ) → Fin q → ℝ} (h : ∀ x ∈ R, Φ x = Φ' x) {C : ℝ≥0}
    (hE : ExpandsOn R Φ n C) : ExpandsOn R Φ' n C := by
  obtain ⟨Dm, h1, h2, h3, h4⟩ := hE
  refine ⟨fun u T => Dm u T ∩ R, fun u T => (h1 u T).inter hR, fun x hx => ?_,
    fun u T T' x hx x' hx' he => h3 u T T' x hx.1 x' hx'.1 (by rw [h x hx.2, h x' hx'.2, he]),
    fun u T x hx x' hx' => by rw [← h x hx.2, ← h x' hx'.2]; exact h4 u T x hx.1 x' hx'.1⟩
  obtain ⟨u, hu⟩ := mem_iUnion.1 (h2 hx)
  obtain ⟨T, hT⟩ := mem_iUnion.1 hu
  exact mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨T, hT, hx⟩⟩

lemma expandsOn_empty_mix {q n : ℕ} {Φ : (Fin q → ℝ) → Fin q → ℝ} {C : ℝ≥0} :
    ExpandsOn ∅ Φ n C :=
  ⟨fun _ _ => ∅, fun _ _ => MeasurableSet.empty, empty_subset _, fun _ _ _ _ hx => hx.elim,
    fun _ _ _ hx => hx.elim⟩

end Congr

section Hexp

open StageTestsV4 Sat13Disc Sat14Disc Sat14Com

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

set_option maxHeartbeats 1000000 in
/-- **The field `hexp` of `Sat15Mix.MixPatchIn` for the explicit partner `PhiM`** (Lemma 8.5 at the
enlarged labels, tex 3224–3246, 4247–4288).

`hHit` (at the retained hits): the facts `MixHit` and the margin `δ_m` of the cube coordinate;
`hPB` (C): the bounds of the patches; `hSu`; `k₀, k₁, k₂`: the mesh constants after `C_s, C₈, C_α`
-/
theorem hexp_mix {UseFr : Prop} {ρb cz ct : ℝ} (hcz : 0 < cz) (hct : 0 < ct)
    (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hp : p = dw + 1)
    {Kp : ℕ} {Ap : Fin Kp → Set (ELab I p)} (hAp : ∀ i, MeasurableSet (Ap i))
    (hfull : ∀ i, Ap i ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full)
    {Rs : ℕ → Set (unitAreaLocus A)} (hRs : ∀ j, MeasurableSet (Rs j)) {j₀ : ℕ}
    {Kb L Vt : Set I.G.Mt} {Cq c₀ Cα Cs : ℝ} {Bad : ℕ → Set (unitAreaLocus A)}
    {C₈ Cσ δ r₁ θ₁ : ℝ} (hC₈ : 0 ≤ C₈) (hCσ : 0 ≤ Cσ) (hCα : 0 ≤ Cα) (hCs : 0 ≤ Cs)
    (hSu : SupplyN I FI Fl hr1 ℓ Kb L Cq c₀ Bad C₈ Cσ δ r₁ θ₁)
    {ρs δm c₁ C₂ r₂ θ₂ : ℝ} {CT : ℝ≥0} (hLem : Lem85 I.G Kb L Vt ρs δm c₁ C₂ r₂ θ₂ CT)
    {rp : ℝ} (hrp : rp ≤ r₂) (hrp1 : rp ≤ r₁)
    (hPB : ∀ i, ∀ v ∈ Ap i ∩ GsE D Wf Pc hlq Bq, ∀ v' ∈ Ap i ∩ GsE D Wf Pc hlq Bq,
      PairBd (atlE D Wf GD Pc hlq Bq hp1 hLq) Kb ρs rp δm c₁ C₂ (trL (I := I) v) (trL (I := I) v'))
    (hHit : ∀ i j, j₀ ≤ j → ∀ v x, (((j, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
        hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
          (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD D.hlab Pc hlq Bq hLq) j ((j, v), x) ∈ Rs j →
        MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ Kb L Cq c₀ Cα Cs Bad hLq j v x ∧
        ∀ k, δm ≤ x k ∧ x k ≤ 1 - δm)
    (k₀ : (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2)
    (k₂ : cMix I.G.V Cs C₈ Cα * (cz + ct) ≤ θ₂)
    (k₁ : ∀ j, j₀ ≤ j →
      Cσ * Real.exp (-(δ * j)) * (cMix I.G.V Cs C₈ Cα * (cz + ct)) ≤ min θ₁ θ₂)
    (i : Fin Kp) (j : ℕ) (hj : j₀ ≤ j) (m : ℤ) :
    ∀ᵐ q ∂(lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
      (Ap i) (GdV D Gd) j ⊗ₘ matchKernel (lawP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (Ap i) (GdV D Gd) j) (measurable_psiP (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)
          m)),
    ExpandsOn {x | (q.1, x) ∈ hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j ∧
        zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x) ∈ Rs j}
      (fun x => czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
        (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq) q.2.2
          (PhiM D Wf GD Pc hlq Bq hp1 hLq j (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x),
            glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2))) 1 CT ∧
    ∀ x, (q.1, x) ∈ hitP (RdE D GD D.hlab Pc hlq Bq hLq) ν (lab := lab) S
        (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x) ∈ Rs j →
      czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
        (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq) q.2.2
          (PhiM D Wf GD Pc hlq Bq hp1 hLq j (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j (q.1, x),
            glE D Wf Pc.D (DmL Pc.D lq hlq Bq) q.2)) ∈ Icc (0 : Fin (p + 1) → ℝ) 1 := by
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
  have hDm : MeasurableSet Dom := by
    have h4 : Measurable fun x : Fin (p + 1) → ℝ => (((j₂, v), x) : (ℕ × ELab I p) × _) :=
      measurable_prodMk_left
    exact (h4 (measurableSet_hitP _ ν S _ hAp (measurableSet_GdV D D.hlab H.hGdm) i j₂)).inter
      (((measurable_zrP _ j₂).comp h4) (hRs j₂))
  -- the partner of the source of `x` is the partner of the label
  have hPhi : ∀ x ∈ Dom, czI D (enlMix D Pc.D (DmL Pc.D lq hlq Bq)
        (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq) hLq) v'
          (PhiM D Wf GD Pc hlq Bq hp1 hLq j₂ (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j₂ ((j₂, v), x),
            glE D Wf Pc.D (DmL Pc.D lq hlq Bq) (j₂, v'))) =
      ofS D GD Pc hlq Bq hLq v' (PhiP D Wf GD Pc hlq Bq hp1 j₂ (j₂, alC (D := D) v) (j₂, alC (D :=
      D) v')
          (toS D GD Pc hlq Bq hLq v x)) := fun x hx => by
    have h4 := (read_outP (hfull i) (hitP_sub _ ν S _ Ap _ i j₂ hx.1)).2
    rw [hg', PhiM, h4]
    rfl
  by_cases hne : Dom.Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.1 hne
    refine ⟨?_, fun x hx hx' => absurd ⟨x, hx, hx'⟩ hne⟩
    rw [he]
    exact expandsOn_empty_mix
  obtain ⟨x₁, hx₁⟩ := hne
  have hk := k₁ j₂ hj
  have key := mix_pair85 (GD := GD) (hp1 := hp1) (hLq := hLq) hC₈ hCσ hCα hCs hSu hLem hv hv' hrp
    hrp1 (hPB i v ⟨hvA, hv.1⟩ v' ⟨hvA', hv'.1⟩) hcz hct hcell hDm (fun x hx => (hHit i j₂ hj v x
    hx.1 hx.2).1) k₀ (hk.trans (min_le_left _ _)) k₂
    (hk.trans (min_le_right _ _))
  refine ⟨expandsOn_congr_mix hDm (fun x hx => (hPhi x hx).symm) key.1, fun x hx hx' => ?_⟩
  rw [hPhi x ⟨hx, hx'⟩]
  have h5 := (key.2 x ⟨hx, hx'⟩).1
  have h6 := (hHit i j₂ hj v x hx hx').2
  exact ⟨fun k => by
    have h7 := abs_le.1 ((dist_le_pi_dist _ _ k).trans h5)
    have := (h6 k).1
    simp only [Pi.zero_apply]; linarith [h7.2], fun k => by
    have h7 := abs_le.1 ((dist_le_pi_dist _ _ k).trans h5)
    have := (h6 k).2
    simp only [Pi.one_apply]; linarith [h7.1]⟩

end Hexp

end Sat16Com
end RationalBilliards
