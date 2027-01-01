/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PatchLossMixed

/-!
# The experiment and the tests of Lemma 10.2, on the constructed patches

* `Sat22.MixExp`: the experiment on one patch of cubes of the enlarged sections;
* `Sat22.MixTestsOK`: the tests (eq:mixedtests), (eq:mixedrow);
* `Sat22.MixTail`, `Sat22.mixTail_of`: the averaged loss in these terms, from the record of a stage.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat22

section MixDefs

open StageChartsV2 StageForecastV3
open StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open ForecastWire StageMixRelV9 CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat8Mix Sat9Mix Sat10Mix Sat11Mix
  Sat14Mix Sat15Mix Sat16Mix Sat17Mix
open Sat10Inc (atl ELab)
open DiscreteBuilder22
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Sheets717 GeomIn717
variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

open MixRel22 Sat17Mix GeomAtlas Sat12Rel

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p dw dq : ℕ}

/-- (D) **the experiment of Section 10 on one patch** (tex 4168–4188, 4279–4288, with 8.2) for the
plaque atlas `D` and the terminal law `ρ`:

* `Lq`: the side of the cubes of the enlarged sections `D̃`, the plaques enlarged by the direction
  `v̂ + z₀`; `Ap` the set of the labels of the cubes of the patch, the entire closed cubes inside
  the chart (`hfull`);
* `cz, ct`: the widths `c, c_r` of the two meshes; `ρb` the side of the bins of the second row (used
  for `ℓ > 0`);
* `Hc j ⊆ Outer j`: the hit region and the outer sections at time `-j`: up to a null set of sources
  they consist of the points whose marked earlier point `a_{-j} ω` is complete and has its cube
  label in `Ap` (`hit_iff`, `out_iff`).

The reading, the matching bins, the kernel and the experiment are defined from these data below. -/
structure MixExp (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (GD : GeomData I) (hlab : Measurable lab)
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (ρ : Measure (unitAreaLocus A)) where
  Lq : ℝ
  hLq : 0 < Lq
  Ap : Set (ELab I p)
  hAp : MeasurableSet Ap
  hfull : Ap ⊆ (RdE D GD hlab Pc hlq Bq hLq).full
  ρb : ℝ
  hρb : 0 < ρb
  cz : ℝ
  hcz : 0 < cz
  ct : ℝ
  hct : 0 < ct
  Outer : ℕ → Set ((ℕ × ELab I p) × (Fin (p + 1) → ℝ))
  hO : ∀ j, MeasurableSet (Outer j)
  Hc : ℕ → Set ((ℕ × ELab I p) × (Fin (p + 1) → ℝ))
  hHc : ∀ j, MeasurableSet (Hc j)
  hHO : ∀ j, Hc j ⊆ Outer j
  out_iff : ∀ j, ∀ᵐ ω ∂ρ, rdP (RdE D GD hlab Pc hlq Bq hLq) Ap j ω ∈ Outer j ↔
    SL2.aSL (-(j : ℝ)) • ω ∈ (RdE D GD hlab Pc hlq Bq hLq).hitS Ap
  hit_iff : ∀ j, ∀ᵐ ω ∂ρ, rdP (RdE D GD hlab Pc hlq Bq hLq) Ap j ω ∈ Hc j ↔
    SL2.aSL (-(j : ℝ)) • ω ∈ (RdE D GD hlab Pc hlq Bq hLq).hitS Ap

namespace MixExp

variable {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {ρ : Measure (unitAreaLocus A)}
  (E : MixExp D Wf GD hlab Pc hlq Bq ρ)

/-- (D) `rd j ω`: the timed label of the enlarged cube of the marked earlier point `a_{-j} ω`, and
the coordinate in the cube -/
noncomputable def rd (j : ℕ) : unitAreaLocus A → (ℕ × ELab I p) × (Fin (p + 1) → ℝ) :=
  rdP (RdE D GD hlab Pc hlq Bq E.hLq) E.Ap j

theorem hrd (j : ℕ) : Measurable (E.rd j) := measurable_rdP _ E.hAp j

/-- (D) the plaque label of an enlarged cube -/
noncomputable def gl (_E : MixExp D Wf GD hlab Pc hlq Bq ρ) : ℕ × ELab I p → ℕ × (atl D Wf).𝒜 :=
  glE D Wf Pc.D (DmL Pc.D lq hlq Bq)

/-- (D) **the matching bins** (tex 4170–4179): the code of the ergodic label, and the cell
`lcode` of the plaque label: the visit, the sign and the integer part of `log |α|`, for `ℓ > 0`
(`UseFr`) the cell of `y` with side `ρ_b`, the cell of the plane `D̃ + Q'` in the mesh
`c e^{-j} e^{⌊log |α|⌋}` and, if `Q' ≠ 0`, the cell of `D̃` in the mesh `c_r e^{-j}` -/
noncomputable def ψ (UseFr : Prop) : ℕ × ELab I p → ℝ × ℕ :=
  binE D Wf Pc hlq Bq (K := (omK0 I).dc) rfl UseFr E.ρb E.cz E.ct

theorem hψ (UseFr : Prop) : Measurable (E.ψ UseFr) :=
  measurable_binE D Wf GD Pc hlq Bq (K := (omK0 I).dc) rfl UseFr E.ρb E.cz E.ct

/-- (D) the hits of the patch -/
noncomputable def hit (j : ℕ) : Set (unitAreaLocus A) := patchHs E.rd E.Hc j

/-- (D) **the kernel of the experiment**: the partner label is drawn from the outer label measure of
the patch, conditioned on the bin of the source (tex 4184–4188); the first coordinate is the
matching integer, which is zero in Section 10 -/
noncomputable def K [IsFiniteMeasure ρ] (UseFr : Prop) (j : ℕ) :
    Kernel (ℤ × (ℕ × ELab I p)) (ℕ × (atl D Wf).𝒜) :=
  (expKernel (outerLaw ρ (E.rd j) (E.Outer j)).fst (psiP (E.ψ UseFr))
    (measurable_psiP (E.hψ UseFr))).map E.gl

/-- (D) **the experiment** as a measure on pairs (source, partner label): the source has the law
`u ρ`, `u` the retained density -/
noncomputable def exper [IsFiniteMeasure ρ] (UseFr : Prop) (j : ℕ) (u : unitAreaLocus A → ℝ) :
    Measure (unitAreaLocus A × (ℕ × (atl D Wf).𝒜)) :=
  DiscreteLoss.experiment ρ u (fun ω => ((0 : ℤ), (E.rd j ω).1))
    (measurable_const.prodMk (measurable_fst.comp (E.hrd j))) (E.K UseFr j)

end MixExp

section TestsDef

variable (D : AtlasData I.G lab Wst p)
  (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- (D) **the tests (eq:mixedtests), (eq:mixedrow)** (tex 4305–4320) at the visit `j`, for the
plaque labels `a` of the source and `a'` of the partner, `d = e^{-j}`, `r_j = c d |α|`, `t_j = c_r
d`:

* `D̃ = colS (mixFt a)` the enlarged plane, `Q'` the span of `ZqF a`, `𝒩_a` that of `naE`; `H + Δ`
  the graph of the enlarged plane of `a'` over that of `a` along `𝒩_a ⊕ Q'`; `mixBar a` the bracket
  `[·]_{D̄}`, the orthogonal projection off `D̃ + Q'`; `p̂ = phS`, `α = αS`;
  `φ = Ω(·, y)` on `D̃` (`mixFv`); `x` the first row of the corner of the plaque, `φ(x) = 1`;
* `‖[H]_{D̄} - φ ⊗ [u p̂]_{D̄}‖ ≤ τ r_j` for some `|u| ≤ C_u r_j`;
* `‖Δ - φ ⊗ w‖ ≤ τ t_j`, `w = Δ x`, `‖w‖ ≤ C_w t_j`;
* for `ℓ = 0` (`top`), `|y' - y - v| ≤ τ` for some `v` in `S + ℝ z₀`, the span of `SL a`. -/
def MixTestsOK (top : Prop) (c cr τ Cu Cw : ℝ) (j : ℕ) (a a' : ℕ × (atl D Wf).𝒜) : Prop :=
  let mv := mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd
  let Zq := ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
  let Nf := ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
    (naE hd (K.d - (p + 1 + 1 + (dq - 1))) (DmL Pc.D lq hlq Bq))
  let α := ofC D Wf Pc.D (αS Pc lq j) a
  MixedForecast.MixedTests
      (mCLM (mixBar I.G (atl D Wf) hd mv Zq a * mixHmP I (atl D Wf) hd mv Zq Nf a a'))
      (mCLM (mixDmP I (atl D Wf) hd mv Zq Nf a a')) (dotCLM (mixFv I.G (atl D Wf) hd mv a))
      (WithLp.toLp 2 (coneMatK I.G (atl D Wf) hd a *ᵥ Fin.cons 1 0))
      (WithLp.toLp 2 (mixBar I.G (atl D Wf) hd mv Zq a *ᵥ ofC D Wf Pc.D (phS Pc lq hd) a))
      (c * dj j * |α|) (cr * dj j) τ Cu Cw ∧
    (top → ∃ e : Fin (dw + 1) → ℝ, eucl (rowCast I.G hd (labRow I.G (atl D Wf) a') -
      rowCast I.G hd (labRow I.G (atl D Wf) a) -
        SL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd a *ᵥ e) ≤ τ)

end TestsDef

/-- the tests are monotone in the tolerance and homogeneous in the widths -/
theorem mixedTests_mono {V Wq Wd : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq] [NormedAddCommGroup Wd]
    [InnerProductSpace ℝ Wd] {H : V →L[ℝ] Wq} {Δ : V →L[ℝ] Wd} {φ : V →L[ℝ] ℝ} {x : V} {g : Wq}
    {rj tj rj' tj' τ τ' Cu Cw Cu' Cw' : ℝ} (h1 : Cu * rj = Cu' * rj') (h2 : Cw * tj = Cw' * tj')
    (h3 : τ * rj ≤ τ' * rj') (h4 : τ * tj ≤ τ' * tj')
    (h : MixedForecast.MixedTests H Δ φ x g rj tj τ Cu Cw) :
    MixedForecast.MixedTests H Δ φ x g rj' tj' τ' Cu' Cw' := by
  obtain ⟨⟨u, hu, hv⟩, hw, hz⟩ := h
  exact ⟨⟨u, hu.trans_eq h1, fun v => (hv v).trans (by gcongr)⟩, hw.trans_eq h2,
    fun v => (hz v).trans (by gcongr)⟩

/-- the tests depend on the constants of the stage through the dimension only -/
theorem mixTestsOK_K {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {Pc : CaseParam.PCoord I (Lbl I) dw dq}
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
    {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    {top : Prop} {c cr τ Cu Cw : ℝ} {j : ℕ} {a a' : ℕ × (atl D Wf).𝒜}
    (h : MixTestsOK D Wf Pc hlq Bq hd top c cr τ Cu Cw j a a') :
    MixTestsOK D Wf Pc hlq Bq (K := (omK0 I).dc) rfl top c cr τ Cu Cw j a a' := by
  cases K
  dsimp only at hd
  subst hd
  exact h

/-- the bins depend on the constants of the stage through the dimension only -/
theorem binE_K {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {Pc : CaseParam.PCoord I (Lbl I) dw dq}
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
    {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    {UseFr : Prop} {ρb cz ct : ℝ} :
    binE D Wf Pc hlq Bq hd UseFr ρb cz ct =
      binE D Wf Pc hlq Bq (K := (omK0 I).dc) rfl UseFr ρb cz ct := by
  cases K
  dsimp only at hd
  subst hd
  rfl

section OfPatch

variable {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {UseFr : Prop} {ρb cz ct : ℝ} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ} {top : Prop}
  (Q : MixPatchIn D Wf GD hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀)
  (H : StageSrc D GD hlab Pc lq hlq Bq top ν S Gd)

/-- (D) the experiment of a constructed patch -/
noncomputable def mixExp (hSm : MeasurableSet S) (hρb : 0 < ρb) (hcz : 0 < cz) (hct : 0 < ct)
    (i : Fin Q.Kp) : MixExp D Wf GD hlab Pc hlq Bq (stageMeas ν lab S) where
  Lq := Q.Lq
  hLq := Q.hLq
  Ap := Q.Ap i
  hAp := Q.hAp i
  hfull := Q.hfull i
  ρb := ρb
  hρb := hρb
  cz := cz
  hcz := hcz
  ct := ct
  hct := hct
  Outer := outP Q.R (Q.Ap i) (GdV D Gd)
  hO := measurableSet_outP Q.R (Q.hAp i) (measurableSet_GdV D hlab H.hGdm)
  Hc := Q.Hc i
  hHc := measurableSet_hitP Q.R ν S _ Q.hAp (measurableSet_GdV D hlab H.hGdm) i
  hHO := hitP_sub Q.R ν S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Q.Ap (GdV D Gd) i
  out_iff := fun j => by
    filter_upwards [H.ae_GdV hSm] with ω hω
    exact (rdP_mem Q.R (Q.hfull i) j ω).trans ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  hit_iff := fun j => by
    filter_upwards [ae_GdP Q.R ν S (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Q.hAp
      (measurableSet_GdV D hlab H.hGdm) (H.ae_GdV hSm) j] with ω hω
    exact (rdP_mem Q.R (Q.hfull i) j ω).trans ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩

variable {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {Bst : ℝ} (Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Bst)

/-- the kernel of the experiment of a constructed patch is that of its record -/
theorem mixExp_K (hSm : MeasurableSet S) (hρb : 0 < ρb) (hcz : 0 < cz) (hct : 0 < ct)
    (hp : p = dw + 1) (i : Fin Q.Kp) (N j : ℕ) :
    (mixExp Q H hSm hρb hcz hct i).K UseFr j =
      (Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j := by
  rw [Q.κp_eq H Rc hp i N j]
  have key : ∀ (b b' : ℕ × ELab I p → ℝ × ℕ) (hb : Measurable b) (hb' : Measurable b')
      (L : Measure (ℕ × ELab I p)) [IsFiniteMeasure L], b = b' →
      expKernel L (psiP b) (measurable_psiP hb) = expKernel L (psiP b') (measurable_psiP hb') := by
    rintro b _ _ _ _ _ rfl; rfl
  exact congrArg (fun k => Kernel.map k (glE D Wf Pc.D (DmL Pc.D lq hlq Bq)))
    (key _ _ ((mixExp Q H hSm hρb hcz hct i).hψ UseFr)
      (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct)
      (lawP Q.R ν (lab := lab) S (Q.Ap i) (GdV D Gd) j) (binE_K hd).symm)

/-- the experiment of a constructed patch is that of its record -/
theorem mixExp_exper (hSm : MeasurableSet S) (hρb : 0 < ρb) (hcz : 0 < cz) (hct : 0 < ct)
    (hp : p = dw + 1) (i : Fin Q.Kp) (N j : ℕ) (u : unitAreaLocus A → ℝ)
    (hv : Measurable ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).v i N j)) :
    (mixExp Q H hSm hρb hcz hct i).exper UseFr j u =
      DiscreteLoss.experiment (stageMeas ν lab S) u
        ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).v i N j) hv
        ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j) := by
  unfold MixExp.exper
  rw [mixExp_K Q H (hνM := hνM) (hνC := hνC) Rc hSm hρb hcz hct hp i N j]
  have key : ∀ (v v' : unitAreaLocus A → ℤ × (ℕ × ELab I p)) (hv : Measurable v)
      (hv' : Measurable v') (k : Kernel (ℤ × (ℕ × ELab I p)) (ℕ × (atl D Wf).𝒜)), v = v' →
      DiscreteLoss.experiment (stageMeas ν lab S) u v hv k =
        DiscreteLoss.experiment (stageMeas ν lab S) u v' hv' k := by
    rintro v _ _ _ _ rfl; rfl
  exact key _ _ _ hv _ (v_W0 (Q.M (hνM := hνM) (hνC := hνC) H hp Rc) i N j).symm

end OfPatch

end MixDefs

end Sat22
end RationalBilliards
