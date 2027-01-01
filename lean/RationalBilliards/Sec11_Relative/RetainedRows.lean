/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RetainedRowsOfPatch
import RationalBilliards.Sec11_Relative.TerminalComparisonRows
import RationalBilliards.Sec07_Leaves.ListModelFromGraph

/-!
# The rows of a patch of the relative stage and the terminal comparison

The parameters `(q, z)` of the rows (`ParRow`, tex 4828–4830); a matched row whose terminal points
lie in the terminal graph has a possible parameter (`mem_W_of_near`); hence the forecast data of
the patch at every error level (`RelFcGeoL.at`, tex 4785–4834).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **`PairGeo0` for fewer rows** -/
def _root_.RationalBilliards.Sat7Rel.PairGeo0.mono {G : Cover (g := g) (κ := κ) μ}
    {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {P57 : Sat11Rel.Plane57 G PS}
    {Ret Ret' : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cb Cx CG CY CX Hl : ℝ} {M : ℕ}
    (Q : PairGeo0 s P hd Rf c j l EX HL P57 Ret b dsp ctr Cb Cx CG CY CX Hl M) (h : Ret' ⊆ Ret) :
    PairGeo0 s P hd Rf c j l EX HL P57 Ret' b dsp ctr Cb Cx CG CY CX Hl M :=
  { Q with
    hcube := h.trans Q.hcube
    hrow := fun t ht => Q.hrow t (h ht)
    hxn := fun t ht => Q.hxn t (h ht)
    hpt := fun t ht => Q.hpt t (h ht)
    hptc := fun t ht => Q.hptc t (h ht)
    hptx := fun t ht => Q.hptx t (h ht)
    hR57 := fun t ht => Q.hR57 t (h ht)
    hXn := fun t ht => Q.hXn t (h ht)
    hXi := fun t ht => Q.hXi t (h ht)
    hz := fun t ht => Q.hz t (h ht)
    hrk := fun t ht => Q.hrk t (h ht)
    hpos := fun t ht => Q.hpos t (h ht)
    htime := fun t ht => Q.htime t (h ht) }

/-- **`PairGeo` for fewer rows** -/
def _root_.RationalBilliards.Sat7Rel.PairGeo.mono {G : Cover (g := g) (κ := κ) μ}
    {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {P57 : Sat11Rel.Plane57 G PS}
    {Ret Ret' : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb Cx CG CY CS CX Hl : ℝ} {M : ℕ}
    (Q : PairGeo s P hd Rf c j l EX HL P57 Ret b dsp ctr Cπ Cb Cx CG CY CS CX Hl M) (h : Ret' ⊆ Ret) :
    PairGeo s P hd Rf c j l EX HL P57 Ret' b dsp ctr Cπ Cb Cx CG CY CS CX Hl M :=
  { Q.toPairGeo0.mono h with
    hang := Q.hang
    hSc := fun t ht => Q.hSc t (h ht) }

/-- **The parameter of a row** `(q, z) = par l t` (D; tex 4828–4830): it lies in the compact set of
parameters (C), `z ∈ Q(η) = S(η)^⊥` for the label `η` of the row, and the coordinates that the list
model reads are those of the vector `z ∈ K` in the orthonormal basis of `Q` -/
def ParRow (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) {Dat : Type} [MeasurableSpace Dat] {pc k : ℕ}
    (GM : GraphModel I Fm Dat pc k) {Q : Submodule ℝ (En K.d)}
    (b : OrthonormalBasis (Fin k) ℝ Q) (l : Dat) (t : Fin (pc + 1) → ℝ) : Prop :=
  GM.par l t ∈ GM.B ∧
  (GM.par l t).2 ∈ (I.SK Fm.eK (GM.lbl l : Measure (unitAreaLocus A)))ᗮ ∧
  cst I.G hd ((Fm.eK (GM.par l t).2 : I.G.V.K) : Fin I.G.V.dV → ℝ) =
    ∑ i, GM.crd l (GM.par l t).2 i • (b i : En K.d)

/-- **The matched point of a row and its terminal points** (tex 4785–4815, 4826–4827):
* (C) the terminal point `a_j p` of the source lies, with the label, in the compact graph `Γg`;
* (G) the partner lies in a conical period box `σ` of radius `r` at the marked point `p = Q.pt t` of
  the source (the pair of patches is small, tex 4783–4785);
* (D) it is the matched point: `w ∈ C_j ⊕ Q` with `x + w ∈ D'`, `D'` the graph of `H` over `D`
  ("project `x` to `D'` along `C_j ⊕ Q` and divide by the pairing with `y'`", tex 4786–4787);
* (C) its terminal point lies in the graph over the same label ("both terminal labels are genuine",
  tex 4812). -/
def TermRow {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {P57 : Sat11Rel.Plane57 G PS}
    {Ret : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb Cx CG CY CS CX Hl : ℝ} {M : ℕ}
    (Q : PairGeo s P hd Rf c j l EX HL P57 Ret b dsp ctr Cπ Cb Cx CG CY CS CX Hl M) (r : ℝ)
    (Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A))
    (η : ProbabilityMeasure (unitAreaLocus A)) (t : Fin (p + 1) → ℝ) : Prop :=
  (η, SL2.aSL (j : ℝ) • G.pr (Q.pt t)) ∈ Γg ∧
  ∃ (σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt) (w : En K.d), ConeBox G (Q.pt t) r σ ∧
    w ∈ LinearMap.range ((mChart G hd EX.toA.toInS.eV (Q.pt t) Q.xs).toLinearMap ∘ₗ
      (EX.toA.toInS.C.Sc (ctr t)).mulVecLin) ⊔ relQ G P hd s l.1.2 ∧
    (∃ u ∈ colSp (coneMatK G P hd l.1.2), Q.x₀ + ∑ k, t k • Q.w k + w =
      u + Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j l.1.2 l.2) u) ∧
    |G.V.Ωf (G.dev (Q.pt t)).1 (labRow G P l.2) - 1| * ‖(G.dev (Q.pt t)).2‖ < r ∧
    (G.dev (Q.pt t)).1 + (cst G hd).symm w ∈ ball (G.dev (Q.pt t)).1 r ∧
    labRow G P l.2 ∈ ball (G.dev (Q.pt t)).2 r ∧
    (η, SL2.aSL (j : ℝ) • G.pr (σ ((G.dev (Q.pt t)).1 + (cst G hd).symm w, labRow G P l.2))) ∈ Γg

/-- the averaged loss of a restriction of the sources whose loss is bounded at every visit, on top
of any other one -/
theorem sum_loss2 {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (H : ℕ → Set Ω)
    (A₁ : ℕ → ℕ → Set Ω) (Sb : ℕ → Set Ω) (j₀ : ℕ)
    {m₁ ε : ℝ≥0∞} (h1 : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ρ (H j ∩ (A₁ N j)ᶜ) ≤ N * m₁) (h2 : ∀ j, ρ (Sb j)ᶜ ≤ ε) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ρ (H j ∩ (A₁ N j ∩ Sb j)ᶜ) ≤ N * (m₁ + ε) := by
  filter_upwards [h1] with N k1
  calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), (ρ (H j ∩ (A₁ N j)ᶜ) + ε) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (measure_mono (t := (H j ∩ (A₁ N j)ᶜ) ∪ (Sb j)ᶜ) ?_).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl (h2 j)))
        intro z hz
        by_contra h
        simp only [mem_union, mem_inter_iff, mem_compl_iff, not_or, not_and, not_not] at h hz
        exact hz.2 (h.1 hz.1) h.2
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        refine add_le_add k1 (mul_le_mul_left ?_ _)
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- **The data of Lemmas 11.5, 11.6 on one patch in rank at least two, without error level** (see
the module docstring).  The fields are those of `Sat7Rel.RelFcInLT` (classes and quotes there),
except:
* `RtG` (C) replaces `Rt₀`: the rows with a good source and a retained partner; `hpairG` (D + G)
  asks at a pair of labels with such a row the label in the compact set, the geometry `PairGeo` of
  the rows and the parameter `ParRow`; `xr, wr` (D) the first rows of the pair,
  `x = xr + ∑ t_k wr_k`; **the matched point `TermRow` is not a field any more**: it is asked at
  almost every hit by `RelFcGeoL.Term`, which the provider proves
  (`Sec11_Relative/PartnerIsMatched.lean`);
* `hJj` (D): the splitting at the visit `j` is `S^{[j]}` (tex 4745–4747), so `L m ≤ j`: the late
  start is after `L m` ("First choose the compact bounds, then `m`, then sufficiently late visits");
* `hεP0` (C): the slack `ε_P` of Lemma 5.8 is below the rate `λ_n = -χ`;
* `Gsr, mS, hsrc, hmS` (C): the restrictions of the sources and their mean loss (Convention 8.1).
  this record is an intermediate one; the provider asks `RelFcGeoL0`
  (`Sec11_Relative/EarlierPointBounds.lean`), where
  the bounds of `S^{[j]}` and of the lift slopes, with their losses (tex 4747–4749, 4861), are no
  fields but proved;
* `hcovG` (G/C): almost every hit with a source in `Gsr` and a partner outside `Bad` is in
  `RtG`: the compact bounds of the pair (`PairGeo`, `ParRow`), no comparison of terminal points, no
  level;
  **Removed**: `hlblpar`, `LateSrc.hcov` (the terminal comparison, now proved).

Classes: `hRtG, hctrR, hctr, hρd` (D); `hpairG` (for its parts `hSc`, `hang`); `P57` (Lemma 5.7:
constructed on the stratum, `Sat11Rel.plane57`); `hcovG` (G/C); `hsrc` (C); `hJj, hεP0` (C); `hbd,
hthr, hεs, hAthr, hεA, hTU, hUthr, hεU, hεP, hthrS, hεS` (C, thresholds; jointly possible for all
large `m`); `hCdt, hmS, hCπ, hCb, hCX, hHl, hM, hCG, hCY, hCS` (C); `hCz, hCθ, hδj, hκn, hκ1, hκc,
hδr, hCk, hc₂X, hζ1, hsmall, hσ, hsG, hsR, hshare` (C). -/
structure RelFcGeoL (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) (RW : RelWalk I.G) (BL : BaseLaw RW)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {pc : ℕ}
    (P : PlaqueAtlas I.G Wf p₁) {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (R : ChartRestV2 P ρ W Bst) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (h : ℕ)
    (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L mm j₀ : ℕ) {𝒜p : Type} [MeasurableSpace 𝒜p]
    (H : ℕ → Set (unitAreaLocus A)) (labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p)
    (hlab : ∀ N j, Measurable (labp N j))
    (κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜)
    (cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ)
    (gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜) (εF : ℝ≥0∞)
    {Yb : Type} [MeasurableSpace Yb]
    (Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb) (Bad : Set Yb)
    (GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)) (ζ : ℝ) (HL : L114 RW Λn)
    (HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) Λn) (HU : ShearTailU I.G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail I.G PS BL.ρ χ) (hr : 1 ≤ I.G.V.r) (hnP : nP = (I.G.V.N - 2) / 2)
    (hPSm : Measurable PS) (hPSi : ∀ x, Function.Injective (PS x).mulVec)
    (VP : Sat8Rel.VisitPrem RW BL PS) :
    Type 1 where
  b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)
  RtG : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ))
  hRtG : ∀ N j, MeasurableSet (RtG N j)
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  m₀ : ℝ≥0∞
  εB : ℝ≥0∞
  N₀ : ℕ
  δ : ℝ
  Vd : VisitFree RW BL K.d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP
  ctrR : ∀ N j, ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ) →
    ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).Z
  hctrR : ∀ N j, Measurable (ctrR N j)
  Cd : ℝ≥0∞
  hρd : ρ ≤ Cd • BL.ρ
  hctr : ∀ N j, j₀ ≤ j → ∀ᵐ ω ∂(ρ.restrict (H j)), ∀ a,
    (Vd.EX N j).toA.toInS.pz (ctrR N j ((labp N j ω, a), cube j ω)) =
      SL2.aSL (-((Vd.EX N j).toA.toInS.Jv : ℝ)) • ω
  hbd : ∀ N j, j₀ ≤ j →
    Cd * ENNReal.ofReal ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).bound ≤ εB
  hthr : ∀ N j, j₀ ≤ j → (Vd.EX N j).toA.toInS.C.thrA * (Vd.EX N j).toA.toInS.C.thrU ≤
    C₁ * Real.exp ((Λn + ε) * (L * mm))
  εA : ℝ≥0∞
  εU : ℝ≥0∞
  εS : ℝ≥0∞
  εs : ℝ
  hεs : 0 < εs
  hAthr : ∀ N j, j₀ ≤ j → ((I.G.V.N - 2 + I.G.V.r + 2).choose (iPpin (I.G.V.N - 2) I.G.V.r) : ℝ) ^
    2 *
    Real.exp (((L * mm : ℕ) : ℝ) * (Λn + εs)) ≤ (Vd.EX N j).toA.toInS.C.thrA
  hεA : Cd * ENNReal.ofReal (tailA HA hεs (L * mm) (iPpin (I.G.V.N - 2) I.G.V.r)) ≤ εA
  TU : ℝ
  hTU : 1 ≤ TU
  hUthr : ∀ N j, j₀ ≤ j → 2 ^ (I.G.V.N - 2 + I.G.V.r + 2) * (((I.G.V.N - 2 + I.G.V.r + 2).factorial
    : ℝ) *
    TU ^ (I.G.V.N - 2 + I.G.V.r + 2)) ≤ (Vd.EX N j).toA.toInS.C.thrU
  hεU : Cd * ENNReal.ofReal (HU.bd TU) ≤ εU
  εP : ℝ
  hεP : 0 < εP
  hthrS : ∀ N j, j₀ ≤ j →
    (Vd.EX N j).toA.toInS.C.Cθ * Real.exp ((χ + εP) * ((L * mm : ℕ) : ℝ)) ≤
    Real.exp (-(lam - ε) * (L * mm))
  hεS : Cd * ENNReal.ofReal (tailS HS Vd.hMt hεP (L * mm)) ≤ εS
  Cπ : ℝ
  Cb : ℝ
  Cx : ℝ
  CG : ℝ
  CY : ℝ
  CS : ℝ
  CX : ℝ
  Hl : ℝ
  M : ℕ
  κn : ℝ
  δr : ℝ
  xr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → En K.d
  wr : ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) → Fin (pc + 1) → En K.d
  hJj : ∀ N j, j₀ ≤ j → Vd.Jv N j = j
  hεP0 : χ + εP < 0
  P57 : Sat11Rel.Plane57 I.G PS
  hpairG : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, {t | (l, t) ∈ RtG N j}.Nonempty →
    GM.lbl l ∈ GM.C ∧
    ∃ Q : PairGeo s P hd Rf c j (lwP gl l) (Vd.EX N j) HL P57 {t | (l, t) ∈ RtG N j} (b (gl l.1.2))
      (GM.model.model.toRelDisp76.dsp l) (fun t => ctrR N j (l, t)) Cπ Cb Cx CG CY CS CX Hl M,
    Q.x₀ = xr l ∧ Q.w = wr l ∧ ∀ t, (l, t) ∈ RtG N j → ParRow I Fm hd GM (b (gl l.1.2)) l t
  hCdt : Cd ≠ ⊤
  Gsr : ℕ → ℕ → Set (unitAreaLocus A)
  mS : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ (H j ∩ (Gsr N j)ᶜ) ≤ N * mS
  hcovG : ∀ N j, j₀ ≤ j →
    ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      q.1 ∈ Gsr N j → Φ N j q ∉ Bad → ((labp N j q.1, q.2), cube j q.1) ∈ RtG N j
  hmS : mS < m₀
  hCπ : 0 ≤ Cπ
  hCb : (pc : ℝ) + 2 ≤ Cb
  hCX : 1 ≤ CX
  hHl : 0 < Hl
  hM : 1 ≤ M * Hl
  hCG : 0 ≤ CG
  hCY : 0 ≤ CY
  hCS : 0 ≤ CS
  hCz : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) *
    (Cπ * (1 + CX * (CS * CX)) * (CG * Cx)) ≤ Cz
  hCθ : ∀ N j, j₀ ≤ j → CX * (CG * c * Cx + Cz * c) ≤ (Vd.EX N j).toA.toInS.C.Cθ
  hδj : CG * c * Real.exp (-(j₀ : ℝ)) * CY ≤ δr
  hκn : 0 ≤ κn
  hκ1 : κn ≤ 1
  hκc : κn * (2 * (Cx * CY)) ≤ 1
  hδr : 0 ≤ δr
  hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) * (1 + Cπ) ≤ Ck
  hc₂X : c₂ * CX ≤ 1
  hζ1 : ζ ≤ 1
  hsmall : CX * (Cπ * (1 + CX * (CS * CX)) * (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (2 * ζ))) ≤
    Real.exp (-(Dl + 2) * mm)
  hσ : 0 < κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δr
  hsG : GM.model.model.toRelDisp76.M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp
    (-(mm : ℝ)) /
    (tauRel h * c / Cb)) + (Module.finrank ℝ I.G.V.K - s : ℕ) *
      (M * ENNReal.ofReal (Hl * δ))) ≤ sG
  hsR : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δr) / Cb)) ≤ sR
  hshare : ((m₀ + (εA + εU + εS)) + εB) + (sG + sR) ≤ εF

/-- **The matched points of the retained rows and their terminal points** (tex 4785–4815): there are a
radius `r` of the boxes and a visit `j₂` such that from `j₂` on, at almost every hit of the
experiment with a retained row and a partner outside `Bad`, the row has a matched point in the box,
and its terminal points lie in the graph over its label (`TermRow`).  A step of the paper; the
provider proves it from the equation of the corrected partner
(`Sec11_Relative/PartnerIsMatched.lean`) -/
def RelFcGeoL.Term {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {RW : RelWalk I.G} {BL : BaseLaw RW}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas I.G Wf p₁} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)}
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ}
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ} {HL : L114 RW Λn}
    {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ} {hr : 1 ≤ I.G.V.r} {hnP : nP = (I.G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {VP : Sat8Rel.VisitPrem RW BL PS}
    (F : RelFcGeoL I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab κp
      cube gl εF Φ Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ j₂ : ℕ, ∀ N j, F.N₀ ≤ N → j₀ ≤ j → j₂ ≤ j →
    ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      q.1 ∈ F.Gsr N j → Φ N j q ∉ Bad → cube j q.1 ∈ {t | ((labp N j q.1, q.2), t) ∈ F.RtG N j} →
      ∀ Q : PairGeo s P hd Rf c j (lwP gl (labp N j q.1, q.2)) (F.Vd.EX N j) HL F.P57
        {t | ((labp N j q.1, q.2), t) ∈ F.RtG N j} (F.b (gl (labp N j q.1).2))
        (GM.model.model.toRelDisp76.dsp (labp N j q.1, q.2))
        (fun t => F.ctrR N j ((labp N j q.1, q.2), t))
        F.Cπ F.Cb F.Cx F.CG F.CY F.CS F.CX F.Hl F.M,
      Q.x₀ = F.xr (labp N j q.1, q.2) → Q.w = F.wr (labp N j q.1, q.2) →
        TermRow Q r GM.Γg (GM.lbl (labp N j q.1, q.2)) (cube j q.1)

/-- the splitting of the centers with its corrections (`VisitFree.EP` with the data named) -/
theorem visitFree_EP {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {d : ℕ} {Λn Dl δ : ℝ} {L mm : ℕ} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hr : 1 ≤ G.V.r}
    {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP) (N j : ℕ) :
    ∃ Pn : PinS (V.EX N j).toA.toInS PS V.Mt, Pn.Hc = V.Hc ∧ Pn.Kc = V.Kc := by
  rw [V.EX_eq]
  exact ⟨{ eθ := Equiv.refl _, Hc := V.Hc, Kc := V.Kc, hcorr := V.hcorr
           hScpin := fun z θ => Sat9Rel.splitOp_mulVec G PS V.Hc V.Kc (V.Jv N j) (V.eV N j) z.1 θ },
    rfl, rfl⟩

lemma mem_Kc_iff {G : Cover (g := g) (κ := κ) μ} {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (v : En K.d) : v ∈ Kc G hd ↔ ∃ k ∈ G.V.K, v = cst G hd k := by
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩

/-- **The hypotheses of the terminal comparison hold at a matched row** whose terminal point `Y`
satisfies the two events of Section 11.4 -/
theorem exists_matchRow {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {P57 : Sat11Rel.Plane57 G PS}
    {Ret : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb Cx CG CY CS CX Hl : ℝ} {M : ℕ}
    (Q : PairGeo s P hd Rf c j l EX HL P57 Ret b dsp ctr Cπ Cb Cx CG CY CS CX Hl M) {r : ℝ}
    {Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)}
    {η : ProbabilityMeasure (unitAreaLocus A)} {t : Fin (p + 1) → ℝ} (ht : t ∈ Ret)
    (hT : TermRow Q r Γg η t) {Mt : ℝ} (Pn : PinS EX.toA.toInS PS Mt)
    (hinj : Function.Injective EX.toA.toInS.pz) (hzg : ∀ z, EX.toA.toInS.pz z ∈ G.good)
    (hF : Sat9Rel.FlagAt G PS EX.toA.toInS.Jv (EX.toA.toInS.pz (ctr t)))
    (hJ : EX.toA.toInS.Jv = j)
    (hCπ : 0 ≤ Cπ) (hCS : 0 ≤ CS) (hCX : 0 ≤ CX)
    {Q₀ : Set G.Mt} {CQ : ℝ} (hCQ0 : 0 ≤ CQ)
    (hCQ : ∀ p ∈ Q₀, G.pr p ∈ G.good → ∀ u, ‖frV G p u‖ ≤ CQ * eucl u)
    {γ : G.Γ} (hγ : γ • SL2.aSL (j : ℝ) • Q.pt t ∈ Q₀)
    {B : Set (ℝ × (Fin G.V.dV → ℝ))} {zV : Fin G.V.dV → ℝ}
    (hB : ((dsp t).1, zV) ∈ B) (hzV : cst G hd zV = ∑ i, (dsp t).2.2 i • (b i : En K.d))
    {a δG : ℝ} (hP : SL2.aSL (j : ℝ) • G.pr (Q.pt t) ∈ Sat9Rel.PrefixGood G PS Pn.Hc Pn.Kc a j)
    (hGr : SL2.aSL (j : ℝ) • G.pr (Q.pt t) ∈ Sat9Rel.GrowGood G δG j) :
    (dsp t).1 = -Real.log (G.V.Ωf (G.dev (Q.pt t)).1 (labRow G P l.2)) ∧
    ∃ (σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt) (w : En K.d) (Sp Γ : En K.d →ₗ[ℝ] En K.d),
      MatchRow G hd Q₀ B r (CX * (CS * CX)) (Cπ * (1 + CX * (CS * CX))) (CG * c) (max Cx 0)
        (max CY 0) (CQ * CX) a δG j (Q.pt t) γ (colSp (coneMatK G P hd l.1.2)) Sp Γ
        (mCLM (relHm G P hd j l.1.2 l.2)) w zV (labRow G P l.2) σ ∧
      (η, SL2.aSL (j : ℝ) •
        G.pr (σ ((G.dev (Q.pt t)).1 + (cst G hd).symm w, labRow G P l.2))) ∈ Γg := by
  obtain ⟨-, σ, w, hbox, hw, ⟨u, huD, hu⟩, hqr, hub, hyb, hY'⟩ := hT
  set QX := Q.toPairGeoX hinj hzg with hQX
  obtain ⟨Pr, hPrD, hPrQ, hPrm, hPrn⟩ := Sat9Rel.exists_slopeProj hCπ Q.hang
  have hy2 : (G.dev (Q.pt t)).2 = labRow G P l.1.2 :=
    G.comp_fiber _ _ ((Q.hptc t ht).trans
      (P.comp_plaqueEv (y := (l.1.2.2, 0)) (show P.cmp l.1.2.2 ∈ G.completeC from Q.ha)).symm)
  have hgd : G.pr (Q.pt t) ∈ G.good := by rw [Q.hpt t ht]; exact hzg _
  have hxs : G.V.Ωf (G.dev (Q.pt t)).2 Q.xs ≠ 0 := by rw [hy2]; exact Q.hxs
  set Xc := mChart G hd EX.toA.toInS.eV (Q.pt t) Q.xs with hXc
  have hXK : (Kspace (G.V.N - 2) G.V.r).map
      (Xc.toLinearMap ∘ₗ Sat6RelGraph.augL EX.toA.toInS.eV) = Kc G hd := QX.hXK t ht
  obtain ⟨z, hzc⟩ : ∃ z : EX.toA.toInS.C.B.Z, z = ctr t := ⟨_, rfl⟩
  have hF : Sat9Rel.FlagAt G PS EX.toA.toInS.Jv (EX.toA.toInS.pz z) := by subst hzc; exact hF
  have hptz : G.pr (Q.pt t) = EX.toA.toInS.pz z := by subst hzc; exact Q.hpt t ht
  have hScz : ∀ θ, eucl (EX.toA.toInS.C.Sc z *ᵥ θ) ≤ CS * eucl θ := by subst hzc; exact Q.hSc t ht
  have hXP' : ∀ v ∈ Q.Pd, ∃ u ∈ colSpan (hatFrame G.relCocycle (EX.toA.toInS.pz z)
      (PS (EX.toA.toInS.pz z))), ∃ s, v = Xc (aug EX.toA.toInS.eV u s) := by
    subst hzc; exact QX.hXP' t ht
  have hw : w ∈ LinearMap.range (Xc.toLinearMap ∘ₗ (EX.toA.toInS.C.Sc z).mulVecLin) ⊔
      relQ G P hd s l.1.2 := by subst hzc; exact hw
  have hzQ : mCLM (relHm G P hd j l.1.2 l.2) (Q.x₀ + ∑ k, t k • Q.w k) -
      ∑ i, (dsp t).2.2 i • (b i : En K.d) ∈ colSp (coneMatK G P hd l.1.2) ⊔
        LinearMap.range (Xc.toLinearMap ∘ₗ (EX.toA.toInS.C.Sc z).mulVecLin) := by
    subst hzc; exact Q.hz t ht
  set Sp := Sat9Rel.splitPart Pn z Xc with hSp
  set Γ := Sat9Rel.gammaR Pn z Xc Pr with hΓ
  have hDP : ∀ v ∈ colSp (coneMatK G P hd l.1.2), v ∈ Q.Pd ⊔ Kc G hd := fun v hv => Q.hDP hv
  have hQP : ∀ v ∈ relQ G P hd s l.1.2, v ∈ Q.Pd ⊔ Kc G hd := fun v hv =>
    Submodule.mem_sup_right (relQ_le G P hd s l.1.2 hv)
  have hS0 : ∀ v ∈ Q.Pd ⊔ Kc G hd, Sp v = 0 := fun v hv =>
    Sat9Rel.splitPart_zero Pn hF hXK hXP' hv
  have hΓ0 : ∀ v ∈ Q.Pd ⊔ Kc G hd, Γ v = Pr v := fun v hv =>
    Sat9Rel.gammaR_of_mem Pn hF hXK hXP' Pr hv
  have hSr : ∀ θ, Sp (Xc (EX.toA.toInS.C.Sc z *ᵥ θ)) =
      Xc (EX.toA.toInS.C.Sc z *ᵥ θ) := fun θ => by
    rw [hSp, Sat9Rel.splitPart_apply, LinearEquiv.symm_apply_apply, Sat9Rel.Sc_eq Pn z θ,
      Sat9Rel.unB_aug, Sat9Rel.thetaZ_left Pn hF, Sat9Rel.Sc_eq Pn z θ]
  have hΓr : ∀ θ, Γ (Xc (EX.toA.toInS.C.Sc z *ᵥ θ)) = 0 := fun θ =>
    Sat9Rel.gammaR_split Pn hF Pr θ
  have hθ : ∀ v, eucl (Sat9Rel.thetaZ Pn z (Sat9Rel.unB EX.toA.toInS.eV (Xc.symm v))) ≤
      CX * ‖v‖ := fun v => (Sat9Rel.thetaZ_le Pn hF _).trans
    ((Sat9Rel.eucl_unB_le _ _).trans (Q.hXi t ht v))
  have hrowV : cst G hd (G.dev (Q.pt t)).1 = Q.x₀ + ∑ k, t k • Q.w k := Q.hptx t ht
  have hΩ : WithLp.ofLp (Q.x₀ + ∑ k, t k • Q.w k) ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P l.2) =
      G.V.Ωf (G.dev (Q.pt t)).1 (labRow G P l.2) := by
    rw [← hrowV]; exact omK_apply G hd _ _
  have htime : (dsp t).1 = -Real.log (G.V.Ωf (G.dev (Q.pt t)).1 (labRow G P l.2)) := by
    rw [Q.htime t ht, hΩ]
  refine ⟨htime, σ, w, Sp, Γ.toLinearMap, ?_, hY'⟩
  exact {
    hpc := by rw [Q.hptc t ht]; exact Q.ha
    hγ := hγ
    hSD := fun v hv => hS0 v (hDP v hv)
    hΓD := fun v hv => (hΓ0 v (hDP v hv)).trans (hPrD v hv)
    hSn := fun v => by
      rw [hSp, Sat9Rel.splitPart_apply, mul_assoc, mul_assoc]
      exact (Q.hXn t ht _).trans (mul_le_mul_of_nonneg_left ((hScz _).trans
        (mul_le_mul_of_nonneg_left (hθ v) hCS)) hCX)
    hΓn := fun v => Γ.le_of_opNorm_le (Sat9Rel.gammaR_le Pn hF hCX hCS (Q.hXn t ht) (Q.hXi t ht)
      hScz hPrn) v
    hΓK := fun v => (mem_Kc_iff hd _).1 (relQ_le G P hd s l.1.2 (hPrm _))
    hH := Q.hHc
    hxD := by rw [hrowV]; exact Q.hrow t ht
    hxn := by rw [hrowV]; exact (Q.hxn t ht).trans (le_max_left _ _)
    hyn := by rw [hy2]; exact Q.hyn0.trans (le_max_left _ _)
    hyn' := Q.hyn.trans (le_max_left _ _)
    hw := by
      obtain ⟨v, ⟨θ, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
      change Xc (EX.toA.toInS.C.Sc z *ᵥ θ) + q =
        Sp (Xc (EX.toA.toInS.C.Sc z *ᵥ θ) + q) + Γ (Xc (EX.toA.toInS.C.Sc z *ᵥ θ) + q)
      rw [map_add, map_add, hSr, hΓr, hS0 q (hQP q hq), hΓ0 q (hQP q hq), hPrQ q hq, add_zero,
        zero_add]
    hD' := ⟨u, huD, by rw [hrowV]; exact hu⟩
    hz := by
      obtain ⟨d', hd', e, ⟨θ, rfl⟩, he⟩ := Submodule.mem_sup.1 (hzQ)
      have h0 : Γ (mCLM (relHm G P hd j l.1.2 l.2) (Q.x₀ + ∑ k, t k • Q.w k) - cst G hd zV) = 0 :=
        by
        rw [hzV, ← he, map_add, hΓ0 d' (hDP d' hd'), hPrD d' hd', zero_add]
        exact hΓr θ
      rw [map_sub, sub_eq_zero] at h0
      have h2 : cst G hd zV ∈ relQ G P hd s l.1.2 := by
        rw [hzV]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
      rw [hrowV]
      exact h0.trans ((hΓ0 _ (hQP _ h2)).trans (hPrQ _ h2))
    hpos := by rw [← hΩ]; exact Q.hpos t ht
    hB := by rw [← htime]; exact hB
    hbox := hbox
    hqr := hqr
    hu := hub
    hy := hyb
    hSp := by
      set θ := Sat9Rel.thetaZ Pn z (Sat9Rel.unB EX.toA.toInS.eV (Xc.symm w)) with hθd
      refine ⟨frV G (Q.pt t) (Sat9Rel.sigZ Pn z θ), ?_, ?_⟩
      · rw [hSp, Sat9Rel.splitPart_apply, Sat9Rel.Sc_eq Pn z θ, hXc,
          mChart_aug hd _ hgd hxs, Pi.zero_apply, Pi.zero_apply, zero_smul, zero_smul, add_zero,
          add_zero]
        rfl
      · have h := transport_split_le Pn hF hCQ0 hCQ hptz hgd (γ := γ) (a := a)
          (by rw [hJ]; exact hγ) (by rw [hJ]; exact hP) θ
        rw [hJ] at h
        refine h.trans ?_
        calc CQ * (Real.exp (a * j) * eucl θ) ≤ CQ * (Real.exp (a * j) * (CX * ‖w‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hθ w) (Real.exp_pos _).le) hCQ0
          _ = _ := by ring
    hgr := fun v hv1 hv2 => by
      obtain ⟨u', s', h1⟩ := Sat10Rel.exists_aug EX.toA.toInS.eV (Xc.symm (cst G hd v))
      have h2 : cst G hd v = cst G hd (frV G (Q.pt t) u' +
          (s' 0 • Q.xs + s' 1 • (G.dev (Q.pt t)).2)) := by
        rw [← Xc.apply_symm_apply (cst G hd v), h1, hXc, mChart_aug hd _ hgd hxs]; rfl
      have h3 := (cst G hd).injective h2
      have h4 : s' 0 = 0 := by
        rw [h3, map_add, (frV_perp hgd u').2, map_add, map_smul, map_smul, G.V.Ωf_self, smul_zero,
          add_zero, zero_add, smul_eq_mul, mul_eq_zero, or_iff_left hxs] at hv2
        exact hv2
      have h5 : s' 1 = 0 := by
        rw [h3, h4, zero_smul, zero_add, map_add, (frV_perp hgd u').1, map_smul, G.dev_area,
          zero_add, smul_eq_mul, mul_one] at hv1
        exact hv1
      have h6 : v = frV G (Q.pt t) u' := by rw [h3, h4, h5, zero_smul, zero_smul, add_zero,
        add_zero]
      have h7 : eucl u' ≤ CX * ‖cst G hd v‖ := by
        have h8 := Sat9Rel.eucl_unB_le EX.toA.toInS.eV (Xc.symm (cst G hd v))
        rw [h1, Sat9Rel.unB_aug, ← h1] at h8
        exact h8.trans (Q.hXi t ht _)
      have h := transport_grow_le hCQ0 hCQ hgd hγ hGr u'
      rw [← h6] at h
      refine h.trans ?_
      calc CQ * (Real.exp ((1 - δG) * j) * eucl u') ≤
            CQ * (Real.exp ((1 - δG) * j) * (CX * ‖cst G hd v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le) hCQ0
        _ = _ := by ring }

/-- **A matched row whose terminal points lie in the graph has a possible parameter at the level
`e`**, from the terminal comparison: `hnear` is the conclusion of `row_terminal` for the
neighbourhood of radius `e` -/
theorem mem_W_of_near (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) {Dat : Type} [MeasurableSpace Dat]
    {pc k : ℕ} (GM : GraphModel I Fm Dat pc k) {e : ℝ}
    {η : ProbabilityMeasure (unitAreaLocus A)} {q : ℝ × EuclideanSpace ℝ (Fin Fm.dk)}
    (hqB : q ∈ GM.B) (hqQ : q.2 ∈ (I.SK Fm.eK (η : Measure (unitAreaLocus A)))ᗮ)
    {p p' : I.G.Mt} (hpg : I.G.pr p ∈ I.G.good) (γ : I.G.Γ)
    (hγc : I.G.comp (γ • p) ∈ I.G.completeC) (hy : (η, I.G.pr p) ∈ GM.Γg)
    (hy' : (η, I.G.pr p') ∈ GM.Γg)
    (hnear : dU (g := g) (κ := κ) A (I.G.pr (SL2.aSL q.1 •
      I.G.Rw ((Fm.eK q.2 : I.G.V.K) : Fin I.G.V.dV → ℝ) (γ • p))) (I.G.pr (γ • p')) < e) :
    q ∈ GM.model.W e η := by
  refine GM.mem_W_of_close hqB hqQ hy hy' (le_of_eq_of_le ?_ hnear.le)
  have h1 : I.G.pr (γ • p) = I.G.pr p := I.G.pr_deck γ p
  have h2 : Fm.J.map (Fm.eK q.2, I.G.pr p) =
      I.G.pr (I.G.Rw ((Fm.eK q.2 : I.G.V.K) : Fin I.G.V.dV → ℝ) (γ • p)) := by
    rw [← h1]
    exact Fm.J.descend (Fm.eK q.2) (γ • p) hγc (by rw [h1]; exact hpg.1)
  rw [I.G.pr_smul, I.G.pr_deck γ p', ← h2]

/-- a compact set of parameters, with the second component read in `V` -/
theorem isCompact_parV (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
    {B : Set (ℝ × EuclideanSpace ℝ (Fin Fm.dk))} (hB : IsCompact B) :
    IsCompact ((fun q : ℝ × EuclideanSpace ℝ (Fin Fm.dk) =>
      (q.1, ((Fm.eK q.2 : I.G.V.K) : Fin I.G.V.dV → ℝ))) '' B) :=
  hB.image (continuous_fst.prodMk (continuous_subtypeVal.comp
    (Fm.eK.continuous.comp continuous_snd)))

/-- the `e`-neighbourhood of the diagonal, read on the cover -/
theorem isOpen_near (I : StratumInputs 𝔐 μ) (e : ℝ) :
    IsOpen {q : I.G.Mt × I.G.Mt | dU (g := g) (κ := κ) A (I.G.pr q.1) (I.G.pr q.2) < e} := by
  have h1 : Continuous fun q : I.G.Mt × I.G.Mt => (I.G.pr q.1, I.G.pr q.2) :=
    (I.G.pr_cont.comp continuous_fst).prodMk (I.G.pr_cont.comp continuous_snd)
  have h2 := (continuous_dU (g := g) (κ := κ) (A := A)).comp h1
  exact h2.isOpen_preimage (Iio e) isOpen_Iio

/-- a property of the source that holds almost surely holds at almost every hit -/
theorem ae_compProd_fst {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y] {ν : Measure Z}
    [SFinite ν] (k : Kernel Z Y) [IsMarkovKernel k] {p : Z → Prop} (h : ∀ᵐ z ∂ν, p z) :
    ∀ᵐ q ∂(ν ⊗ₘ k), p q.1 := by
  rw [ae_iff] at h ⊢
  have h1 : (ν ⊗ₘ k) (Prod.fst ⁻¹' {z | ¬ p z}) = 0 :=
    le_antisymm ((Sat7Rel.compProd_fst_le ν k {z | ¬ p z}).trans_eq h) bot_le
  exact measure_mono_null (fun q hq => hq) h1

set_option maxHeartbeats 800000 in
/-- **The forecast data at every error level, constructed** (tex 4785–4834): the retained set at the
level `e` is `RtG` cut down to the possible parameters, and from some visit `j₁(e)` on it contains
almost every hit of `RtG` whose terminal point satisfies the two events of Section 11.4 -/
theorem RelFcGeoL.at {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} (hG : Sat7.ProperMod I.G)
    {RW : RelWalk I.G} {BL : BaseLaw RW}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas I.G Wf p₁} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)}
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)]
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ}
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ} {HL : L114 RW Λn}
    {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ} {hr : 1 ≤ I.G.V.r} {hnP : nP = (I.G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {VP : Sat8Rel.VisitPrem RW BL PS} (hc : 0 < c)
    (F : RelFcGeoL I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab κp
      cube gl εF Φ Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP) (hT : F.Term) {e : ℝ}
    (he : 0 < e) :
    Nonempty (RelFcInLT RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab κp
      cube gl εF Φ Bad GM.model.model.toRelDisp76 ζ e HL HA HU PS χ HS hr hnP hPSm hPSi VP) := by
  obtain ⟨r, hr0, j₂, hTm⟩ := hT
  obtain ⟨Q₀, hQ₀, hQc, hQl⟩ := GM.exists_liftCompact hG
  obtain ⟨CQ, hCQ0, -, hCQ⟩ := exists_frV_bound (G := I.G) hQ₀
  have hCX : 0 ≤ F.CX := zero_le_one.trans F.hCX
  obtain ⟨j₁, hj₁⟩ := row_terminal hd hQ₀ (fun p hp => (hQc p hp).1) (isCompact_parV I Fm GM.hB)
    (by rintro _ ⟨q, -, rfl⟩; exact (Fm.eK q.2).2) (isOpen_near I e)
    (fun p => by change dU (g := g) (κ := κ) A _ _ < e; rw [dU_self]; exact he) hr0
    (CSp := F.CX * (F.CS * F.CX)) (CΓ := F.Cπ * (1 + F.CX * (F.CS * F.CX))) (CH := F.CG * c)
    (Cx := max F.Cx 0) (CY := max F.CY 0) (CC := CQ * F.CX) (a := χ + F.εP)
    (δG := VP.grow.choose)
    (mul_nonneg hCX (mul_nonneg F.hCS hCX))
    (mul_nonneg F.hCπ (add_nonneg zero_le_one (mul_nonneg hCX (mul_nonneg F.hCS hCX))))
    (mul_nonneg F.hCG hc.le) (le_max_right _ _) (le_max_right _ _) (mul_nonneg hCQ0 hCX) F.hεP0
    VP.grow.choose_spec.choose_spec.choose_spec.1
  -- the possible rows
  set Pos : Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ)) :=
    {q | GM.lbl q.1 ∈ GM.C ∧ GM.par q.1 q.2 ∈ GM.model.W e (GM.lbl q.1)} with hPos
  have hPosm : MeasurableSet Pos := GM.measurableSet_pos e
  set Rt : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ)) :=
    fun N j => if F.N₀ ≤ N then F.RtG N j ∩ Pos else F.RtG N j with hRt
  have hRtG : ∀ N j, Rt N j ⊆ F.RtG N j := fun N j => by
    simp only [hRt]; split_ifs; exacts [inter_subset_left, subset_rfl]
  -- the centers and their flags, for almost every hit
  have hflag : ∀ N j, j₀ ≤ j → ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      (∀ a, (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j ((labp N j q.1, a), cube j q.1)) =
        SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • q.1) ∧
      Sat9Rel.FlagAt I.G PS (F.Vd.EX N j).toA.toInS.Jv
        (SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • q.1) := fun N j hj => by
    refine ae_compProd_fst (ν := ρ.restrict (H j)) (p := fun ω => (∀ a, (F.Vd.EX N j).toA.toInS.pz
        (F.ctrR N j ((labp N j ω, a), cube j ω)) =
          SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • ω) ∧
        Sat9Rel.FlagAt I.G PS (F.Vd.EX N j).toA.toInS.Jv
          (SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • ω)) ((κp N j).comap (labp N j) (hlab N j))
            ?_
    refine (F.hctr N j hj).and ?_
    refine ae_restrict_of_ae ?_
    have hac : ρ ≪ BL.ρ := Measure.absolutelyContinuous_of_le_smul F.hρd
    exact hac.ae_le (VP.flag _)
  refine ⟨{
    b := F.b
    Rt₀ := Rt
    hRt₀ := fun N j => by
      simp only [hRt]; split_ifs; exacts [(F.hRtG N j).inter hPosm, F.hRtG N j]
    sG := F.sG
    sR := F.sR
    m₀ := F.m₀
    εB := F.εB
    N₀ := F.N₀
    δ := F.δ
    Vd := F.Vd
    ctrR := F.ctrR
    hctrR := F.hctrR
    Cd := F.Cd
    hρd := F.hρd
    hctr := F.hctr
    hbd := F.hbd
    hthr := F.hthr
    εA := F.εA
    εU := F.εU
    εS := F.εS
    εs := F.εs
    hεs := F.hεs
    hAthr := F.hAthr
    hεA := F.hεA
    TU := F.TU
    hTU := F.hTU
    hUthr := F.hUthr
    hεU := F.hεU
    εP := F.εP
    hεP := F.hεP
    hthrS := F.hthrS
    hεS := F.hεS
    hlblpar := fun N j hN _ l t hlt => by
      simp only [hRt, hN, ↓reduceIte] at hlt
      exact hlt.2
    Cπ := F.Cπ
    Cb := F.Cb
    Cx := F.Cx
    CG := F.CG
    CY := F.CY
    CS := F.CS
    CX := F.CX
    Hl := F.Hl
    M := F.M
    κn := F.κn
    δr := F.δr
    P57 := F.P57
    hpair := fun N j hN hj l hne => by
      have hss : {t | (l, t) ∈ retC (rt0 (Rt N j) (F.ctrR N j) ((F.Vd.EX N j).toA.toInS.C.bc lam ε))
          (F.ctrR N j) ((F.Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).B} ⊆
          {t | (l, t) ∈ F.RtG N j} := fun t ht => hRtG N j ht.1.1
      obtain ⟨-, Q, -⟩ := F.hpairG N j hN hj l (hne.mono hss)
      exact ⟨Q.mono hss⟩
    hCdt := F.hCdt
    LC := {
      Gsr := F.Gsr
      mS := F.mS
      hsrc := F.hsrc
      j₁ := max j₁ j₂
      hcov := fun N j hj hj1 => ?_
      hm := F.hmS }
    hCπ := F.hCπ
    hCb := F.hCb
    hCX := F.hCX
    hHl := F.hHl
    hM := F.hM
    hCG := F.hCG
    hCY := F.hCY
    hCS := F.hCS
    hCz := F.hCz
    hCθ := F.hCθ
    hδj := F.hδj
    hκn := F.hκn
    hκ1 := F.hκ1
    hκc := F.hκc
    hδr := F.hδr
    hCk := F.hCk
    hc₂X := F.hc₂X
    hζ1 := F.hζ1
    hsmall := F.hsmall
    hσ := F.hσ
    hsG := F.hsG
    hsR := F.hsR
    hshare := F.hshare }⟩
  by_cases hN : F.N₀ ≤ N
  swap
  · filter_upwards [F.hcovG N j hj] with q h1 hs hgd hb
    simp only [hRt, hN, ↓reduceIte]; exact h1 hs hb
  filter_upwards [F.hcovG N j hj, hflag N j hj, hTm N j hN hj ((le_max_right _ _).trans hj1)]
    with q h1 ⟨h2, h3⟩ hTq hs hgd hb
  have hin := h1 hs hb
  simp only [hRt, hN, ↓reduceIte]
  refine ⟨hin, ?_⟩
  obtain ⟨hlC, Q, hQx, hQw, hQ⟩ := F.hpairG N j hN hj _ ⟨_, hin⟩
  obtain ⟨hpB, hpQ, hpc⟩ := hQ _ hin
  have hT := hTq hs hb hin Q hQx hQw
  refine ⟨hlC, ?_⟩
  have hJ : (F.Vd.EX N j).toA.toInS.Jv = j := (F.Vd.EX_Jv N j).trans (F.hJj N j hj)
  have hpt := Q.hpt _ hin
  have hY : SL2.aSL (j : ℝ) • I.G.pr (Q.pt (cube j q.1)) = q.1 := by
    rw [hpt, h2 q.2, hJ, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  obtain ⟨Pn, hPH, hPK⟩ := visitFree_EP F.Vd N j
  have hpt' : I.G.pr (SL2.aSL (j : ℝ) • Q.pt (cube j q.1)) = q.1 := by rw [I.G.pr_smul]; exact hY
  obtain ⟨γ, hγ⟩ := hQl _ hT.1 (SL2.aSL (j : ℝ) • Q.pt (cube j q.1)) (I.G.pr_smul _ _)
  obtain ⟨htime, σ, w, Sp, Γ, hMR, hY'⟩ := exists_matchRow Q hin hT Pn (F.Vd.pz_emb N j).injective
    (F.Vd.pz_good N j) (by
      have h4 := h3
      rw [← h2 q.2] at h4
      exact h4) hJ F.hCπ F.hCS hCX hCQ0 hCQ hγ
    (B := (fun q : ℝ × EuclideanSpace ℝ (Fin Fm.dk) =>
      (q.1, ((Fm.eK q.2 : I.G.V.K) : Fin I.G.V.dV → ℝ))) '' GM.B)
    ⟨_, hpB, rfl⟩ hpc (a := χ + F.εP) (δG := VP.grow.choose)
    (by rw [hPH, hPK, hY]; exact hgd.1) (by rw [hY]; exact hgd.2)
  have hn := hj₁ j ((le_max_left _ _).trans hj1) _ _ _ _ _ _ _ _ _ _ hMR
  rw [← htime] at hn
  have hgood : I.G.pr (SL2.aSL (j : ℝ) • Q.pt (cube j q.1)) ∈ I.G.good := by
    rw [← I.G.pr_deck γ]; exact (hQc _ hγ).2
  refine mem_W_of_near I Fm GM hpB hpQ (p := SL2.aSL (j : ℝ) • Q.pt (cube j q.1))
    (p' := SL2.aSL (j : ℝ) • σ ((I.G.dev (Q.pt (cube j q.1))).1 + (cst I.G hd).symm w,
      labRow I.G P q.2)) hgood γ (hQc _ hγ).1 ?_ ?_ hn
  · rw [I.G.pr_smul]; exact hT.1
  · rw [I.G.pr_smul]; exact hY'

end Sat10Rel
end RationalBilliards
