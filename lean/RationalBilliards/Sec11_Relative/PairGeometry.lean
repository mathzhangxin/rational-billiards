/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.EarlierPointBounds
import RationalBilliards.Sec11_Relative.PlaneOfPlaqueLabelAlgebra

/-!
# The geometry of the matched rows of the relative stage

A matched row (`RowReal`, tex 4497, 4783–4785, 4872–4874) is the section point over its centre; the
geometry of the retained rows of a pair of labels (`PairGeo1`) follows from facts about the plaque
labels of the sources and of the partners.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology
namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel Sat10Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **A matched row of the experiment** (tex 4497, 4783–4785, 4872–4874, 4911–4917): `a` the label
of the source, `z` its marked point, `x` its first row, `a'` the label of the drawn partner -/
structure RowReal {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (R : Set (unitAreaLocus A)) (s : ℕ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c : ℝ) (j : ℕ) (a a' : ℕ × P.𝒜) (z : G.Mt)
    (x : En K.d) : Prop where
  pln : PlnAt G PS R s P a z
  row : x = cst G hd (G.dev z).1
  rk : ∀ u ∈ colSp (coneMatK G P hd a),
    u - (WithLp.ofLp u ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P a)) • x +
      (WithLp.ofLp u ⬝ᵥ omK G hd *ᵥ WithLp.ofLp x) •
        WithLp.toLp 2 (rowCast G hd (labRow G P a)) ∈ colSp (Rf a)
  tr : IsUnit ((labFrame G P a).transpose * labFrame G P a').det
  yD : WithLp.toLp 2 (rowCast G hd (labRow G P a')) ∈ colSp (coneMatK G P hd a')
  gr : ∀ v ∈ colSp (coneMatK G P hd a),
    ‖mCLM (relHm G P hd j a a') v‖ ≤ 2 * ((K.d : ℝ) * K.d) * c * ‖v‖
  pos : 0 < WithLp.ofLp x ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P a')

/-- **The bounds of a matched row** (tex 2941–2950, 4783–4786): `x₀, w` the base row and the frame
of the plaque, a bounded basis of its plane, bounded rows, and the first direction of the cube is
`y` with a half chord length `hl` between two bounds ("chords parallel to `y`", tex 4865) -/
structure RowBd (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV) {q : ℕ} (C₀ : ℝ)
    (a a' : ℕ × P.𝒜) (x₀ : En K.d) (w : Fin q → En K.d) (x : En K.d) : Prop where
  basis : ∀ v ∈ colSp (coneMatK G P hd a), ∃ (a₀ : ℝ) (e : Fin q → ℝ),
    v = a₀ • x₀ + ∑ i, e i • w i ∧ |a₀| + ∑ i, |e i| ≤ C₀ * ‖v‖
  xn : ‖x‖ ≤ C₀
  yn : ‖WithLp.toLp 2 (rowCast G hd (labRow G P a'))‖ ≤ C₀
  yn0 : ‖WithLp.toLp 2 (rowCast G hd (labRow G P a))‖ ≤ C₀
  chord : ∀ k : Fin q, k.1 = 0 → ∃ hl : ℝ, 0 < hl ∧ hl ≤ C₀ ∧ 1 ≤ C₀ * hl ∧
    w k = hl⁻¹ • WithLp.toLp 2 (rowCast G hd (labRow G P a))

lemma RowBd.cast {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} {P : PlaqueAtlas G Wf p} {K : DiscreteConstants} {hd : K.d = G.V.dV} {q q' : ℕ} {C₀ : ℝ}
    {a a' : ℕ × P.𝒜} {x₀ : En K.d} {w : Fin q → En K.d} {x : En K.d}
    (h : RowBd G P hd C₀ a a' x₀ w x) (e : q' = q) :
    RowBd G P hd C₀ a a' x₀ (fun k => w (Fin.cast e k)) x := by
  subst e; exact h

/-- the first row of the base point of the plaque of a label, `x_*` -/
noncomputable def baseX (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    (a : ℕ × P.𝒜) : Fin G.V.dV → ℝ := (G.dev (P.plaqueEv (a.2, 0))).1

/-- **the period chart at the marked source, with the base row of the plaque as first axis, is
bounded with its inverse** (tex 812, 4497–4504); proved for the retained sources of the patches,
which lie in one compact set (`Sat15Rel.cptC_spec`) -/
def ChartBd (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV) (C₀ : ℝ)
    (a : ℕ × P.𝒜) (z : G.Mt) : Prop :=
  ∀ e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2),
    (∀ v, ‖Sat10Rel.mChart G hd e z (baseX G P a) v‖ ≤ C₀ * eucl v) ∧
      ∀ v, eucl ((Sat10Rel.mChart G hd e z (baseX G P a)).symm v) ≤ C₀ * ‖v‖

/-- **The geometry of the retained rows of one pair of labels, as asked**: `Sat7Rel.PairGeo0`
(quotes there) without what is proved (`PairGeo1.toPairGeo0`): the marked point of the row `t` is
the section point over its center, `x_*` the base row `baseX` of the plaque.

Classes: `hcube, hz, htime` (D).  The bounds of the rows and of the frame, the chords along `y`
and the positive pairing are proved (`RowBd`, `RowReal.pos`) -/
structure PairGeo1 {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {p : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {hr : 1 ≤ G.V.r}
    (j : ℕ) (l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜))
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi) (HL : L114 RW Λn)
    (Ret : Set (Fin (p + 1) → ℝ))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2))
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ))
    (ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z)
    (x₀ : En K.d) (w : Fin (p + 1) → En K.d) : Prop where
  hcube : Ret ⊆ Icc 0 1
  hz : ∀ t ∈ Ret, mCLM (relHm G P hd j l.1.2 l.2) (x₀ + ∑ k, t k • w k) -
      ∑ i, (dsp t).2.2 i • (b i : En K.d) ∈
    colSp (coneMatK G P hd l.1.2) ⊔
      LinearMap.range ((Sat10Rel.mChart G hd EX.toA.toInS.eV
        (G.sec (EX.toA.toInS.pz (ctr t))) (baseX G P l.1.2)).toLinearMap ∘ₗ
        (EX.toA.toInS.C.Sc (ctr t)).mulVecLin)
  htime : ∀ t ∈ Ret, (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK G hd *ᵥ rowCast G hd (labRow G P l.2))

/-- **The geometry of the retained rows of a pair of labels, at matched rows of the experiment**
(tex 4497–4504, 4783–4812, 4865–4874), see the module docstring -/
noncomputable def PairGeo1.toPairGeo0 {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G}
    {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} {s : ℕ} {p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    (P57 : Sat11Rel.Plane57 G PS)
    {Ret : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {x₀ : En K.d} {w : Fin (p + 1) → En K.d}
    {C₀ Cb Cx CG CX CY Hl : ℝ} {M : ℕ}
    (Q : PairGeo1 s P hd j l EX HL Ret b dsp ctr x₀ w) (hne : Ret.Nonempty)
    (hc : 0 ≤ c) (hCG : 2 * ((K.d : ℝ) * K.d) ≤ CG)
    (hg : ∀ t ∈ Ret, EX.toA.toInS.pz (ctr t) ∈ G.good)
    (hreal : ∀ t ∈ Ret, RowReal PS P57.R s P hd Rf c j l.1.2 l.2
      (G.sec (EX.toA.toInS.pz (ctr t))) (x₀ + ∑ k, t k • w k))
    (hC₀b : C₀ ≤ Cb) (hC₀x : C₀ ≤ Cx) (hC₀Y : C₀ ≤ CY) (hC₀H : C₀ ≤ Hl) (hC₀M : C₀ ≤ M)
    (hC₀X : C₀ ≤ CX)
    (hbd : ∀ t ∈ Ret, RowBd G P hd C₀ l.1.2 l.2 x₀ w (x₀ + ∑ k, t k • w k))
    (hch : ∀ t ∈ Ret, ChartBd G P hd C₀ l.1.2 (G.sec (EX.toA.toInS.pz (ctr t)))) :
    PairGeo0 s P hd Rf c j l EX HL P57 Ret b dsp ctr Cb Cx CG CY CX Hl M := by
  have h₀ := hreal _ hne.some_mem
  have ha := h₀.pln.2.2.2.1
  have hbx : baseX G P l.1.2 ∈ LinearMap.range (coneV G P l.1.2.2) := by
    rw [baseX, dev_plaqueEv_fst G P ha]; exact ⟨_, rfl⟩
  have hby : G.V.Ωf (baseX G P l.1.2) (labRow G P l.1.2) = 1 := by
    rw [← labRow_eq G P ha 0]; exact G.dev_area _
  have hyb : G.V.Ωf (labRow G P l.1.2) (baseX G P l.1.2) = -1 := by
    have h := G.V.Ωf_self (baseX G P l.1.2 + labRow G P l.1.2)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self,
      hby] at h
    linarith
  have hrow : ∀ t ∈ Ret, (G.dev (G.sec (EX.toA.toInS.pz (ctr t)))).2 = labRow G P l.1.2 :=
    fun t ht => (hreal t ht).pln.row
  have hyR : labRow G P l.1.2 ∈ LinearMap.range (coneV G P l.1.2.2) := by
    have h := h₀.pln.row_mem
    rwa [h₀.pln.row] at h
  have hKc : Kc G hd = G.V.K.map (cst G hd).toLinearMap := by
    rw [Kc, ← Submodule.map_comp]; rfl
  exact {
    ha := ha
    hs := by
      have h1 := finrank_relQnat G P hd l.1.2
      have h2 := h₀.pln.finrank_inf (hPSi _) hd
      omega
    htr := h₀.tr
    Pd := (Sat11Rel.cenPl G PS (G.sec (EX.toA.toInS.pz (ctr hne.some))) ⊔
      Submodule.span ℝ {baseX G P l.1.2}).map
        ((toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap)
    hPD := by
      rw [colSp_eq_map]
      exact Submodule.map_mono (h₀.pln.plane_le hbx)
    hDP := by
      rw [colSp_eq_map, hKc]
      refine (Submodule.map_mono (h₀.pln.le_plane hbx ?_)).trans (le_of_eq (Submodule.map_sup _ _
          _))
      rw [hrow _ hne.some_mem, hby]; exact one_ne_zero
    x₀ := x₀
    w := w
    hbasis := fun v hv => by
      obtain ⟨a₀, e, h1, h2⟩ := (hbd _ hne.some_mem).basis v hv
      exact ⟨a₀, e, h1, h2.trans (mul_le_mul_of_nonneg_right hC₀b (norm_nonneg _))⟩
    hcube := Q.hcube
    hrow := fun t ht => by
      rw [(hreal t ht).row, colSp_eq_map]
      exact ⟨_, (hreal t ht).pln.fst_mem, rfl⟩
    hxn := fun t ht => (hbd t ht).xn.trans hC₀x
    hHc := fun v hv => (h₀.gr v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCG hc) (norm_nonneg _))
    xs := baseX G P l.1.2
    hxs := by rw [hyb]; norm_num
    pt := fun t => G.sec (EX.toA.toInS.pz (ctr t))
    hpt := fun t ht => G.pr_sec _ (hg t ht).2
    hptc := fun t ht => (hreal t ht).pln.2.2.1
    hptx := fun t ht => (hreal t ht).row.symm
    p₀ := G.sec (EX.toA.toInS.pz (ctr hne.some))
    hp₀ := h₀.pln.1
    hp₀c := h₀.pln.2.2.1
    hPd := rfl
    hR57 := fun t ht => (hreal t ht).pln.1
    hXn := fun t ht v => ((hch t ht _).1 v).trans
      (mul_le_mul_of_nonneg_right hC₀X (eucl_nonneg _))
    hXi := fun t ht v => ((hch t ht _).2 v).trans
      (mul_le_mul_of_nonneg_right hC₀X (norm_nonneg _))
    hz := Q.hz
    hl := (hbd _ hne.some_mem).chord 0 rfl |>.choose
    hhl := ((hbd _ hne.some_mem).chord 0 rfl).choose_spec.1
    hlH := ((hbd _ hne.some_mem).chord 0 rfl).choose_spec.2.1.trans hC₀H
    hlM := ((hbd _ hne.some_mem).chord 0 rfl).choose_spec.2.2.1.trans
      (mul_le_mul_of_nonneg_right hC₀M ((hbd _ hne.some_mem).chord 0 rfl).choose_spec.1.le)
    hw0 := ((hbd _ hne.some_mem).chord 0 rfl).choose_spec.2.2.2
    hyD := by
      rw [colSp_eq_map]
      exact ⟨labRow G P l.1.2, hyR, rfl⟩
    hyD' := h₀.yD
    hyn := (hbd _ hne.some_mem).yn.trans hC₀Y
    hyn0 := (hbd _ hne.some_mem).yn0.trans hC₀Y
    hrk := fun t ht => (hreal t ht).rk
    hpos := fun t ht => (hreal t ht).pos
    htime := Q.htime }

/-- **The restriction of the rows of a pair to a smaller set** -/
theorem PairGeo1.mono {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} {s : ℕ} {p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {Ret Ret' : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {x₀ : En K.d} {w : Fin (p + 1) → En K.d}
    (Q : PairGeo1 s P hd j l EX HL Ret b dsp ctr x₀ w) (h : Ret' ⊆ Ret) :
    PairGeo1 s P hd j l EX HL Ret' b dsp ctr x₀ w :=
  { Q with
    hcube := h.trans Q.hcube
    hz := fun t ht => Q.hz t (h ht)
    htime := fun t ht => Q.htime t (h ht) }

/-- **The data of Lemmas 11.5, 11.6 on one patch in rank at least two, as asked**:
`Sat10Rel.RelFcGeoL0` (classes and quotes there) with `PairGeo1` in the place of `PairGeo0`. `hCGd`
(C): the constant `C_G` of the graph maps dominates `2 d²`, the constant of the cells.

Classes, those of `RelFcGeoL0`: `hRtG, hctrR, hctr, hρd, hJj` (D); `hpairG` (kept at the
unfavourable class: bounds over the compact restriction and chords, but also the tie of the
displacement, `PairGeo1`); `hcovG, hsrc` (kept at the unfavourable class); `hεP0, hbd, hthr, hεs,
hAthr, hεA, hTU, hUthr, hεU, hεP, hthrS, hεS` (C, thresholds; jointly possible for all large `m`);
`hCdt, hmS, hCπ, hCb, hCX, hHl, hM, hCG, hCGd, hCY, hC₀b, hC₀x, hC₀Y, hC₀H, hC₀M, hCS, hCS₀, hCl₀,
hCz, hCθ, hδj, hκn, hκ1, hκc, hδr, hCk, hc₂X, hζ1, hsmall, hσ, hsG, hsR, hshare` (C). -/
structure RelFcGeoL1 (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn) (RW : RelWalk I.G) (BL : BaseLaw
  RW)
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
    (VP : Sat8Rel.VisitPrem RW BL PS) (εSb : ℝ≥0∞) (CS₀ Cl₀ : ℝ) (C₀ : ℝ) :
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
  hC₀b : C₀ ≤ Cb
  hC₀x : C₀ ≤ Cx
  hC₀Y : C₀ ≤ CY
  hC₀H : C₀ ≤ Hl
  hC₀M : C₀ ≤ M
  hC₀X : C₀ ≤ CX
  hJj : ∀ N j, j₀ ≤ j → Vd.Jv N j = j
  hεP0 : χ + εP < 0
  P57 : Sat11Rel.Plane57 I.G PS
  hpairG : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, {t | (l, t) ∈ RtG N j}.Nonempty →
    GM.lbl l ∈ GM.C ∧
    (PairGeo1 s P hd j (lwP gl l) (Vd.EX N j) HL {t | (l, t) ∈ RtG N j}
      (b (gl l.1.2)) (GM.model.model.toRelDisp76.dsp l) (fun t => ctrR N j (l, t))
      (xr l) (wr l)) ∧
    ∀ t, (l, t) ∈ RtG N j → ParRow I Fm hd GM (b (gl l.1.2)) l t
  hCdt : Cd ≠ ⊤
  Gsr : ℕ → ℕ → Set (unitAreaLocus A)
  mS : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ (H j ∩ (Gsr N j)ᶜ) ≤ N * mS
  hcovG : ∀ N j, j₀ ≤ j →
    ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      q.1 ∈ Gsr N j → Φ N j q ∉ Bad → ((labp N j q.1, q.2), cube j q.1) ∈ RtG N j
  hCS₀ : CS₀ ≤ CS
  hCl₀ : CX * ((1 + Cl₀) * CX) ≤ Cπ
  hmS : mS + Cd * εSb < m₀
  hCπ : 0 ≤ Cπ
  hCb : (pc : ℝ) + 2 ≤ Cb
  hCX : 1 ≤ CX
  hHl : 0 < Hl
  hM : 1 ≤ M * Hl
  hCG : 0 ≤ CG
  hCGd : 2 * ((K.d : ℝ) * K.d) ≤ CG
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

set_option maxHeartbeats 800000 in
/-- **The data of the retained rows of a patch in rank at least two**, see the module docstring:
`θ` reads the source from the label of its patch and its cube coordinate, `hreal` says that almost
every pair of the experiment is a matched row (`RowReal`) -/
theorem RelFcGeoL1.exists_geoL0 {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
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
    [hκ : ∀ N j, IsMarkovKernel (κp N j)] {εSb : ℝ≥0∞} {CS₀ Cl₀ C₀ : ℝ}
    [StandardBorelSpace 𝒜p] (hc : 0 ≤ c) (hcubem : ∀ j, Measurable (cube j))
    (F : RelFcGeoL1 I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab
      κp cube gl εF Φ Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP εSb CS₀ Cl₀
      C₀)
    (θ : ℕ → 𝒜p × (Fin (pc + 1) → ℝ) → unitAreaLocus A) (hθm : ∀ j, Measurable (θ j))
    (hθ : ∀ N j, j₀ ≤ j → ∀ᵐ ω ∂(ρ.restrict (H j)), θ j ((labp N j ω).2, cube j ω) = ω)
    (Dm : ℕ → Set (unitAreaLocus A)) (hDm : ∀ j, MeasurableSet (Dm j))
    (hGD : ∀ N j q, q.1 ∈ F.Gsr N j → Φ N j q ∉ Bad → q.1 ∈ Dm j)
    (hreal : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)), q.1 ∈ Dm j →
        RowReal PS F.P57.R s P hd Rf c j (gl (labp N j q.1).2) q.2
          (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
          (F.xr (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.wr (labp N j q.1, q.2) k) ∧
        RowBd I.G P hd C₀ (gl (labp N j q.1).2) q.2 (F.xr (labp N j q.1, q.2))
          (F.wr (labp N j q.1, q.2))
          (F.xr (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.wr (labp N j q.1, q.2) k) ∧
        ChartBd I.G P hd C₀ (gl (labp N j q.1).2) (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))) :
    ∃ F' : RelFcGeoL0 I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab
      κp cube gl εF Φ Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP εSb CS₀ Cl₀,
      F'.P57 = F.P57 ∧ F'.Vd.Hc = F.Vd.Hc ∧ F'.Vd.Kc = F.Vd.Kc ∧ F'.xr = F.xr ∧ F'.wr = F.wr ∧
        F'.Gsr = F.Gsr := by
  classical
  have hMk : ∀ N j, IsMarkovKernel ((κp N j).comap (labp N j) (hlab N j)) := fun N j =>
    Kernel.IsMarkovKernel.comap _ _
  -- the pair of the experiment, read from a row, and the row of a pair
  set gm : ℕ → ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ) →
      unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 :=
    fun j x => (θ j (x.1.1.2, x.2), x.1.2) with hgm
  set fm : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 →
      ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ) :=
    fun N j q => ((labp N j q.1, q.2), cube j q.1) with hfm
  have hgmm : ∀ j, Measurable (gm j) := fun j =>
    ((hθm j).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hfmm : ∀ N j, Measurable (fm N j) := fun N j =>
    (((hlab N j).comp measurable_fst).prodMk measurable_snd).prodMk
      ((hcubem j).comp measurable_fst)
  have hJ : ∀ N j, j₀ ≤ j → (F.Vd.EX N j).toA.toInS.Jv = j := fun N j hj =>
    (F.Vd.EX_Jv N j).trans (F.hJj N j hj)
  -- what holds at almost every pair
  set Good : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Prop := fun N j q =>
    (q.1 ∈ Dm j → RowReal PS F.P57.R s P hd Rf c j (gl (labp N j q.1).2) q.2
          (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
          (F.xr (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.wr (labp N j q.1, q.2) k) ∧
        RowBd I.G P hd C₀ (gl (labp N j q.1).2) q.2 (F.xr (labp N j q.1, q.2))
          (F.wr (labp N j q.1, q.2))
          (F.xr (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.wr (labp N j q.1, q.2) k) ∧
        ChartBd I.G P hd C₀ (gl (labp N j q.1).2) (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))) ∧
      (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j (fm N j q)) = SL2.aSL (-(j : ℝ)) • q.1 with hGood
  have hGae : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)), Good N j q :=
    fun N j hj => by
    have h0 := ae_compProd_fst ((κp N j).comap (labp N j) (hlab N j)) (F.hctr N j hj)
    filter_upwards [hreal N j hj, h0] with q h1 h2
    refine ⟨h1, ?_⟩
    have h3 := h2 q.2
    rwa [hJ N j hj] at h3
  set Nl : ℕ → ℕ → Set (unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜) := fun N j =>
    toMeasurable ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
      {q | ¬ Good N j q} with hNl
  set RtG' : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) ×
      (Fin (pc + 1) → ℝ)) := fun N j =>
    F.RtG N j ∩ ((gm j ⁻¹' ((Nl N j)ᶜ ∩ Prod.fst ⁻¹' Dm j)) ∩ {x | fm N j (gm j x) = x}) with hRt
  have hsub : ∀ N j, RtG' N j ⊆ F.RtG N j := fun N j => inter_subset_left
  have hG : ∀ N j x, x ∈ RtG' N j → Good N j (gm j x) := fun N j x hx => by
    by_contra h
    exact hx.2.1.1 (subset_toMeasurable _ _ h)
  have hrow : ∀ N j, j₀ ≤ j → ∀ l t, (l, t) ∈ RtG' N j →
      RowReal PS F.P57.R s P hd Rf c j (gl l.1.2) l.2
        (I.G.sec ((F.Vd.EX N j).toA.toInS.pz (F.ctrR N j (l, t))))
        (F.xr l + ∑ k, t k • F.wr l k) ∧
      RowBd I.G P hd C₀ (gl l.1.2) l.2 (F.xr l) (F.wr l)
        (F.xr l + ∑ k, t k • F.wr l k) ∧
      ChartBd I.G P hd C₀ (gl l.1.2) (I.G.sec ((F.Vd.EX N j).toA.toInS.pz (F.ctrR N j (l, t)))) :=
    fun N j hj l t hx => by
    obtain ⟨h1, h2⟩ := hG N j _ hx
    have h3 : fm N j (gm j (l, t)) = (l, t) := hx.2.2
    have e1 : (labp N j (gm j (l, t)).1, (gm j (l, t)).2) = l := congrArg Prod.fst h3
    have e2 : cube j (gm j (l, t)).1 = t := congrArg Prod.snd h3
    have e3 : labp N j (gm j (l, t)).1 = l.1 := congrArg Prod.fst e1
    rw [h3] at h2
    have h1 := h1 hx.2.1.2
    rw [← h2, e1, e2, e3] at h1
    exact h1
  refine ⟨{
    RtG := RtG'
    hRtG := fun N j => (F.hRtG N j).inter (((hgmm j)
      ((measurableSet_toMeasurable _ _).compl.inter (measurable_fst (hDm j)))).inter
      (measurableSet_eq_fun ((hfmm N j).comp (hgmm j)) measurable_id))
    hpairG := fun N j hN hj l hne => by
      obtain ⟨hlC, Q, hpar⟩ := F.hpairG N j hN hj l (hne.mono fun t ht => hsub N j ht)
      have hss : {t | (l, t) ∈ RtG' N j} ⊆ {t | (l, t) ∈ F.RtG N j} := fun t ht => hsub N j ht
      exact ⟨hlC, (Q.mono hss).toPairGeo0 F.P57 hne hc F.hCGd
        (fun t _ => F.Vd.pz_good N j _) (fun t ht => (hrow N j hj l t ht).1) F.hC₀b F.hC₀x
        F.hC₀Y F.hC₀H F.hC₀M F.hC₀X (fun t ht => (hrow N j hj l t ht).2.1)
        (fun t ht => (hrow N j hj l t ht).2.2), rfl, rfl,
        fun t ht => hpar t (hsub N j ht)⟩
    hcovG := fun N j hj => by
      have h1 : ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
          q ∉ Nl N j := by
        refine measure_eq_zero_iff_ae_notMem.1 ?_
        rw [hNl, measure_toMeasurable]
        exact hGae N j hj
      have h0 := ae_compProd_fst ((κp N j).comap (labp N j) (hlab N j)) (hθ N j hj)
      filter_upwards [F.hcovG N j hj, h1, h0] with q h2 h3 h4 hs hb
      have h5 : gm j (fm N j q) = q := Prod.ext h4 rfl
      refine ⟨h2 hs hb, ?_, ?_⟩
      · show gm j (fm N j q) ∈ (Nl N j)ᶜ ∩ Prod.fst ⁻¹' Dm j
        rw [h5]; exact ⟨h3, hGD N j q hs hb⟩
      · show fm N j (gm j (fm N j q)) = fm N j q
        rw [h5]
    b := F.b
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
    xr := F.xr
    wr := F.wr
    hJj := F.hJj
    hεP0 := F.hεP0
    P57 := F.P57
    hCdt := F.hCdt
    Gsr := F.Gsr
    mS := F.mS
    hsrc := F.hsrc
    hCS₀ := F.hCS₀
    hCl₀ := F.hCl₀
    hmS := F.hmS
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
    hshare := F.hshare
  }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Sat14Rel
end RationalBilliards
