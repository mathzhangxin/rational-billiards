/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedPlaquesMixed
import RationalBilliards.Sec10_Mixed.VolumeComparison
import RationalBilliards.Sec09_Counting.IncidenceTerminalBound
import RationalBilliards.Sec10_Mixed.Transversality

/-!
# Lemma 9.2 along the enlarged planes, from the retained set

The direction `v̂ + z₀` is bounded at all visits (`EnlRet.hE₀`), and its transport has distance at
least `δ` from the transport of the stage plane (`EnlRet.hδ`), when the terminal points are in a
suitable compact set; the section coordinates are isometric on `y^⊥` (`SecIso`, tex 2207–2215).
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat11Mix

open Sat10Inc
open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat9Mix
open GeomCharts GeomAtlas MixRel22
open Thm18.GeomCoords (Mw)

/-- the residual of a vector is not longer than the vector -/
lemma rinv_inv_le {n p : ℕ} {f : Fin p → Fin n → ℝ}
    (horth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0) (e : Fin n → ℝ) :
    (rinv f e)⁻¹ ≤ eucl e := by
  rw [rinv, inv_inv, eucl]
  refine Real.sqrt_le_sqrt ?_
  have h1 : e = resid f e + ∑ k, (f k ⬝ᵥ e) • f k := by rw [resid]; abel
  have h2 : resid f e ⬝ᵥ (∑ k, (f k ⬝ᵥ e) • f k) = 0 := by
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotProduct_smul, dotProduct_comm (resid f e), dot_resid horth, smul_zero]
  have h3 : e ⬝ᵥ e = resid f e ⬝ᵥ resid f e +
      (∑ k, (f k ⬝ᵥ e) • f k) ⬝ᵥ (∑ k, (f k ⬝ᵥ e) • f k) := by
    conv_lhs => rw [h1]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h2,
      dotProduct_comm (∑ k, (f k ⬝ᵥ e) • f k) (resid f e), h2]
    ring
  have h4 := dotProduct_self_nonneg (∑ k, (f k ⬝ᵥ e) • f k)
  linarith

/-! ## The volume of the chart of an enlarged plane is bounded at all visits -/

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (G) **the section coordinates of `y^⊥` are isometric** (tex 2207–2215, 2964: `Φ` is defined on
`y^⊥ ⊂ V` itself); a theorem for the constructed cover (`Sat9Top.CoverCore.secι_isometric`) -/
def SecIso (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∀ b ∈ G.completeC, ∀ v, G.secι b v ⬝ᵥ G.secι b v = v ⬝ᵥ v

/-- **the lifted slope at the earlier point of the visit `j` is at most one** (tex 4140: "At
retained earlier hits all lifted slopes are bounded"): `|v̂| ≤ 1` for the vector `v̂ = e/|ι_Q lq|`
of the last quotient that goes with the unit vector `z₀`, at the label of the earlier point -/
def SlopeOne {dw dq dq' : ℕ} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (j : ℕ) (ω : unitAreaLocus A) : Prop :=
  eucl ((Dl (lab (I.G.pr (secAtJ I.G j ω)))).e (secAtJ I.G j ω)) ≤
    eucl (relQ (Dq (lab (I.G.pr (secAtJ I.G j ω))))
      ((Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω)))

/-- **The retained set, for the incidence estimate along the enlarged planes** (tex 3651–3673,
4111–4132, 4408–4416).  `Ret N j` the retained sources at the visit `j`, `Dl, Dq` the coordinate
data of the labels with the mixed line, `C₁` the constant of the good-block bound, `Cinc` the
constant of the experiment. Fields:
* `Lc` (C): the side of the enlarged cubes (tex 2942);
* `C, hcpt` (C): the retained earlier points lie over a compact set of the base; `C', hsrc` (C): the
  retained sources are in a compact set and on the good locus ("Take a compact set of generic points
  with their exceptional labels", tex 2321; "on compact endpoint patches", tex 4408; Convention 8.1,
  tex 2926–2933);
* `hP, hfr` (C): the retained earlier points avoid the null set where the label is not a probability
  or the frame of the coordinate data is not direct (`Sat10Inc.ae_frameAt_posQ`: it is null for the
  law of every visit);
* `hTv` (tex 4408–4412, proved off a null set of sources, at all visits: `Sat12Mix.ae_termVec`):
  "the last vector maps to the terminal mixed vector modulo `T Ê_ℓ`" (`Sat12Mix.TermVec`);
* `δ, hfar` (C, tex 4408–4414: "the last vector maps to the terminal mixed vector modulo `T Ê_ℓ`.
  All these frames are uniformly transverse on our restrictions"): the distance of the vector
  `v̂ + z₀` **of the terminal point** from `span(x, W)` is at least `δ`; the loss is small for the
  one law `ν` (`Sat12Mix.exists_termFar_mass`). This is **not** the truncation of the absolute
  quotient norm away from zero (tex 4140–4142): `v̂ + z₀` can be far from `span(x, W)` while the
  quotient norm of `v̂` is small, because of `z₀`. That truncation is `Sat10Mix.TermCut.low`.
* `c₀, hc₀` (proved: `Sat10Inc.exists_outerConstE` for every compact `C`, from `Sec7Inputs`,
  `GeomData`, `SecIotaBdd`): the density constant of the enlarged plaques over `C` (Lemma 7.4 at
  every visit, tex 2280–2305);
* `R, hR` (G, proved: `Sat10Inc.exists_termBound`): the bound of the terminal first rows (tex
  3658–3663);
* `hCinc` (C): the constant of the experiment is chosen after these ("the constants depend on the
  compact sets", tex 3668–3673). -/
structure EnlRet (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {dw dq dq' : ℕ}
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (hme : Measurable (eMix lab Dl Dq)) (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (C₁ Cinc : ℝ) where
  Lc : ℝ
  hLc : 0 < Lc
  C : Set (unitAreaLocus A)
  hcpt : ∀ N j, ∀ ω ∈ Ret N j, SL2.aSL (-(j : ℝ)) • ω ∈ C
  C' : Set (unitAreaLocus A)
  hsrc : ∀ N j, ∀ ω ∈ Ret N j, ω ∈ I.G.good ∧ ω ∈ C'
  hP : ∀ N j, ∀ ω ∈ Ret N j, lab (I.G.pr (secAtJ I.G j ω)) univ = 1
  hfr : ∀ N j, ∀ ω ∈ Ret N j, FrameAt (Dl (lab (I.G.pr (secAtJ I.G j ω))))
    (Wst (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)
  hTv : ∀ N j, ∀ ω ∈ Ret N j, Sat12Mix.TermVec lab Dl Dq j ω
  δ : ℝ
  hδ0 : 0 < δ
  hfar : ∀ N j, ∀ ω ∈ Ret N j, Sat12Mix.TermFar lab Dl Dq δ ω
  c₀ : ℝ≥0∞
  hc₀ : OuterConstE (enlMix D Dl Dq hme hLc) C c₀
  R : ℝ
  hR : ∀ ω ∈ C', ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R
  hCinc : c₀ * ENNReal.ofReal ((Lc / D.L) ^ p * (Lc * (1 + 1)⁻¹))⁻¹ *
    ((p + 1 + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep (p + 1)) R) *
      ENNReal.ofReal (δ⁻¹ * C₁) ≤ ENNReal.ofReal Cinc

namespace EnlRet

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {dw dq dq' : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {hme : Measurable (eMix lab Dl Dq)}
  {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {C₁ Cinc : ℝ}

/-- **One bound of the direction `v̂ + z₀` at all visits** (tex 4141–4150) -/
theorem hE₀ (hι : SecIso I.G) (E : EnlRet D Wf Dl Dq hme Ret C₁ Cinc)
    (hsl : ∀ N j, ∀ ω ∈ Ret N j, SlopeOne lab Dl Dq j ω)
    (hgood : ∀ N j, Ret N j ⊆ goodAt I.G j)
    {N j : ℕ}
    {ω : unitAreaLocus A} (hω : ω ∈ Ret N j) :
    (rinv (D.frq (secAtJ I.G j ω)) ((enlMix D Dl Dq hme E.hLc).e (secAtJ I.G j ω)))⁻¹ ≤
      1 + 1 := by
  refine (rinv_inv_le (D.F.orth _ _) _).trans ?_
  have h0 : ∀ v, eucl v = eucl (I.G.secι (I.G.comp (secAtJ I.G j ω)) v) := fun v => by
    rw [eucl, eucl]
    exact congrArg Real.sqrt (hι _ (hgood N j hω).2 v).symm
  rw [h0]
  have h1 : I.G.secι (I.G.comp (secAtJ I.G j ω)) ((enlMix D Dl Dq hme E.hLc).e (secAtJ I.G j ω)) =
      mixU (Dq (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω) :=
    secι_emixU _ (hgood N j hω).2 (E.hfr N j ω hω).2.1
  rw [h1]
  exact eucl_mixU_le _ zero_le_one ((hsl N j ω hω).trans_eq (one_mul _).symm)

/-- the vector of the plaque label at a retained source is `v̂ + z₀` at the earlier point -/
theorem vecL_early (E : EnlRet D Wf Dl Dq hme Ret C₁ Cinc)
    (hgood : ∀ N j, Ret N j ⊆ goodAt I.G j)
    (hp : p = dw + 1) {N j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ Ret N j) :
    vecL D Dl Dq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      I.G.secι (I.G.comp (secAtJ I.G j ω)) ((enlMix D Dl Dq hme E.hLc).e (secAtJ I.G j ω)) := by
  have h1 : (atl D Wf).earlyPt j ω = D.rd (secAtJ I.G j ω) := by
    have hg : ω ∈ goodAt I.G j := hgood N j hω
    classical
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  have h2 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (j, D.codeOf (secAtJ I.G j ω)) := by
    show (j, ((atl D Wf).earlyPt j ω).1) = _
    rw [h1, D.rd_of_complete (q := secAtJ I.G j ω) (hgood N j hω).2]
    rfl
  have h3 := vecL_codeOf (D := D) (Dq := Dq) (hgood N j hω).2 hp (E.hfr N j ω hω) j
  generalize (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = a at h2 ⊢
  subst h2
  exact h3

/-- **The transport of `v̂ + z₀` has distance at least `δ` from the transport of the plane `D` at
every visit** (tex 4408–4412): the field `hδ` now from the truncation at the terminal label -/
theorem hδ (E : EnlRet D Wf Dl Dq hme Ret C₁ Cinc) (hgood : ∀ N j, Ret N j ⊆ goodAt I.G j)
    (hp : p = dw + 1) {N j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ Ret N j) (v : Ep p) :
    E.δ ≤ ‖flatAct I (flatOf I.G (γret I.G j ω)⁻¹)
        (mixU (Dq (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)) -
      (flatAct I (flatOf I.G (γret I.G j ω)⁻¹) ∘ₗ
        coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2) v‖ := by
  set q := secAtJ I.G j ω with hq
  have hc : I.G.comp q ∈ I.G.completeC := (hgood N j hω).2
  have h1 : (atl D Wf).earlyPt j ω = D.rd q := by
    have hg : ω ∈ goodAt I.G j := hgood N j hω
    classical
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  have h2 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 = D.codeOf q := by
    show ((atl D Wf).earlyPt j ω).1 = _
    rw [h1, D.rd_of_complete hc]
  -- the image of the cone is in `span(x, W)`
  have hfr := E.hfr N j ω hω
  have hdim := (hfr.finrank hc).trans hp.symm
  have hL : ∀ z, (atl D Wf).Lsec (D.codeOf q) z ∈ Wst (lab (I.G.pr q)) (I.G.comp q) := fun z => by
    have e : (atl D Wf).Lsec (D.codeOf q) z = sh (D.frq q) D.L z := by
      show D.L • ∑ k, z k • D.frm (D.codeOf q) k = _
      rw [D.frm_codeOf hc]; rfl
    rw [e]; exact sh_mem D hdim z
  have hx : (cmpData I.G (I.G.comp q)).1 + (cmpData I.G (I.G.comp q)).2.2
      ((atl D Wf).w₀ (D.codeOf q)) = (I.G.dev q).1 -
        I.G.secι (I.G.comp q) ((atl D Wf).Lsec (D.codeOf q) (D.zq q)) := by
    have h3 := D.ev_codeOf hc
    rw [D.cmpOf_codeOf] at h3
    have h4 := (I.G.sec_spec hc).2.2.2 ((D.codeOf q).2.1 + D.Lsec (D.codeOf q) (D.zq q))
    rw [h3] at h4
    rw [h4, (cmpData_eq hc).1, (cmpData_eq hc).2, map_add]
    show _ = _ + (_ + I.G.secι _ (D.Lsec (D.codeOf q) (D.zq q))) -
      I.G.secι _ (D.Lsec (D.codeOf q) (D.zq q))
    rw [← add_assoc, add_sub_cancel_right]; rfl
  have hWr : ∀ w ∈ Wst (lab (I.G.pr q)) (I.G.comp q), ∃ u,
      Mw (Dl (lab (I.G.pr q))) q *ᵥ u = I.G.secι (I.G.comp q) w := fun w hw => by
    rw [hfr.2.2, Submodule.mem_comap] at hw
    exact hw
  obtain ⟨u, hu⟩ := hWr (lsec p v • -((atl D Wf).Lsec (D.codeOf q) (D.zq q)) +
    (atl D Wf).Lsec (D.codeOf q) (tailE v)) (Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.neg_mem _ (hL _))) (hL _))
  have hcone : coneV I.G (atl D Wf) (D.codeOf q) v =
      lsec p v • (I.G.dev q).1 + Mw (Dl (lab (I.G.pr q))) q *ᵥ u := by
    have hcm : (atl D Wf).cmp (D.codeOf q) = I.G.comp q := D.cmpOf_codeOf q
    have h6 := coneV_apply I.G (atl D Wf) (D.codeOf q) v
    rw [hcm, hx, (cmpData_eq hc).2] at h6
    refine h6.trans ?_
    rw [hu, map_add, map_smul, map_neg, smul_sub, smul_neg]
    abel
  have h5 := (E.hTv N j ω hω).dist_le (E.hfar N j ω hω) (E.hsrc N j ω hω).1 (lsec p v) u
  rw [eucl_eq_norm] at h5
  refine h5.trans_eq ?_
  rw [LinearMap.comp_apply, ← map_sub, h2, hcone, ← sub_sub]
  show _ = ‖WithLp.toLp 2 ((flatOf I.G (γret I.G j ω)⁻¹).mat *ᵥ _)‖
  rw [flatOf_mat, flatHom_mulVec]
  rfl

end EnlRet

section Skel

variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **The inputs of Lemma 9.2 along the enlarged planes at every visit** (tex 3651–3673, 4111–4132,
4408–4416), for the skeleton of the mixed stage, from the retained set.  `hfacts` (proved for the
labels of every visit: `Sat10Inc.ae_enlFacts_mix`, Lemmas 7.14, 7.16). -/
theorem EnlRet.enlIncP
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : MixedConstants} {hd : K.dc.d = I.G.V.dV} {Es : Set (unitAreaLocus A)}
    {hE : MeasurableSet Es} {d₀ : ℕ} {O : MixTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) d₀}
    {Tp : MixPar} {hOK : ∀ j, MeasurableSet {w | O.OK Tp j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {pm : ℕ} {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (StageMixedV6.W0 A) Bst
      (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab pm
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {dw dq dq' : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {hme : Measurable (eMix lab Dl Dq)} (hp : p = dw + 1)
    {C₁ : ℝ}
    (hι : SecIso I.G)
    (E : EnlRet D Wf Dl Dq hme (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf
        hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret C₁ K.dc.Cinc)
    (hsl : ∀ N j, ∀ ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j, SlopeOne lab Dl Dq j ω)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, EnlFacts (enlMix D Dl Dq hme E.hLc) (bwd j (lab ζ)))
    {Irt γ lam ε : ℝ} (hεγ : ε ≤ γ) (hrate : Irt ≤ ((p + 1 + 1 : ℕ) : ℝ) + lam) (N : ℕ) :
    Nonempty (EnlIncP (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) N Irt γ lam
      (fun j (ω : unitAreaLocus A) => (rows I.G j ω).1)
      (enlCone I (atl D Wf) (vecU I (atl D Wf) D.lbl Dl Dq))
      (fun j (ω : unitAreaLocus A) => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      (fun j (ω : unitAreaLocus A) =>
        coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2)
      (flatAct I) ε C₁) := by
  set Sk := mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp with hSk
  have hgood : ∀ N j, (Sk.Ret N j : Set (unitAreaLocus A)) ⊆ goodAt I.G j := fun N j ω hω =>
    ((atl D Wf).earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 hω.1)
  have hdim : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j → Module.finrank ℝ
      (Wst (lab (I.G.pr (secAtJ I.G j ω))) (I.G.comp (secAtJ I.G j ω))) = p := fun j ω hω =>
    ((E.hfr N j ω hω).finrank (hgood N j hω).2).trans hp.symm
  have hvec : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j →
      vecL D Dl Dq ((enlMix D Dl Dq hme E.hLc).al Wf j ω) =
        I.G.secι (I.G.comp (secAtJ I.G j ω)) ((enlMix D Dl Dq hme E.hLc).e (secAtJ I.G j ω)) :=
    fun j ω hω => vecL_alC Wf (hgood N j hω).2 (E.hP N j ω hω) hp (E.hfr N j ω hω) j
  have hvec' : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j →
      vecL D Dl Dq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
        I.G.secι (I.G.comp (secAtJ I.G j ω)) ((enlMix D Dl Dq hme E.hLc).e (secAtJ I.G j ω)) :=
    fun j ω hω => E.vecL_early hgood hp hω
  have hres : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j →
      resid (D.frq (secAtJ I.G j ω)) ((enlMix D Dl Dq hme E.hLc).e (secAtJ I.G j ω)) ≠ 0 :=
    fun j ω hω => by
      refine resid_ne_zero ?_
      have h1 := D.F.span _ _ (hdim j ω hω)
      show _ ∉ Submodule.span ℝ (range (D.F.fr _ _))
      rw [h1]
      exact (E.hfr N j ω hω).emixU_notMem (hgood N j hω).2 _
  have h := enlIncP_vecL (D := D) (Wf := Wf) hp E.hc₀ hfacts hεγ hrate (E.hcpt N) (E.hP N) (E.hfr N)
    (by norm_num) (fun j ω hω => E.hE₀ hι hsl hgood hω) E.R
    (hterm_vec (vec := vecL D Dl Dq) (enlMix D Dl Dq hme E.hLc) E.hR (E.hsrc N) (E.hP N) hvec)
    (inv_pos.2 E.hδ0) (fun j ω hω => hcmp_early (enlMix D Dl Dq hme E.hLc) j (hgood N j hω)
      (E.hP N j ω hω) (hres j ω hω) (hvec j ω hω) (hvec' j ω hω) (Sk.retMat j ω) E.hδ0 fun v => by
        have h1 : I.G.secι (I.G.comp (secAtJ I.G j ω))
            ((enlMix D Dl Dq hme E.hLc).e (secAtJ I.G j ω)) =
            mixU (Dq (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω) :=
          secι_emixU _ (hgood N j hω).2 (E.hfr N j ω hω).2.1
        rw [h1]
        exact E.hδ hgood hp hω v) E.hCinc
  rw [vecU_atl Wf D Dl Dq]
  exact h

end Skel

end Sat11Mix
end RationalBilliards
