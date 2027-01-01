/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FlatExperiments
import RationalBilliards.Sec07_Leaves.ListModelFromCompact
import RationalBilliards.Sec11_Relative.RadicalsClose

/-!
# The compact restriction with the marked points in one compact set

Paper, tex 2954–2955 ("frame patches of compact closure"), 3838, 4788–4789 ("Choose compact
transverse bounds before a sufficiently small fixed `c`"), 4890–4891, 4904–4905.

* `CptRet P Kr L`: the retained plaque data lie in an admissible compact restriction, on complete
  components, and their marked points `ev(a, x)` lie in the compact set `L` of the marked cover;
* `exists_cptRet`: such a restriction exists with loss `≤ ε` on average, from the heights of
  Theorem 1.10, `PlaqueProper` and the bound of the marked section on compact sets
  (`GeomData.sec_bdd`);
* `relSkel21_ret`, `nearSrc_of_grid`, `RowGrid.toG`, `exists_late`: the two records on the skeleton
  of the stage, at late visits.

`exists_cptRet` uses the heights of [EMM15].
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageTestsV4
  StageDiscV7 StageGoodBlocks DiscreteAssembly ExperimentCore MixedCase

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **A compact restriction of the plaque data with marked points in the compact set `L`** (C) -/
structure CptRet (P : PlaqueAtlas G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set G.Mt) :
    Prop where
  meas : MeasurableSet Kr
  cpt : IsCompact L
  sub : ∃ Kc, DiscreteBuilder.RetCpt P Kc ∧ Kr ⊆ Kc
  hit : ∀ ζ ∈ Kr, P.cmp ζ.1.2 ∈ G.completeC
  mem : ∀ ζ ∈ Kr, P.plaqueEv (ζ.1.2, ζ.2) ∈ L

/-- **the compact restriction exists with small average loss** ("Choose the compact bounds and
coarse patches to meet their share of this budget", tex 4056) -/
theorem exists_cptRet (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (P : PlaqueAtlas G Wf p)
    (hpp : DiscreteBuilder.PlaqueProper P)
    (hsec : ∀ C : Set (unitAreaLocus A), IsCompact C → ∃ L : Set G.Mt, IsCompact L ∧
      ∀ x ∈ C, x ∈ μ.support → G.sec x ∈ L)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [hF : Fact (ν (lab ⁻¹' S) ≠ 0)] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (L : Set G.Mt), CptRet P Kr L ∧
      ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N,
        StratumDisc2.stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr)ᶜ ≤ N * ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨K₁, hc, hK₁, hl⟩ :=
    Sat6RelStage.exists_restriction hg hκ 𝔐 x₀ P hpp ν hheight lab S hε2
  simp only [inter_univ] at hl
  set a := ν (lab ⁻¹' S) with ha
  have ha0 : a ≠ 0 := hF.out
  have hat : a ≠ ⊤ := measure_ne_top _ _
  obtain ⟨C, hCc, hC⟩ := tight_bwd_of_height hg hκ 𝔐 x₀ ν hheight (a * (ε / 2))
    (pos_iff_ne_zero.2 (mul_ne_zero ha0 hε2))
  obtain ⟨L, hL, hsL⟩ := hsec C hCc
  let Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
    K₁ ∩ {ζ | P.cmp ζ.1.2 ∈ G.completeC ∧ P.plaqueEv (ζ.1.2, ζ.2) ∈ L}
  have hm : MeasurableSet Kr := by
    refine hK₁.inter (MeasurableSet.inter (s₁ := {ζ : (ℕ × P.𝒜) × (Fin p → ℝ) |
      P.cmp ζ.1.2 ∈ G.completeC})
      (s₂ := {ζ : (ℕ × P.𝒜) × (Fin p → ℝ) | P.plaqueEv (ζ.1.2, ζ.2) ∈ L}) ?_ ?_)
    · exact (P.hcmp.comp (measurable_snd.comp measurable_fst)) G.measurableSet_completeC
    · exact (P.measurable_plaqueEv.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)) hL.measurableSet
  refine ⟨Kr, L, ⟨hm, hL, ⟨K₁, hc, inter_subset_left⟩, fun ζ h => h.2.1, fun ζ h => h.2.2⟩,
    fun N => ?_⟩
  have hj : ∀ j, StratumDisc2.stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Kr)ᶜ ≤
      StratumDisc2.stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' K₁)ᶜ + ε / 2 := by
    intro j
    have hsub : (PlaqueAtlasT.earlyPt P j ⁻¹' Kr)ᶜ ⊆ (PlaqueAtlasT.earlyPt P j ⁻¹' K₁)ᶜ ∪
        ({x | SL2.aSL (-(j : ℝ)) • x ∉ C} ∪
          PlaqueAtlasT.earlyPt P j ⁻¹' (PlaqueAtlasT.hitReg P j)ᶜ) := by
      intro ω hω
      by_contra h
      simp only [mem_union, not_or, mem_compl_iff, not_not, mem_preimage, mem_ofPred_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hg' : ω ∈ goodAt G j := by
        by_contra hn
        refine P.hout ?_
        have h4 := h3.2
        change P.cmp (P.earlyPt j ω).1 ∈ G.completeC at h4
        rwa [PlaqueAtlas.earlyPt, ite_eq_right hn] at h4
      refine hω ⟨h1, h3.2, ?_⟩
      have h5 : P.plaqueEv (P.earlyPt j ω) = G.sec (SL2.aSL (-(j : ℝ)) • ω) := by
        rw [PlaqueAtlas.earlyPt, ite_eq_left hg']
        exact (P.hrd_ev _ hg'.2).2
      change P.plaqueEv (P.earlyPt j ω) ∈ L
      rw [h5]
      exact hsL _ h2 ((G.smul_mem_support_iff _ _).2 hg'.1)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    gcongr
    refine (measure_union_le _ _).trans ?_
    rw [StratumDisc2.stageMeas_ac ν (PlaqueAtlasT.earlyPt_mem_ae P ν hνM hνC j), add_zero]
    refine (StratumDisc2.stageMeas_le ν _).trans ?_
    rw [smul_apply, smul_eq_mul]
    calc a⁻¹ * ν {x | SL2.aSL (-(j : ℝ)) • x ∉ C} ≤ a⁻¹ * (a * (ε / 2)) := by
          gcongr; exact hC j
      _ = ε / 2 := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  refine (add_le_add (hl N) le_rfl).trans (le_of_eq ?_)
  rw [← mul_add, ENNReal.add_halves]

/-- **the rows of the retained sources are bounded** (tex 3838, 4788–4789): constants that depend
on the compact set of marked points only, not on the constants of the experiment (these are chosen
afterwards) -/
theorem CptRet.exists_bounds {P : PlaqueAtlas G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    {L : Set G.Mt} (h : CptRet P Kr L) :
    ∃ Cx Cy : ℝ, 0 ≤ Cx ∧ 0 ≤ Cy ∧ ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV) (j : ℕ) ω,
      PlaqueAtlasT.earlyPt P j ω ∈ Kr →
      eucl (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone G P j ω) ≤ Cx ∧
      eucl (omK G hd *ᵥ rowCast G hd (labRow G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy ∧
      eucl (rowCast G hd (labRow G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy := by
  have hcast : ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV) (v : Fin G.V.dV → ℝ),
      eucl (rowCast (K := K) G hd v) = eucl v := fun K hd v => by
    rw [eucl, eucl, rowCast_eq_comp, comp_equiv_dotProduct_comp_equiv]
  let Om := LinearMap.toMatrix₂' ℝ G.V.Ωf
  have hom : ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV) (v : Fin G.V.dV → ℝ),
      omK (K := K) G hd *ᵥ rowCast G hd v = rowCast G hd (Om *ᵥ v) := fun K hd v => by
    rw [omK, rowCast_eq_comp, rowCast_eq_comp, Matrix.submatrix_mulVec_equiv,
      Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have heu : Continuous (eucl : (Fin G.V.dV → ℝ) → ℝ) := by
    simp_rw [funext (eucl_eq_norm (d := G.V.dV))]
    fun_prop
  have h1 : Continuous fun q : G.Mt => eucl (G.dev q).1 :=
    heu.comp (continuous_fst.comp G.dev_cont)
  have h2 : Continuous fun q : G.Mt => eucl (Om *ᵥ (G.dev q).2) :=
    heu.comp ((continuous_const.matrix_mulVec continuous_id).comp
      (continuous_snd.comp G.dev_cont))
  have h3 : Continuous fun q : G.Mt => eucl (G.dev q).2 :=
    heu.comp (continuous_snd.comp G.dev_cont)
  obtain ⟨Cx, hCx⟩ := h.cpt.bddAbove_image h1.continuousOn
  obtain ⟨Cy, hCy⟩ := h.cpt.bddAbove_image h2.continuousOn
  obtain ⟨Cr, hCr⟩ := h.cpt.bddAbove_image h3.continuousOn
  refine ⟨max Cx 0, max (max Cy Cr) 0, le_max_right _ _, le_max_right _ _,
    fun K hd j ω hω => ?_⟩
  have hc := h.hit _ hω
  have hq := h.mem _ hω
  refine ⟨le_max_of_le_left ?_, le_max_of_le_left (le_max_of_le_left ?_),
    le_max_of_le_left (le_max_of_le_right ?_)⟩
  · rw [coneMatK_eq_labFrame G P hd hc, srcCone, labFrame_cons G P hc, hcast]
    exact hCx ⟨_, hq, rfl⟩
  · rw [← labRow_eq G P hc (PlaqueAtlasT.earlyPt P j ω).2, hom, hcast]
    exact hCy ⟨_, hq, rfl⟩
  · rw [← labRow_eq G P hc (PlaqueAtlasT.earlyPt P j ω).2, hcast]
    exact hCr ⟨_, hq, rfl⟩

/-- **The cells of the successor planes**, for bounds `C_x`, `C_y` of the rows and the scale
`c e^{-j}`: the message records the cell of the successor plane (`hz`), and the successor mesh is
at least a constant times `c e^{-j} e^{-h}` (`hnx`, tex 4933–4939) -/
structure NearGrid {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h)
    (Rn : ℝ) (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (zc : Submodule ℝ (Fin K.d → ℝ) → Fin G.n → ℝ) (Cz c Cx Cy : ℝ) where
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ i,
    |G.z (S.msgOf (S.out N j (j + h) ω)) i -
      zc ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤
        G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  Cnx : ℝ
  hCnx : 0 ≤ Cnx
  hnx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → c * Real.exp (-(j : ℝ)) ≤
    Cnx * Real.exp h * G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  hRn : 4 * (2 * (Cy * Cnx * (Cz + K.C * Cx) + Cy * K.C * Cx * Cnx + K.C ^ 2 * Cnx)) ≤ Rn

/-- **The row frames of a relative stage** for given bounds `C_x`, `C_y` of the rows of the
retained sources: its fields (classes and quotes there), without `hrad`, `hx`; the bound `Crad`,
which is also asked for the partners, is at least `C_y`. Classes:
`hCr, hlateD, hCn, hτ0, hrowC, hh1, hh2, hCm` (C); `hQ₀, hRf, hyD, hgD0` (D); `hperp, hrank` (D);
`hradA, hgapD, hA, hAi` (G). -/
structure RowGrid {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) (h : ℕ) (τ : ℝ) (yP : S.Pt →
  Fin K.d → ℝ)
    (Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ) (Good : ℕ → ℕ → S.X → Prop) (Cm : ℝ)
    (J : Matrix (Fin K.d) (Fin K.d) ℝ) (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (xr : ℕ → ℕ → S.X → Fin K.d → ℝ) (Cx Cy : ℝ) where
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  hRf : ∀ N j ω, Good N j ω → (Rf N j ω).transpose * Rf N j ω = 1
  Crad : ℝ
  hCr : Cy ≤ Crad
  hradA : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    a ∈ S.Suc N j ω → eucl (yP a) ≤ Crad
  hyD : ∀ N j ω, Good N j ω → S.y N j ω ∈ Epl N j ω
  hperp : ∀ N j ω, Good N j ω → ∀ v ∈ LinearMap.range (Rf N j ω).mulVecLin,
    v ∈ Epl N j ω ∧ ∀ u ∈ Epl N j ω, v ⬝ᵥ J *ᵥ u = 0
  hrank : ∀ N j ω, Good N j ω → ∀ u ∈ Epl N j ω,
    u - (u ⬝ᵥ J *ᵥ S.y N j ω) • xr N j ω + (u ⬝ᵥ J *ᵥ xr N j ω) • S.y N j ω ∈
      LinearMap.range (Rf N j ω).mulVecLin
  gD : ℕ → ℕ → S.Msg → ℝ
  hgD0 : ∀ N j m, 0 ≤ gD N j m
  hgapD : ∀ N j ω ω', Good N j ω → Good N j ω' → S.msg N j ω = S.msg N j ω' →
    ∀ v ∈ Epl N j ω, distTo (Epl N j ω') v ≤ gD N j (S.msg N j ω) * eucl v
  cl : ℝ
  hlateD : ∀ N j ω, Good N j ω →
    (1 + 4 * entrySum J * Cx * Crad) * gD N j (S.msg N j ω) ≤
      cl * K.ρb * Real.exp (-(4 * h))
  Cn : ℝ
  hCn : 0 ≤ Cn
  hA : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v
  hAi : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)
  hτ0 : 0 ≤ τ
  hrowC : 2 * τ + cl * K.ρb * Real.exp (-(4 * h)) * (2 * Crad + τ) <
    K.C₀ * K.ρb * Real.exp (-(4 * h))
  hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2
  hh2 : 2 * Cn ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1
  hCm : entrySum J * Cx * Crad ≤ Real.exp Cm

/-- the row frames from the bounds of the source rows -/
def RowGrid.toG {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ} {τ : ℝ}
    {yP : S.Pt → Fin K.d → ℝ} {Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ}
    {Good : ℕ → ℕ → S.X → Prop} {Cm : ℝ} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {xr : ℕ → ℕ → S.X → Fin K.d → ℝ} {Cx Cy : ℝ}
    (F : RowGrid S h τ yP Rf Good Cm J Epl xr Cx Cy)
    (hy : ∀ N j ω, Good N j ω → eucl (S.y N j ω) ≤ Cy)
    (hx : ∀ N j ω, Good N j ω → eucl (xr N j ω) ≤ Cx) :
    Sat9Rel.RelRowFramesG S h τ yP Rf Good Cm J Epl xr where
  Q₀ := F.Q₀
  hQ₀ := F.hQ₀
  hRf := F.hRf
  Crad := F.Crad
  hradA := F.hradA
  hyD := F.hyD
  hperp := F.hperp
  hrank := F.hrank
  gD := F.gD
  hgD0 := F.hgD0
  hgapD := F.hgapD
  cl := F.cl
  hlateD := F.hlateD
  Cn := F.Cn
  hCn := F.hCn
  hA := F.hA
  hAi := F.hAi
  hτ0 := F.hτ0
  hrowC := F.hrowC
  hh1 := F.hh1
  hh2 := F.hh2
  hCm := F.hCm
  hrad := fun N j ω h => (hy N j ω h).trans F.hCr
  Cx := Cx
  hx := hx

/-- **the late visits** ("take `cd ≤ e^{-6h}` at late visits", tex 4904–4905): the condition
`hlate` of `NearSrc` holds from a visit chosen after `h`, the constants and the compact bounds -/
theorem exists_late (K : DiscreteConstants) (h : ℕ) (Cy Cz c : ℝ) : ∃ jl₀ : ℕ, ∀ j : ℕ, jl₀ ≤ j →
    K.C ^ 2 * Real.exp (2 * h) * (Cy * Cz + 1) * (c * Real.exp (-(j : ℝ))) ≤ 1 / 2 := by
  have t1 : Tendsto (fun j : ℕ => K.C ^ 2 * Real.exp (2 * h) * (Cy * Cz + 1) *
      (c * Real.exp (-(j : ℝ)))) atTop (𝓝 (K.C ^ 2 * Real.exp (2 * h) * (Cy * Cz + 1) * (c * 0))) :=
    ((Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul c).const_mul _
  rw [mul_zero, mul_zero] at t1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (t1.eventually (gt_mem_nhds (one_half_pos (α := ℝ))))
  exact ⟨n, fun j hj => (hn j hj).le⟩

section Skel

open StageLossV4 StratumSkel StratumDisc StratumDisc2 StratumExp StageMixedV6 StratumRel
  RelForecastTests RelAssembly RelDirections StageGraphObjs LabelMeas StageRelV6 StageRelV7
  StageMixRelV9 DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21

variable {𝔐 : SurfaceModel g κ A}

/-- **the retained sources**: the earlier point is in the compact restriction, the visit is late,
the source hits a complete plaque, and the second row of the skeleton is the row of the plaque -/
theorem relSkel21_ret (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    (cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
    (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → R.𝒲)
    (hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S R).Hs j,
        binOf N j ζ (msgS (stageCR P ν hνM hνC lab S R) cell N j ω) =
          (stageCR P ν hνM hνC lab S R).ψ N j ((stageCR P ν hνM hνC lab S R).mj N j ω)
            ((stageCR P ν hνM hνC lab S R).ι j ω).1)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) (O : RelTestObj (stageCR P ν hνM hνC lab S R) K.d K.m) (h : ℕ)
    (hOK : ∀ j, MeasurableSet {w | O.OK h j w})
    {KJ lam γ lamI εI C₁ : ℝ} (jl : ℕ)
    (hGbm : ∀ j, MeasurableSet (Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl j))
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc)
    {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    (M : PatchMsg (Pt := ℕ × P.𝒜) (W0 A) Bst (stageCR P ν hνM hνC lab S R).Hs
      (msgS (stageCR P ν hνM hνC lab S R) cell) lab p ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × P.𝒜) → Prop)
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l})
    {N j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ (relSkel21 I P ν hνM hνC lab hL S hS R cell hcell
      binOf hbin hd hE O h
      hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j) :
    PlaqueAtlasT.earlyPt P j ω ∈ Kc ∧ jl ≤ j ∧ (relSkel21 I P ν hνM hνC lab hL S hS R cell hcell
      binOf hbin hd hE O h
      hOK hGbm jl hKc hGs hBad M OKp hOKp).y N j ω =
        rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) := by
  have h1 : 0 < (stageCR P ν hνM hνC lab S R).uOf
      (Kc ∩ ChartsR.Kg (stageCR P ν hνM hνC lab S R)
        (Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl) jl) Gs N j ω := hω.2
  obtain ⟨h2, h3, h4⟩ := ChartsR.good_of_uOf_pos (stageCR P ν hνM hνC lab S R) (N := N) h1
  refine ⟨?_, h3, by rw [(stratum_rows I.G P h4.2 h2.2).2]; rfl⟩
  by_contra hn
  have h5 := indicator_of_notMem (M := ℝ) (f := fun _ => 1)
    (show ω ∉ (stageCR P ν hνM hνC lab S R).ι j ⁻¹' (Kc ∩
      ChartsR.Kg (stageCR P ν hνM hνC lab S R)
        (Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl) jl ∩
      (stageCR P ν hνM hνC lab S R).Rt) ∩ Gs ∩ (stageCR P ν hνM hνC lab S R).Hs j
      from fun hm => hn hm.1.1.1.1)
  exact lt_irrefl _ (h1.trans_eq h5)

/-- **`NearSrc` on the skeleton of the relative stage** from the compact restriction, the cells and
the mesh: the bounds of the rows and the late condition are proved -/
theorem nearSrc_of_grid (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    (cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
    (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → R.𝒲)
    (hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S R).Hs j,
        binOf N j ζ (msgS (stageCR P ν hνM hνC lab S R) cell N j ω) =
          (stageCR P ν hνM hνC lab S R).ψ N j ((stageCR P ν hνM hνC lab S R).mj N j ω)
            ((stageCR P ν hνM hνC lab S R).ι j ω).1)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) (O : RelTestObj (stageCR P ν hνM hνC lab S R) K.d K.m) (h : ℕ)
    (hOK : ∀ j, MeasurableSet {w | O.OK h j w})
    {KJ lam γ lamI εI C₁ : ℝ} (jl : ℕ)
    (hGbm : ∀ j, MeasurableSet (Gb7 I.G P hd KJ lam γ lamI εI C₁ h jl j))
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc)
    {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad)
    (M : PatchMsg (Pt := ℕ × P.𝒜) (W0 A) Bst (stageCR P ν hνM hνC lab S R).Hs
      (msgS (stageCR P ν hνM hνC lab S R) cell) lab p ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × P.𝒜) → Prop)
    (hOKp : ∀ i j, MeasurableSet {l | OKp i j l})
    {Cz c Cx Cy Rn : ℝ} (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hb : ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ Kc →
      eucl (coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Cx ∧
      eucl (omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy ∧
      eucl (rowCast I.G hd (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1)) ≤ Cy)
    (hl : ∀ j : ℕ, jl ≤ j →
      K.C ^ 2 * Real.exp (2 * h) * (Cy * Cz + 1) * (c * Real.exp (-(j : ℝ))) ≤ 1 / 2)
    {Gr : ChartGrid (relSkel21 I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h hOK hGbm
      jl hKc hGs hBad M OKp hOKp) h}
    {zc : Submodule ℝ (Fin K.d → ℝ) → Fin Gr.n → ℝ}
    (Ng : NearGrid (relSkel21 I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h hOK hGbm
      jl hKc hGs hBad M OKp hOKp) Gr Rn (EplS I.G P hd) zc Cz c Cx Cy) :
    Nonempty (Sat7Rel.NearSrc (relSkel21 I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h
      hOK hGbm jl hKc hGs hBad M OKp hOKp) Gr Rn (EplS I.G P hd) zc
      (fun _ j ω => coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1)
      (fun _ j ω => srcCone I.G P j ω) (omK I.G hd) Cz (fun _ j _ => c * Real.exp (-(j : ℝ)))) := by
  have hr := fun N j ω => relSkel21_ret I P ν hνM hνC lab hL S hS R cell hcell binOf hbin hd hE O h
    hOK jl hGbm hKc hGs hBad M OKp hOKp (N := N) (j := j) (ω := ω)
  exact ⟨{
    hz := Ng.hz
    Cx := Cx
    hCx := hCx
    hx := fun N j ω h1 _ => (hb j ω (hr N j ω h1).1).1
    Cy := Cy
    hCy := hCy
    hy := fun N j ω h1 => by
      obtain ⟨h2, -, h3⟩ := hr N j ω h1
      rw [h3]
      exact (hb j ω h2).2.1
    Cnx := Ng.Cnx
    hCnx := Ng.hCnx
    hnx := Ng.hnx
    hlate := fun N j ω h1 _ => hl j (hr N j ω h1).2.1
    hRn := Ng.hRn }⟩

end Skel

end Sat10Rel
end RationalBilliards
