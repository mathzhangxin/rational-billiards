/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.DisplacementCoordinates
import RationalBilliards.Sec08_Matching.RayScales

/-!
# The relative displacement in the frame of `Q`

Paper, tex 2466–2470, 2538–2541, 3398–3403.

* `linv_apply`: the coordinates `linv` of a vector of the range of an injective map;
* `exists_qEmb_bound`: `‖qEmb F ι‖ ≤ C ∑ |ι|` with `C` the constant of the linear model;
* `SrcPt.qEmb_inj`, `SrcPt.compl`: at the source, `Q` is a complement of `S = D_j ∩ K` in `K`;
* `disp_eq`: **the displacement is read by the tests**: `qEmb` of the third coordinate of `xiD` is
  the vector `e^j Δ x` of `StageTestsV4.xiOf`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom
  Sat8Limit StratumCharts StageTestsV4 StageCodingV3 Sat8Depth Sat13Disc Sat10Len StageIncV3

section Lin

variable {dq : ℕ}

theorem linv_apply {n : ℕ} (L : (Fin dq → ℝ) →L[ℝ] (Fin n → ℝ)) (hL : Function.Injective L)
    {w : Fin n → ℝ} (hw : ∃ z, L z = w) : L (linv L w) = w := by
  obtain ⟨z, rfl⟩ := hw
  set M := LinearMap.toMatrix' L.toLinearMap with hM
  have hLM : ∀ z, L z = M *ᵥ z := fun z => by
    rw [hM, LinearMap.toMatrix'_mulVec]; rfl
  have hinj : Function.Injective M.mulVec := fun a b h => hL (by rw [hLM, hLM]; exact h)
  have hdet : IsUnit (M.transpose * M).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, vecMul_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose,
        hv, zero_dotProduct]
    have h2 : M *ᵥ v = 0 := dotProduct_self_eq_zero.1 h1
    exact hv0 (hinj (h2.trans (mulVec_zero _).symm))
  have h1 : linv L (L z) = z := by
    show ((M.transpose * M)⁻¹ * M.transpose) *ᵥ L z = z
    rw [hLM, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  rw [h1]

/-- the sum of the absolute values of the entries -/
noncomputable def esum {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

lemma esum_nonneg {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ esum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma norm_mulVec_le_esum {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (z : Fin k → ℝ) :
    ‖M *ᵥ z‖ ≤ esum M * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (esum_nonneg M) (norm_nonneg _))).2 fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ j, M i j * z j| ≤ ∑ j, |M i j| * ‖z‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖z‖ := by rw [Finset.sum_mul]
    _ ≤ esum M * ‖z‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)

/-- the map `qEmb` is bounded by the frame `ι` alone -/
theorem exists_qEmb_bound (V : VModel) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {q : ℕ} (F : Matrix (Fin V.dV) (Fin q) ℝ)
    (ι : Matrix (Fin V.dV) (Fin dq) ℝ), ‖qEmb V F ι‖ ≤ C * esum ι := by
  let A : (Fin V.r → ℝ) →L[ℝ] (Fin V.dV → ℝ) :=
    LinearMap.toContinuousLinearMap (V.adapt.symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _)
  let R : (Fin V.dV → ℝ) →L[ℝ] (Fin V.r → ℝ) := LinearMap.toContinuousLinearMap (relP V)
  let T : (Fin V.r → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin V.r) :=
    LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin V.r → ℝ)).symm.toLinearMap
  let T' : EuclideanSpace ℝ (Fin V.r) →L[ℝ] (Fin V.r → ℝ) :=
    LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin V.r → ℝ)).toLinearMap
  refine ⟨‖A‖ * (‖T'‖ * (‖T‖ * ‖R‖)), by positivity, fun F ι => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (esum_nonneg _))
    fun z => ?_
  set y := relP V (ι *ᵥ z) with hy
  have h1 : qEmb V F ι z = A (y - prS V F y) := by rw [qEmb_apply]; rfl
  have h2 : y - prS V F y = T' (T y - (kerS V F).starProjection (T y)) := by
    rw [map_sub]; rfl
  have h3 : ‖T y - (kerS V F).starProjection (T y)‖ ≤ ‖T y‖ := by
    have h := (kerS V F)ᗮ.norm_starProjection_apply_le (T y)
    rwa [Submodule.starProjection_orthogonal_val] at h
  have h4 : ‖y‖ ≤ ‖R‖ * (esum ι * ‖z‖) :=
    (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mulVec_le_esum ι z) (norm_nonneg _))
  rw [h1, h2]
  calc _ ≤ ‖A‖ * (‖T'‖ * (‖T‖ * (‖R‖ * (esum ι * ‖z‖)))) := by
        refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((T'.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (h3.trans ((T.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))) (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

end Lin

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
  {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
  {FI : FlatInputs I.G} {r : ℕ}
  {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI r}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
  {DL : FlagLabelIn I FI Fg Fk P Kr}

/-- the vectors of `K` in the plaque plane are the same at all visits (`ρ_K`) -/
lemma SrcPt.mem_plane {ω : unitAreaLocus A} (h : SrcPt Pf Pc lab φ lc DL ω) (j : ℕ)
    {w : Fin I.G.V.dV → ℝ} (hw : w ∈ I.G.V.K) :
    w ∈ LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin ↔
      w ∈ Submodule.span ℝ {(I.G.dev (I.G.sec ω)).1} ⊔
        LinearMap.range (Mw (Pc.D (lab ω)) (Z0 I (I.G.sec ω))).mulVecLin := by
  have h1 := h.moves 0 j
  rw [zero_add] at h1
  rw [h1, h.plane]
  set γ := γint I.G 0 j ω
  constructor
  · rintro ⟨u, hu, he⟩
    have he' : I.G.ρ γ u = I.G.ρ γ w := by rw [I.G.ρ_K γ w hw]; exact he
    rwa [← (I.G.ρ γ).injective he']
  · exact fun hu => ⟨w, hu, I.G.ρ_K γ w hw⟩

lemma SrcPt.nframe {ω : unitAreaLocus A} (h : SrcPt Pf Pc lab φ lc DL ω) :
    NFrame (Pc.D (lab ω)) (I.G.sec ω) := by
  have := (h.deck.ok 1).frame.1
  rwa [one_smul, I.G.pr_sec _ h.hgood.2] at this

lemma SrcPt.ιQ_mem {ω : unitAreaLocus A} (h : SrcPt Pf Pc lab φ lc DL ω) (z : Fin dq → ℝ) :
    (Pc.D (lab ω)).ιQ *ᵥ z ∈ I.G.V.K := by
  have := h.deck.hQK z
  rwa [I.G.pr_sec _ h.hgood.2] at this

/-- `Q ⊕ S = K` at the visit `j` (tex 2466–2470) -/
theorem SrcPt.compl {ω : unitAreaLocus A} (h : SrcPt Pf Pc lab φ lc DL ω) (j : ℕ)
    (w : Fin I.G.V.dV → ℝ) (hw : I.G.V.absP w = 0) :
    ∃ c z, I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = 0 ∧
      w = labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c + (Pc.D (lab ω)).ιQ *ᵥ z := by
  obtain ⟨a, ha, _, ⟨z, rfl⟩, he⟩ := Submodule.mem_sup.1 (h.KQ (show w ∈ I.G.V.K from hw))
  have h1 : a ∈ I.G.V.K := by
    have : a = w - (Pc.D (lab ω)).ιQ *ᵥ z := by rw [← he]; simp
    rw [this]; exact Submodule.sub_mem _ hw (h.ιQ_mem z)
  obtain ⟨c, hc⟩ := (h.mem_plane j h1).2 (Submodule.mem_sup_right ha)
  rw [mulVecLin_apply] at hc
  exact ⟨c, z, by rw [hc]; exact h1, by rw [hc, ← he]; rfl⟩

/-- `Q ∩ S = 0` at the visit `j` -/
theorem SrcPt.inter {ω : unitAreaLocus A} (h : SrcPt Pf Pc lab φ lc DL ω) (j : ℕ)
    {z : Fin dq → ℝ} (hz : (Pc.D (lab ω)).ιQ *ᵥ z ∈
      LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin) : z = 0 := by
  have hn := h.nframe
  obtain ⟨x, hx, _, ⟨u, rfl⟩, he⟩ := Submodule.mem_sup.1 ((h.mem_plane j (h.ιQ_mem z)).1 hz)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  set q := I.G.sec ω with hq
  set D := Pc.D (lab ω) with hD
  rw [mulVecLin_apply] at he
  have h1 : D.Z (Z0 I q) *ᵥ cz 0 z (-u) = t • (I.G.dev q).1 := by
    rw [Z_cz, zero_smul, zero_add, mulVec_neg, ← he]; abel
  have h2 := hn.2.2 (cz 0 z (-u))
  have ht : t = 0 := by
    rw [h1, dev_Z0, map_smul, smul_eq_mul] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
    rwa [map_smul, LinearMap.smul_apply, I.G.dev_area, smul_eq_mul, mul_one] at h3
  rw [ht, zero_smul] at h1
  have h4 := D.Lm_Z_mulVec hn.2.1 (cz 0 z (-u))
  rw [h1, mulVec_zero] at h4
  funext k
  exact (congrFun h4.symm (Sum.inr (Sum.inr k)))

/-- the place of the relative coordinates is injective -/
theorem SrcPt.qEmb_inj {ω : unitAreaLocus A} (h : SrcPt Pf Pc lab φ lc DL ω) (j : ℕ) :
    Function.Injective (qEmb I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
      (Pc.D (lab ω)).ιQ) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  set F := labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1
  rw [qEmb_apply, LinearEquiv.symm_apply_eq, map_zero] at hz
  have h1 : relP I.G.V ((Pc.D (lab ω)).ιQ *ᵥ z) = prS I.G.V F (relP I.G.V
      ((Pc.D (lab ω)).ιQ *ᵥ z)) := sub_eq_zero.1 (congrArg Prod.snd hz)
  obtain ⟨c, hc, he⟩ := Sat11Disc.prS_mem I.G.V F (relP I.G.V ((Pc.D (lab ω)).ιQ *ᵥ z))
  refine h.inter j ⟨c, ?_⟩
  rw [mulVecLin_apply]
  refine sub_eq_zero.1 (eq_zero_of_parts I.G.V ?_ ?_)
  · rw [map_sub, hc, show I.G.V.absP ((Pc.D (lab ω)).ιQ *ᵥ z) = 0 from h.ιQ_mem z, sub_zero]
  · rw [map_sub, ← he, ← h1, sub_self]

/-- **the relative displacement is read by the tests** (tex 3398–3403) -/
theorem SrcPt.disp_eq {ω : unitAreaLocus A} (h : SrcPt Pf Pc lab φ lc DL ω) (j : ℕ)
    {a' : ℕ × P.𝒜} (htr : IsUnit (annL I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
      (labFrame I.G P a')).det) (x : Fin (p + 1) → ℝ) (t : ℝ) :
    qEmb I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) (Pc.D (lab ω)).ιQ
      (linv (qEmb I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1) (Pc.D (lab ω)).ιQ)
        (t • (((1 - absProj I.G) * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a') *ᵥ x))) =
      t • (((1 - absProj I.G) * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a') *ᵥ x) := by
  set F := labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 with hF
  set w := gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a' *ᵥ x with hw
  have e : ((1 - absProj I.G) * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a') *ᵥ x =
      w - absProj I.G *ᵥ w := by
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec]
  have e2 : absProj I.G *ᵥ w = I.G.V.incl (I.G.V.absP w) := by rw [absProj_eq]
  have e3 : relP I.G.V (I.G.V.incl (I.G.V.absP w)) = 0 := by simp [relP, VModel.incl]
  refine linv_apply _ (h.qEmb_inj j) (Sat11Disc.exists_qEmb I.G.V F _ (h.compl j) ?_ fun c hc => ?_)
  · rw [map_smul, e, e2, show I.G.V.absP (w - I.G.V.incl (I.G.V.absP w)) = 0 from
      I.G.V.sub_incl_mem_K w, smul_zero]
  · rw [map_smul, e, e2, map_sub, e3, sub_zero, dotProduct_smul]
    have := (gIncN_mem I.G.V htr x).2 c hc
    rw [show relP I.G.V w = relP I.G.V (gIncN I.G.V F (labFrame I.G P a') *ᵥ x) from rfl, this,
      smul_zero]

end Sat17Disc
end RationalBilliards
