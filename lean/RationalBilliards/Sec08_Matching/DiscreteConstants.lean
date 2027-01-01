/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.FirstCubeDirection
import RationalBilliards.Sec08_Matching.MatchedPairBounds

/-!
# The constants of a discrete stage and the frame along the second row

`exists_consts`: all constants of the correction and of the grid together, in the paper's order.
`towardY`: charts whose frame is turned so that its first vector is the direction of `y` when the
plaque plane contains `y` (`first_of_labOK`, tex 2937–2945).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 NearTwoMesh Disc38AbsTest
open Dynamics Moduli Thm18 StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts
open GeomAtlas Sat15Disc Sat14Rel Sat10Inc CanonFr StageTestsV4 Sat12Disc Sat13Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- the constants before `C_gap, C_rest` -/
noncomputable def K₀ (d mm q : ℕ) (B cG aG RG Ci : ℝ) (hB : 0 ≤ B) (ha : 0 < aG) :
    DiscreteConstants where
  d := d
  m := mm
  B := B
  q := q
  ρb := 1
  a₀ := min aG (1 / 4)
  C := max cG 0
  C₀ := max RG 1
  KJ := 1
  Crest := 0
  Cinc := max Ci 1
  Cgap := 0
  hB := hB
  hρb := one_pos
  ha₀ := lt_min ha (by norm_num)
  ha₀' := by have := min_le_right aG (1 / 4 : ℝ); linarith
  hC := le_max_right _ _
  hC₀ := zero_le_one.trans (le_max_right _ _)
  hKJ := one_pos
  hCrest := le_rfl
  hCinc := zero_lt_one.trans_le (le_max_right _ _)

/-- smaller patches are small -/
lemma patchSmall_mono {K : DiscreteConstants} {V : VModel} {κ₂ ρ ρ' : ℝ} (hκ : 0 ≤ κ₂)
    (h : ρ ≤ ρ') (H : PatchSmall K V κ₂ ρ') : PatchSmall K V κ₂ ρ := by
  have h1 := zero_le_one.trans (one_le_θV (V := V) hκ)
  have h2 := Ldd_nonneg K
  have h3 := mul_nonneg (cIn_nonneg V) (cAP_nonneg V)
  exact ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h2) h1).trans H.1,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h2) h3).trans H.2⟩

/-- **all pins on `K` and all inequalities of the grid together**, in the order `ρ₁ < (ρ, N_p, K_p,
N_t) < K < h < (c, c_r) < (W, j₀)` (tex 4053–4070) -/
theorem exists_consts (I : StratumInputs 𝔐 μ) (p mm q₀ : ℕ) (qb : Bool) (UseFr : Prop)
    {Rb cW κ₂ γ aG δ B : ℝ} (cG RG Ci : ℝ) (hRb : 0 ≤ Rb) (hκ : 1 ≤ κ₂) (hγ : 0 < γ) (haG : 0 < aG)
    -- `B` is fixed first (tex 4053): only `dim V` enters
    (hB : 4 * ((I.G.V.dV * I.G.V.dV + I.G.V.dV * I.G.V.dV : ℕ) : ℝ) + 2 * I.G.V.dV ≤ B) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∀ Np Kp Nt : ℕ,
      ∃ (K : DiscreteConstants) (hd : K.d = I.G.V.dV),
        K.m = mm ∧ K.B = B ∧ K.q = q₀ ∧ cG ≤ K.C ∧ K.a₀ * K.ρb ≤ aG ∧ RG ≤ K.C₀ * K.ρb ∧
        Ci ≤ K.Cinc ∧ ∀ᶠ h : ℕ in atTop, ∀ c cr : ℝ, 0 < c → 0 < cr → ∃ (W₀ : ℝ) (j₀ : ℕ),
          ∀ Wl, W₀ ≤ Wl → ∀ jl₀ : ℕ, j₀ ≤ jl₀ →
            GridNum I hd qb UseFr p h jl₀ Np Kp Nt cW Rb κ₂ ρ Wl c cr δ γ := by
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  let K1 := K₀ I.G.V.dV mm q₀ B cG aG RG Ci hB0 haG
  have hd1 : K1.d = I.G.V.dV := rfl
  have hC := Sat11Row.CxR_nonneg (G := I.G) (hd := hd1) Rb
  obtain ⟨ρ₁, h0, h1, h2⟩ := exists_patchSmall K1 I.G.V (zero_le_one.trans hκ)
    (t := 1 / (2 * (Sat11Row.CxR I.G hd1 Rb * I.G.V.dV + 1))) (by positivity)
  refine ⟨ρ₁, h0, fun ρ hρ hρ1 Np Kp Nt => ?_⟩
  set c1 : ℝ := cKey K1 p cW δ Np Kp Nt * (2 * rGap I hd1 (cW + 2) + 2) ^ nG K1 *
      (2 ^ K1.d * (2 * (K1.C₀ + K1.C * K1.a₀) / K1.a₀) ^ K1.d * (K1.C + 1) ^ K1.d) with hc1
  set c2 : ℝ := cKey K1 p cW δ Np Kp Nt * (2 * (rNext I hd1 qb Rb κ₂ (cW + 2) + 1) + 2) ^ nG K1
    with hc2
  let K2 : DiscreteConstants :=
    { K1 with
      Cgap := c1
      Crest := max c2 0
      hCrest := le_max_right _ _ }
  have hd2 : K2.d = I.G.V.dV := rfl
  have hρ' : Sat11Row.CxR I.G hd2 Rb * (I.G.V.dV * ρ) ≤ 1 / 2 := by
    show Sat11Row.CxR I.G hd1 Rb * (I.G.V.dV * ρ) ≤ 1 / 2
    have h3 : 0 ≤ Sat11Row.CxR I.G hd1 Rb * I.G.V.dV := by positivity
    have h4 := hρ1.trans h1
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith
  refine ⟨K2, hd2, rfl, rfl, rfl, le_max_left _ _, ?_, ?_, le_max_left _ _, ?_⟩
  · show min aG (1 / 4) * 1 ≤ aG
    rw [mul_one]; exact min_le_left _ _
  · show RG ≤ max RG 1 * 1
    rw [mul_one]; exact le_max_left _ _
  · exact exists_gridNum (K := K2) I hd2 hRb hκ hγ (zero_lt_one.trans_le (le_max_right RG 1))
      (patchSmall_mono (zero_le_one.trans hκ) hρ1 h2) hρ' hB (le_of_eq hc1.symm) (le_max_left c2 0)

/-! ## The frame along the second row -/

section Frame

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the charts with the frame turned towards the second row** (D; tex 2937–2942, 3551) -/
noncomputable def towardY (GD : GeomData I) (D : AtlasData I.G lab Wst p) (k₀ : Fin p) :
    AtlasData I.G lab Wst p :=
  { D with F := D.F.toward k₀ (Sat8Rel.measurable_vyB GD) }

/-- **its first vector is the direction of `y`** where the plaque plane contains `y` (tex 2937–2942,
3551) -/
theorem first_of_labOK (GD : GeomData I) (D : AtlasData I.G lab Wst p) (k₀ : Fin p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {j : ℕ} {q : I.G.Mt}
    (hq : I.G.comp q ∈ I.G.completeC)
    (hc : ∃ c, labFrame I.G (atl (towardY GD D k₀) Wf) (j, (towardY GD D k₀).codeOf q) *ᵥ c =
      labRow I.G (atl (towardY GD D k₀) Wf) (j, (towardY GD D k₀).codeOf q)) :
    (towardY GD D k₀).F.fr (lab (I.G.pr q)) (I.G.comp q) k₀ =
      (lenY (I := I) (I.G.comp q))⁻¹ • I.G.vy (I.G.comp q) := by
  set D' := towardY GD D k₀ with hD'
  obtain ⟨c, hc⟩ := hc
  set a : ℕ × (atl D' Wf).𝒜 := (j, D'.codeOf q) with ha
  have hcm : D'.cmpOf (D'.codeOf q) = I.G.comp q := D'.cmpOf_codeOf q
  have hca : (atl D' Wf).cmp a.2 ∈ I.G.completeC := by
    show D'.cmpOf (D'.codeOf q) ∈ _
    rw [hcm]; exact hq
  have h0 : c 0 = 0 := by
    have h1 := pair_labFrame hca c
    rw [hc] at h1
    rw [← h1, I.G.V.Ωf_self]
  have h2 := labFrame_split hca 0 c
  rw [h0, zero_smul, zero_add, zero_smul, sub_zero, hc] at h2
  have hy : labRow I.G (atl D' Wf) a = I.G.secι (I.G.comp q) (I.G.vy (I.G.comp q)) := by
    rw [← labRow_eq I.G (atl D' Wf) hca 0, I.G.secι_vy hq, ← hcm]
    exact congrArg Prod.snd ((I.G.sec_spec hca).2.2.2 _)
  have h3 : I.G.secι (I.G.comp q) (I.G.vy (I.G.comp q)) =
      I.G.secι (I.G.comp q) (D'.Lsec (D'.codeOf q) (Fin.tail c)) := by
    rw [← hy, h2]
    show I.G.secι (D'.cmpOf (D'.codeOf q)) _ = _
    rw [hcm]; rfl
  have h4 := (I.G.sec_spec hq).1 h3
  have h6 : Sat8Rel.vyB (I := I) (I.G.comp q) = I.G.vy (I.G.comp q) :=
    (Sat8Rel.vy_eq_secInv hq).symm
  have h5 : I.G.vy (I.G.comp q) ∈ Submodule.span ℝ (range (D.F.fr (lab (I.G.pr q)) (I.G.comp q))) :=
      by
    rw [← span_rotFr (f := D.F.fr (lab (I.G.pr q)) (I.G.comp q)) k₀
      (Sat8Rel.vyB (I := I) (I.G.comp q)), h4,
      D'.Lsec_apply, D'.frm_codeOf hq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have h7 := rotFr_first (D.F.orth (lab (I.G.pr q)) (I.G.comp q)) k₀ h5 (vy_ne_zero hq)
  refine Eq.trans ?_ h7
  show rotFr k₀ _ (Sat8Rel.vyB (I := I) (I.G.comp q)) k₀ = _
  rw [h6]

/-- the global label of a complete visit is the datum of its marked lift -/
theorem label_glob (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ goodAt I.G j) : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      (j, D.codeOf (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))) := by
  set q := I.G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  have h2 : (atl D Wf).earlyPt j ω = (D.codeOf q, D.zq q) := by
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]
    exact D.rd_of_complete h.2
  exact congrArg (fun x : Code I.G × (Fin p → ℝ) => ((j, x.1) : ℕ × Code I.G)) h2

end Frame

end Sat16Disc
end RationalBilliards
