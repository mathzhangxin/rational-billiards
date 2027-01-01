/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PartnerEquation
import RationalBilliards.Sec08_Matching.GraphOperator
import RationalBilliards.Sec09_Counting.IncrementsOfMessageCode

/-!
# The bounds of a matched pair for the message code of the discrete stage

`codeBd_std`: for two labels with the same message code, in one small patch, the coordinates of the
planes differ by at most the two meshes (tex 2866–2877, 3055–3071), as Lemma 8.5 uses it.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the cells of side `c e^{-m_j}` have side `≪ D_j`** (tex 2866–2877): the matching integer is
within
two of the depth `W_j = j - log b_j` -/
theorem exp_mjOf_le {Z : Type*} {W : ℕ → Z → ℝ} (Bst : ℝ) (Hs : ℕ → Set Z) (N j : ℕ) (ω : Z) {b : ℝ}
    (hb : 0 < b) (hW : W j ω = (j : ℝ) - Real.log b) :
    Real.exp (-(StratumSkel.mjOf W Bst Hs N j ω : ℝ)) ≤
      Real.exp 2 * (Real.exp (-(j : ℝ)) * b) := by
  have h : W j ω - 2 ≤ (StratumSkel.mjOf W Bst Hs N j ω : ℝ) := by
    unfold StratumSkel.mjOf StratumSkel.matchIdx
    push_cast
    have h1 := Int.lt_floor_add_one (W (StratumSkel.firstHit (DiscreteLoss.cls (DiscreteLoss.nb
        Bst N)
      N (j % DiscreteLoss.nb Bst N)) Hs ω) ω)
    have h2 := Int.lt_floor_add_one (W j ω - W (StratumSkel.firstHit (DiscreteLoss.cls
      (DiscreteLoss.nb Bst N) N (j % DiscreteLoss.nb Bst N)) Hs ω) ω)
    linarith
  have e : Real.exp 2 * (Real.exp (-(j : ℝ)) * b) = Real.exp (2 - W j ω) := by
    rw [hW]
    nth_rewrite 1 [← Real.exp_log hb]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [e]
  exact Real.exp_le_exp.2 (by linarith)

/-- **the bounds of a matched pair for the constructed code** (tex 3055–3071), `D_j = e^{-j}
    b_j(Y)` -/
theorem codeBd_std {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {𝒢 : Set (ℕ × P.𝒜)}
    {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
    {T : Measure (unitAreaLocus A) → Submodule ℝ (Fin I.G.V.dV → ℝ)} {Rb κ₂ ρ : ℝ} {pG : P.𝒜 → ℕ}
    {pix : ℕ × P.𝒜 → ℕ} {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
    {hlbl : Measurable lbl} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr}
    {hδ : 0 < δ} (hP : PixOK I.G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK I.G P lbl T a)
    (hκ : 0 ≤ κ₂) (hρ : 0 ≤ ρ) (hs : PatchSmall K I.G.V κ₂ ρ) {a a' : ℕ × P.𝒜}
    (ha : SrcOK I.G P 𝒢 lbl T Rb κ₂ a) (hp : pix a = pix a') {s s' : ℝ} (hs0 : 0 ≤ s)
    (hs0' : 0 ≤ s') (h : ∀ k, |(stdCode I.G P hd q LC hlbl hpix hc hcr hδ).pc a' k -
      (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).pc a k| ≤ s)
    (h' : ∀ k, |(stdCode I.G P hd q LC hlbl hpix hc hcr hδ).gc a' k -
      (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).gc a k| ≤ s') {r₀ c₀ Bm : ℝ} (hρr : ρ ≤ r₀)
    (hc₀ : 0 ≤ c₀) (j : ℕ) (Y : unitAreaLocus A)
    (hsY : s ≤ c₀ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y)) (hBm : bT I FI Fl hr1 j Y ≤ Bm)
    {cq : ℝ} (hs' : s' ≤ cq * Real.exp (-(j : ℝ))) :
    CodeBd I FI Fl hr1 P κ₂ r₀ (CLs K I.G.V κ₂ * (cIn I.G.V * cAP I.G.V) * c₀) j Y a a' ∧
      ∀ e, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ e)) ≤
        (1 + cIn I.G.V * cAP I.G.V) * CLs K I.G.V κ₂ * (c₀ * Bm + κQ q * cq) *
          Real.exp (-(j : ℝ)) * eucl (labFrame I.G P a *ᵥ e) := by
  have hca := (hG a ha.mem).1
  have hL := CLs_nonneg K I.G.V hκ
  have hi := cIn_nonneg I.G.V; have hA := cAP_nonneg I.G.V
  have hq := κQ_nonneg q
  have hap : ∀ v, eucl (absProj I.G *ᵥ v) ≤ cIn I.G.V * cAP I.G.V * eucl v := fun v => by
    rw [Sat13Disc.absProj_eq, mul_assoc]
    exact (eucl_incl_le _ _).trans (mul_le_mul_of_nonneg_left (eucl_absP_le _ _) hi)
  have hb := bT_nonneg I FI Fl hr1 j Y
  have hEj := Real.exp_pos (-(j : ℝ))
  refine ⟨⟨?_, std_htr hP hG hκ hs ha hp, ha.low, fun e => ?_⟩, fun e => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (hρ.trans hρr)).2 fun k => ?_
    obtain ⟨-, -, -, h1⟩ := hP.hcl a a' hp ha.mem ha.row
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
    exact (h1 k).trans hρr
  · have h1 := std_abs hP hG hκ hs ha hp hs0 h e
    rw [gIncLK_mulVec, coneMatK_eq_labFrame I.G P hd hca, absK_mulVec_rowCast,
      absK_mulVec_rowCast, eucl_rowCast7, eucl_rowCast7] at h1
    refine h1.trans ?_
    have hF := eucl_nonneg (labFrame I.G P a *ᵥ e)
    calc _ ≤ CLs K I.G.V κ₂ * (c₀ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y)) *
          (cIn I.G.V * cAP I.G.V * eucl (labFrame I.G P a *ᵥ e)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsY hL) (hap _) (eucl_nonneg _) (by positivity)
      _ = _ := by ring
  · have h1 := std_full hP hG hκ hs ha hp hs0 hs0' h h' e
    rw [gIncLK_mulVec, coneMatK_eq_labFrame I.G P hd hca, eucl_rowCast7, eucl_rowCast7] at h1
    have hF := eucl_nonneg (labFrame I.G P a *ᵥ e)
    have h2 : eucl ((1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ e)) ≤
        (1 + cIn I.G.V * cAP I.G.V) * eucl (gIncL I.G P a a' *ᵥ e) := by
      rw [sub_mulVec, one_mulVec]
      refine (Sat15Com.eucl_sub_le _ _).trans ?_
      have := hap (gIncL I.G P a a' *ᵥ e)
      linarith
    have h3 : s + κQ q * s' ≤ (c₀ * Bm + κQ q * cq) * Real.exp (-(j : ℝ)) := by
      have e1 : s ≤ c₀ * (Real.exp (-(j : ℝ)) * Bm) := hsY.trans (by gcongr)
      have e2 : κQ q * s' ≤ κQ q * (cq * Real.exp (-(j : ℝ))) := mul_le_mul_of_nonneg_left hs' hq
      calc _ ≤ _ := add_le_add e1 e2
        _ = _ := by ring
    calc _ ≤ (1 + cIn I.G.V * cAP I.G.V) * (CLs K I.G.V κ₂ * ((c₀ * Bm + κQ q * cq) *
          Real.exp (-(j : ℝ))) * eucl (labFrame I.G P a *ᵥ e)) := by
          refine h2.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hL) hF
      _ = _ := by ring

end Sat15Com
end RationalBilliards
