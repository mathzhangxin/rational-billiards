/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.ReturnMatrixNorms
import RationalBilliards.Sec11_Relative.PartnerTerminalDisplacement
import RationalBilliards.Sec11_Relative.RetainedSourceLosses
import RationalBilliards.Sec11_Relative.DecompositionBound

/-!
# The constants of a retained source, and the matrix of the partner

`PreLo`: `‖T|_{C_j}‖ ≤ 1` at all late visits off a small set, uniformly in the terminal choices
(Lemma 5.8, tex 2003–2010, 4530–4533). `ContNum`: the numbers for which the partner has the return
matrix of its source; `SrcLo`: the constants of a retained source (tex 4745–4751, 4784–4785).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open Sat7Rel Sat10Rel Sat11Rel Sat13Rel Sat9Box Sat11Com GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the prefix bound at the late visits** (tex 2003–2010 with `R = j`, 4530–4533): for every
bound of the terminal choice and every loss a first visit; a theorem (`preLo_of`) -/
def PreLo (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (ρ : Measure (unitAreaLocus A)) :
    Prop :=
  ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ J : ℕ,
    ∀ (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ),
      (∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G PS 0 Y b ∧
        eucl (Kc Y *ᵥ b) ≤ M * qY G PS 0 Y b) →
      ∀ j, J ≤ j → ρ (Sat9Rel.PrefixGood G PS Hc Kc 0 j)ᶜ ≤ ε

/-- **the prefix bound holds** for a law dominated by a multiple of the law of Lemma 5.8, when its
rate is negative (`λ_{n-1} < λ_n`), or without columns (rank one) -/
theorem preLo_of {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ ρ₀ : Measure (unitAreaLocus A)}
    {χ : ℝ} (HS : RelPrefixTail G PS ρ₀ χ) (hχ : χ < 0 ∨ n = 0) {Cd : ℝ≥0∞} (hCd : Cd ≠ ⊤)
    (hρ : ρ ≤ Cd • ρ₀) : PreLo G PS ρ := by
  intro M hM ε hε
  rcases hχ with hχ | rfl
  · have h1 : ε / (Cd + 1) ≠ 0 := (ENNReal.div_pos hε (ENNReal.add_ne_top.2
      ⟨hCd, ENNReal.one_ne_top⟩)).ne'
    obtain ⟨C, c, hc0, h⟩ := HS.2 M hM (-χ) (neg_pos.2 hχ)
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c * j))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j : ℕ => C * Real.exp (-c * j)) atTop (𝓝 (C * 0)) :=
        (Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
          (neg_lt_zero.2 hc0))).const_mul C
      rw [mul_zero] at h2
      simpa using ENNReal.tendsto_ofReal h2
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (pos_iff_ne_zero.2 h1)))
    refine ⟨J, fun Hc Kc hc j hj => (hρ _).trans ?_⟩
    have h2 : ρ₀ (Sat9Rel.PrefixGood G PS Hc Kc 0 j)ᶜ ≤ ε / (Cd + 1) := by
      refine le_trans (measure_mono fun Y hY => ?_) ((h Hc Kc hc j j le_rfl).trans (hJ j hj))
      simp only [Sat9Rel.PrefixGood, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hY
      obtain ⟨b, hb⟩ := hY
      exact ⟨b, by rw [Nat.sub_self, add_neg_cancel]; exact hb⟩
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    calc _ ≤ (Cd + 1) * (ε / (Cd + 1)) := mul_le_mul' le_self_add h2
      _ ≤ ε := ENNReal.mul_div_le
  · refine ⟨0, fun Hc Kc _ j _ => ?_⟩
    have he : (Sat9Rel.PrefixGood G PS Hc Kc 0 j)ᶜ = ∅ := by
      refine compl_empty_iff.2 (eq_univ_of_forall fun Y b => ?_)
      have hb0 : b = 0 := funext fun i => i.elim0
      have hN : NY G PS Hc Kc 0 Y b = 0 := by
        have hv : termV G PS (Hc Y) (Kc Y) Y b = 0 := by
          rw [termV, hb0, yv, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
            Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
          ext i; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
        rw [NY, hv, Matrix.mulVec_zero]; simp [eucl]
      rw [hN]
      exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    rw [he, measure_empty]; exact zero_le

/-- **the numbers with which the partner has the matrix of its source** (C, tex 3235–3243,
4784–4785, 4799–4802), for `K₁` the marked earlier points, `L` the marked terminal points, `ρs`
the margin of the sheets and the bounds `M₁, C₁, Cσ` -/
def ContNum (G : Cover (g := g) (κ := κ) μ) (K₁ L : Set G.Mt) (ρs M₁ C₁ Cσ η₁ β₁ : ℝ) : Prop :=
  0 < η₁ ∧ 0 < β₁ ∧
    ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ n s : ℕ}
      (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {ω₀ : ℝ}
      (B : Bd85 ω₀) (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
      (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (Tm : Set (unitAreaLocus A)) (j : ℕ)
      (a a' : ℕ × P.𝒜) (x Φ : Fin p₁ → ℝ) (b r : ℝ), P.cmp a.2 ∈ G.completeC →
      LabBd P hd B a a' → ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖ → B.M ≤ M₁ → B.Cx ≤ C₁ →
      ω₀ * (3 * B.Cx) * B.ηp ≤ η₁ →
      (∀ v ∈ colSp (coneMatK G P hd a),
        ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖) →
      (∀ v ∈ colSp (coneMatK G P hd a),
        ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤
          β₁ * Real.exp (-(j : ℝ)) * ‖v‖) →
      SrcBd P hd B s PS Hc Kc Tm j a x → MatchEq P s PS Hc Kc j (a, x) a' (a', Φ) →
      P.plaqueEv (a.2, x) ∈ K₁ → G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) ∈ L →
      SameSheet G ρs r (P.plaqueEv (a.2, x)) (P.plaqueEv (a'.2, Φ)) →
      ‖(G.dev (P.plaqueEv (a'.2, Φ))).2 - (G.dev (P.plaqueEv (a.2, x))).2‖ ≤ η₁ → b ≤ 0 →
      0 < gramDet (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)))) →
      (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))))ᵀ * G.V.Jb *
        PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) = 0 →
      IsLag G.V.Jb (PS (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)))) →
      (∀ u, eucl (frS G (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) u) ≤ Cσ * eucl u) →
      SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)) ∈ Sat9Rel.PrefixGood G PS Hc Kc b j →
      trMat G j (P.plaqueEv (a'.2, Φ)) = trMat G j (P.plaqueEv (a.2, x))

/-- such numbers exist after any compact bounds; a theorem (`contOk_of`) -/
def ContOk (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∀ K₁ L : Set G.Mt, IsCompact K₁ → IsCompact L → L ⊆ interior (fdom G) → ∀ ρs : ℝ, 0 < ρs →
    ∀ M₁ C₁ Cσ : ℝ, 0 ≤ M₁ → 0 ≤ C₁ → 0 ≤ Cσ → ∃ q : ℝ × ℝ, ContNum G K₁ L ρs M₁ C₁ Cσ q.1 q.2

theorem contOk_of {𝔐 : SurfaceModel g κ A} {G : Cover (g := g) (κ := κ) μ} (hlb : SysLB 𝔐 μ)
    (hsh : ShearBound 𝔐 G) : ContOk G := by
  intro K₁ L hK hL hLf ρs hρ M₁ C₁ Cσ h1 h2 h3
  obtain ⟨η₁, k1, β₁, k2, k3⟩ := Sat15Com.exists_hcont_rel hlb hsh hK hL hLf isOpen_univ
    (subset_univ L) hρ h1 h2 h3
  refine ⟨(η₁, β₁), k1, k2, ?_⟩
  intro Wf p₁ n s P K hd ω₀ B PS Hc Kc Tm j a a' x Φ b r e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
    e14 e15 e16 e17 e18 e19 e20
  exact (k3 P hd B PS Hc Kc Tm j a a' x Φ b r e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
    e14 e15 e16 e17 e18 e19 e20).1

open Classical in
/-- the numbers `(η₁, β₁)` -/
noncomputable def ContOk.num {G : Cover (g := g) (κ := κ) μ} (h : ContOk G) (K₁ L : Set G.Mt)
    (ρs M₁ C₁ Cσ : ℝ) : ℝ × ℝ :=
  if h' : IsCompact K₁ ∧ IsCompact L ∧ L ⊆ interior (fdom G) ∧ 0 < ρs ∧ 0 ≤ M₁ ∧ 0 ≤ C₁ ∧ 0 ≤ Cσ
      then
    (h K₁ L h'.1 h'.2.1 h'.2.2.1 ρs h'.2.2.2.1 M₁ C₁ Cσ h'.2.2.2.2.1 h'.2.2.2.2.2.1
      h'.2.2.2.2.2.2).choose else 0

lemma ContOk.num_spec {G : Cover (g := g) (κ := κ) μ} (h : ContOk G) {K₁ L : Set G.Mt}
    {ρs M₁ C₁ Cσ : ℝ} (h1 : IsCompact K₁) (h2 : IsCompact L) (h3 : L ⊆ interior (fdom G))
    (h4 : 0 < ρs) (h5 : 0 ≤ M₁) (h6 : 0 ≤ C₁) (h7 : 0 ≤ Cσ) :
    ContNum G K₁ L ρs M₁ C₁ Cσ (h.num K₁ L ρs M₁ C₁ Cσ).1 (h.num K₁ L ρs M₁ C₁ Cσ).2 := by
  have e : h.num K₁ L ρs M₁ C₁ Cσ = (h K₁ L h1 h2 h3 ρs h4 M₁ C₁ Cσ h5 h6 h7).choose := by
    rw [ContOk.num, dite_eq_left_of_eq_true (eq_true ⟨h1, h2, h3, h4, h5, h6, h7⟩)]
  rw [e]; exact (h K₁ L h1 h2 h3 ρs h4 M₁ C₁ Cσ h5 h6 h7).choose_spec

/-- **the constants of a retained source** (tex 4745–4751, 4784–4785, 4799–4802); proved at the top
(`srcLo_of`) and never asked -/
structure SrcLo (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (ρ : Measure (unitAreaLocus A)) :
    Prop where
  tails : TailLo G PS ρ
  pre : PreLo G PS ρ
  cont : ContOk G

theorem srcLo_of {𝔐 : SurfaceModel g κ A} {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ ρ₀ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ₀] {χ : ℝ} (HS : RelPrefixTail G PS ρ₀ χ) (HI : Sat8Rel.InvTail G ρ₀)
    (LT : Sat8Rel.LiftTail G ρ₀ PS) {Cd : ℝ≥0∞} (hCd : Cd ≠ ⊤) (hρ : ρ ≤ Cd • ρ₀)
    (hχ : χ < 0 ∨ n = 0) (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G) : SrcLo G PS ρ :=
  ⟨tailLo_of HS HI LT hCd hρ, preLo_of HS hχ hCd hρ, contOk_of hlb hsh⟩

section Const

variable {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {ρ : Measure (unitAreaLocus A)}

/-- the pair `(C_S, C_l)` for the terminal bound `M` and the loss `ε` -/
noncomputable def SrcLo.C (h : SrcLo G PS ρ) (M : ℝ) (ε : ℝ≥0∞) : ℝ × ℝ := h.tails.C M ε

open Classical in
/-- the first late visit for the terminal bound `M` and the loss `ε` -/
noncomputable def SrcLo.J (h : SrcLo G PS ρ) (M : ℝ) (ε : ℝ≥0∞) : ℕ :=
  if h' : 0 ≤ M ∧ ε ≠ 0 then (h.pre M h'.1 ε h'.2).choose else 0

lemma SrcLo.J_spec (h : SrcLo G PS ρ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    {Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ}
    {Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ}
    (hc : ∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G PS 0 Y b ∧
      eucl (Kc Y *ᵥ b) ≤ M * qY G PS 0 Y b) {j : ℕ} (hj : h.J M ε ≤ j) :
    ρ (Sat9Rel.PrefixGood G PS Hc Kc 0 j)ᶜ ≤ ε := by
  have e : h.J M ε = (h.pre M hM ε hε).choose := by
    rw [SrcLo.J, dite_eq_left_of_eq_true (eq_true ⟨hM, hε⟩)]
  rw [e] at hj
  exact (h.pre M hM ε hε).choose_spec Hc Kc hc j hj

end Const

section Lab

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ}
  (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV)

lemma eucl_le_norm (v : Fin G.V.dV → ℝ) : eucl v ≤ (G.V.dV + 1) * ‖v‖ := by
  have hd0 : (0 : ℝ) ≤ G.V.dV := Nat.cast_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc v ⬝ᵥ v ≤ G.V.dV * ‖v‖ ^ 2 := nsq_le_norm_sq v
    _ ≤ (G.V.dV + 1) ^ 2 * ‖v‖ ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

lemma norm_le_eucl (v : Fin G.V.dV → ℝ) : ‖v‖ ≤ eucl v :=
  Real.le_sqrt_of_sq_le (norm_sq_le_nsq v)

/-- (as `Sat15Com.labBd_of_pairBd`, whose file imports `Sat12RelPatch`)
**the record `LabBd` of matched labels** (field `hlab` of the relative `PatchIn`) from the
patches of Lemma 8.5: `Cy` the bound of the rows over `K₁`, `c₁, C₂` the constants of the plaques,
`ηp` the size of the patches up to the factor of the norms -/
theorem labBd_of_pairBd {ω₀ : ℝ} (B : Sat13Rel.Bd85 ω₀) {K₁ : Set G.Mt} {ρ r δ c₁ C₂ : ℝ}
    {a a' : ℕ × P.𝒜} (h : Sat15Com.PairBd P K₁ ρ r δ c₁ C₂ a.2 a'.2)
    (hy : ∀ q ∈ K₁, eucl (G.dev q).2 ≤ B.Cy) (hr : (G.V.dV + 1) * r ≤ B.ηp) (hc : B.c₁ ≤ c₁)
    (hC : (G.V.dV + 1) * C₂ ≤ B.C₂) : Sat13Rel.LabBd P hd B a a' := by
  have hrow : ∀ (a : ℕ × P.𝒜) z z', ‖Sat13Rel.rowE P hd a z - Sat13Rel.rowE P hd a z'‖ =
      eucl (Sat15Com.rowX P a.2 z - Sat15Com.rowX P a.2 z') := fun a z z' => by
    rw [Sat13Rel.rowE, Sat13Rel.rowE, ← map_sub, norm_cst]; rfl
  have h0 : (0 : Fin p₁ → ℝ) ∈ Icc (0 : Fin p₁ → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd0 : (0 : ℝ) ≤ G.V.dV := Nat.cast_nonneg _
  refine ⟨?_, fun z hz => ?_, ?_, fun z z' => ?_, fun z z' => ?_, fun z z' => ?_⟩
  · rw [norm_cst]; exact hy _ (h.mem 0 h0)
  · rw [Sat13Rel.rowE, Sat13Rel.rowE, ← map_sub, norm_cst]
    refine (eucl_le_norm _).trans (le_trans ?_ hr)
    exact mul_le_mul_of_nonneg_left (Sat15Com.sheet_fst (h.near z hz)) (by positivity)
  · rw [← map_sub, norm_cst]
    refine (eucl_le_norm _).trans (le_trans ?_ hr)
    exact mul_le_mul_of_nonneg_left (Sat15Com.sheet_snd (h.near 0 h0)) (by positivity)
  · rw [hrow]
    exact (mul_le_mul_of_nonneg_right hc dist_nonneg).trans ((h.lo z z').trans (norm_le_eucl _))
  · rw [hrow]
    exact (mul_le_mul_of_nonneg_right hc dist_nonneg).trans ((h.lo' z z').trans (norm_le_eucl _))
  · rw [hrow]
    refine (eucl_le_norm _).trans ?_
    calc _ ≤ (G.V.dV + 1) * (C₂ * dist z z') :=
          mul_le_mul_of_nonneg_left (h.up' z z') (by positivity)
      _ = (G.V.dV + 1) * C₂ * dist z z' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC dist_nonneg

end Lab

end Sat15Rel
end RationalBilliards
