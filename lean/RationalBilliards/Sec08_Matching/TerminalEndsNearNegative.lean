/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalEndsNearPositive
import RationalBilliards.Sec08_Matching.TerminalEndsNegative

/-!
# The two terminal ends at late visits, negative stages

Paper, tex 2492–2499, 3063–3150, 3398–3436, at a stage with `S = K`, `Q = 0`, `k = r + 1`.

* `near_neg_visit`: the developed rows of the two marked terminal ends at one visit;
* `exists_near_neg`: the constants, at late visits off small mass.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com Sat10Geom
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Visit

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
  {D : I.CoordData (I.dwn (r + 1)) 0}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {pd : ℕ} {P : PlaqueAtlas I.G Wf pd}
  {a a' : ℕ × P.𝒜} {j : ℕ} {x : Fin pd → ℝ} {Y : unitAreaLocus A}

/-- **the two terminal ends at one visit of a negative stage** (tex 3098–3150, 3398–3436); as
`Sat17Com.near_pos_visit`, with eq:FYGY for `F_Y` (`Cθ`) and `G_Y` (`θ`) in place of Lemma 8.3 -/
theorem near_neg_visit (hrn : r + 1 ≤ (I.G.V.N - 2) / 2) (V : VisNeg FI Fl (r + 1) P a x j Y)
    (ha' : P.cmp a'.2 ∈ I.G.completeC)
    (R : RepN I FI Fl hr1 Y) (H : FrNeg FI Fl (r + 1) D (I.G.sec Y))
    (hh : GraphOp P a.2 a'.2 (annN I.G.V (labFrame I.G P a)) (hL P a a'))
    {a₁ b₁ Cs c₁ θ Cθ κ₀ σ M M' B err : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁)
    (hFp : FrBd I.G a₁ b₁ (P.plaqueEv (a.2, x))) (hFY : FrBd I.G a₁ b₁ (I.G.sec Y)) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ v, eucl (v - (I.G.V.Ωf v (I.G.dev (P.plaqueEv (a.2, x))).2 •
        (I.G.dev (P.plaqueEv (a.2, x))).1 + I.G.V.Ωf (I.G.dev (P.plaqueEv (a.2, x))).1 v •
          (I.G.dev (P.plaqueEv (a.2, x))).2)) ≤ Cs * eucl v)
    (hc₁ : 0 ≤ c₁) (hκ : 0 ≤ κ₀) (hσ : 0 ≤ σ) (hs : σ * κ₀ ≤ 1 / 2)
    (hBd : CorrBd P a.2 (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) j
      (PYL P a (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))) (hL P a a') κ₀ σ)
    (hH : ∀ v, ‖HmB P a a' v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖)
    (hΔ : ∀ v, DeB P a a' v = 0)
    (hθ0 : 0 ≤ θ) (hθ : ∀ u, bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (I.canonFrames FI Fl r Y *ᵥ u)) ≤ θ * eucl (I.canonFrames FI Fl r Y *ᵥ u))
    (hCθ0 : 0 ≤ Cθ)
    (hCθ : ∀ u, bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
      (I.canonFrames FI Fl (r + 1) Y *ᵥ u)) ≤ Cθ * eucl (I.canonFrames FI Fl (r + 1) Y *ᵥ u))
    (hrow : ∀ u, I.G.V.Ωf (I.G.dev (P.plaqueEv (a.2, x))).1 u = 0 → Real.exp (-(j : ℝ)) *
      ‖I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))⁻¹ u‖ ≤ err * ‖u‖) (herr : 0 ≤ err)
    (hM : ‖I.G.dev (P.plaqueEv (a.2, x))‖ ≤ M) (hM' : ‖labRow I.G P a'‖ ≤ M') (hB : 0 ≤ B)
    (hΩ : ∀ u v : Fin I.G.V.dV → ℝ, |I.G.V.Ωf u v| ≤ B * ‖u‖ * ‖v‖)
    {v₀ : Fin I.G.V.dV → ℝ} (hv₀ : IsCorr (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))
      (PYL P a (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))) (hL P a a') (rowX P a.2 x) v₀)
    {x' : Fin pd → ℝ} (hx' : rowX P a'.2 x' = (I.G.V.Ωf (rowX P a.2 x + v₀) (labRow I.G P a'))⁻¹ •
      (rowX P a.2 x + v₀)) (hp'g : I.G.pr (P.plaqueEv (a'.2, x')) ∈ I.G.good)
    (hT : Sat13Rel.trMat I.G j (P.plaqueEv (a'.2, x')) =
      Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) :
    ∃ (ω : ℝ) (w : Fin I.G.V.dV → ℝ) (u : Fin (I.dwn (r + 1) + 1) → ℝ),
      |ω - I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a')| ≤ B * (σ * κ₀ * (2 * M)) * M' ∧
      ‖w‖ ≤ κ₀ * (2 * M) ∧
      (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, x'))))).1 =
        ω⁻¹ • ((I.G.dev (I.G.sec Y)).1 + w) ∧
      ‖(I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, x'))))).2 -
        I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a') • (I.G.dev (I.G.sec Y)).2‖ ≤
          err * (M' + B * M * M' * M) ∧
      ‖w - D.Z (I.G.sec Y) *ᵥ cz (Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
            I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y))
        (zCo I.G.V (labFrame I.G P a) D.ιQ (Real.exp j • DeB P a a' (rowX P a.2 x))) u‖ ≤
      a₁ * (2 * (b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) * θ * (2 * M) +
        b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * c₁) * Cθ * (σ * κ₀ * (2 * M)))) ∧
      I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y) ≠ 0 := by
  set p := P.plaqueEv (a.2, x) with hp
  set γ := Sat13Rel.trMat I.G j p with hγ
  set y' := labRow I.G P a' with hy'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans hM'
  have C : CorrOps P a.2 a'.2 (annN I.G.V (labFrame I.G P a)) (relQ I.G.V (labFrame I.G P a)) γ
      (PYL P a γ) (hL P a a') := corrOps_B V.cmpl hh γ
  have hX : ‖rowX P a.2 x‖ ≤ M := (norm_fst_le _).trans hM
  obtain ⟨c1, c2, c3⟩ := corr_facts (C.toOp hBd V.cmpl x) hσ hκ hs hX hv₀
  have hxv : ‖rowX P a.2 x + v₀‖ ≤ 2 * M := by
    refine (norm_add_le _ _).trans ?_
    have : σ * κ₀ * (2 * M) ≤ 1 / 2 * (2 * M) := mul_le_mul_of_nonneg_right hs (by positivity)
    linarith
  obtain ⟨hne, u, hu⟩ := coords_neg hrn V R H C ha₁ hb₁ hFp hFY hCs0 hCs hc₁
    (fun v => by rw [hL_split, hΔ, add_zero]) hH hθ0 hθ hCθ0 hCθ (rowX P a.2 x) v₀
  have hw0 : I.G.ρ γ⁻¹ v₀ = PYL P a γ (I.G.ρ γ⁻¹ (hL P a a' (rowX P a.2 x + v₀))) := by
    conv_lhs => rw [show v₀ = _ from hv₀]
    exact rho_cancel' _ _
  obtain ⟨r1, r2⟩ := rows_pair (p := p) (p' := P.plaqueEv (a'.2, x')) V.good hp'g hT (v₀ := v₀)
    (ω := I.G.V.Ωf (rowX P a.2 x + v₀) y') hx' (I.G.V.Ωf (rowX P a.2 x) y')
  rw [← V.term] at r1 r2
  have hy2 : (I.G.dev (P.plaqueEv (a'.2, x'))).2 = y' := snd_const ha' x' 0
  have hκn : |I.G.V.Ωf (rowX P a.2 x) y'| ≤ B * M * M' := (hΩ _ _).trans (by gcongr)
  refine ⟨I.G.V.Ωf (rowX P a.2 x + v₀) y', Real.exp j • I.G.ρ γ⁻¹ v₀, u, ?_, ?_, r1, ?_, ?_, hne⟩
  · rw [map_add, LinearMap.add_apply, add_sub_cancel_left]
    exact (hΩ _ _).trans (by gcongr)
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact c3
  · rw [r2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hy2]
    have h5 : I.G.V.Ωf (I.G.dev p).1 (y' - I.G.V.Ωf (rowX P a.2 x) y' • (I.G.dev p).2) = 0 := by
      have h6 : I.G.V.Ωf (I.G.dev p).1 (I.G.dev p).2 = 1 := I.G.dev_area p
      rw [map_sub, map_smul, h6, smul_eq_mul, mul_one]
      exact sub_self _
    refine (hrow _ h5).trans (mul_le_mul_of_nonneg_left ?_ herr)
    refine (norm_sub_le _ _).trans (add_le_add hM' ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hκn ((norm_snd_le _).trans hM) (norm_nonneg _) (by positivity)
  · rw [hw0]
    refine (hu _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
      zero_le_two) ha₁)
    · exact mul_le_mul_of_nonneg_left hxv (by have := hb₁.le; positivity)
    · exact mul_le_mul_of_nonneg_left c2 (by have := hb₁.le; positivity)

end Visit

/-- **the terminal ends of the pairs at late visits, negative stages** (tex 2492–2499, 3063–3150,
3398–3436).

Order of the constants: compact sets `K` (marked earlier points), `L` (marked terminal points), the
lower bound `κ₂` of the frames, the width `c₁`, the loss `ε`; then the bound `C_w` of the
displacement; then the precision `δ'`; then the first visit and the exceptional terminal points
`Bad j` (they depend on `δ'` through eq:FYGY for `G_Y`).

Conclusions as in `Sat17Com.exists_near_pos`; `Q = 0`, so the relative coordinates lie in `ℝ^0`. -/
theorem exists_near_neg [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {r : ℕ} (hrn : r + 1 ≤ (I.G.V.N - 2) / 2) (hr1 : r + 1 ≤ I.G.V.N - 2)
    {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Cw : ℝ, ∀ δ' : ℝ, 0 < δ' → ∃ (j₁ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)),
      (∀ j, j₁ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : ℕ × P.𝒜) (x : Fin q → ℝ) (j : ℕ) (Y : unitAreaLocus A)
        (D : I.CoordData (I.dwn (r + 1)) 0),
        j₁ ≤ j → P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
        ‖labRow I.G P a' - (I.G.dev (P.plaqueEv (a.2, x))).2‖ ≤ 1 →
        (∀ w, I.G.V.Ωf w (I.G.dev (P.plaqueEv (a.2, x))).2 = 0 → ‖w‖ ≤ 1 →
          |I.G.V.Ωf ((I.G.dev (P.plaqueEv (a.2, x))).1 + w) (labRow I.G P a') - 1| ≤ 1 / 2) →
        IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det →
        (∀ c, (∀ z, I.G.V.absP (labFrame I.G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
          eucl (labFrame I.G P a *ᵥ c) ≤
            κ₂ * eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ c)))) →
        P.plaqueEv (a.2, x) ∈ K → I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good →
        I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) →
        Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) → Y ∉ Bad j → I.G.sec Y ∈ L →
        LinearMap.range (labFrame I.G P a).mulVecLin =
          Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔ I.omegaPerp
            (LinearMap.range (I.relPl FI Fl (r + 1) (P.plaqueEv (a.2, x))).mulVecLin) →
        FrNeg FI Fl (r + 1) D (I.G.sec Y) →
        (∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤ c₁ * (Real.exp (-(j : ℝ)) *
          bT I FI Fl hr1 j Y) * eucl (labFrame I.G P a *ᵥ c)) →
        I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x)) ∈ I.G.good →
        Sat13Rel.trMat I.G j (P.plaqueEv (a'.2, PhiB P j a a' x)) =
          Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)) →
        ∃ (ω : ℝ) (w : Fin I.G.V.dV → ℝ) (u : Fin (I.dwn (r + 1) + 1) → ℝ),
          |I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a') - 1| ≤ 1 / 2 ∧
          |ω - I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a')| ≤ δ' ∧ ‖w‖ ≤ Cw ∧
          (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x))))).1 =
            ω⁻¹ • ((I.G.dev (I.G.sec Y)).1 + w) ∧
          ‖(I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x))))).2 -
            I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a') • (I.G.dev (I.G.sec Y)).2‖ ≤ δ' ∧
          I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y) ≠ 0 ∧ 0 < bT I FI Fl hr1 j Y ∧
          ‖w - D.Z (I.G.sec Y) *ᵥ cz (Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
              (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
                I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y))
            (zCo I.G.V (labFrame I.G P a) D.ιQ (Real.exp j • DeB P a a' (rowX P a.2 x))) u‖ ≤
              δ' := by
  have hε4 : ε / 4 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨a₁, b₁, ha₁, hb₁, hF₁⟩ := exists_frBd I.G (hK.union hL)
  obtain ⟨-, Cs, -, hCs0, -, hCs⟩ := Sat15Com.exists_splitBd I.G hK
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound I.G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn I.G.dev_cont.continuousOn
  have hB0 : 0 ≤ B := by linarith
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨CP, hCP, hPY⟩ := exists_PYB_le I.G hL (c₀ := 0) le_rfl
  obtain ⟨C₈, Cσ, jc, B₁, hC₈, hCσ, hB₁, hbd⟩ := exists_corrBd_neg hg hκ x₀ hμ herg hsupp hdich
    huniq I FI O hrow ν hU hheight hgood hY hδ1 hRd hgap hFl hrn hr1 hK hL hCP hε4
  obtain ⟨Cθ, jl, hCθ, hB₂⟩ := exists_FY hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight
    hgood hFl.1 hr1 hε4
  obtain ⟨Cy', ε₂, jr, B₃, hCy', hε₂, hB₃, hrowY⟩ := exists_rowY hg hκ x₀ hμ herg hsupp hdich huniq
    hlen I FI O ν hU hsys hheight hgood (by omega) hK hL hε4
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ((∀ j : ℕ, ∀ i ≤ (I.G.V.N - 2) / 2, ∀ p : I.G.Mt,
      I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p →
        LinearMap.range (I.relPl FI Fl i p).mulVecLin =
          (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
            (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap) ∧
      (∀ j, 0 < bT I FI Fl hr1 j Y) ∧ RepN I FI Fl hr1 Y)} with hN0
  have hN0m : ν N0 = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [ae_relPl hRd hgap hFl hgood, (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O
      ν hU hheight hgood hFl.1 hr1 one_pos).2, ae_repN hg hκ x₀ hμ herg hsupp hdich huniq I FI O
      ν hU hheight hgood hFl.1 hr1] with Y h0 ⟨⟨h3, _⟩, h4, _⟩ h5
    exact ⟨h0, fun j => div_pos h3 (h4 j), h5⟩
  have hπ := cPi_nonneg I.G.V hκ₂
  set k₁ := cPi I.G.V κ₂ * c₁ with hk₁
  have hk₁0 : 0 ≤ k₁ := mul_nonneg hπ hc₁
  set κ₀ := C₈ * k₁ + cPi I.G.V κ₂ * 0 with hκ₀
  have hκ0 : 0 ≤ κ₀ := by positivity
  set B₀ := b₁⁻¹ * Cs * (((I.G.V.dV : ℝ) + 1) * k₁) with hB₀
  have hB₀0 : 0 ≤ B₀ := by have := hb₁.le; positivity
  refine ⟨κ₀ * (2 * M), fun δ' hδ' => ?_⟩
  -- the number of eq:FYGY for `G_Y`
  obtain ⟨θ, hθ0, hθs⟩ : ∃ θ : ℝ, 0 < θ ∧ a₁ * (2 * (B₀ * θ * (2 * M))) ≤ δ' / 2 := by
    set Q := a₁ * (2 * (B₀ * (2 * M))) with hQ
    have hQ0 : 0 ≤ Q := by have := ha₁.le; positivity
    refine ⟨δ' / 2 / (Q + 1), by positivity, ?_⟩
    calc _ = Q * (δ' / 2 / (Q + 1)) := by rw [hQ]; ring
      _ = δ' / 2 * (Q / (Q + 1)) := by ring
      _ ≤ δ' / 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = _ := mul_one _
  obtain ⟨jg, hB₄⟩ := exists_GY hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight
    hgood hFl.1 hr1 hθ0 hε4
  have hδy := δ.2
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (((ev_exp_le (Cσ * κ₀) hδy
    (by norm_num : (0 : ℝ) < 1 / 2)).and
    (ev_exp_le (Cσ * κ₀ * (2 * M)) hδy one_pos)).and
    ((ev_exp_le (B * (Cσ * κ₀ * (2 * M)) * (M + 1)) hδy hδ').and
    ((ev_exp_le (Cy' * ((M + 1) + B * M * (M + 1) * M)) hε₂ hδ').and
    (ev_exp_le (a₁ * (2 * (B₀ * Cθ * (Cσ * κ₀ * (2 * M))))) hδy (half_pos hδ')))))
  refine ⟨max (max j₁ jg) (max jc (max jl jr)), fun j => (B₁ j ∪ {Y | ¬ ∀ u,
      bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
        (I.canonFrames FI Fl (r + 1) Y *ᵥ u)) ≤ Cθ * eucl (I.canonFrames FI Fl (r + 1) Y *ᵥ u)}) ∪
      ({Y | ¬ ∀ u, bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ
        (I.canonFrames FI Fl r Y *ᵥ u)) ≤ θ * eucl (I.canonFrames FI Fl r Y *ᵥ u)} ∪ B₃ j) ∪ N0,
      fun j hj => ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]
    simp only [max_le_iff] at hj
    obtain ⟨⟨-, l4⟩, l1, l2, l3⟩ := hj
    calc _ ≤ (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (hB₁ j l1) (hB₂ j l2)))
          ((measure_union_le _ _).trans (add_le_add (hB₄ j l4) (hB₃ j l3))))
      _ = 4 * (ε / 4) := by ring
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  intro Wf q P a a' x j Y D hj ha ha' hr1' hrs htr hlow hpK hpg hps hYd hYB hYL hpl hFr h7 hp'g hT
  obtain ⟨⟨s1, s2⟩, s3, s4, s5⟩ := hj₁ j (((le_max_left _ _).trans (le_max_left _ _)).trans hj)
  set p := P.plaqueEv (a.2, x) with hp
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hYB
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hYB
  rw [hN0, mem_ofPred_eq, not_not] at h5
  obtain ⟨h5, h6, hR⟩ := h5
  have hYg : Y ∈ I.G.good := by rw [hYd]; exact (I.G.smul_mem_good_iff _ _).2 hpg
  have hpX := planeX_eq_labFrame P ha
  have V : VisNeg FI Fl (r + 1) P a x j Y := ⟨ha, hpg, hYd, hpl, h5 j _ hrn p hps hYd⟩
  obtain ⟨h, hh0, hh, hsz⟩ := graphOp_of_inc (FI := FI) (Fl := Fl) (hr1 := hr1) P ha ha' htr hκ₂
    hlow
  obtain rfl : h = (hBm I.G.V (labFrame I.G P a) (labFrame I.G P a')).mulVecLin :=
    LinearMap.ext fun v => by rw [hh0, hBm_apply]
  obtain ⟨hKr, hann⟩ := plane_neg hr1 hpg hpl
  have hQ := relQ_eq_bot hKr
  have hrel : ∀ c, (1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ c) = 0 := fun c =>
    rel_inc_zero P htr hKr c
  have hz0 : eucl (0 : Fin I.G.V.dV → ℝ) = 0 := by simp [eucl]
  have hPYv : ∀ v, ‖PYL P a (Sat13Rel.trMat I.G j p) v‖ ≤ CP * ‖v‖ := by
    refine hPY P a x j ha hpg (by rw [← hYd]; exact hYL) fun u hu hu0 w hw => ?_
    rw [hQ, Submodule.mem_bot] at hw
    rw [hw, zero_mul, hz0]
  have hBd := hbd P a.2 a'.2 x j Y ha h1 hpK hpg hps hYd hYL
    (fun v hv => by rw [hpX]; exact hann v hv) _ _ _ _ (corrOps_B ha hh _)
    (relQ_le_K _) hPYv _ _ (hsz j Y c₁ 0 hc₁ le_rfl (h6 j).le h7
      (fun c => by rw [hrel, zero_mul, zero_mul, hz0]))
  set σ := Cσ * Real.exp (-(δ.1 * j)) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have t1 : σ * κ₀ ≤ 1 / 2 := (by rw [hσ]; ring : σ * κ₀ = _).le.trans s1
  have t2 : σ * κ₀ * (2 * M) ≤ 1 := (by rw [hσ]; ring : σ * κ₀ * (2 * M) = _).le.trans s2
  have hpM : ‖I.G.dev p‖ ≤ M := (hM₀ p hpK).trans (le_max_right _ _)
  obtain ⟨v₀, hv₀, hx'⟩ := partner_Bw ha ha' hh hκ0 hσ0 t1 t2 hpg hps hpM hrs hBd
  have hszv := sizes_of_inc (a' := a') ha hκ₂ hlow (b₁ := c₁ * (Real.exp (-(j : ℝ)) *
    bT I FI Fl hr1 j Y)) (b₂ := 0) (by have := (h6 j).le; positivity) le_rfl h7
    (fun c => by rw [hrel, zero_mul, hz0])
  have hy'M : ‖labRow I.G P a'‖ ≤ M + 1 := by
    have e : labRow I.G P a' = (I.G.dev p).2 + (labRow I.G P a' - (I.G.dev p).2) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans hpM) hr1')
  obtain ⟨ω, w, u, g1, g2, g3, g4, g5, hne⟩ := near_neg_visit hrn V ha' hR hFr hh ha₁.le hb₁
    (hF₁ p (Or.inl hpK) hpg) (hF₁ _ (Or.inr hYL) (by rw [I.G.pr_sec _ hYg.2]; exact hYg)) hCs0
    (hCs p hpK) hk₁0 hκ0 hσ0 t1 hBd
    (fun v => (hszv v).1.trans_eq (by rw [hk₁]; ring))
    (fun v => norm_le_zero_iff.1 ((hszv v).2.trans_eq (zero_mul _))) hθ0.le h3 hCθ h2
    (hrowY j Y h4 p hpK hpg hYd hYL) (by positivity) hpM hy'M hB0 hΩ hv₀ hx' hp'g hT
  refine ⟨ω, w, u, ?_, g1.trans ?_, g2, g3, g4.trans ?_, hne, h6 j, g5.trans ?_⟩
  · have := hrs 0 (by simp) (by simp)
    rwa [add_zero] at this
  · exact (by rw [hσ]; ring : _ = B * (Cσ * κ₀ * (2 * M)) * (M + 1) * Real.exp (-(δ.1 *
        j))).le.trans
      s3
  · exact (by ring : _ = Cy' * ((M + 1) + B * M * (M + 1) * M) * Real.exp (-(ε₂ * j))).le.trans s4
  · have e2 : a₁ * (2 * (B₀ * Cθ * (σ * κ₀ * (2 * M)))) ≤ δ' / 2 := (by rw [hσ]; ring :
      _ = a₁ * (2 * (B₀ * Cθ * (Cσ * κ₀ * (2 * M)))) * Real.exp (-(δ.1 * j))).le.trans s5
    calc _ = a₁ * (2 * (B₀ * θ * (2 * M))) + a₁ * (2 * (B₀ * Cθ * (σ * κ₀ * (2 * M)))) := by
          rw [hB₀]; ring
      _ ≤ δ' / 2 + δ' / 2 := add_le_add hθs e2
      _ = δ' := add_halves _

end Sat17Com
end RationalBilliards
