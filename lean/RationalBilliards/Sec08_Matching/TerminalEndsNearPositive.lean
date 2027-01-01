/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalSecondRow
import RationalBilliards.Sec08_Matching.TerminalEndsPositive

/-!
# The two terminal ends at late visits, positive stages

Paper, tex 3063–3150, 3398–3436: the constants of `Sat17Com.near_pos_visit`.

* `relPl_le_of_termRep`: the lifted planes are nested at a terminal point with its representative;
* `sizes_of_inc`: eq:HD for the two parts of `h`;
* `exists_near_pos`: off terminal sets of mass at most `ε`, at late visits, the marked terminal end
  of the partner is within `δ` of the position `X' = (X + w) / ω`, `Y' = κ Y` with `w ∈ W⁺` of the
  coordinates read at the source.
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

/-- the planes `ℝy + Ê_ℓ ⊂ ℝy + Ê_{ℓ+1}` at a terminal point (tex 1946–1956; `TermRep.nest`) -/
lemma relPl_le_of_termRep {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {ℓ : ℕ} {Y : unitAreaLocus A}
    (hY : Y ∈ I.G.good) {w : Fin (I.G.V.N - 2) → ℝ} (hw : TermRep I FI Fl ℓ Y w) :
    LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin ≤
      LinearMap.range (I.relPl FI Fl (ℓ + 1) (I.G.sec Y)).mulVecLin := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  obtain ⟨c, h1, h2⟩ := hw.nest
  rw [StratumInputs.relPl, CD2.range_snocCol, StratumInputs.relPl, CD2.range_snocCol]
  refine sup_le_sup_right ?_ _
  rintro _ ⟨u, rfl⟩
  refine ⟨c *ᵥ u, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, I.ptLift_mulVec, I.ptLift_mulVec, hprY, mulVec_mulVec,
    mulVec_mulVec, ← h1, ← h2]

/-- **eq:HD for the two parts of `h`** (tex 3063–3071), from the increments in the frame -/
lemma sizes_of_inc {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {pd : ℕ} {P : PlaqueAtlas G Wf pd} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {κ₂ : ℝ}
    (hκ : 0 ≤ κ₂) (hlow : ∀ c, (∀ z, G.V.absP (labFrame G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
      eucl (labFrame G P a *ᵥ c) ≤ κ₂ * eucl (G.V.incl (G.V.absP (labFrame G P a *ᵥ c))))
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h1 : ∀ c, eucl (absProj G *ᵥ (gIncL G P a a' *ᵥ c)) ≤ b₁ * eucl (labFrame G P a *ᵥ c))
    (h2 : ∀ c, eucl ((1 - absProj G) *ᵥ (gIncL G P a a' *ᵥ c)) ≤ b₂ * eucl (labFrame G P a *ᵥ c))
    (v : Fin G.V.dV → ℝ) :
    ‖HmB P a a' v‖ ≤ b₁ * (cPi G.V κ₂ * ‖v‖) ∧ ‖DeB P a a' v‖ ≤ b₂ * (cPi G.V κ₂ * ‖v‖) := by
  have hinj : Function.Injective (labFrame G P a).mulVec := fun x y hxy => sub_eq_zero.1
    (labFrame_injective G P ha _ (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy))
  have hπ : eucl (labFrame G P a *ᵥ coF (labFrame G P a) v) ≤ cPi G.V κ₂ * ‖v‖ := by
    refine (eucl_projD_le hinj hκ hlow v).trans ?_
    have := cIn_nonneg G.V; have := cAP_nonneg G.V
    have := cRP_nonneg G.V; have := cRI_nonneg G.V
    unfold cPi
    rw [mul_assoc _ _ ‖v‖]
    exact mul_le_mul_of_nonneg_left (eucl_le_norm v) (by positivity)
  have hv : hL P a a' v = gIncL G P a a' *ᵥ coF (labFrame G P a) v := hBm_apply _ _ _ _
  constructor
  · show ‖absProj G *ᵥ hL P a a' v‖ ≤ _
    rw [hv]
    exact (Sat14Com.norm_le_eucl _).trans ((h1 _).trans (mul_le_mul_of_nonneg_left hπ hb₁))
  · show ‖(1 - absProj G) *ᵥ hL P a a' v‖ ≤ _
    rw [hv]
    exact (Sat14Com.norm_le_eucl _).trans ((h2 _).trans (mul_le_mul_of_nonneg_left hπ hb₂))

/-- a bound `C e^{-c j}` is eventually small -/
lemma ev_exp_le (C : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, C * Real.exp (-(c * j)) ≤ δ := by
  have h1 : Tendsto (fun j : ℕ => C * Real.exp (-(c * j))) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hc
  rw [mul_zero] at h1
  exact (h1.eventually (gt_mem_nhds hδ)).mono fun j hj => le_of_lt hj

/-- **the terminal ends of the pairs at late visits, positive stages** (tex 3063–3150, 3398–3436).

Order of the constants: compact sets `K` (marked earlier points), `L` (marked terminal points), the
bound `C_q` of `‖q_j‖`, the lower bound `κ₂` of the frames, the widths `c₁, c₂`, the loss `ε`; then
the bound `C_w` of the displacement, the exceptional terminal points `Bad j`; then the precision
`δ'`; then the first visit.

For a pair of labels `a, a'` as in `Sat15Com.exists_partner_pos_B` and the frame `FrAt` of `W⁺` at
the terminal lift, the partner `x' = PhiB x` with the same transport matrix satisfies, with
`κ = Ω(x, y')`: `X' = (X + w) / ω`, `|ω - κ| ≤ δ'`, `‖Y' - κ Y‖ ≤ δ'`, `‖w‖ ≤ C_w`, and `w` is
within `δ'` of the vector of `W⁺` with scalar coordinate `e^j Ω(T H x, f_Y) / Ω(e, f_Y)` and
relative
coordinates those of `e^j Δ x`. -/
theorem exists_near_pos [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {Cq : ℝ} (hCq : 0 ≤ Cq) {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Cw : ℝ) (jB : ℕ) (Bad : ℕ → Set (unitAreaLocus A)),
      (∀ j, jB ≤ j → ν (Bad j) ≤ ε) ∧ ∀ δ' : ℝ, 0 < δ' → ∃ j₁ : ℕ,
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : ℕ × P.𝒜) (x : Fin q → ℝ) (j : ℕ) (Y : unitAreaLocus A)
        (η : Measure (unitAreaLocus A)) {s : ℕ} (D : I.CoordData (s + ℓ) (I.G.V.r - s)),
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
        I.qnPin FI Fl hr1 j Y ≤ Cq → I.relStab η ≤ I.G.V.K →
        LinearMap.range (labFrame I.G P a).mulVecLin =
          Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔ (I.relStab η ⊔
            LinearMap.range (I.relPl FI Fl ℓ (P.plaqueEv (a.2, x))).mulVecLin) →
        FrAt FI Fl η s ℓ D (I.G.sec Y) →
        (∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤ c₁ * (Real.exp (-(j : ℝ)) *
          bT I FI Fl hr1 j Y) * eucl (labFrame I.G P a *ᵥ c)) →
        (∀ c, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤
          c₂ * Real.exp (-(j : ℝ)) * eucl (labFrame I.G P a *ᵥ c)) →
        I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x)) ∈ I.G.good →
        Sat13Rel.trMat I.G j (P.plaqueEv (a'.2, PhiB P j a a' x)) =
          Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)) →
        ∃ (ω : ℝ) (w : Fin I.G.V.dV → ℝ) (u : Fin (s + ℓ + 1) → ℝ),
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
  have hℓN : ℓ ≤ I.G.V.N - 2 := by omega
  have hℓn : ℓ ≤ (I.G.V.N - 2) / 2 := by omega
  have hε4 : ε / 4 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨a₁, b₁, ha₁, hb₁, hF₁⟩ := exists_frBd I.G hL
  obtain ⟨-, Cs, -, hCs0, -, hCs⟩ := Sat15Com.exists_splitBd I.G hL
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound I.G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn I.G.dev_cont.continuousOn
  have hB0 : 0 ≤ B := by linarith
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have LT := Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
    hheight hgood Fl hFl.2.1 ℓ hℓn
  obtain ⟨C, hC, hLB⟩ := Sat11Com.exists_liftBd I.G (I.canonFrames FI Fl ℓ) LT hε4
  have hRI := cRI_nonneg I.G.V; have hRP := cRP_nonneg I.G.V
  obtain ⟨CP, hCP, hPY⟩ := exists_PYB_le I.G hL
    (c₀ := cRI I.G.V * cRP I.G.V * (a₁ * ((1 + C) * (b₁⁻¹ * Cs)))) (by positivity)
  obtain ⟨C₈, Cσ, jc, B₁, hC₈, hCσ, hB₁, hbd⟩ := exists_corrBd_pos hg hκ x₀ hμ herg hsupp hdich
    huniq hlen I FI O hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hℓ hr hr1 hK hL hCP hCq hε4
  obtain ⟨C₉, ε₁, jl, B₂, hC₉, hε₁, hB₂, hline⟩ := exists_line hg hκ x₀ hμ herg hsupp hdich huniq
    hlen I FI O ν hU hsys hheight hgood hRd hgap hFl hℓ hr hr1 hK hL hCq hε4
  obtain ⟨Cy', ε₂, jr, B₃, hCy', hε₂, hB₃, hrowY⟩ := exists_rowY hg hκ x₀ hμ herg hsupp hdich huniq
    hlen I FI O ν hU hsys hheight hgood (by omega) hK hL hε4
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ((∀ j : ℕ, ∀ i ≤ (I.G.V.N - 2) / 2, ∀ p : I.G.Mt,
      I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p →
        LinearMap.range (I.relPl FI Fl i p).mulVecLin =
          (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
            (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap) ∧
      ∀ j, 0 < bT I FI Fl hr1 j Y)} with hN0
  have hN0m : ν N0 = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [ae_relPl hRd hgap hFl hgood, (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O
      ν
      hU hheight hgood hFl.1 hr1 one_pos).2] with Y h0 ⟨⟨h3, _⟩, h4, _⟩
    exact ⟨h0, fun j => div_pos h3 (h4 j)⟩
  have hπ := cPi_nonneg I.G.V hκ₂
  set k₁ := cPi I.G.V κ₂ * c₁ with hk₁
  set k₂ := cPi I.G.V κ₂ * c₂ with hk₂
  have hk₁0 : 0 ≤ k₁ := mul_nonneg hπ hc₁
  have hk₂0 : 0 ≤ k₂ := mul_nonneg hπ hc₂
  set κ₀ := C₈ * k₁ + k₂ with hκ₀
  have hκ0 : 0 ≤ κ₀ := by positivity
  refine ⟨κ₀ * (2 * M), max jc (max jl jr), fun j => (B₁ j ∪ ((fun x : unitAreaLocus A =>
    SL2.aSL (-((0 : ℕ) : ℝ)) • x) ⁻¹' (Sat11Com.LiftBd I.G (I.canonFrames FI Fl ℓ) C)ᶜ)) ∪
      (B₂ j ∪ B₃ j) ∪ N0, fun j hj => ?_, fun δ' hδ' => ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]
    have l1 : jc ≤ j := (le_max_left _ _).trans hj
    have l2 : jl ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
    have l3 : jr ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
    calc _ ≤ (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (hB₁ j l1) (hLB 0)))
          ((measure_union_le _ _).trans (add_le_add (hB₂ j l2) (hB₃ j l3))))
      _ = 4 * (ε / 4) := by ring
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  -- the first visit
  have hδy := δ.2
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (((ev_exp_le (Cσ * κ₀) hδy
    (by norm_num : (0 : ℝ) < 1 / 2)).and
    (ev_exp_le (Cσ * κ₀ * (2 * M)) hδy one_pos)).and
    ((ev_exp_le (B * (Cσ * κ₀ * (2 * M)) * (M + 1)) hδy hδ').and
    ((ev_exp_le (Cy' * ((M + 1) + B * M * (M + 1) * M)) hε₂ hδ').and
    ((ev_exp_le (CP * C₉ * k₁ * (2 * M)) hε₁ (half_pos hδ')).and
    (ev_exp_le ((C₉ * k₁ * (CP * C₉) + k₂) * (Cσ * κ₀ * (2 * M))) hδy (half_pos hδ'))))))
  refine ⟨j₁, ?_⟩
  intro Wf q P a a' x j Y η s D hj ha ha' hr1' hrs htr hlow hpK hpg hps hYd hYB hYL hq hSK hpl hFr
    h7
    h8 hp'g hT
  obtain ⟨⟨s1, s2⟩, s3, s4, s5, s6⟩ := hj₁ j hj
  set p := P.plaqueEv (a.2, x) with hp
  simp only [mem_union, not_or, mem_preimage, mem_compl_iff, not_not] at hYB
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hYB
  rw [hN0, mem_ofPred_eq, not_not] at h5
  obtain ⟨h5, h6⟩ := h5
  rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul] at h2
  have hYg : Y ∈ I.G.good := by rw [hYd]; exact (I.G.smul_mem_good_iff _ _).2 hpg
  have hpX := planeX_eq_labFrame P ha
  have V : VisAt FI Fl η ℓ P a x j Y := ⟨ha, hpg, hYd, hpl, h5 j ℓ hℓn p hps hYd⟩
  obtain ⟨h, hh0, hh, hsz⟩ := graphOp_of_inc (FI := FI) (Fl := Fl) (hr1 := hr1) P ha ha' htr hκ₂
    hlow
  obtain rfl : h = (hBm I.G.V (labFrame I.G P a) (labFrame I.G P a')).mulVecLin :=
    LinearMap.ext fun v => by rw [hh0, hBm_apply]
  have hPYv : ∀ v, ‖PYL P a (Sat13Rel.trMat I.G j p) v‖ ≤ CP * ‖v‖ := by
    refine hPY P a x j ha hpg (by rw [← hYd]; exact hYL) fun u hu hu0 q hq => ?_
    rw [← hYd] at hu0
    have hSD : I.relStab η ≤ LinearMap.range (labFrame I.G P a).mulVecLin := by
      rw [hpl]; exact le_sup_left.trans le_sup_right
    exact angle_pos hℓN hYg ha₁.le hb₁ hC (mul_nonneg hRI hRP)
      (hF₁ _ hYL (by rw [I.G.pr_sec _ hYg.2]; exact hYg)) h2 (hCs _ hYL) hSK (relQ_le_K _)
      (fun s hs w hw => angle_relQ (hSD hs) (hSK hs) hw)
      (plane_term hpg j hYd V.move hSK (by rw [← hpl, ← hpX]; exact hu)) hu0 hq
  have hBd := hbd P a.2 a'.2 x j Y ha h1 hpK hpg hps hYd hYL hq
    (by rw [hpX, hpl]; exact Submodule.mem_sup_right (Submodule.mem_sup_right (snd_mem_relPl _ _)))
    (fun u => by
      rw [hpX, hpl]
      refine Submodule.mem_sup_right (Submodule.mem_sup_right ?_)
      rw [StratumInputs.relPl, CD2.range_snocCol]
      exact Submodule.mem_sup_left ⟨u, rfl⟩) _ _ _ _ (corrOps_B ha hh _)
    (relQ_le_K _) hPYv _ _ (hsz j Y c₁ c₂ hc₁ hc₂ (h6 j).le h7 h8)
  set σ := Cσ * Real.exp (-(δ.1 * j)) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have t1 : σ * κ₀ ≤ 1 / 2 := (by rw [hσ]; ring : σ * κ₀ = _).le.trans s1
  have t2 : σ * κ₀ * (2 * M) ≤ 1 := (by rw [hσ]; ring : σ * κ₀ * (2 * M) = _).le.trans s2
  have hpM : ‖I.G.dev p‖ ≤ M := (hM₀ p hpK).trans (le_max_right _ _)
  obtain ⟨v₀, hv₀, hx'⟩ := partner_Bw ha ha' hh hκ0 hσ0 t1 t2 hpg hps hpM hrs hBd
  obtain ⟨hw, heH, hΩ1, key⟩ := hline j Y h3 p hpK hpg hps hYd hYL hq
  have hle := relPl_le_of_termRep hYg hw
  have hszv := sizes_of_inc (a' := a') ha hκ₂ hlow (b₁ := c₁ * (Real.exp (-(j : ℝ)) *
    bT I FI Fl hr1 j Y)) (b₂ := c₂ * Real.exp (-(j : ℝ))) (by have := (h6 j).le; positivity)
    (by positivity) h7 h8
  have hy'M : ‖labRow I.G P a'‖ ≤ M + 1 := by
    have e : labRow I.G P a' = (I.G.dev p).2 + (labRow I.G P a' - (I.G.dev p).2) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans hpM) hr1')
  have hne := (coords_exact V hSK (by omega) hFr (corrOps_B ha hh _) hw hle hΩ1 0
    (relQ I.G.V (labFrame I.G P a)).zero_mem).1
  obtain ⟨ω, w, u, g1, g2, g3, g4, g5⟩ := near_pos_visit V ha' hSK (by omega) hFr htr hh hw hle hΩ1
    hCP hC₉ hk₁0 hk₂0 hκ0 hσ0 t1 hPYv hBd (h6 j)
    (fun v => (hszv v).1.trans_eq (by rw [hk₁]; ring))
    (fun v => (hszv v).2.trans_eq (by rw [hk₂]; ring)) heH key
    (hrowY j Y h4 p hpK hpg hYd hYL) (by positivity) hpM hy'M hB0 hΩ hv₀ hx' hp'g hT
  refine ⟨ω, w, u, ?_, g1.trans ?_, g2, g3, g4.trans ?_, hne, h6 j, g5.trans ?_⟩
  · have := hrs 0 (by simp) (by simp)
    rwa [add_zero] at this
  · exact (by rw [hσ]; ring : _ = B * (Cσ * κ₀ * (2 * M)) * (M + 1) * Real.exp (-(δ.1 *
        j))).le.trans
      s3
  · exact (by ring : _ = Cy' * ((M + 1) + B * M * (M + 1) * M) * Real.exp (-(ε₂ * j))).le.trans s4
  · have e1 : CP * C₉ * k₁ * Real.exp (-(ε₁ * j)) * (2 * M) ≤ δ' / 2 := (by ring :
      _ = CP * C₉ * k₁ * (2 * M) * Real.exp (-(ε₁ * j))).le.trans s5
    have e2 : (C₉ * k₁ * (CP * C₉) + k₂) * (σ * κ₀ * (2 * M)) ≤ δ' / 2 := (by rw [hσ]; ring :
      _ = (C₉ * k₁ * (CP * C₉) + k₂) * (Cσ * κ₀ * (2 * M)) * Real.exp (-(δ.1 * j))).le.trans s6
    linarith

end Sat17Com
end RationalBilliards
