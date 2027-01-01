/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ForecastOnPatch

/-!
# The numbers of the mixed forecast, chosen in the order of the paper

`mixFcChoiceQ_of_steps`: the numbers of Lemma 10.2 on the experiment of one patch, with all
inequalities between them, chosen in the order of Section 10.3 (tex 4196–4273) and of the proof of
Lemma 10.2 (tex 4333–4404), when the steps of the paper hold at the rows at arbitrary error levels
(`StepAt`: the possible parameters, tex 4339–4343, the bound of `P_Y`, and the correction).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups InnerProductSpace

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 StageForecastV3 StageMixRelV9 ForecastWire DiscreteLoss
open MixedForecast MixedCase StratumMixed StageMixedV6 MixRel22 RelLists76 Sat9Mix Sat14Mix
open Sat8Mix Sat16Mix

/-! ## 1. One row -/

/-- **What Section 10.3 gives at a row**: `hPY` "It is bounded on the terminal truncations" (tex
4196–4197); `hcont` the corrected partner exists and has the common matrix (tex 4247–4273), with a
bound `b₀ > 0` of the correction (`v₀ = o(1)`) -/
structure RowStep {n r : ℕ} (CP b₀ : ℝ) (Cn : (En n ≃L[ℝ] En n) → En n → ℝ → Prop)
    (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (α d : ℝ) (xr : En n) (T : En n ≃L[ℝ] En n) :
    Prop where
  hPY : ‖G.PY T‖ ≤ CP
  hcont : ∀ v₀ : En n,
    v₀ = T.symm (G.PY T (T (graphMap G.H₀ Δ₀ α d (projAlong G.Dp G.Npl (xr + v₀))))) → Cn T v₀ b₀

/-- the data of a corrected partner with a smaller bound of the correction -/
def contRow_mono {Zs : Type} {n r p : ℕ} {RS : RowSpec Zs n r p} {jv : ℕ}
    {IsPar : Zs → Zs → Prop} {G : PairGeo n r} {ω : Zs} {d : ℝ} {xr δt : En n} {qt e₁ ζ₀ : ℝ}
    {f : En n} {T : En n ≃L[ℝ] En n} {v₀ : En n} {B₀ B₁ : ℝ} (h : B₀ ≤ B₁)
    (C : ContRow RS jv IsPar G ω d xr δt qt e₁ ζ₀ f T v₀ B₁) :
    ContRow RS jv IsPar G ω d xr δt qt e₁ ζ₀ f T v₀ B₀ :=
  { C with
    hζ₀ := le_trans (by gcongr) C.hζ₀ }

/-- `∃` a positive number below `a / A` -/
lemma exists_small {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) : ∃ x : ℝ, 0 < x ∧ ∀ y, y ≤ x → A * y ≤ a := by
  refine ⟨a / (A + 1), by positivity, fun y hy => ?_⟩
  rcases le_or_gt y 0 with h0 | h0
  · exact (mul_nonpos_of_nonneg_of_nonpos hA h0).trans ha.le
  · calc A * y ≤ (A + 1) * (a / (A + 1)) := by gcongr; linarith
      _ = a := by field_simp

/-- **The numbers of the correction at one row** (tex 4222–4262): for all late visits
`RowCorr1` holds at every row at which the step holds -/
theorem exists_rowCorr {cJ CP b₀ e₁ wB sz st rB yB nB Bq : ℝ} (N : GrowNum) (hcJ : 0 < cJ)
    (hCP : 0 ≤ CP) (hb₀ : 0 < b₀) (he₁ : 0 < e₁) (hw : 0 ≤ wB) (hsz : 0 ≤ sz) (hst : 0 ≤ st)
    (hrB : 0 ≤ rB) (hyB : 0 ≤ yB) (hnB : 0 ≤ nB) (hBq : 0 ≤ Bq)
    (hrate : 0 < N.lam - N.μr - 3 * N.εr) (hβ : Tendsto N.β atTop (𝓝 0)) :
    ∃ J : ℕ, ∀ jv, J ≤ jv → ∀ {n r : ℕ} (Cn : (En n ≃L[ℝ] En n) → En n → ℝ → Prop),
      (∀ T v B B', B ≤ B' → Cn T v B' → Cn T v B) →
      ∀ (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (α d : ℝ) (xr q : En n) (T : En n ≃L[ℝ] En n),
        ‖G.Ω‖ ≤ wB → ‖G.z₀‖ ≤ 1 → ‖G.H₀‖ ≤ sz → ‖Δ₀‖ ≤ st → ‖xr‖ ≤ rB → ‖G.y‖ ≤ yB →
        ‖projAlong G.Dp G.Npl‖ ≤ nB → ‖q‖ ≤ Bq → RowStep CP b₀ Cn G Δ₀ α d xr T →
        Nonempty (RowCorr1 cJ N jv Cn G Δ₀ α d xr q e₁ T) := by
  set A₁ := (wB * Bq * 1 + 1) * sz + st with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  obtain ⟨x₁, hx₁, h1⟩ := exists_small (A := sz * rB) (by positivity) (half_pos he₁)
  obtain ⟨x₂, hx₂, h2⟩ := exists_small (A := A₁ * nB * 2 * rB) (by positivity) (half_pos he₁)
  obtain ⟨x₃, hx₃, h3⟩ := exists_small (A := 2 * rB) (by positivity) hb₀
  set ε₁ := min 1 x₁ with hε₁
  set ε := min (1 / 2) (min x₂ x₃) with hε
  have hε₁0 : 0 < ε₁ := lt_min one_pos hx₁
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min hx₂ hx₃)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  set R := |N.Cd * N.Cv| * (CP + wB * N.Cf * 1) * N.CN * (1 + 2 * wB * rB * yB) / cJ with hR
  have hCf := N.hCf
  have hCN := N.hCN
  have hR0 : 0 ≤ R := by positivity
  have t1 : Tendsto (fun j : ℕ => R * Real.exp (-((N.lam - N.μr - 3 * N.εr) * j))) atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => (N.lam - N.μr - 3 * N.εr) * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hrate
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul R
  have t2 : Tendsto (fun j : ℕ => N.β j * (A₁ * nB)) atTop (𝓝 0) := by
    simpa using hβ.mul_const (A₁ * nB)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((t1.eventually (ge_mem_nhds hε₁0)).and
    (t2.eventually (ge_mem_nhds hε0)))
  refine ⟨J, fun jv hjv n r Cn hCn G Δ₀ α d xr q T hΩ hz hH hΔ hx hy hp hq S => ?_⟩
  obtain ⟨k1, k2⟩ := hJ jv hjv
  have hβ0 := N.hβ jv
  have hdb : dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ ≤ A₁ := by
    unfold dispBound
    have : ε₁ ≤ 1 := min_le_left _ _
    rw [hA₁]
    gcongr
  have hdb0 : 0 ≤ dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ := by
    unfold dispBound; positivity
  have hsm : N.β jv * dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ * ‖projAlong G.Dp G.Npl‖ ≤ ε := by
    refine le_trans ?_ k2
    rw [mul_assoc]
    gcongr
  have hdiv : ε / (1 - ε) ≤ 2 * ε := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hdiv0 : 0 ≤ ε / (1 - ε) := div_nonneg hε0.le (by linarith)
  refine ⟨{
    ε₁ := ε₁
    hε₁ := ?_
    ε := ε
    hsmall := hsm
    hε := by linarith
    he₁ := ?_
    hcont := fun v₀ h => hCn _ _ _ _ ?_ (S.hcont v₀ h) }⟩
  · refine le_trans ?_ k1
    unfold pytRate
    have e : -((N.lam - N.μr - 3 * N.εr) * (jv : ℝ)) = -((N.lam - N.μr - 3 * N.εr) * jv) := rfl
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [hR]
    refine div_le_div_of_nonneg_right ?_ hcJ.le
    have hPY := S.hPY
    calc _ ≤ |N.Cd * N.Cv| * (‖G.PY T‖ + ‖G.Ω‖ * N.Cf * ‖G.z₀‖) * N.CN *
          (1 + 2 * ‖G.Ω‖ * ‖xr‖ * ‖G.y‖) := by
          gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  · have l1 := h1 ε₁ (min_le_right _ _)
    have l2 := h2 ε ((min_le_right _ _).trans (min_le_left _ _))
    calc _ ≤ (ε₁ * sz + A₁ * nB * (2 * ε)) * rB := by gcongr
      _ = sz * rB * ε₁ + A₁ * nB * 2 * rB * ε := by ring
      _ ≤ e₁ := by linarith
  · have l3 := h3 ε ((min_le_right _ _).trans (min_le_right _ _))
    calc _ ≤ 2 * ε * rB := by gcongr
      _ = 2 * rB * ε := by ring
      _ ≤ b₀ := l3

/-! ## 2. The steps at the rows of a patch -/

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {k : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p] {Y : Type}
  [MeasurableSpace Y] {pc : ℕ}

/-- **The compact bounds of the steps** (C, "fix the compact bounds", tex 4401): `CP` of `P_Y`, `CI`
of the inclusion of `Q`, the constants of the length test (`K_κ e^{-c u}`, `K_δ e^{-c u}` at errors
`≤ K_z e^{-D u}`), the first test length -/
structure StNums where
  CP : ℝ
  CI : ℝ
  Kκ : ℝ
  Kδ : ℝ
  cl : ℝ
  Kz : ℝ
  Dz : ℝ
  u₀ : ℝ
  hCP : 0 ≤ CP
  hCI : 0 ≤ CI
  hKκ : 0 < Kκ
  hKδ : 0 ≤ Kδ
  hcl : 0 < cl
  hKz : 0 < Kz

/-- **The steps of Sections 10.3, 10.4 at the rows of one patch, at the error level `e₀`, with the
averaged loss `m`, for the test length `u`** (tex 4189–4201, 4247–4273, 4339–4404).  Classes:
`N₀, Exc, hExcm` (D); `hExc` (Convention 8.1: "The errors can be made smaller than any prescribed
fixed threshold outside arbitrarily small mass", tex 4342–4344); `hGp` (tex 4339–4343): the label
and the parameter of a row are among the possible ones; `b₀, e₁, ζ₀` (C) the error level;
`ιQ, hιQ, hιn` (D) the inclusion of `Q` in the coordinates of the model; `hrow` (E, `RowStep`):
`P_Y` is bounded and the corrected partner exists; `hlen` (G, tex 4377–4404) the geometric data of
the length test on the chords; `hyt` (D, tex 4343–4349): the second row of the partner lies in its
plane and the time parameter of a row is `-log Ω(x, y')` -/
structure StepAt {d₀ : ℕ} (O : MixTestObj D d₀)
    (Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r) (Ro : D.𝒜 → RowSet d₀) (T : MixPar) (pc j₀ : ℕ)
    (RS : RowSpec Z O.n O.r pc) (Bq CE : ℝ)
    (Ln0 : ℕ → LnT Z O.n O.r pc)
    (H : ℕ → Set Z) (G₀ : Set Z) (labp : ℕ → ℕ → Z → ℤ × 𝒜p)
    (cube : ℕ → Z → Fin (pc + 1) → ℝ) (iv : ℕ → 𝒜p → (Fin (pc + 1) → ℝ) → Z) (gl : 𝒜p → D.𝒜)
    (X₀ : ℕ → 𝒜p → En O.n) (Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n)
    (Y₀ : ℕ → 𝒜p → En d₀) (Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀)
    (τ : ℕ → Z → Y) (Φ : ℕ → ℕ → Z × D.𝒜 → Y) (Pr : ℕ → ℕ → Set (Z × D.𝒜)) (Bad Rs : Set Y)
    (Cel : (ℤ × 𝒜p) × D.𝒜 → Prop) (Eg : ℕ → Set Y)
    (Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k) (A : StNums) (u : ℕ) (e₀ : ℝ) (m : ℝ≥0∞) (ee : Md.E)
    where
  N₀ : ℕ
  Exc : ℕ → ℕ → Set Y
  hExcm : ∀ N j, MeasurableSet (Exc N j)
  hExc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ.map (τ j) (Exc N j) ≤ N * m
  hGp : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j →
    ¬ O.OK T j (lwP gl l) → Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W ee (Md.lbl l)
  b₀ : ℝ
  hb₀ : 0 < b₀
  e₁ : ℝ
  he₁ : 0 < e₁
  ζ₀ : ℝ
  hζ₀ : 0 ≤ ζ₀
  he : e₁ + ζ₀ ≤ e₀
  ιQ : ℕ → (ℤ × 𝒜p) × D.𝒜 → (Fin k → ℝ) →L[ℝ] En O.n
  hιQ : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l,
    (∃ t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j) →
    ∀ ξ, ιQ j l ξ ∈ Submodule.span ℝ {(Ge j (lwP gl l)).z₀} ⊔ (Ge j (lwP gl l)).Qp
  hιn : ∀ j l, ‖ιQ j l‖ ≤ A.CI
  hrow : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l → ¬ O.GOK T j (lwP gl l) →
    ∀ t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j →
    ∀ T' : En O.n ≃L[ℝ] En O.n, RS.IsT j (iv j l.1.2 t) T' →
    ∀ q, RS.IsN j (iv j l.1.2 t) (Ge j (lwP gl l)) q →
      (Ge j (lwP gl l)).Ω (Ge j (lwP gl l)).pv q = 1 → ‖q‖ ≤ Bq →
    RowStep A.CP b₀ (fun T' v₀ B₀ => Nonempty (ContRow RS j (fun ω ω' => τ j ω' = Φ N j (ω, l.2))
        (Ge j (lwP gl l)) (iv j l.1.2 t) (dj j) (cubeRow (X₀ j l.1.2) (Wr j l.1.2) t)
        (ιQ j l (Md.dsp l t).2.2) (Md.dsp l t).1 e₁ ζ₀
        (dispF (Ge j (lwP gl l)) (O.Δ₀ j (lwP gl l)) (cubeRow (X₀ j l.1.2) (Wr j l.1.2) t) q)
        T' v₀ B₀))
      (Ge j (lwP gl l)) (O.Δ₀ j (lwP gl l)) (O.α j (lwP gl l).1.2) (dj j)
      (cubeRow (X₀ j l.1.2) (Wr j l.1.2) t) T'
  hlen : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l → ¬ O.GOK T j (lwP gl l) →
    ∀ Eh ≤ (Ge j (lwP gl l)).Dp, (∀ e ∈ Eh, ∀ k ∈ (Ge j (lwP gl l)).rad, ‖e‖ ≤ CE * ‖e + k‖) →
    ∀ A₀ ⊆ {t | (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j}, MeasurableSet A₀ →
    (∀ t ∈ A₀, RS.IsE j (iv j l.1.2 t) Eh) →
    ∀ t₀, (l, t₀) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j →
    ∀ ζ' : ℝ, 0 ≤ ζ' → ζ' ≤ A.Kz * Real.exp (-(A.Dz * u)) →
      Ln0 j (Ge j (lwP gl l)) Eh (X₀ j l.1.2) (Wr j l.1.2) A₀ (iv j l.1.2)
        ⟪(Ge j (lwP gl l)).z₀, ιQ j l (Md.dsp l t₀).2.2⟫_ℝ (A.Kκ * Real.exp (-(A.cl * u)))
        (A.Kδ * Real.exp (-(A.cl * u))) ζ'
  hyt : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l →
    (∃ t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j) → O.GOK T j (lwP gl l) →
    ¬ O.ROK T (lwP gl l) →
      WithLp.toLp 2 (O.yr (lwP gl l).2) ∈ (Ro (lwP gl l).2).Dp ∧
      ∀ t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j →
        (Ro (lwP gl l).1.2).Ω (cubeRow (Y₀ j l.1.2) (Vr j l.1.2) t)
          (WithLp.toLp 2 (O.yr (lwP gl l).2)) = Real.exp (-((Md.dsp l t).1))

/-- the bounds of the row test (tex 4343–4354): `x₀`, the two second rows, `φ`, the generator, and
"at distance `O(|α|)` from `S + ℝ z₀`" (tex 4350) -/
structure RowBds {d₀ n r : ℕ} (XB yB y'B φB gB mB : ℝ) (x₀ : En d₀) (y y' : Fin d₀ → ℝ)
    (φ : En n →L[ℝ] ℝ) (g : En r) (z₀ m : En d₀) (α : ℝ) : Prop where
  x₀ : ‖x₀‖ ≤ XB
  y : ‖(WithLp.toLp 2 y : En d₀)‖ ≤ yB
  y' : ‖(WithLp.toLp 2 y' : En d₀)‖ ≤ y'B
  φ : ‖φ‖ ≤ φB
  g : ‖g‖ ≤ gB
  m : ‖m - z₀‖ ≤ mB * |α|

omit [MeasurableSpace 𝒜p] [MeasurableSpace Y] in
/-- rows off a larger exceptional set are rows -/
lemma rowsQ_mono {iv : ℕ → 𝒜p → (Fin (pc + 1) → ℝ) → Z} {H : ℕ → Set Z} {G₀ : Set Z}
    {labp : ℕ → ℕ → Z → ℤ × 𝒜p} {cube : ℕ → Z → Fin (pc + 1) → ℝ}
    {τ : ℕ → Z → Y} {Φ : ℕ → ℕ → Z × D.𝒜 → Y} {Pr : ℕ → ℕ → Set (Z × D.𝒜)} {Bad Rs : Set Y} {Eg : ℕ → Set Y}
    {Exc Exc' : ℕ → ℕ → Set Y} {N j : ℕ} (h : Exc N j ⊆ Exc' N j) :
    rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc' N j ⊆ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1, fun h' => hx.2.2.2.2.2.2.2.1 (h h'), hx.2.2.2.2.2.2.2.2.1,
    fun h' => hx.2.2.2.2.2.2.2.2.2.1 (h h'), hx.2.2.2.2.2.2.2.2.2.2⟩

/-- the numbers of the row test (tex 4343–4354) at one pair: all `C, D` below are the compact bounds
and `δ` bounds `|α|` and the scale `d` -/
theorem exists_rowNum {XB yB y'B φB gB mB wB Cb Cs : ℝ} (T : MixPar) (hc : 0 ≤ T.c)
    (hcr : 0 ≤ T.cr) (hCu : 0 ≤ T.Cu) (hCw : 0 ≤ T.Cw) (hτ : 0 ≤ T.τ) (hτr : 0 < T.τr)
    (hX : 0 ≤ XB) (hy : 0 ≤ yB) (hy' : 0 ≤ y'B) (hφ : 0 ≤ φB) (hg : 0 ≤ gB) (hm : 0 ≤ mB)
    (hw : 0 ≤ wB) (hCb : 0 ≤ Cb) (hCs : 0 ≤ Cs) (pc : ℕ) :
    ∃ δ > 0, ∃ Kr ≥ 0, ∀ (e ζ : ℝ), 0 ≤ ζ → ζ ≤ e → ζ ≤ 1 → ∀ {d₀ n r : ℕ} (x₀ : En d₀)
      (y y' : Fin d₀ → ℝ) (φ : En n →L[ℝ] ℝ) (g : En r) (z₀ m : En d₀) (α d : ℝ)
      (Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ), ‖Ω‖ ≤ wB → RowBds XB yB y'B φB gB mB x₀ y y' φ g z₀ m α →
      |α| ≤ δ → 0 ≤ d → d ≤ δ → ∀ (Ret : Set (Fin (pc + 1) → ℝ)) (w : Fin (pc + 1) → En d₀)
      (tm : (Fin (pc + 1) → ℝ) → ℝ) (PY : Prop), PY →
      (∀ t ∈ Ret, Ω (cubeRow x₀ w t) (WithLp.toLp 2 y') = Real.exp (-(tm t))) →
      RowRows1 pc Ret (ENNReal.ofReal (Kr * e)) Cb y y' T.τr x₀ w tm ζ Ω z₀ m
        (rowEta ‖φ‖ ‖g‖ d α T Cs) PY := by
  set RC := 1 + 2 * wB * XB * yB with hRC
  have hRC0 : 0 ≤ RC := by positivity
  set Eη := Cs * ((φB * T.Cu * gB + T.τ) * T.c) + (φB * T.Cw + T.τ) * T.cr with hEη
  have hEη0 : 0 ≤ Eη := by positivity
  obtain ⟨x₁, hx₁, h1⟩ := exists_small (A := mB) hm (a := 1 / 2) (by norm_num)
  obtain ⟨x₂, hx₂, h2⟩ := exists_small (A := Eη) hEη0 (a := 1 / 2) (by norm_num)
  obtain ⟨x₃, hx₃, h3⟩ := exists_small (A := 2 * RC * (y'B + yB + y'B) * mB + RC * (2 * Eη * y'B))
    (by positivity) (half_pos hτr)
  refine ⟨min 1 (min x₁ (min x₂ x₃)), by positivity,
    (4 * ((pc + 1 : ℕ) : ℝ) + 4) * 2 * (XB * (Cb * yB) + yB + 1) / (T.τr / 2), by positivity, ?_⟩
  intro e ζ hζ0 hζ hζ1 d₀ n r x₀ y y' φ g z₀ m α d Ω hΩ B hα hd0 hd Ret w tm PY hPY htm
  set δ := min 1 (min x₁ (min x₂ x₃)) with hδ
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have l1 := h1 δ ((min_le_right _ _).trans (min_le_left _ _))
  have l2 := h2 δ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have l3 := h3 δ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ0 : 0 ≤ δ := (abs_nonneg α).trans hα
  have b1 := B.x₀
  have b2 := B.y
  have b3 := B.y'
  have b4 := B.φ
  have b5 := B.g
  have hη : rowEta ‖φ‖ ‖g‖ d α T Cs ≤ Eη * δ := by
    unfold rowEta
    have hα1 : |α| ≤ 1 := hα.trans hδ1
    calc _ ≤ Cs * ((φB * T.Cu * gB + T.τ) * (T.c * δ * 1)) + (φB * T.Cw + T.τ) * (T.cr * δ) := by
          gcongr
      _ = _ := by rw [hEη]; ring
  have hη0 : 0 ≤ rowEta ‖φ‖ ‖g‖ d α T Cs := by unfold rowEta; positivity
  have hm' : ‖m - z₀‖ ≤ mB * δ := B.m.trans (mul_le_mul_of_nonneg_left hα hm)
  have hrc : rowC Ω x₀ y ≤ RC := by unfold rowC; rw [hRC]; gcongr
  have hrc0 : 0 ≤ rowC Ω x₀ y := by unfold rowC; positivity
  refine ⟨hPY, hζ1, htm, hm'.trans l1, hη.trans l2, ?_, ?_⟩
  · set η := rowEta ‖φ‖ ‖g‖ d α T Cs with hηd
    have h5 : ‖(WithLp.toLp 2 y' : En d₀) - WithLp.toLp 2 y‖ ≤ y'B + yB :=
      (norm_sub_le _ _).trans (add_le_add b3 b2)
    have h6 : 2 * η * ‖(WithLp.toLp 2 y' : En d₀)‖ ≤ 1 * y'B := by
      gcongr; linarith
    have h7 : 2 * η * ‖(WithLp.toLp 2 y' : En d₀)‖ ≤ 2 * (Eη * δ) * y'B := by gcongr
    calc _ ≤ 2 * RC * (y'B + yB + 1 * y'B) * (mB * δ) + RC * (2 * (Eη * δ) * y'B) := by gcongr
      _ = (2 * RC * (y'B + yB + y'B) * mB + RC * (2 * Eη * y'B)) * δ := by ring
      _ ≤ _ := l3
  · refine ENNReal.ofReal_le_ofReal ?_
    have he : 0 ≤ e := hζ0.trans hζ
    set P := ‖x₀‖ * (Cb * ‖(WithLp.toLp 2 y : En d₀)‖) + ‖(WithLp.toLp 2 y : En d₀)‖ + 1 with hP
    have hP0 : 0 < P := by positivity
    have hP1 : P ≤ XB * (Cb * yB) + yB + 1 := by rw [hP]; gcongr
    rw [div_div_eq_mul_div]
    calc _ ≤ (4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * e) * (XB * (Cb * yB) + yB + 1) / (T.τr / 2) := by
          gcongr
      _ = _ := by ring

/-! ## 3. The record of the patch -/

set_option maxHeartbeats 1600000 in
/-- **The data of Lemma 10.2 on the experiment of one patch, from the steps of the paper** (tex
4333–4404): all numbers are chosen.  Hypotheses: the tests `T` with positive meshes and constants
`C_u, C_w` large against the compact bounds and `σ` (C); the constants of the growth bounds
(proved); bounds of the pairs at the hits (proved at the stage); `hSm`: `|α|` small and the visit
late off a set of small averaged loss; `hst`: the steps, `StepAt` -/
theorem mixFcChoiceQ_of_steps {d₀ : ℕ} {O : MixTestObj D d₀}
    {Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r} {Ro : D.𝒜 → RowSet d₀} {T : MixPar} {j₀ : ℕ}
    {RS : ℕ → RowSpec Z O.n O.r pc} {cJf : ℝ → ℝ} {Bq CE g₀ Cb : ℝ} {Gn : GrowNum}
    {Ln0 : ℕ → ℕ → LnT Z O.n O.r pc}
    {H : ℕ → Set Z} {G₀ : Set Z} {labp : ℕ → ℕ → Z → ℤ × 𝒜p}
    {cube : ℕ → Z → Fin (pc + 1) → ℝ} {iv : ℕ → 𝒜p → (Fin (pc + 1) → ℝ) → Z} {gl : 𝒜p → D.𝒜}
    {X₀ : ℕ → 𝒜p → En O.n} {Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n}
    {Y₀ : ℕ → 𝒜p → En d₀} {Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀}
    {τ : ℕ → Z → Y} {Φ : ℕ → ℕ → Z × D.𝒜 → Y} {Pr : ℕ → ℕ → Set (Z × D.𝒜)} {Bad Rs : Set Y}
    {Cel : (ℤ × 𝒜p) × D.𝒜 → Prop} {Cs : ℝ} {Nb : RowNums} {Eg : ℕ → ℕ → Set Y}
    {Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k} (A : StNums) {wB XB yB y'B φB gB mB : ℝ}
    (hc : 0 < T.c) (hcr : 0 < T.cr) (hτ : 0 < T.τ) (hτr : 0 < T.τr) (hCu0 : 0 ≤ T.Cu)
    (hCw0 : 0 ≤ T.Cw) (hcJ : 0 < cJf CE) (hCE : 0 ≤ CE) (hg₀ : 0 < g₀) (hCb : 0 ≤ Cb)
    (hCs : 0 ≤ Cs) (hw : 0 ≤ wB) (hsz : 0 ≤ Nb.sz) (hstn : 0 ≤ Nb.st) (hrB : 0 ≤ Nb.rB)
    (hpB : 0 ≤ Nb.pB) (hyB : 0 ≤ Nb.yB) (hfB : 0 ≤ Nb.fB) (hnB : 0 ≤ Nb.nB)
    (hX : 0 ≤ XB) (hy : 0 ≤ yB) (hy' : 0 ≤ y'B) (hφ : 0 ≤ φB) (hg : 0 ≤ gB) (hm : 0 ≤ mB)
    {σ : ℝ} (hσ : 0 < σ) (hσc : σ * (1 + Nb.fB * Nb.xB) ≤ T.τ * T.c)
    (hσcr : σ * (1 + Nb.fB * Nb.xB) ≤ T.τ * T.cr)
    (hCu : σ * Nb.xB / g₀ + (wB * (Nb.sz * Nb.rB) * |Bq| + 1) ≤ T.Cu * T.c)
    (hCw : σ * Nb.xB + (Nb.st * Nb.rB + 1) ≤ T.Cw * T.cr)
    (hrate : 0 < Gn.lam - Gn.μr - 3 * Gn.εr) (hβ : Tendsto Gn.β atTop (𝓝 0))
    (hcu : ∀ j, ∀ ω ∈ H j, cube j ω ∈ Icc (0 : Fin (pc + 1) → ℝ) 1)
    (hΩ : ∀ j w, ‖(Ge j w).Ω‖ ≤ wB) (hz₀ : ∀ j w, ‖(Ge j w).z₀‖ ≤ 1) (hRΩ : ∀ a, ‖(Ro a).Ω‖ ≤ wB)
    (hRB : ∀ N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ G₀ → labp N j ω = l.1 →
      τ j ω ∉ Bad → τ j ω ∈ Rs → Φ N j (ω, l.2) ∉ Bad → (ω, l.2) ∈ Pr N j → Cel l →
      RowBds XB yB y'B φB gB mB (Y₀ j l.1.2) (O.yr (lwP gl l).1.2) (O.yr (lwP gl l).2)
        (O.φ j (lwP gl l)) (O.g j (lwP gl l)) (Ro (lwP gl l).1.2).z₀
        ((Ro (lwP gl l).1.2).mx (O.yr (lwP gl l).1.2) (Y₀ j l.1.2)) (O.α j (lwP gl l).1.2))
    (hSm : ∀ δ m : ℝ, 0 < δ → 0 < m → ∃ E : ℕ → Set Y, (∀ j, MeasurableSet (E j)) ∧
      (∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
        ρ.map (τ j) (E j) ≤ N * ENNReal.ofReal m) ∧
      ∀ N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ G₀ → labp N j ω = l.1 →
        τ j ω ∉ Bad → τ j ω ∈ Rs → τ j ω ∉ E j → δ⁻¹ ≤ j ∧ |O.α j (lwP gl l).1.2| ≤ δ)
    (hst : ∀ (u : ℕ) (e₀ m : ℝ), A.u₀ ≤ u → 0 < u → 0 < e₀ → 0 < m → ∃ᶠ ee in Md.l,
      Nonempty (StepAt O Ge Ro T pc j₀ (RS u) Bq CE (Ln0 u) H G₀ labp cube iv gl X₀ Wr Y₀ Vr τ Φ Pr
        Bad Rs Cel (Eg u) Md A u e₀ (ENNReal.ofReal m) ee)) :
    Nonempty (MixFcChoiceQ O Ge Ro T pc j₀ RS cJf Bq CE g₀ Cb Gn Ln0 H G₀ labp cube iv gl X₀ Wr Y₀
      Vr τ Φ Pr Bad Rs Cel Cs Nb Eg Md) := by
  obtain ⟨δr, hδr, Kr, hKr, hrow⟩ := exists_rowNum T hc.le hcr.le hCu0 hCw0 hτ.le hτr hX hy hy' hφ
    hg hm hw hCb hCs pc
  set CC : ℝ := 4 * ((pc + 1 : ℕ) : ℝ) + 4 with hCC
  have hCC0 : 0 < CC := by positivity
  have hKκ := A.hKκ
  have hCI := A.hCI
  have hKδ := A.hKδ
  refine ⟨{
    Kg := CC * Cb / σ
    Kl := CC * A.Kκ * Cb / σ + A.Kδ
    Kr := Kr
    Ke := 0
    cl := A.cl
    u₀ := A.u₀
    hKg := by positivity
    hKl := by positivity
    hKr := hKr
    hKe := le_rfl
    hcl := A.hcl
    hdat := fun u e m hu₀ hu0 he0 hm0 => ?_ }⟩
  -- the error level and the scale
  set zz := min (min 1 e) (A.Kz * Real.exp (-(A.Dz * u))) with hzz
  have hzz0 : 0 < zz := lt_min (lt_min one_pos he0) (mul_pos A.hKz (Real.exp_pos _))
  set e₀ := zz / 2 with he₀
  have he₀0 : 0 < e₀ := half_pos hzz0
  have hz1 : zz ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hze : zz ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have hzK : zz ≤ A.Kz * Real.exp (-(A.Dz * u)) := min_le_right _ _
  set ζ := e₀ / (2 * A.CI + 1) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζe : ζ ≤ e₀ := div_le_self he₀0.le (by linarith)
  have hζI : A.CI * (2 * ζ) ≤ e₀ := by
    have : (2 * A.CI + 1) * ζ = e₀ := by rw [hζ]; field_simp
    nlinarith
  refine ⟨ζ, hζ0, (hst u e₀ (m / 2) hu₀ hu0 he₀0 (half_pos hm0)).mono ?_⟩
  rintro ee ⟨F⟩
  have he₁0 := F.he₁
  have hζ₀0 := F.hζ₀
  have he' := F.he
  -- the numbers of the correction
  obtain ⟨J, hJ⟩ := exists_rowCorr (nB := Nb.nB) (yB := Nb.yB) (rB := Nb.rB) (sz := Nb.sz)
    (st := Nb.st) Gn hcJ A.hCP F.hb₀ F.he₁ hw hsz hstn hrB hyB hnB (abs_nonneg Bq) hrate hβ
  -- the bound of `|α|`
  set κ := A.Kκ * Real.exp (-(A.cl * u)) with hκ
  have hκ0 : 0 < κ := mul_pos A.hKκ (Real.exp_pos _)
  set AA := 2 * (2 * Nb.pB * ((1 + CE) * (1 + 2 * wB * Nb.rB * Nb.yB) * (Nb.sz * Nb.rB +
    (wB * (Nb.sz * Nb.rB) * |Bq| + 1) * Nb.pB))) with hAA
  obtain ⟨x₁, hx₁, h1⟩ := exists_small (A := AA) (by positivity) hκ0
  set δ := min x₁ (min δr (1 / (J + 1))) with hδ
  have hδ0 : 0 < δ := lt_min hx₁ (lt_min hδr (by positivity))
  obtain ⟨E, hEm, hEs, hE⟩ := hSm δ (m / 2) hδ0 (half_pos hm0)
  set Exc' : ℕ → ℕ → Set Y := fun N j => F.Exc N j ∪ E j with hExc'
  have hsub : ∀ N j, F.Exc N j ⊆ Exc' N j := fun N j => subset_union_left
  -- what is known at a row
  have hrw : ∀ N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) (t : Fin (pc + 1) → ℝ),
      (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs (Eg u) Exc' N j →
      J ≤ j ∧ dj j ≤ δ ∧ |O.α j (lwP gl l).1.2| ≤ δ ∧ t ∈ Icc (0 : Fin (pc + 1) → ℝ) 1 := by
    intro N j hj l t ht
    obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, -⟩ := ht
    obtain ⟨k1, k2⟩ := hE N j hj l _ g1 g2 g3 g5 g6 fun h => g8 (Or.inr h)
    have hδJ : ((J : ℝ) + 1) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hδ0, ← one_div]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hjp : 0 < (j : ℝ) := (inv_pos.2 hδ0).trans_le k1
    refine ⟨?_, ?_, k2, ?_⟩
    · have : (J : ℝ) ≤ j := by linarith
      exact_mod_cast this
    · have h2 : (j : ℝ) ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
      show Real.exp (-(j : ℝ)) ≤ δ
      rw [Real.exp_neg]
      exact (inv_anti₀ hjp h2).trans (inv_le_of_inv_le₀ hδ0 k1)
    · have h3 := hcu j _ g1
      have g4' : cube j (iv j l.1.2 t) = t := g4
      rwa [g4'] at h3
  refine ⟨{
    N₀ := F.N₀
    Exc := Exc'
    hExcm := fun N j => (F.hExcm N j).union (hEm j)
    hExc := ?_
    hGp := fun N j hN hj l t ht hf => F.hGp N j hN hj l t (rowsQ_mono (hsub N j) ht) hf
    hGd := ?_
    hRd := ?_ }⟩
  · filter_upwards [F.hExc, hEs] with N k1 k2
    calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
          (ρ.map (τ j) (F.Exc N j) + ρ.map (τ j) (E j)) :=
          Finset.sum_le_sum fun j _ => measure_union_le _ _
      _ ≤ N * ENNReal.ofReal (m / 2) + N * ENNReal.ofReal (m / 2) := by
          rw [Finset.sum_add_distrib]; exact add_le_add k1 k2
      _ = _ := by
          rw [← mul_add, ← ENNReal.ofReal_add (half_pos hm0).le (half_pos hm0).le]
          congr 2; ring
  · intro N j hN hj l hcel ⟨t₀, ht₀⟩ hgok hnum Eh hEh hEs' hEc CL
    obtain ⟨g1, g2, g3, -⟩ := hrw N j hj l t₀ ht₀
    have hmono := rowsQ_mono (iv := iv) (H := H) (G₀ := G₀) (labp := labp) (cube := cube) (τ := τ)
      (Φ := Φ) (Pr := Pr) (Bad := Bad) (Rs := Rs) (Eg := Eg u) (hsub N j)
    set G := Ge j (lwP gl l) with hG
    have b1 := hnum.hH
    have b2 := hnum.hΔ
    have b3 := hnum.row
    have b4 := hnum.pv
    have b5 := hnum.y
    have b6 := hnum.phi
    have b7 := hnum.br
    have b8 := hnum.x
    have b9 := hnum.pr
    have b10 := hΩ j (lwP gl l)
    have b11 := hz₀ j (lwP gl l)
    have hrB' := rowB_nonneg (X₀ j l.1.2) (Wr j l.1.2)
    have hιn := F.hιn j l
    have hee : F.e₁ + F.ζ₀ ≤ 1 := by linarith
    have hBB : ‖G.Ω‖ * (‖G.H₀‖ * rowB (X₀ j l.1.2) (Wr j l.1.2)) * Bq ≤
        wB * (Nb.sz * Nb.rB) * |Bq| :=
      (mul_le_mul_of_nonneg_left (le_abs_self Bq) (by positivity)).trans (by gcongr)
    have herr : F.e₁ + (F.ζ₀ + ‖F.ιQ j l‖ * (2 * ζ)) ≤ zz := by
      have : ‖F.ιQ j l‖ * (2 * ζ) ≤ A.CI * (2 * ζ) := by gcongr
      have h2 : zz = e₀ + e₀ := by rw [he₀]; ring
      linarith
    have herr0 : 0 ≤ F.e₁ + (F.ζ₀ + ‖F.ιQ j l‖ * (2 * ζ)) := by positivity
    refine ⟨{
      ιQ := F.ιQ j l
      hιQ := F.hιQ N j hN hj l ⟨t₀, hmono ht₀⟩
      e₁ := F.e₁
      ζ₀ := F.ζ₀
      corr := fun t ht T' hT' q h1 h2 h3 => ?_
      σ := σ
      hσ := hσ
      hτc := le_trans (by gcongr) hσc
      hτcr := le_trans (by gcongr) hσcr
      hCu := le_trans (add_le_add (by gcongr) (add_le_add hBB hee)) hCu
      hCw := le_trans (by gcongr) hCw
      κ := κ
      hκ := hκ0
      hακ := ?_
      δ := A.Kδ * Real.exp (-(A.cl * u))
      hlen := fun i hi => ?_
      hs := ?_ }⟩
    · obtain ⟨-, -, -, k4⟩ := hrw N j hj l t ht
      refine hJ j g1 _ ?_ G _ _ _ _ q T' b10 b11 b1 b2 ((norm_row_le _ _ k4).trans b3) b5 b9
        (h3.trans (le_abs_self _))
        (F.hrow N j hN hj l hcel hgok t (hmono ht) T' hT' q h1 h2 h3)
      rintro T'' v B B' hBB ⟨C⟩
      exact ⟨contRow_mono hBB C⟩
    · have h5 : ‖G.Br G.pv‖ ≤ 2 * Nb.pB := (G.Br.le_opNorm _).trans (by gcongr)
      have h6 : angC G CE (rowB (X₀ j l.1.2) (Wr j l.1.2)) ≤
          (1 + CE) * (1 + 2 * wB * Nb.rB * Nb.yB) := by unfold angC; gcongr
      have h60 : 0 ≤ angC G CE (rowB (X₀ j l.1.2) (Wr j l.1.2)) := by unfold angC; positivity
      calc _ ≤ 2 * (|O.α j (lwP gl l).1.2| * (‖G.Br G.pv‖ *
            (angC G CE (rowB (X₀ j l.1.2) (Wr j l.1.2)) * (‖G.H₀‖ * rowB (X₀ j l.1.2) (Wr j l.1.2) +
              (‖G.Ω‖ * (‖G.H₀‖ * rowB (X₀ j l.1.2) (Wr j l.1.2)) * |Bq| + (F.e₁ + F.ζ₀)) *
                ‖G.pv‖)))) := by
            have := le_abs_self Bq
            gcongr
        _ ≤ 2 * (δ * (2 * Nb.pB * ((1 + CE) * (1 + 2 * wB * Nb.rB * Nb.yB) * (Nb.sz * Nb.rB +
            (wB * (Nb.sz * Nb.rB) * |Bq| + 1) * Nb.pB)))) := by gcongr
        _ = AA * δ := by rw [hAA]; ring
        _ ≤ κ := h1 δ (min_le_left _ _)
    · obtain ⟨t₁, ht₁, hc₁⟩ := CL.hctr i hi
      rw [hc₁]
      have hAsub := CL.hAsR i hi
      exact F.hlen N j hN hj l hcel hgok Eh hEh hEc (CL.As i) (hAsub.trans fun t ht => hmono ht)
        (CL.hAs i hi) (fun t ht => hEs' t (hAsub ht)) t₁ (hmono ht₁) _ herr0 (herr.trans hzK)
    · refine mul_le_mul' le_rfl (max_le ?_ ?_)
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [div_div_eq_mul_div]
        calc _ ≤ CC * e * Cb / σ := by
              have := herr.trans hze
              gcongr
          _ = CC * Cb / σ * e := by ring
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_div_eq_mul_div]
        have e1 : (4 * ((pc + 1 : ℕ) : ℝ) + 4) * κ * Cb / σ + A.Kδ * Real.exp (-(A.cl * u)) =
            (CC * A.Kκ * Cb / σ + A.Kδ) * Real.exp (-(A.cl * u)) := by rw [hκ, hCC]; ring
        rw [e1]
        exact le_add_of_nonneg_left (by positivity)
  · intro N j hN hj l hcel ⟨t₀, ht₀⟩ hgok hrok
    obtain ⟨-, g2, g3, -⟩ := hrw N j hj l t₀ ht₀
    have hmono := rowsQ_mono (iv := iv) (H := H) (G₀ := G₀) (labp := labp) (cube := cube) (τ := τ)
      (Φ := Φ) (Pr := Pr) (Bad := Bad) (Rs := Rs) (Eg := Eg u) (hsub N j)
    have hδδ : δ ≤ δr := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨f1, f2⟩ := F.hyt N j hN hj l hcel ⟨t₀, hmono ht₀⟩ hgok hrok
    exact hrow e ζ hζ0.le (by linarith) (by linarith) _ _ _ _ _ _ _ _ _ _ (hRΩ _)
      (hRB N j hj l _ ht₀.1 ht₀.2.1 ht₀.2.2.1 ht₀.2.2.2.2.1 ht₀.2.2.2.2.2.1
        ht₀.2.2.2.2.2.2.2.2.1 ht₀.2.2.2.2.2.2.2.2.2.2 hcel)
      (g3.trans hδδ) (dj_pos j).le (g2.trans hδδ) _ _ _ _ f1 fun t ht => f2 t (hmono ht)

/-! ## 4. The numbers of the tests -/

/-- the scale `σ` of the failing tests: `σ (1 + ‖φ‖‖x‖) = τ min(c, c_r)` (tex 4354–4376) -/
noncomputable def sigT (T : MixPar) (Nb : RowNums) : ℝ :=
  T.τ * min T.c T.cr / (1 + Nb.fB * Nb.xB)

/-- **The constants of the tests (10.4) are large against the compact bounds** (C; tex 4305–4331:
"`|u| ≪ r_j`", "`‖w‖ ≪ t_j`"; "`|a| ≪ c + O(ζ)`, `‖z'‖ ≪ c_r + O(ζ)`", tex 4370–4372): positive
meshes `c, c_r`, then `C_u, C_w`; `g₀` the lower bound of `[p̂]_{D̄}`, `Bq` the bound of `q_j`, `wB`
the norm of the form -/
structure TestNum (T : MixPar) (Nb : RowNums) (g₀ Bq wB : ℝ) : Prop where
  hc : 0 < T.c
  hcr : 0 < T.cr
  hCu : sigT T Nb * Nb.xB / g₀ + (wB * (Nb.sz * Nb.rB) * |Bq| + 1) ≤ T.Cu * T.c
  hCw : sigT T Nb * Nb.xB + (Nb.st * Nb.rB + 1) ≤ T.Cw * T.cr

/-- the consequences of the choice of the constants of the tests -/
theorem TestNum.spec {T : MixPar} {Nb : RowNums} {g₀ Bq wB : ℝ} (h : TestNum T Nb g₀ Bq wB)
    (hτ : 0 < T.τ) (hg : 0 < g₀) (hw : 0 ≤ wB) (h1 : 0 ≤ Nb.fB) (h2 : 0 ≤ Nb.xB) (h3 : 0 ≤ Nb.sz)
    (h4 : 0 ≤ Nb.st) (h5 : 0 ≤ Nb.rB) : 0 < sigT T Nb ∧
      sigT T Nb * (1 + Nb.fB * Nb.xB) ≤ T.τ * T.c ∧ sigT T Nb * (1 + Nb.fB * Nb.xB) ≤ T.τ * T.cr ∧
      0 ≤ T.Cu ∧ 0 ≤ T.Cw := by
  have hc := h.hc
  have hcr := h.hcr
  have h0 : 0 < 1 + Nb.fB * Nb.xB := by positivity
  have hs : 0 < sigT T Nb := div_pos (mul_pos hτ (lt_min hc hcr)) h0
  have e : sigT T Nb * (1 + Nb.fB * Nb.xB) = T.τ * min T.c T.cr := div_mul_cancel₀ _ h0.ne'
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [e]; gcongr; exact min_le_left _ _
  · rw [e]; gcongr; exact min_le_right _ _
  · have h6 : 0 < T.Cu * T.c := lt_of_lt_of_le (by positivity) h.hCu
    exact (pos_of_mul_pos_left h6 hc.le).le
  · have h6 : 0 < T.Cw * T.cr := lt_of_lt_of_le (by positivity) h.hCw
    exact (pos_of_mul_pos_left h6 hcr.le).le

end Sat17Mix
end RationalBilliards
