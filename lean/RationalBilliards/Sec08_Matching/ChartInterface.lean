/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartObjects
import RationalBilliards.Sec05_Flags.PrefixOnStratum

/-!
# The chart interface of the experiment (Sections 8 and 9)

The two earlier enlarged rays are compared after "`(h,t,z) ↦ (h, e^m t, e^j z)`" at both terminal
points; the scaling is an automorphism of the ray structure (`preservesRay_map_dScale_iff`).
Corollary 5.9 on the stratum as tightness of `θ_j = ‖q_j‖` (`tightSeq_qj_stratum`) and on the
measure of a stage (`tightSeq_stage`). Paper: tex 3353, 3368–3371.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported

namespace RationalBilliards
namespace StageChartsV2

section Scaling

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- the diagonal scaling `(h, t, z) ↦ (h, s t, c z)` -/
noncomputable def dScale (s c : ℝ) (x : ℝ × ℝ × Q) : ℝ × ℝ × Q := (x.1, s * x.2.1, c • x.2.2)

/-- the conjugated parameters: `gAct p ∘ dScale = dScale ∘ gAct (conjP p)` -/
noncomputable def conjP (s c : ℝ) (p : ℝ × ℝ × ℝ × Q) : ℝ × ℝ × ℝ × Q :=
  (p.1, p.2.1, p.2.2.1 / s, c⁻¹ • p.2.2.2)

lemma continuous_dScale (s c : ℝ) : Continuous (dScale (Q := Q) s c) :=
  continuous_fst.prodMk ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_const.smul (continuous_snd.comp continuous_snd)))

lemma dScale_dScale (s c s' c' : ℝ) (x : ℝ × ℝ × Q) :
    dScale s' c' (dScale s c x) = dScale (s' * s) (c' * c) x := by
  simp [dScale, mul_assoc, smul_smul]

lemma dScale_one (x : ℝ × ℝ × Q) : dScale 1 1 x = x := by simp [dScale]

lemma dScale_zero (s c : ℝ) : dScale (Q := Q) s c 0 = 0 := by
  simp [dScale]

theorem gAct_dScale {s c : ℝ} (hs : s ≠ 0) (hc : c ≠ 0) (p : ℝ × ℝ × ℝ × Q)
    (x : ℝ × ℝ × Q) : gAct p (dScale s c x) = dScale s c (gAct (conjP s c p) x) := by
  simp only [gAct, dScale, conjP]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only; field_simp
  · simp only [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_comm]

/-- **The scaling is an automorphism of the ray structure**: `dScale` conjugates the ray
stabilizers (`PreservesRay`) and the fixing of the origin. -/
theorem preservesRay_map_dScale_iff [MeasurableSpace Q] [BorelSpace Q]
    {s c : ℝ} (hs : s ≠ 0) (hc : c ≠ 0)
    (Θ : Measure (ℝ × ℝ × Q)) (p : ℝ × ℝ × ℝ × Q) :
    PreservesRay (Θ.map (dScale s c)) (gAct p) ↔ PreservesRay Θ (gAct (conjP s c p)) := by
  have hD : Measurable (dScale (Q := Q) s c) := (continuous_dScale s c).measurable
  have hDi : Measurable (dScale (Q := Q) s⁻¹ c⁻¹) := (continuous_dScale _ _).measurable
  have hg : ∀ q : ℝ × ℝ × ℝ × Q, Measurable (gAct q) := fun q =>
    (continuous_gAct_uncurry.comp (continuous_const.prodMk continuous_id)).measurable
  have hinv : ∀ x : ℝ × ℝ × Q, dScale s⁻¹ c⁻¹ (dScale s c x) = x := fun x => by
    rw [dScale_dScale, inv_mul_cancel₀ hs, inv_mul_cancel₀ hc, dScale_one]
  have hcomp : (Θ.map (dScale s c)).map (gAct p) =
      (Θ.map (gAct (conjP s c p))).map (dScale s c) := by
    rw [Measure.map_map (hg p) hD, Measure.map_map hD (hg _)]
    congr 1
    funext x
    exact gAct_dScale hs hc p x
  constructor
  · rintro ⟨k, hk0, hkt, hk⟩
    refine ⟨k, hk0, hkt, ?_⟩
    have h1 := congrArg (fun μ => μ.map (dScale (Q := Q) s⁻¹ c⁻¹)) (hcomp.symm.trans hk)
    rw [Measure.map_map hDi hD] at h1
    rwa [ Measure.map_smul _ hDi.aemeasurable, Measure.map_map hDi hD,
      show (dScale (Q := Q) s⁻¹ c⁻¹ ∘ dScale s c) = id from funext hinv, Measure.map_id,
      Measure.map_id] at h1
  · rintro ⟨k, hk0, hkt, hk⟩
    refine ⟨k, hk0, hkt, ?_⟩
    rw [hcomp, hk, Measure.map_smul _ hD.aemeasurable]

theorem gAct_zero_dScale_iff {s c : ℝ} (hs : s ≠ 0) (hc : c ≠ 0) (p : ℝ × ℝ × ℝ × Q) :
    gAct p 0 = 0 ↔ gAct (conjP s c p) 0 = 0 := by
  have h := gAct_dScale hs hc p 0
  rw [dScale_zero] at h
  rw [h]
  constructor
  · intro h0
    have := congrArg (dScale (Q := Q) s⁻¹ c⁻¹) h0
    rwa [dScale_dScale, inv_mul_cancel₀ hs, inv_mul_cancel₀ hc, dScale_one, dScale_zero] at this
  · intro h0; rw [h0, dScale_zero]

lemma dist_conjP_le {s c σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hs : σ ≤ |s|) (hc : σ ≤ |c|)
    (p : ℝ × ℝ × ℝ × Q) :
    dist (conjP s c p) (gOne : ℝ × ℝ × ℝ × Q) ≤ σ⁻¹ * dist p gOne := by
  have hs0 : 0 < |s| := hσ.trans_le hs
  have hc0 : 0 < |c| := hσ.trans_le hc
  have h1 : 1 ≤ σ⁻¹ := one_le_inv₀ hσ |>.2 hσ1
  have hd0 : 0 ≤ dist p gOne := dist_nonneg
  obtain ⟨r, a, b, w⟩ := p
  simp only [conjP, gOne, Prod.dist_eq, dist_zero_right, Real.dist_eq] at hd0 ⊢
  have hb : |b / s| ≤ σ⁻¹ * |b| := by
    rw [abs_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hs0 hσ).2 hs) (abs_nonneg b)
  have hw : ‖c⁻¹ • w‖ ≤ σ⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hc0 hσ).2 hc) (norm_nonneg w)
  have hr : |r| ≤ σ⁻¹ * |r| := le_mul_of_one_le_left (abs_nonneg r) h1
  have ha : |a - 1| ≤ σ⁻¹ * |a - 1| := le_mul_of_one_le_left (abs_nonneg _) h1
  have hσ0 : 0 ≤ σ⁻¹ := (inv_pos.2 hσ).le
  refine max_le (hr.trans ?_) (max_le (ha.trans ?_) (max_le (hb.trans ?_) (hw.trans ?_)))
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hσ0
  · exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hσ0
  · exact mul_le_mul_of_nonneg_left
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hσ0
  · exact mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hσ0

variable [MeasurableSpace Q] [BorelSpace Q]

/-- **Lemma 7.17 on a closed ball of the identity** (the retained form "a common identity
neighborhood in which each ray symmetry fixes the origin", tex 3353–3356) -/
def LocSymBall (Θ : Measure (ℝ × ℝ × Q)) (r : ℝ) : Prop :=
  ∀ p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) r, PreservesRay Θ (gAct p) → gAct p 0 = 0

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [BorelSpace Q] in
lemma preservesRay_smul_iff (Θ : Measure (ℝ × ℝ × Q)) {k : ℝ≥0∞} (hk0 : k ≠ 0) (hkt : k ≠ ⊤)
    {g : ℝ × ℝ × Q → ℝ × ℝ × Q} (hg : Measurable g) :
    PreservesRay (k • Θ) g ↔ PreservesRay Θ g := by
  constructor
  · rintro ⟨c, hc0, hct, hc⟩
    refine ⟨c, hc0, hct, ?_⟩
    rw [Measure.map_smul _ hg.aemeasurable, smul_comm] at hc
    ext S hS
    have h1 := congrArg (fun μ : Measure (ℝ × ℝ × Q) => μ S) hc
    simp only [smul_apply, smul_eq_mul] at h1
    exact (ENNReal.mul_right_inj hk0 hkt).1 h1
  · rintro ⟨c, hc0, hct, hc⟩
    exact ⟨c, hc0, hct, by rw [Measure.map_smul _ hg.aemeasurable, hc, smul_comm]⟩

lemma locSymBall_smul_iff (Θ : Measure (ℝ × ℝ × Q)) {k : ℝ≥0∞} (hk0 : k ≠ 0) (hkt : k ≠ ⊤)
    (r : ℝ) : LocSymBall (k • Θ) r ↔ LocSymBall Θ r := by
  have hg : ∀ q : ℝ × ℝ × ℝ × Q, Measurable (gAct q) := fun q =>
    (continuous_gAct_uncurry.comp (continuous_const.prodMk continuous_id)).measurable
  simp only [LocSymBall, fun q => preservesRay_smul_iff Θ hk0 hkt (hg q)]

/-- **The common identity neighborhood survives a bounded scaling** (the step "The two factors
and their inverses are bounded", tex 3395–3396): if the scaling factors are at least `σ ≤ 1` in
absolute value, the ball of radius `r` for `Θ` gives the ball of radius `σ r` for the scaled
ray. -/
theorem locSymBall_map_dScale {Θ : Measure (ℝ × ℝ × Q)} {r σ s c : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hs : σ ≤ |s|) (hc : σ ≤ |c|) (h : LocSymBall Θ r) :
    LocSymBall (Θ.map (dScale s c)) (σ * r) := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs; linarith
  have hc0 : c ≠ 0 := by intro h0; rw [h0, abs_zero] at hc; linarith
  intro p hp hpr
  rw [gAct_zero_dScale_iff hs0 hc0]
  refine h _ ?_ ((preservesRay_map_dScale_iff hs0 hc0 Θ p).1 hpr)
  rw [mem_closedBall] at hp ⊢
  calc dist (conjP s c p) gOne ≤ σ⁻¹ * dist p gOne := dist_conjP_le hσ hσ1 hs hc p
    _ ≤ σ⁻¹ * (σ * r) := mul_le_mul_of_nonneg_left hp (inv_pos.2 hσ).le
    _ = r := by field_simp

end Scaling

/-! ## Lemma 8.4 with the bound on `q_j` left to the retained set -/

section DepthPre

open StratumDisc

/-- **The configuration of Lemma 8.4 without the bound `‖q_j‖ ≤ C_q`** (`DepthConfig` minus its
field `hCq`): all other fields with the classification of `DepthConfig`.  The bound `‖q_j‖ ≤ C_q`
(Corollary 5.9: "Bound `q_j` using Corollary 5.9", tex 3364) is not part of the configuration; it
holds on the retained set (`DepthPre.toDepthConfig`). -/
structure DepthPre (E₀ E : Type) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  T : E₀ →L[ℝ] E
  H : E₀ →L[ℝ] E₀
  lam : E₀ →L[ℝ] ℝ
  q : E₀
  G : Submodule ℝ E₀
  G' : Submodule ℝ E₀
  LL : Submodule ℝ E
  LL' : Submodule ℝ E
  b : ℝ
  b' : ℝ
  hbpos : 0 < b
  hq : infDist q (G : Set E₀) = 1
  hb : infDist (T q) ((G.map (T : E₀ →ₗ[ℝ] E) ⊔ LL : Submodule ℝ E) : Set E) = b
  hb' : infDist (T (q + H q)) ((G'.map (T : E₀ →ₗ[ℝ] E) ⊔ LL' : Submodule ℝ E) : Set E) =
    b' * infDist (q + H q) (G' : Set E₀)
  hG' : ∀ x, x ∈ G' ↔ ∃ g ∈ G, x = (g + lam g • q) + H (g + lam g • q)
  γ : ℝ
  η : ℝ
  hγ : ∀ g ∈ G, b * ‖g‖ ≤ γ * ‖T g‖
  hη : γ * (‖T‖ * ‖H‖ + ‖lam‖ * ‖T (q + H q)‖) / b ≤ η
  hη0 : 0 ≤ η
  hη1 : η < 1
  Cq : ℝ
  Cp : ℝ
  g₀ : ℝ
  gL : ℝ
  ε : ℝ
  κ : ℝ
  hg₀ : 0 ≤ g₀
  hgL : 0 ≤ gL
  hκ0 : 0 ≤ κ
  hCp : ‖T (q + H q)‖ ≤ Cp * b
  hε : infDist (T (H q)) (LL : Set E) ≤ ε * b
  hG₀ : SubspaceNear G G' g₀
  hG₀' : SubspaceNear G' G g₀
  hL : SubspaceNear LL LL' gL
  hL' : SubspaceNear LL' LL gL
  hangle : ∀ u ∈ G.map (T : E₀ →ₗ[ℝ] E), ∀ l ∈ LL, ‖u‖ + ‖l‖ ≤ κ * ‖u + l‖
  hsmall₁ : (κ + 1) * (η / (1 - η) + gL) ≤ 1 / 2
  hsmall₂ : Cq * (‖H‖ + 2 * g₀) ≤ 1 / 2
  hsmall : 2 * (Cq * (2 * g₀ + ‖H‖) + ε + 4 * κ * Cp * (η / (1 - η) + gL)) ≤ 1 / 2

/-- **The configuration of Lemma 8.4 on the retained set**: the bound `‖q_j‖ ≤ C_q` is supplied
by the retention ("Bound `q_j` using Corollary 5.9", tex 3364). -/
def DepthPre.toDepthConfig {E₀ E : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : DepthPre E₀ E) (h : ‖c.q‖ ≤ c.Cq) :
    DepthConfig E₀ E :=
  { c with hCq := h }

/-- **Tightness of a sequence of functions** (the conclusion of Corollary 5.9 for `‖q_j‖`,
`Thm18.Cover.FlatBundle.qj_tight_stratum`): for every `η > 0` one level `C` bounds all of them
outside mass `η`, uniformly in `j`. -/
def TightSeq {X : Type*} [MeasurableSpace X] (ρ : Measure X) (f : ℕ → X → ℝ) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ C : ℝ, ∀ j : ℕ, ρ {ω | C < f j ω} ≤ η

/-- tightness is transported along a measurable map of the sources -/
lemma TightSeq.comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ρ : Measure X}
    {τ : X → Y} (hτ : Measurable τ) {f : ℕ → Y → ℝ} (hf : ∀ j, Measurable (f j))
    (h : TightSeq (ρ.map τ) f) : TightSeq ρ (fun j ω => f j (τ ω)) := by
  intro η hη
  obtain ⟨C, hC⟩ := h η hη
  refine ⟨C, fun j => ?_⟩
  have := hC j
  rwa [Measure.map_apply hτ (measurableSet_lt measurable_const (hf j))] at this

end DepthPre

/-! ## The charts of Section 8.1 with the quantitative bounds on a retained set -/

section Charts

open StratumSkel StratumDisc DiscreteLoss

/-- **The charts of Section 8.1**:
* the plaque data carry their **time** (`tm`, `htmι`, `hHc_tm`; D: "`V_j = (a, j, m, a')`", tex
  3367, "The time ... common side information"), so that sets of earlier points may depend on the
  visit;
* the quantitative bounds are imposed only on the **retained set** `Rt = R_q ∩ R_g` of earlier
  points: `R_q = {‖q_j‖ ≤ C_q}` (Corollary 5.9, "Bound `q_j` using Corollary 5.9", tex 3364) and
  `R_g` (G: "impose the compact, margin and operator bounds used for the correction above", tex
  3213–3214): the branch cover of Lemma 8.5 (`hbranch`, "Write `𝖣_{m,T}(a,a')` for the retained
  source domain on this branch", tex 3245) and the configuration of Lemma 8.4 (`depth`, now
  `DepthPre`, without `‖q_j‖ ≤ C_q`, with `q` the earlier unit quotient of the source,
  `‖q‖ ≤ θ_j = qn j`) are required only at retained sources;
* the complement of the retained set is **charged as loss**: `hηq` (Corollary 5.9 at the level
  `C_q`; it follows from tightness) and `hεG` (G: "Their simultaneous retention costs arbitrarily
  little, by inner regularity and Lemma 8.5", tex 3362–3363). All other fields as in `ChartInputs`
  (same classification). -/
structure ChartsR {X : Type} [mX : MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    (W : ℕ → X → ℝ) (Bst : ℝ) where
  𝒜 : Type
  [m𝒜 : MeasurableSpace 𝒜]
  [t𝒜 : TopologicalSpace 𝒜]
  [p𝒜 : PolishSpace 𝒜]
  [b𝒜 : BorelSpace 𝒜]
  [n𝒜 : Nonempty 𝒜]
  Xs : Type
  [mXs : MeasurableSpace Xs]
  [tXs : TopologicalSpace Xs]
  [pXs : PolishSpace Xs]
  [bXs : BorelSpace Xs]
  [nXs : Nonempty Xs]
  𝒲 : Type
  [m𝒲 : MeasurableSpace 𝒲]
  [s𝒲 : StandardBorelSpace 𝒲]
  /-- (D) the time of a plaque datum -/
  tm : 𝒜 → ℕ
  htm : Measurable tm
  ι : ℕ → X → 𝒜 × Xs
  hι : ∀ j, Measurable (ι j)
  htmι : ∀ j ω, tm (ι j ω).1 = j
  θ : ℕ → 𝒜 × Xs → X
  hθm : ∀ j, Measurable (θ j)
  Hc : ℕ → Set (𝒜 × Xs)
  hHc : ∀ j, MeasurableSet (Hc j)
  hHc_tm : ∀ j, ∀ y ∈ Hc j, tm y.1 = j
  hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω
  hHc_ae : ∀ j, ρ (ι j ⁻¹' (Hc j)ᶜ) = 0
  Outer : ℕ → Set (𝒜 × Xs)
  hO : ∀ j, MeasurableSet (Outer j)
  hHO : ∀ j, Hc j ⊆ Outer j
  hW : ∀ i, Measurable (W i)
  ψ : ℕ → ℕ → ℤ → 𝒜 → 𝒲
  hψ : ∀ N j m, Measurable (ψ N j m)
  j₀ : ℕ
  Φp : ℕ → ℕ → (𝒜 × Xs) × 𝒜 → Xs
  hΦp : ∀ N j, Measurable (Φp N j)
  𝒯 : Type
  [c𝒯 : Countable 𝒯]
  C₁ : ℝ≥0∞
  hC₁ : C₁ ≠ ⊤
  /-- (D) the norm `θ_j = ‖q_j‖` of the earlier unit quotient of the source (Cor 5.9) -/
  qn : ℕ → X → ℝ
  hqn : ∀ j, Measurable (qn j)
  /-- (D) the level of the bound on `q_j` -/
  Cq : ℝ
  /-- (G) the retained set of the compact, margin and operator bounds -/
  Rg : Set (𝒜 × Xs)
  hRg : MeasurableSet Rg
  /-- (G) Lemma 8.5, branch cover at **retained** sources only -/
  hbranch : ∀ N j m, j₀ ≤ j →
    ∀ᵐ p ∂((outerLaw ρ (ι j) (Outer j)).fst ⊗ₘ
      matchKernel (outerLaw ρ (ι j) (Outer j)).fst (hψ N j m)),
    ∃ (Dom : 𝒯 → Set Xs) (Φb : 𝒯 → Xs → Xs) (Im : 𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E →
        (outerLaw ρ (ι j) (Outer j)).condKernel p.1 (Dom T ∩ Φb T ⁻¹' E) ≤
          C₁ * (outerLaw ρ (ι j) (Outer j)).condKernel p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc j → (p.1, x) ∈ Rg → qn j (θ j (p.1, x)) ≤ Cq →
        ∃ T, x ∈ Dom T ∧ Φp N j ((p.1, x), p.2) = Φb T x
  β : ℕ → ℕ → 𝒜 × Xs → ℝ
  hβ : ∀ N j, Measurable (β N j)
  Nexc : ℕ → ℕ → Set (𝒜 × Xs)
  hNexc : ∀ N j, outerLaw ρ (ι j) (Outer j) (Nexc N j) = 0
  E₀ : Type
  [nE₀ : NormedAddCommGroup E₀]
  [sE₀ : NormedSpace ℝ E₀]
  E : Type
  [nE : NormedAddCommGroup E]
  [sE : NormedSpace ℝ E]
  /-- (G/D) the configuration of Lemma 8.4 at matched pairs with a **retained** source -/
  depth : ∀ N j, j₀ ≤ j → ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc j → p.1 ∈ Rg →
    qn j (θ j p.1) ≤ Cq →
    ψ N j (mjOf W Bst (fun i => ι i ⁻¹' Hc i) N j (θ j p.1)) p.2 =
      ψ N j (mjOf W Bst (fun i => ι i ⁻¹' Hc i) N j (θ j p.1)) p.1.1 →
    (p.2, Φp N j p) ∉ Nexc N j →
    ∃ (c : DepthPre E₀ E) (d : ℝ), c.Cq = Cq ∧ ‖c.q‖ ≤ qn j (θ j p.1) ∧ 0 < d ∧
      W j (θ j p.1) = -Real.log (d * c.b) ∧ β N j (p.2, Φp N j p) = Real.log (d * c.b')
  /-- (Corollary 5.9 at the level `C_q`) the loss of the bound on `q_j` -/
  ηq : ℝ≥0∞
  hηq : ∀ j, ρ {ω | Cq < qn j ω} ≤ ηq
  /-- (G) the loss of the other retained bounds -/
  εG : ℝ≥0∞
  hεG : ∀ j, ρ (ι j ⁻¹' Rgᶜ) ≤ εG

attribute [instance] ChartsR.m𝒜 ChartsR.t𝒜 ChartsR.p𝒜 ChartsR.b𝒜 ChartsR.n𝒜 ChartsR.mXs
  ChartsR.tXs ChartsR.pXs ChartsR.bXs ChartsR.nXs ChartsR.m𝒲 ChartsR.s𝒲 ChartsR.c𝒯
  ChartsR.nE₀ ChartsR.sE₀ ChartsR.nE ChartsR.sE

namespace ChartsR

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ}
  {Bst : ℝ} (D : ChartsR ρ W Bst)

/-- the hit events `H_j` -/
def Hs (i : ℕ) : Set X := D.ι i ⁻¹' D.Hc i

lemma measurableSet_Hs (i : ℕ) : MeasurableSet (D.Hs i) := D.hι i (D.hHc i)

/-- the retained earlier points: `‖q_j‖ ≤ C_q` at the visit of the datum, and the bounds `R_g` -/
def Rt : Set (D.𝒜 × D.Xs) := {y | D.qn (D.tm y.1) (D.θ (D.tm y.1) y) ≤ D.Cq} ∩ D.Rg

lemma measurableSet_Rt : MeasurableSet D.Rt := by
  refine MeasurableSet.inter ?_ D.hRg
  have e : {y : D.𝒜 × D.Xs | D.qn (D.tm y.1) (D.θ (D.tm y.1) y) ≤ D.Cq} =
      ⋃ j : ℕ, {y | D.tm y.1 = j} ∩ {y | D.qn j (D.θ j y) ≤ D.Cq} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    (D.htm.comp measurable_fst (measurableSet_singleton j)).inter
      (measurableSet_le ((D.hqn j).comp (D.hθm j)) measurable_const)

lemma mem_Rt_iff {j : ℕ} {y : D.𝒜 × D.Xs} (hy : D.tm y.1 = j) :
    y ∈ D.Rt ↔ D.qn j (D.θ j y) ≤ D.Cq ∧ y ∈ D.Rg := by
  subst hy; rfl

/-- **The loss of the retained set at one visit**: `ρ(τ_j ∉ Rt) ≤ η_q + ε_G` (the hits are
almost sure and the source is recovered from its earlier point) -/
theorem measure_not_Rt_le (j : ℕ) : ρ (D.ι j ⁻¹' D.Rtᶜ) ≤ D.ηq + D.εG := by
  have hsub : D.ι j ⁻¹' D.Rtᶜ ⊆ (D.ι j ⁻¹' (D.Hc j)ᶜ ∪ {ω | D.Cq < D.qn j ω}) ∪
      D.ι j ⁻¹' D.Rgᶜ := by
    intro ω hω
    by_cases hH : D.ι j ω ∈ D.Hc j
    · have hω' : ¬ (D.qn j (D.θ j (D.ι j ω)) ≤ D.Cq ∧ D.ι j ω ∈ D.Rg) := by
        rw [← D.mem_Rt_iff (D.htmι j ω)]; exact hω
      rw [D.hθ j ω hH] at hω'
      by_cases hq : D.qn j ω ≤ D.Cq
      · exact Or.inr fun h => hω' ⟨hq, h⟩
      · exact Or.inl (Or.inr (not_le.1 hq))
    · exact Or.inl (Or.inl hH)
  calc ρ (D.ι j ⁻¹' D.Rtᶜ) ≤ (ρ (D.ι j ⁻¹' (D.Hc j)ᶜ) + ρ {ω | D.Cq < D.qn j ω}) +
        ρ (D.ι j ⁻¹' D.Rgᶜ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (0 + D.ηq) + D.εG := by
        gcongr
        · exact (D.hHc_ae j).le
        · exact D.hηq j
        · exact D.hεG j
    _ = D.ηq + D.εG := by rw [zero_add]

/-- the matching integer `m_j` of (8.4) -/
noncomputable def mj (N j : ℕ) : X → ℤ := mjOf W Bst D.Hs N j

lemma measurable_mj (N j : ℕ) : Measurable (D.mj N j) :=
  measurable_mjOf D.hW Bst D.measurableSet_Hs N j

/-- the data `(m_j, a)` revealed before the draw -/
noncomputable def v (N j : ℕ) (ω : X) : ℤ × D.𝒜 := (D.mj N j ω, (D.ι j ω).1)

lemma measurable_v (N j : ℕ) : Measurable (D.v N j) :=
  (D.measurable_mj N j).prodMk (measurable_fst.comp (D.hι j))

/-- the outer label measure `L_j` and the section volumes `ℓ` (disintegration, tex 2894) -/
noncomputable def L (j : ℕ) : Measure D.𝒜 := (outerLaw ρ (D.ι j) (D.Outer j)).fst

instance (j : ℕ) : IsFiniteMeasure (D.L j) := by unfold L; infer_instance

/-- the partner kernel `K_m(a, ·) = κ_{m, ψ_m(a)}` -/
noncomputable def κ (N j : ℕ) : Kernel (ℤ × D.𝒜) D.𝒜 := expKernel (D.L j) (D.ψ N j) (D.hψ N j)

instance (N j : ℕ) : IsMarkovKernel (D.κ N j) := by unfold κ; infer_instance

/-- the earlier point of the corrected partner -/
def Φ (N j : ℕ) (q : X × D.𝒜) : D.𝒜 × D.Xs := (q.2, D.Φp N j (D.ι j q.1, q.2))

lemma measurable_Φ (N j : ℕ) : Measurable (D.Φ N j) :=
  measurable_snd.prodMk ((D.hΦp N j).comp (((D.hι j).comp measurable_fst).prodMk measurable_snd))

/-- the data of a pair -/
noncomputable def Wq (N j : ℕ) (q : X × D.𝒜) : (ℤ × D.𝒜) × D.𝒜 := (D.v N j q.1, q.2)

lemma measurable_Wq (N j : ℕ) : Measurable (D.Wq N j) :=
  ((D.measurable_v N j).comp measurable_fst).prodMk measurable_snd

end ChartsR

end Charts

/-! ## The first-row frame, the forecasts and the coding on the charts -/

section Model

open StratumSkel StratumDisc StratumDisc2 DiscreteLoss ExperimentCore DiscreteAssembly

namespace ChartsR

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ}
  {Bst : ℝ} (D : ChartsR ρ W Bst)

/-- **The first-row frame of the charts**: the chart inputs with the same plaque data, first-row
coordinates, earlier points, transport, hit region, outer sections and depths, and with exact bins
and the source as its own partner. Only its objects `ι, θ, Hc` (hence `H_j`, `m_j`, `v`) enter the
first-row estimate of Lemma 8.2 (`FirstRowData`), which are therefore stated on this frame; the
matching objects of the experiment are those of `D`. -/
noncomputable def frameCI : ChartInputs ρ W Bst where
  𝒜 := D.𝒜
  Xs := D.Xs
  𝒲 := D.𝒜
  ι := D.ι
  hι := D.hι
  θ := D.θ
  hθm := D.hθm
  Hc := D.Hc
  hHc := D.hHc
  hθ := D.hθ
  hHc_ae := D.hHc_ae
  Outer := D.Outer
  hO := D.hO
  hHO := D.hHO
  hW := D.hW
  ψ := fun _ _ _ a => a
  hψ := fun _ _ _ => measurable_id
  j₀ := D.j₀
  Φp := fun _ _ q => q.1.2
  hΦp := fun _ _ => measurable_snd.comp measurable_fst
  𝒯 := Unit
  C₁ := 1
  hC₁ := ENNReal.one_ne_top
  hbranch := fun N j m _ => by
    filter_upwards [ae_matchKernel_fiber _ (measurable_id : Measurable fun a : D.𝒜 => a)]
      with q hq
    refine ⟨fun _ => univ, fun _ x => x, fun _ => univ, fun _ => MeasurableSet.univ,
      fun T T' hTT' => absurd (Subsingleton.elim T T') hTT', fun _ x _ => mem_univ x,
      fun _ E _ => ?_, fun x _ => ⟨(), mem_univ x, rfl⟩⟩
    rw [univ_inter, preimage_id', one_mul, show q.2 = q.1 from hq]
  β := fun _ j y => -W j (D.θ j y)
  hβ := fun _ j => ((D.hW j).comp (D.hθm j)).neg
  Nexc := fun _ _ => ∅
  hNexc := fun _ _ => measure_empty
  E₀ := ℝ
  E := ℝ
  depth := fun N j _ q _ hψq _ => by
    have he : q.2 = q.1.1 := hψq
    refine ⟨StratumCharts.trivialDepthConfig, Real.exp (-W j (D.θ j q.1)), Real.exp_pos _, ?_, ?_⟩
    · rw [StratumCharts.trivialDepthConfig_b, mul_one, Real.log_exp, neg_neg]
    · show -W j (D.θ j (q.2, q.1.2)) = _
      rw [StratumCharts.trivialDepthConfig_b', mul_one, Real.log_exp, he]

/-- the first-row frame as `ChartData` -/
noncomputable abbrev frame : ChartData ρ W Bst := D.frameCI.toChartData

variable {D} {R : FirstRowData D.frame}

variable (D)

/-! ### Coding (Definition 9.1) and the skeleton -/

/-- **The coding of Definition 9.1 on the charts**. -/
structure Coding (K : DiscreteConstants) (p₀ : ℝ) where
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  P : Measure Ξ
  hP : P Set.univ ≤ 1
  ρc : Ξ → Measure X
  hρc : AEMeasurable ρc P
  hρ : ρ = P.bind ρc
  Lab : Ξ → Set X
  hLab : ∀ ζ, ∀ᵐ ω ∂(ρc ζ), ω ∈ Lab ζ
  E : Set X
  hE : MeasurableSet E
  hpE : (ρ E).toReal = p₀
  Msg : Type
  O : Type
  [cO : Countable O]
  [mO : MeasurableSpace O]
  [sO : MeasurableSingletonClass O]
  𝒯 : Type
  [cT : Countable 𝒯]
  [mT : MeasurableSpace 𝒯]
  [sT : MeasurableSingletonClass 𝒯]
  [mulT : Mul 𝒯]
  msg : ℕ → ℕ → X → Msg
  out : ℕ → ℕ → ℕ → X → O
  init : ℕ → ℕ → X → O
  msgOf : O → Msg
  mat : O → 𝒯
  retMat : ℕ → X → 𝒯
  hout : ∀ N j j', Measurable (out N j j')
  hinit : ∀ N j, Measurable (init N j)
  hretm : ∀ j, Measurable (retMat j)
  hmsg_out : ∀ N j j', ∀ ω ∈ D.Hs j ∩ D.Hs j', msg N j' ω = msgOf (out N j j' ω)
  hmsg_init : ∀ N j, ∀ ω ∈ D.Hs j, msg N j ω = msgOf (init N j ω)
  hret_init : ∀ N j, ∀ ω ∈ D.Hs j, retMat j ω = mat (init N j ω)
  A : O → Matrix (Fin K.d) (Fin K.d) ℝ
  y : ℕ → ℕ → X → Fin K.d → ℝ
  mOf : ℕ → ℕ → Msg → ℤ
  binOf : ℕ → ℕ → Ξ → Msg → D.𝒲
  hmsg_m : ∀ N j ζ, ∀ ω ∈ Lab ζ ∩ D.Hs j, mOf N j (msg N j ω) = D.mj N j ω
  hmsg_bin : ∀ N j ζ, ∀ ω ∈ Lab ζ ∩ D.Hs j,
    binOf N j ζ (msg N j ω) = D.ψ N j (D.mj N j ω) (D.ι j ω).1

attribute [instance] Coding.mΞ Coding.cO Coding.mO Coding.sO Coding.cT Coding.mT Coding.sT
  Coding.mulT

/-- the success sets: joint tests succeed and the partner is retained -/
def Suc (SucT : ℕ → ℕ → Set (X × D.𝒜)) (Bad : Set (D.𝒜 × D.Xs)) (N j : ℕ) : Set (X × D.𝒜) :=
  SucT N j ∩ (D.Φ N j ⁻¹' Bad)ᶜ

/-- `s_j = u q^{suc}` -/
noncomputable def sOf (SucT : ℕ → ℕ → Set (X × D.𝒜)) (u : ℕ → ℕ → X → ℝ)
    (Bad : Set (D.𝒜 × D.Xs)) (N j : ℕ) (ω : X) : ℝ :=
  u N j ω * (D.κ N j (D.v N j ω) (Prod.mk ω ⁻¹' D.Suc SucT Bad N j)).toReal

/-- **the retained density** `u = 1_{τ_j ∈ K ∩ Rt} 1_{Gr} 1_{H_j}`: compact restriction, growth
restriction, and the retained set of the quantitative bounds -/
noncomputable def uOf (K : Set (D.𝒜 × D.Xs)) (G : Set X) (_N j : ℕ) : X → ℝ :=
  (D.ι j ⁻¹' (K ∩ D.Rt) ∩ G ∩ D.Hs j).indicator fun _ => 1

lemma measurable_uOf {K : Set (D.𝒜 × D.Xs)} {G : Set X} (hK : MeasurableSet K)
    (hG : MeasurableSet G) (N j : ℕ) : Measurable (D.uOf K G N j) :=
  measurable_const.indicator (((D.hι j (hK.inter D.measurableSet_Rt)).inter hG).inter
    (D.measurableSet_Hs j))

lemma uOf_mem (K : Set (D.𝒜 × D.Xs)) (G : Set X) (N j : ℕ) (ω : X) :
    D.uOf K G N j ω ∈ Icc (0 : ℝ) 1 := by
  simp only [uOf, indicator]
  split_ifs <;> simp

lemma mem_Hs_of_uOf_pos {K : Set (D.𝒜 × D.Xs)} {G : Set X} {N j : ℕ} {ω : X}
    (h : 0 < D.uOf K G N j ω) : ω ∈ D.Hs j := by
  by_contra hω
  simp only [uOf, indicator] at h
  split_ifs at h with h1
  · exact hω h1.2
  · exact lt_irrefl _ h

/-- **The skeleton of Definition 9.1 on the charts** (as `ChartData.toSkeleton`). -/
noncomputable def toSkeleton {K : DiscreteConstants} {p₀ : ℝ} (C : D.Coding K p₀)
    (SucT : ℕ → ℕ → Set (X × D.𝒜)) (hSucT : ∀ N j, MeasurableSet (SucT N j))
    {Kc : Set (D.𝒜 × D.Xs)} (hKc : MeasurableSet Kc) {G : Set X} (hG : MeasurableSet G)
    {Bad : Set (D.𝒜 × D.Xs)} (hBad : MeasurableSet Bad) : Skeleton K p₀ where
  X := X
  ρ := ρ
  Ξ := C.Ξ
  P := C.P
  hP := C.hP
  ρc := C.ρc
  hρc := C.hρc
  hρ := C.hρ
  Lab := C.Lab
  hLab := C.hLab
  E := C.E
  hE := C.hE
  hpE := C.hpE
  s := D.sOf SucT (D.uOf Kc G) Bad
  hs := fun N j => by
    have hS : MeasurableSet (D.Suc SucT Bad N j) :=
      (hSucT N j).inter ((D.measurable_Φ N j) hBad).compl
    exact (D.measurable_uOf hKc hG N j).mul (ENNReal.measurable_toReal.comp
      (Kernel.measurable_kernel_prodMk_left
        (κ := (D.κ N j).comap (D.v N j) (D.measurable_v N j)) hS))
  hs01 := fun N j ω => by
    have h1 := D.uOf_mem Kc G N j ω
    have h2 : (D.κ N j (D.v N j ω) (Prod.mk ω ⁻¹' D.Suc SucT Bad N j)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have h3 : 0 ≤ (D.κ N j (D.v N j ω) (Prod.mk ω ⁻¹' D.Suc SucT Bad N j)).toReal :=
      ENNReal.toReal_nonneg
    simp only [sOf]
    exact ⟨mul_nonneg h1.1 h3, (mul_le_mul h1.2 h2 h3 zero_le_one).trans (one_mul 1).le⟩
  Ret := fun N j => D.Hs j ∩ {ω | 0 < D.uOf Kc G N j ω}
  hRet := fun N j => (D.measurableSet_Hs j).inter
    (measurableSet_lt measurable_const (D.measurable_uOf hKc hG N j))
  hsRet := fun N j ω h => by
    have hu : 0 < D.uOf Kc G N j ω := by
      by_contra hu
      have : D.uOf Kc G N j ω = 0 := le_antisymm (not_lt.1 hu) (D.uOf_mem Kc G N j ω).1
      simp [sOf, this] at h
    exact ⟨D.mem_Hs_of_uOf_pos hu, hu⟩
  Msg := C.Msg
  O := C.O
  𝒯 := C.𝒯
  msg := C.msg
  out := C.out
  init := C.init
  msgOf := C.msgOf
  mat := C.mat
  retMat := C.retMat
  hout := C.hout
  hinit := C.hinit
  hretm := C.hretm
  hmsg_out := fun N j j' ω hω => C.hmsg_out N j j' ω ⟨hω.1.1, hω.2.1⟩
  hmsg_init := fun N j ω hω => C.hmsg_init N j ω hω.1
  hret_init := fun N j ω hω => C.hret_init N j ω hω.1
  Pt := D.𝒜
  κ := fun N ζ j m => condBin (D.L j) (D.ψ N j (C.mOf N j m)) (C.binOf N j ζ m)
  hκ := fun N ζ j m => prob_le_one
  Suc := fun N j ω => Prod.mk ω ⁻¹' D.Suc SucT Bad N j
  hSuc := fun N j ω => measurable_prodMk_left ((hSucT N j).inter ((D.measurable_Φ N j) hBad).compl)
  hs_le := fun N ζ j ω hω => by
    by_cases hu : 0 < D.uOf Kc G N j ω
    · have hH := D.mem_Hs_of_uOf_pos hu
      have e : D.κ N j (D.v N j ω) = condBin (D.L j) (D.ψ N j (C.mOf N j (C.msg N j ω)))
          (C.binOf N j ζ (C.msg N j ω)) := by
        rw [C.hmsg_m N j ζ ω ⟨hω, hH⟩, C.hmsg_bin N j ζ ω ⟨hω, hH⟩]
        rfl
      simp only [sOf]
      rw [← e]
      have h1 := D.uOf_mem Kc G N j ω
      calc ENNReal.ofReal (D.uOf Kc G N j ω *
            (D.κ N j (D.v N j ω) (Prod.mk ω ⁻¹' D.Suc SucT Bad N j)).toReal)
          ≤ ENNReal.ofReal ((D.κ N j (D.v N j ω) (Prod.mk ω ⁻¹' D.Suc SucT Bad N j)).toReal) := by
            gcongr
            exact mul_le_of_le_one_left ENNReal.toReal_nonneg h1.2
        _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)
    · have : D.uOf Kc G N j ω = 0 := le_antisymm (not_lt.1 hu) (D.uOf_mem Kc G N j ω).1
      simp [sOf, this]
  A := C.A
  y := C.y

end ChartsR

end Model

/-! ## The discrete experiment and the data of the stage on the charts -/

section Experiment

open StratumSkel StratumDisc StratumDisc2 DiscreteLoss ExperimentCore StratumExp
  DiscreteAssembly

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-! ### Fixed sources: the stage measure -/

variable {Z : Type} [MeasurableSpace Z]

/-- **The coding of Definition 9.1 with the label side information fixed**, on the charts. -/
structure CodingR {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ} {Bst : ℝ}
    (D : ChartsR ρ W Bst) (K : DiscreteConstants) (lab : Z → Measure Z) where
  Msg : Type
  O : Type
  [cO : Countable O]
  [mO : MeasurableSpace O]
  [sO : MeasurableSingletonClass O]
  𝒯 : Type
  [cT : Countable 𝒯]
  [mT : MeasurableSpace 𝒯]
  [sT : MeasurableSingletonClass 𝒯]
  [mulT : Mul 𝒯]
  msg : ℕ → ℕ → Z → Msg
  out : ℕ → ℕ → ℕ → Z → O
  init : ℕ → ℕ → Z → O
  msgOf : O → Msg
  mat : O → 𝒯
  retMat : ℕ → Z → 𝒯
  hout : ∀ N j j', Measurable (out N j j')
  hinit : ∀ N j, Measurable (init N j)
  hretm : ∀ j, Measurable (retMat j)
  hmsg_out : ∀ N j j', ∀ ω ∈ D.Hs j ∩ D.Hs j', msg N j' ω = msgOf (out N j j' ω)
  hmsg_init : ∀ N j, ∀ ω ∈ D.Hs j, msg N j ω = msgOf (init N j ω)
  hret_init : ∀ N j, ∀ ω ∈ D.Hs j, retMat j ω = mat (init N j ω)
  A : O → Matrix (Fin K.d) (Fin K.d) ℝ
  y : ℕ → ℕ → Z → Fin K.d → ℝ
  mOf : ℕ → ℕ → Msg → ℤ
  binOf : ℕ → ℕ → Z → Msg → D.𝒲
  hmsg_m : ∀ N j (ζ : Z), ∀ ω ∈ {w | lab w = lab ζ} ∩ D.Hs j, mOf N j (msg N j ω) = D.mj N j ω
  hmsg_bin : ∀ N j (ζ : Z), ∀ ω ∈ {w | lab w = lab ζ} ∩ D.Hs j,
    binOf N j ζ (msg N j ω) = D.ψ N j (D.mj N j ω) (D.ι j ω).1

attribute [instance] CodingR.cO CodingR.mO CodingR.sO CodingR.cT CodingR.mT CodingR.sT
  CodingR.mulT

/-- the visit coding of a stage with the sources fixed -/
noncomputable def CodingR.ofStage (ν : Measure Z) [IsFiniteMeasure ν] {lab : Z → Measure Z}
    (hL : LabelData ν lab) {S : Set (Measure Z)} (hS : MeasurableSet S)
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → Z → ℝ} {Bst : ℝ}
    {D : ChartsR (stageMeas ν lab S) W Bst} {K : DiscreteConstants} (CD : CodingR D K lab)
    {E : Set Z} (hE : MeasurableSet E) :
    D.Coding K (stageMeas ν lab S E).toReal where
  Ξ := Z
  P := stageMeas ν lab S
  hP := prob_le_one
  ρc := labC lab
  hρc := aemeasurable_labC ν hL.meas hL.atom
  hρ := stageMeas_eq_bind ν hL.meas hL.bind hL.atom hS
  Lab ζ := {w | lab w = lab ζ}
  hLab ζ := ae_labC_mem lab ζ
  E := E
  hE := hE
  hpE := rfl
  Msg := CD.Msg
  O := CD.O
  𝒯 := CD.𝒯
  msg := CD.msg
  out := CD.out
  init := CD.init
  msgOf := CD.msgOf
  mat := CD.mat
  retMat := CD.retMat
  hout := CD.hout
  hinit := CD.hinit
  hretm := CD.hretm
  hmsg_out := CD.hmsg_out
  hmsg_init := CD.hmsg_init
  hret_init := CD.hret_init
  A := CD.A
  y := CD.y
  mOf := CD.mOf
  binOf := CD.binOf
  hmsg_m := CD.hmsg_m
  hmsg_bin := CD.hmsg_bin

variable {ν : Measure Z} [IsFiniteMeasure ν] {lab : Z → Measure Z} {hL : LabelData ν lab}
  {S : Set (Measure Z)} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)] {E : Set Z}
  {W : ℕ → Z → ℝ} {K : DiscreteConstants} {I lamJ γ bud : ℝ} {h : ℕ}

end Experiment

/-! ## The builder from the fixed objects of `StratumCharts` -/

section Builder

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

namespace PlaqueAtlasT

variable (P : PlaqueAtlas G Wf p)

/-- **the timed earlier point**: the plaque reading of `sec(a_{-j} ω)`, with its time `j` -/
noncomputable def earlyPt (j : ℕ) (ω : unitAreaLocus A) : (ℕ × P.𝒜) × (Fin p → ℝ) :=
  ((j, (P.earlyPt j ω).1), (P.earlyPt j ω).2)

lemma measurable_earlyPt (j : ℕ) : Measurable (earlyPt P j) :=
  (measurable_const.prodMk (measurable_fst.comp (P.measurable_earlyPt j))).prodMk
    (measurable_snd.comp (P.measurable_earlyPt j))

/-- the untimed plaque datum of a timed one -/
def untime (y : (ℕ × P.𝒜) × (Fin p → ℝ)) : P.𝒜 × (Fin p → ℝ) := (y.1.2, y.2)

lemma measurable_untime : Measurable (untime P) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

/-- transport to time zero of a timed datum (as `PlaqueAtlas.toZero`) -/
noncomputable def toZero (j : ℕ) (y : (ℕ × P.𝒜) × (Fin p → ℝ)) : unitAreaLocus A :=
  P.toZero j (untime P y)

lemma measurable_toZero (j : ℕ) : Measurable (toZero P j) :=
  (P.measurable_toZero j).comp (measurable_untime P)

/-- the hit region at the visit `j`: complete plaque data at time `j` -/
def hitReg (j : ℕ) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) := {y | y.1.1 = j ∧ untime P y ∈ P.hitReg}

lemma measurableSet_hitReg (j : ℕ) : MeasurableSet (hitReg P j) :=
  (measurable_fst.comp measurable_fst (measurableSet_singleton j)).inter
    (measurable_untime P P.measurableSet_hitReg)

lemma earlyPt_mem_iff (j : ℕ) (ω : unitAreaLocus A) :
    earlyPt P j ω ∈ hitReg P j ↔ P.earlyPt j ω ∈ P.hitReg :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem toZero_earlyPt (j : ℕ) (ω : unitAreaLocus A) (h : earlyPt P j ω ∈ hitReg P j) :
    toZero P j (earlyPt P j ω) = ω :=
  P.toZero_earlyPt j ω h.2

theorem earlyPt_mem_ae (ν : Measure (unitAreaLocus A)) (hνM : ν (μ.support)ᶜ = 0)
    (hC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (j : ℕ) :
    ν (earlyPt P j ⁻¹' (hitReg P j)ᶜ) = 0 := by
  have e : earlyPt P j ⁻¹' (hitReg P j)ᶜ = P.earlyPt j ⁻¹' P.hitRegᶜ := by
    ext ω; simp only [mem_preimage, mem_compl_iff, earlyPt_mem_iff]
  rw [e]
  exact P.earlyPt_mem_ae ν hνM hC j

end PlaqueAtlasT

/-- **The fields of `ChartsR` that are not fixed by the plaque atlas** (same classification as in
`ChartsR`), on the timed plaque data `ℕ × 𝒜`. -/
structure ChartRestV2 (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A))
    [IsFiniteMeasure ρ] (W : ℕ → unitAreaLocus A → ℝ) (Bst : ℝ) where
  𝒲 : Type
  [m𝒲 : MeasurableSpace 𝒲]
  [s𝒲 : StandardBorelSpace 𝒲]
  Outer : ℕ → Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hO : ∀ j, MeasurableSet (Outer j)
  hHO : ∀ j, PlaqueAtlasT.hitReg P j ⊆ Outer j
  hW : ∀ i, Measurable (W i)
  ψ : ℕ → ℕ → ℤ → ℕ × P.𝒜 → 𝒲
  hψ : ∀ N j m, Measurable (ψ N j m)
  j₀ : ℕ
  Φp : ℕ → ℕ → ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜) → (Fin p → ℝ)
  hΦp : ∀ N j, Measurable (Φp N j)
  𝒯 : Type
  [c𝒯 : Countable 𝒯]
  C₁ : ℝ≥0∞
  hC₁ : C₁ ≠ ⊤
  qn : ℕ → unitAreaLocus A → ℝ
  hqn : ∀ j, Measurable (qn j)
  Cq : ℝ
  Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hRg : MeasurableSet Rg
  hbranch : ∀ N j m, j₀ ≤ j →
    ∀ᵐ q ∂((outerLaw ρ (PlaqueAtlasT.earlyPt P j) (Outer j)).fst ⊗ₘ
      matchKernel (outerLaw ρ (PlaqueAtlasT.earlyPt P j) (Outer j)).fst (hψ N j m)),
    ∃ (Dom : 𝒯 → Set (Fin p → ℝ)) (Φb : 𝒯 → (Fin p → ℝ) → (Fin p → ℝ))
      (Im : 𝒯 → Set (Fin p → ℝ)), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set (Fin p → ℝ)), MeasurableSet E →
        (outerLaw ρ (PlaqueAtlasT.earlyPt P j) (Outer j)).condKernel q.1 (Dom T ∩ Φb T ⁻¹' E) ≤
          C₁ * (outerLaw ρ (PlaqueAtlasT.earlyPt P j) (Outer j)).condKernel q.2 E) ∧
      ∀ x, (q.1, x) ∈ PlaqueAtlasT.hitReg P j → (q.1, x) ∈ Rg →
        qn j (PlaqueAtlasT.toZero P j (q.1, x)) ≤ Cq →
        ∃ T, x ∈ Dom T ∧ Φp N j ((q.1, x), q.2) = Φb T x
  β : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℝ
  hβ : ∀ N j, Measurable (β N j)
  Nexc : ℕ → ℕ → Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hNexc : ∀ N j, outerLaw ρ (PlaqueAtlasT.earlyPt P j) (Outer j) (Nexc N j) = 0
  E₀ : Type
  [nE₀ : NormedAddCommGroup E₀]
  [sE₀ : NormedSpace ℝ E₀]
  E : Type
  [nE : NormedAddCommGroup E]
  [sE : NormedSpace ℝ E]
  depth : ∀ N j, j₀ ≤ j → ∀ q : ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜),
    q.1 ∈ PlaqueAtlasT.hitReg P j → q.1 ∈ Rg → qn j (PlaqueAtlasT.toZero P j q.1) ≤ Cq →
    ψ N j (mjOf W Bst (fun i => PlaqueAtlasT.earlyPt P i ⁻¹' PlaqueAtlasT.hitReg P i) N j
      (PlaqueAtlasT.toZero P j q.1)) q.2 =
      ψ N j (mjOf W Bst (fun i => PlaqueAtlasT.earlyPt P i ⁻¹' PlaqueAtlasT.hitReg P i) N j
        (PlaqueAtlasT.toZero P j q.1)) q.1.1 →
    (q.2, Φp N j q) ∉ Nexc N j →
    ∃ (c : DepthPre E₀ E) (d : ℝ), c.Cq = Cq ∧ ‖c.q‖ ≤ qn j (PlaqueAtlasT.toZero P j q.1) ∧
      0 < d ∧ W j (PlaqueAtlasT.toZero P j q.1) = -Real.log (d * c.b) ∧
      β N j (q.2, Φp N j q) = Real.log (d * c.b')
  ηq : ℝ≥0∞
  hηq : ∀ j, ρ {ω | Cq < qn j ω} ≤ ηq
  εG : ℝ≥0∞
  hεG : ∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Rgᶜ) ≤ εG

attribute [instance] ChartRestV2.m𝒲 ChartRestV2.s𝒲 ChartRestV2.c𝒯 ChartRestV2.nE₀
  ChartRestV2.sE₀ ChartRestV2.nE ChartRestV2.sE

/-- **The charts with the plaque objects fixed**: plaque data `ℕ × 𝒜` (time and plaque label),
section coordinates `ℝ^p`, earlier points `PlaqueAtlasT.earlyPt`, transport `PlaqueAtlasT.toZero`,
hit regions `PlaqueAtlasT.hitReg`; `hθ` and `hHc_ae` proved. -/
noncomputable def chartsROfAtlas (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A))
    [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (R : ChartRestV2 P ρ W Bst) : ChartsR ρ W Bst where
  𝒜 := ℕ × P.𝒜
  Xs := Fin p → ℝ
  𝒲 := R.𝒲
  tm := Prod.fst
  htm := measurable_fst
  ι := PlaqueAtlasT.earlyPt P
  hι := PlaqueAtlasT.measurable_earlyPt P
  htmι := fun _ _ => rfl
  θ := PlaqueAtlasT.toZero P
  hθm := PlaqueAtlasT.measurable_toZero P
  Hc := PlaqueAtlasT.hitReg P
  hHc := PlaqueAtlasT.measurableSet_hitReg P
  hHc_tm := fun _ _ hy => hy.1
  hθ := fun j ω hω => PlaqueAtlasT.toZero_earlyPt P j ω hω
  hHc_ae := fun j => PlaqueAtlasT.earlyPt_mem_ae P ρ hρM hρC j
  Outer := R.Outer
  hO := R.hO
  hHO := R.hHO
  hW := R.hW
  ψ := R.ψ
  hψ := R.hψ
  j₀ := R.j₀
  Φp := R.Φp
  hΦp := R.hΦp
  𝒯 := R.𝒯
  C₁ := R.C₁
  hC₁ := R.hC₁
  qn := R.qn
  hqn := R.hqn
  Cq := R.Cq
  Rg := R.Rg
  hRg := R.hRg
  hbranch := R.hbranch
  β := R.β
  hβ := R.hβ
  Nexc := R.Nexc
  hNexc := R.hNexc
  E₀ := R.E₀
  E := R.E
  depth := R.depth
  ηq := R.ηq
  hηq := R.hηq
  εG := R.εG
  hεG := R.hεG

/-! ### Lemma 7.17 at the terminal points, for the labels of `ν` -/

/-- **The marked lift of a terminal point is charged by the lifted labels of `ν`**:
`(ν.map sec)(T) ≤ ∫ lift(lab z)(T) dν(z)` — the lift counts sheets and `sec x` is a sheet over `x`
(`pr_sec`), and `ν = ∫ lab dν`.  Hence `ν.map sec ≪ ν.bind (lift ∘ lab)`: Lemma 7.17 for the
labels of `ν` (on their lifts) gives it at the marked terminal points. -/
theorem map_sec_le_bind_lift (ν : Measure (unitAreaLocus A)) (hνM : ν (μ.support)ᶜ = 0)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hLκ : AEMeasurable (fun z => G.lift (lab z)) ν)
    {T : Set G.Mt} (hT : MeasurableSet T) :
    ν.map G.sec T ≤ (ν.bind fun z => G.lift (lab z)) T := by
  have hsupp : MeasurableSet μ.support := (Measure.isClosed_support (μ := μ)).measurableSet
  have hS : MeasurableSet (G.sec ⁻¹' T ∩ μ.support) := (G.sec_meas hT).inter hsupp
  rw [Measure.map_apply G.sec_meas hT, Measure.bind_apply hT hLκ]
  have h1 : ν (G.sec ⁻¹' T) = ν (G.sec ⁻¹' T ∩ μ.support) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc ν (G.sec ⁻¹' T) ≤ ν (G.sec ⁻¹' T ∩ μ.support) + ν (μ.support)ᶜ := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          intro x hx
          by_cases h : x ∈ μ.support
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h
      _ = ν (G.sec ⁻¹' T ∩ μ.support) := by rw [hνM, add_zero]
  rw [h1]
  conv_lhs => rw [hbind]
  rw [Measure.bind_apply hS hlab.aemeasurable]
  refine lintegral_mono fun z => ?_
  rw [G.lift_apply _ _ hT, ← lintegral_indicator_one hS]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ G.sec ⁻¹' T ∩ μ.support
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hne : (G.pr ⁻¹' {x} ∩ T).Nonempty :=
      ⟨G.sec x, by simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
                   exact ⟨G.pr_sec x hx.2, hx.1⟩⟩
    have h1 : (1 : ℕ∞) ≤ (G.pr ⁻¹' {x} ∩ T).encard := Set.one_le_encard_iff_nonempty.2 hne
    rw [← ENat.toENNReal_one]
    exact ENat.toENNReal_le.2 h1
  · rw [indicator_of_notMem hx]
    exact bot_le

/-- the charts of the stage measure with the plaque objects fixed -/
noncomputable abbrev stageCR (P : PlaqueAtlas G Wf p) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (R : ChartRestV2 P (stageMeas ν lab S) W Bst) : ChartsR (stageMeas ν lab S) W Bst :=
  chartsROfAtlas P _ (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) R

variable {P : PlaqueAtlas G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
  {I lamJ γ bud : ℝ} {h : ℕ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]

end Builder

/-! ## Corollary 5.9 suffices for the retained depth condition -/

section Cor59

open StratumDisc

/-- tightness passes to a dominated measure (the stage measure is dominated by `ν`) -/
theorem TightSeq.of_le {Y : Type*} [MeasurableSpace Y] {ρ ν : Measure Y} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hle : ρ ≤ c • ν) {f : ℕ → Y → ℝ} (h : TightSeq ν f) : TightSeq ρ f := by
  intro η hη
  obtain ⟨η', hη', hlt⟩ := ENNReal.exists_pos_mul_lt (a := c) (b := η) hc hη.ne'
  obtain ⟨C, hC⟩ := h η' hη'
  refine ⟨C, fun j => ?_⟩
  calc ρ {ω | C < f j ω} ≤ (c • ν) {ω | C < f j ω} := Measure.le_iff'.1 hle _
    _ = c * ν {ω | C < f j ω} := by rw [smul_apply, smul_eq_mul]
    _ ≤ c * η' := by gcongr; exact hC j
    _ ≤ η := by rw [mul_comm]; exact hlt.le

/-! ### On the stratum: `qj_tight_stratum` is the tightness needed -/

open Dynamics Moduli Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase Matrix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g)
  (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
  (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
  (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
  (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
  (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
  (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
  (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
  (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
  (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
  (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
  (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle FI 0))
  [IsProbabilityMeasure ρ] (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
  (hH : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
    ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a)

include hg hκ hμ herg hsupp hdec hdich huniq hF a₀ O hCb hρ hH in
/-- **Corollary 5.9 on the stratum is the tightness `TightSeq` of `θ_j = ‖q_j‖`**
(`qj_tight_stratum`, hypotheses as there). -/
theorem tightSeq_qj_stratum [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
    (hgap : SI.Λ (r - 1) + SI.Λ (r + 1) < 2 * SI.Λ r)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} (hwm : Measurable w)
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E) :
    TightSeq ρ (theta (Abw FI) (fun ω => frS FI r (Fg ω).1) w) :=
  qj_tight_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O Cb hCb ρ hρ hH hr hr1
    hgap hFg hπFg hFgU hFk hπFk hFkU hwm hw0 hwF

/-- **The retained bound of the stage from Corollary 5.9**: if the law `ν.map τB` of the section
points satisfies the hypotheses of `tightSeq_qj_stratum` (so `θ_j` is tight there), then
`qn j x := θ_j(τB x)` is tight for every stage measure `stageMeas ν lab S` (dominated by
`(ν(lab⁻¹S))⁻¹ ν`); by tightness, every loss level `η > 0` has a bound `C_q` (the fields
`qn, Cq, ηq, hηq` of `ChartsR`). -/
theorem tightSeq_stage {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    (h0 : ν (lab ⁻¹' S) ≠ 0) {f : ℕ → FlatBundle FI 0 → ℝ} (hf : ∀ j, Measurable (f j))
    (h : TightSeq (ν.map (τB FI)) f) :
    TightSeq (StratumDisc2.stageMeas ν lab S) (fun j x => f j (τB FI x)) :=
  TightSeq.of_le (StratumDisc2.inv_mass_ne_top ν h0) (StratumDisc2.stageMeas_le ν)
    (h.comp (measurable_τB FI) hf)

end Cor59

/-! ## Degeneracy test -/

section Degenerate

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts DiscreteAssembly

/-- the pre-configuration of `trivialDepthConfig` at an arbitrary level `C` (`b = b' = 1`,
`q = 1`, `G = G' = 0`, `T = id`, `H = 0`) -/
noncomputable def trivialDepthPre (C : ℝ) : DepthPre ℝ ℝ where
  T := ContinuousLinearMap.id ℝ ℝ
  H := 0
  lam := 0
  q := 1
  G := ⊥
  G' := ⊥
  LL := ⊥
  LL' := ⊥
  b := 1
  b' := 1
  hbpos := one_pos
  hq := trivialDepthConfig.hq
  hb := trivialDepthConfig.hb
  hb' := trivialDepthConfig.hb'
  hG' := trivialDepthConfig.hG'
  γ := 0
  η := 0
  hγ := trivialDepthConfig.hγ
  hη := trivialDepthConfig.hη
  hη0 := le_rfl
  hη1 := one_pos
  Cq := C
  Cp := 1
  g₀ := 0
  gL := 0
  ε := 0
  κ := 0
  hg₀ := le_rfl
  hgL := le_rfl
  hκ0 := le_rfl
  hCp := trivialDepthConfig.hCp
  hε := trivialDepthConfig.hε
  hG₀ := trivialDepthConfig.hG₀
  hG₀' := trivialDepthConfig.hG₀'
  hL := trivialDepthConfig.hL
  hL' := trivialDepthConfig.hL'
  hangle := trivialDepthConfig.hangle
  hsmall₁ := trivialDepthConfig.hsmall₁
  hsmall₂ := by simp
  hsmall := by simp

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

end Degenerate

end StageChartsV2
end RationalBilliards
