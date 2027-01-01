/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ForecastTests
import RationalBilliards.Sec08_Matching.Skeleton
import RationalBilliards.Sec07_Leaves.GenericSets

/-!
# The discrete case: depths, planes and rows

`DepthConfig`: the configuration of Lemma 8.4 at a matched pair of hits (tex 3157–3211);
`PlaneData`: the planes of Lemma 9.4 at the ordinary steps (tex 3779–3800), and the packing of the
rows from them (`planeInput_of_planeData`, Remark 9.5).
-/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace StratumDisc

open StratumSkel

/-! ## Lemma 8.4 at a matched pair -/

/-- **The configuration of Lemma 8.4 at one matched pair of hits** (tex 3157–3211).  Every
field is one of the hypotheses of the steps `subspaceNear_map_of_graph` ("`gap(Ta G', G_Y) ≪
γ`") and `depth_ratio_sub_one_le` (Lemma 8.4) of `Sec08_Matching/DepthComparison.lean`; their
docstrings carry
the quotes and the classification:
* `T` (`= Ta`), `H` (`= H_*`), `lam` (`= ℓ`), `q` (`= q_j`), `G`, `G'`, `LL` (`= 𝖫 = ℝπY₂`),
  `LL'` (`= 𝖫'`), `b`, `b'` (`= b_j, b_j'`): (D) the objects of Section 8.4;
* `hq`, `hb`, `hb'` (D): "We have `dist(q_j,G) = dist(p, G_Y + 𝖫) = 1`"; "The exact ratio is
  `b_j'/b_j = dist(p+e, Ta G' + 𝖫') / dist((I + H_*)q_j, G')`";
* `hG'` (G): "`(I+H_*)^{-1}G'` consists of the vectors `g + ℓ(g)q_j` for `g ∈ G` ... by uniform
  transversality"; `hγ` (D): "`‖g‖ ≤ γ‖u‖/b_j`"; `hη`, `hη0`, `hη1` (G: "`‖Ta‖ ≪ d^{-1}`",
  `‖H_*‖ ≪ c d b_j`, bounded `p`, `e`: the added terms are `O(γ‖u‖)`, small on small patches);
* `hCq` (Corollary 5.9): "`‖p‖ + ‖q_j‖` is bounded on retained sources"; `hCp`: the same for
  `p + e`; `hε` (G): "`e` ... has ... distance `O(cσ)` to `𝖫`";
* `hL`, `hL'` (G): `gap(𝖫', 𝖫) ≤ gL` ("`gap(𝖫',𝖫) ≪ ‖y'-y‖` by `d‖Ta‖ ≪ 1`"); `hG₀`, `hG₀'`:
  `gap(G', G) ≤ g₀`;
* `hangle` (G): "When `G_Y ≠ 0` its angle with `𝖫` is bounded away from zero, by the bounded
  terminal tautological frame";
* `hsmall₁`, `hsmall₂`, `hsmall` (G): the smallness of the patches: "Take the initial `G` patches
  small relative to the fixed bound on `‖q_j‖`", "a fixed small common row patch already
  suffices for bounded comparison, using (5.8) and the subunit balanced bound at late visits"
  (the right side of Lemma 8.4 is at most `1/2`). -/
structure DepthConfig (E₀ E : Type) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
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
  hCq : ‖q‖ ≤ Cq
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

namespace DepthConfig

variable {E₀ E : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (c : DepthConfig E₀ E)

/-- **Lemma 8.4 at the configuration**: `|b_j'/b_j - 1| ≤ 1/2`.  The proof is the paper's:
`gap(Ta G', G_Y) ≪ γ` (`subspaceNear_map_of_graph`), then the comparison of numerator and
denominator (`depth_ratio_sub_one_le`), then the smallness of the patches. -/
theorem ratio_sub_one_le : |c.b' / c.b - 1| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := subspaceNear_map_of_graph c.T c.H c.lam c.q c.G c.G' c.hG' c.hbpos c.hγ c.hη
  have h2 := h2 c.hη1
  have hle : c.η ≤ c.η / (1 - c.η) := by
    rw [le_div_iff₀ (by linarith [c.hη1])]
    nlinarith [c.hη0, c.hη1]
  have hγ₁ : 0 ≤ c.η / (1 - c.η) := div_nonneg c.hη0 (by linarith [c.hη1])
  have key := depth_ratio_sub_one_le (c.T : E₀ →ₗ[ℝ] E) c.H c.G c.G'
    (c.G.map (c.T : E₀ →ₗ[ℝ] E)) (c.G'.map (c.T : E₀ →ₗ[ℝ] E)) c.LL c.LL' c.q c.hbpos c.hq c.hb
    c.hb' c.hg₀ hγ₁ c.hgL c.hκ0 c.hCq c.hCp c.hε c.hG₀ c.hG₀' (h1.mono hle) h2 c.hL c.hL'
    c.hangle c.hsmall₁ c.hsmall₂
  exact key.trans c.hsmall

/-- "In particular `b_j' ≍ b_j`": `|log(b_j'/b_j)| ≤ log 2` -/
theorem abs_log_ratio_le : |Real.log (c.b' / c.b)| ≤ Real.log 2 :=
  abs_log_le_of_abs_sub_one_le c.ratio_sub_one_le

lemma b'_pos : 0 < c.b' := by
  have h := c.ratio_sub_one_le
  obtain ⟨h1, -⟩ := abs_le.1 h
  have : 0 < c.b' / c.b := by linarith
  exact (div_pos_iff_of_pos_right c.hbpos).1 this

/-- the depth comparison in the form used by Lemma 8.5: with `W_j = -log(d b_j)` and
`β = log(d b_j')`, `|W_j + β| ≤ log 2` -/
theorem abs_depth_add_le {d : ℝ} (hd : 0 < d) :
    |-Real.log (d * c.b) + Real.log (d * c.b')| ≤ Real.log 2 := by
  have e : -Real.log (d * c.b) + Real.log (d * c.b') = Real.log (c.b' / c.b) := by
    rw [Real.log_div c.b'_pos.ne' c.hbpos.ne', Real.log_mul hd.ne' c.hbpos.ne',
      Real.log_mul hd.ne' c.b'_pos.ne']
    ring
  rw [e]
  exact c.abs_log_ratio_le

end DepthConfig

/-! ## The charts of Section 8.1, with the outer disintegration constructed and Lemma 8.4 proved -/

/-- the restriction to the outer sections of the law `ρ_j` of the earlier point -/
noncomputable def outerLaw {X 𝒜 Xs : Type*} [MeasurableSpace X] [MeasurableSpace 𝒜]
    [MeasurableSpace Xs] (ρ : Measure X) (ι : X → 𝒜 × Xs) (O : Set (𝒜 × Xs)) :
    Measure (𝒜 × Xs) :=
  (ρ.map ι).restrict O

instance {X 𝒜 Xs : Type*} [MeasurableSpace X] [MeasurableSpace 𝒜] [MeasurableSpace Xs]
    (ρ : Measure X) [IsFiniteMeasure ρ] (ι : X → 𝒜 × Xs) (O : Set (𝒜 × Xs)) :
    IsFiniteMeasure (outerLaw ρ ι O) := by
  unfold outerLaw; infer_instance

/-- **The inputs of the charts of Section 8.1.** The same data as `StratumSkel.ChartData`, except:
* the outer label measure `L_j` and the normalized section volumes `ℓ_a` are **constructed**:
  `L_j = (ρ_j|_{outer}).fst` and `ℓ = (ρ_j|_{outer}).condKernel` (the disintegration theorem for a
  standard Borel fiber, `Measure.condKernel`): "Disintegrating the restriction of `ρ_j` to the
  outer sections gives `d𝔪_j(a, x) = L_j(da) ℓ_a(dx)`" (tex 2894). The geometric inputs that
  mention `ℓ_a` (`hbranch`) are statements about this conditional kernel; they are (G) because
  `ℓ_a` is (almost surely) the normalized flat section volume;
* the exceptional partner set is null for `ρ_j|_{outer}` itself;
* the field `hdepth` (Lemma 8.4) is given by the **configuration of Lemma 8.4** at every matched
  pair (`depth`, a `DepthConfig` with the definitions `W_j = -log(d b_j)` (D, tex 2862) and
  `β = log(d b_j')` (D, tex 3265)); the conclusion `|W_j + β| ≤ C₂ - 2` with `C₂ = 2 + log 2` is
  then **proved** (`DepthConfig.abs_depth_add_le`). All other fields are those of `ChartData` with
  the same classification and quotes. -/
structure ChartInputs {X : Type} [mX : MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    (W : ℕ → X → ℝ) (Bst : ℝ) where
  /-- (D) plaque data (tex 2888–2890) -/
  𝒜 : Type
  [m𝒜 : MeasurableSpace 𝒜]
  [t𝒜 : TopologicalSpace 𝒜]
  [p𝒜 : PolishSpace 𝒜]
  [b𝒜 : BorelSpace 𝒜]
  [n𝒜 : Nonempty 𝒜]
  /-- (D) first-row coordinates of the points of a section -/
  Xs : Type
  [mXs : MeasurableSpace Xs]
  [tXs : TopologicalSpace Xs]
  [pXs : PolishSpace Xs]
  [bXs : BorelSpace Xs]
  [nXs : Nonempty Xs]
  /-- (D) the matching bins (tex 2900) -/
  𝒲 : Type
  [m𝒲 : MeasurableSpace 𝒲]
  [s𝒲 : StandardBorelSpace 𝒲]
  /-- (D) the earlier point `(a, x)` of a source at time `-j` (tex 2910) -/
  ι : ℕ → X → 𝒜 × Xs
  hι : ∀ j, Measurable (ι j)
  /-- (G) transport to time zero (tex 2910–2911) -/
  θ : ℕ → 𝒜 × Xs → X
  hθm : ∀ j, Measurable (θ j)
  /-- (D) the hit region in coordinates (tex 2937–2940) -/
  Hc : ℕ → Set (𝒜 × Xs)
  hHc : ∀ j, MeasurableSet (Hc j)
  /-- (G) -/
  hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω
  /-- (G) "Thus any inner point is covered ... A finite family suffices" (tex 2952–2955) -/
  hHc_ae : ∀ j, ρ (ι j ⁻¹' (Hc j)ᶜ) = 0
  /-- (D) the outer sections (tex 2850–2853) -/
  Outer : ℕ → Set (𝒜 × Xs)
  hO : ∀ j, MeasurableSet (Outer j)
  hHO : ∀ j, Hc j ⊆ Outer j
  /-- (D) the depths are measurable -/
  hW : ∀ i, Measurable (W i)
  /-- (D) the matching bins at the prescribed integer -/
  ψ : ℕ → ℕ → ℤ → 𝒜 → 𝒲
  hψ : ∀ N j m, Measurable (ψ N j m)
  /-- (D) the late visits -/
  j₀ : ℕ
  /-- (D) the corrected partner row `x'` (Section 8.3), "computed after this draw" (tex 2919) -/
  Φp : ℕ → ℕ → (𝒜 × Xs) × 𝒜 → Xs
  hΦp : ∀ N j, Measurable (Φp N j)
  /-- (G) the countable deck system of transport matrices -/
  𝒯 : Type
  [c𝒯 : Countable 𝒯]
  /-- (G) "`C_1` bounds the inverse section Jacobian times the ratio of the two normalizing
  volumes" -/
  C₁ : ℝ≥0∞
  hC₁ : C₁ ≠ ⊤
  /-- (G) proof of Lemma 8.5 (tex 3224–3255), as in `ChartData.hbranch`, for the constructed
  disintegration -/
  hbranch : ∀ N j m, j₀ ≤ j →
    ∀ᵐ p ∂((outerLaw ρ (ι j) (Outer j)).fst ⊗ₘ
      matchKernel (outerLaw ρ (ι j) (Outer j)).fst (hψ N j m)),
    ∃ (Dom : 𝒯 → Set Xs) (Φb : 𝒯 → Xs → Xs) (Im : 𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E →
        (outerLaw ρ (ι j) (Outer j)).condKernel p.1 (Dom T ∩ Φb T ⁻¹' E) ≤
          C₁ * (outerLaw ρ (ι j) (Outer j)).condKernel p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc j → ∃ T, x ∈ Dom T ∧ Φp N j ((p.1, x), p.2) = Φb T x
  /-- (G) `β(a', x') = log(d b_j')` on the actual partner orbit (tex 3265) -/
  β : ℕ → ℕ → 𝒜 × Xs → ℝ
  hβ : ∀ N j, Measurable (β N j)
  /-- (D) "exceptional partner set of zero section volume" -/
  Nexc : ℕ → ℕ → Set (𝒜 × Xs)
  hNexc : ∀ N j, outerLaw ρ (ι j) (Outer j) (Nexc N j) = 0
  /-- (D) the absolute spaces at the earlier and terminal ends -/
  E₀ : Type
  [nE₀ : NormedAddCommGroup E₀]
  [sE₀ : NormedSpace ℝ E₀]
  E : Type
  [nE : NormedAddCommGroup E]
  [sE : NormedSpace ℝ E]
  /-- **the configuration of Lemma 8.4** at every matched pair of hits at a late visit with a
  non-exceptional partner (`DepthConfig`: G/D/E Cor. 5.9 inputs of the lemma's proof), together
  with the definitions (D) `W_j = -log(d b_j)` (tex 2862: "`W_j = -log D_j`") and
  `β(a', x') = log(d b_j')` (tex 3265) for a common scale `d > 0` -/
  depth : ∀ N j, j₀ ≤ j → ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc j →
    ψ N j (mjOf W Bst (fun i => ι i ⁻¹' Hc i) N j (θ j p.1)) p.2 =
      ψ N j (mjOf W Bst (fun i => ι i ⁻¹' Hc i) N j (θ j p.1)) p.1.1 →
    (p.2, Φp N j p) ∉ Nexc N j →
    ∃ (c : DepthConfig E₀ E) (d : ℝ), 0 < d ∧ W j (θ j p.1) = -Real.log (d * c.b) ∧
      β N j (p.2, Φp N j p) = Real.log (d * c.b')

attribute [instance] ChartInputs.m𝒜 ChartInputs.t𝒜 ChartInputs.p𝒜 ChartInputs.b𝒜 ChartInputs.n𝒜
  ChartInputs.mXs ChartInputs.tXs ChartInputs.pXs ChartInputs.bXs ChartInputs.nXs
  ChartInputs.m𝒲 ChartInputs.s𝒲 ChartInputs.c𝒯 ChartInputs.nE₀ ChartInputs.sE₀ ChartInputs.nE
  ChartInputs.sE

namespace ChartInputs

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ}
  {Bst : ℝ} (I : ChartInputs ρ W Bst)

/-- **The charts of Section 8.1** built from the inputs: the outer disintegration `hdis` is the
disintegration theorem, and the field `hdepth` is **Lemma 8.4** (`DepthConfig`), with
`C₂ = 2 + log 2` ("`|m + log(d b_j')| ≤ 2 + |log(b_j'/b_j)| ≤ C_2`"). -/
noncomputable def toChartData : ChartData ρ W Bst where
  𝒜 := I.𝒜
  Xs := I.Xs
  𝒲 := I.𝒲
  ι := I.ι
  hι := I.hι
  θ := I.θ
  hθm := I.hθm
  Hc := I.Hc
  hHc := I.hHc
  hθ := I.hθ
  hHc_ae := I.hHc_ae
  Outer := I.Outer
  hO := I.hO
  hHO := I.hHO
  L := fun j => (outerLaw ρ (I.ι j) (I.Outer j)).fst
  ℓ := fun j => (outerLaw ρ (I.ι j) (I.Outer j)).condKernel
  hdis := fun j => Measure.disintegrate _ _
  hW := I.hW
  ψ := I.ψ
  hψ := I.hψ
  j₀ := I.j₀
  Φp := I.Φp
  hΦp := I.hΦp
  𝒯 := I.𝒯
  C₁ := I.C₁
  hC₁ := I.hC₁
  hbranch := I.hbranch
  β := I.β
  hβ := I.hβ
  Nexc := I.Nexc
  hNexc := fun N j => by
    rw [Measure.disintegrate]
    exact I.hNexc N j
  C₂ := 2 + Real.log 2
  hdepth := fun N j hj p hp hm hN => by
    obtain ⟨c, d, hd, hWd, hβd⟩ := I.depth N j hj p hp hm hN
    rw [hWd, hβd]
    have := c.abs_depth_add_le hd
    linarith

end ChartInputs

/-! ## Lemma 8.2: the comparison with the history alone, by resampling at a single hit -/

section Resample

variable {X 𝒜 Xs 𝒞 Rc : Type*} [m0 : MeasurableSpace X] [MeasurableSpace 𝒜]
  [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs]

/-- the joint law of the earlier point `(a, z)` on the hit `H = ι⁻¹ Hc` -/
noncomputable def hitLaw (ρ : Measure X) (ι : X → 𝒜 × Xs) (Hc : Set (𝒜 × Xs)) :
    Measure (𝒜 × Xs) :=
  (ρ.restrict (ι ⁻¹' Hc)).map ι

instance (ρ : Measure X) [IsFiniteMeasure ρ] (ι : X → 𝒜 × Xs) (Hc : Set (𝒜 × Xs)) :
    IsFiniteMeasure (hitLaw ρ ι Hc) := by
  unfold hitLaw; infer_instance

/-- **The resampling coupling** of the step "Comparison with the history alone": "On `H_j` keep
the label and replace `z` by an independent uniform `z̃ ∈ I`".  The source `ω` restricted to the
hit, and given it a fresh coordinate `z̃` drawn from the conditional law of the hit coordinate
given the label (the disintegration of the hit law at this single hit). -/
noncomputable def resampleMeasure (ρ : Measure X) [IsFiniteMeasure ρ] {ι : X → 𝒜 × Xs}
    (hι : Measurable ι) (Hc : Set (𝒜 × Xs)) : Measure (X × Xs) :=
  (ρ.restrict (ι ⁻¹' Hc)) ⊗ₘ
    ((hitLaw ρ ι Hc).condKernel.comap (fun ω => (ι ω).1) (measurable_fst.comp hι))

/-- the event `f_j ≠ f̃_j`: the history record of the source differs from that of the
replacement trajectory `θ(a, z̃)` -/
def resampleDiff {R : Type*} (ι : X → 𝒜 × Xs) (θ : 𝒜 × Xs → X) (rec : X → R) :
    Set (X × Xs) :=
  {y | rec y.1 ≠ rec (θ ((ι y.1).1, y.2))}

variable (ρ : Measure X) [IsFiniteMeasure ρ] {ι : X → 𝒜 × Xs} (hι : Measurable ι)
  {Hc : Set (𝒜 × Xs)} (hHc : MeasurableSet Hc)

include hι in
/-- the coupling keeps the law of the earlier point: `(a, z̃)` has the hit law -/
lemma resampleMeasure_map :
    (resampleMeasure ρ hι Hc).map (fun y => ((ι y.1).1, y.2)) = hitLaw ρ ι Hc := by
  set J := hitLaw ρ ι Hc
  have hg : Measurable fun y : X × Xs => ((ι y.1).1, y.2) :=
    (measurable_fst.comp (hι.comp measurable_fst)).prodMk measurable_snd
  have hfst : J.fst = (ρ.restrict (ι ⁻¹' Hc)).map (fun ω => (ι ω).1) := by
    show (hitLaw ρ ι Hc).map Prod.fst = _
    rw [hitLaw, Measure.map_map measurable_fst hι]
    rfl
  ext s hs
  rw [Measure.map_apply hg hs, resampleMeasure, Measure.compProd_apply (hg hs)]
  conv_rhs => rw [← Measure.disintegrate J J.condKernel, Measure.compProd_apply hs, hfst]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hι.fst]
  rfl

include hι hHc in
/-- almost surely, the resampled point is again in the hit region -/
lemma ae_resample_mem : ∀ᵐ y ∂(resampleMeasure ρ hι Hc), ((ι y.1).1, y.2) ∈ Hc := by
  have hg : Measurable fun y : X × Xs => ((ι y.1).1, y.2) :=
    (measurable_fst.comp (hι.comp measurable_fst)).prodMk measurable_snd
  refine ae_of_ae_map hg.aemeasurable ?_
  rw [resampleMeasure_map ρ hι, hitLaw]
  exact (ae_map_iff hι.aemeasurable hHc).2 (ae_restrict_mem (hι hHc))

include hι hHc in
/-- integrals over the replacement trajectory `θ(a, z̃)` are integrals over the hit -/
lemma lintegral_resample_θ {θ : 𝒜 × Xs → X} (hθ : Measurable θ)
    (hθι : ∀ ω ∈ ι ⁻¹' Hc, θ (ι ω) = ω) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ (θ ((ι y.1).1, y.2)) ∂(resampleMeasure ρ hι Hc) =
      ∫⁻ ω in ι ⁻¹' Hc, φ ω ∂ρ := by
  have hg : Measurable fun y : X × Xs => ((ι y.1).1, y.2) :=
    (measurable_fst.comp (hι.comp measurable_fst)).prodMk measurable_snd
  rw [← lintegral_map (f := fun p => φ (θ p)) (hφ.comp hθ) hg, resampleMeasure_map ρ hι,
    hitLaw, lintegral_map (f := fun p => φ (θ p)) (hφ.comp hθ) hι]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (hι hHc)] with ω hω
  rw [hθι ω hω]

omit m0 in
/-- a function measurable for a history sub-σ-algebra generated by a record is constant on the
fibers of the record -/
lemma eq_of_rec_eq {R : Type*} [MeasurableSpace R] {F : MeasurableSpace X} {rec : X → R}
    (hF : F ≤ MeasurableSpace.comap rec inferInstance) {g : X → ℝ≥0∞} (hg : Measurable[F] g)
    {ω ω' : X} (h : rec ω = rec ω') : g ω = g ω' := by
  have hm : MeasurableSet[MeasurableSpace.comap rec inferInstance] (g ⁻¹' {g ω}) :=
    hF _ (hg (measurableSet_singleton _))
  obtain ⟨S, -, hS⟩ := hm
  have h1 : ω ∈ rec ⁻¹' S := by rw [hS]; rfl
  have h2 : ω' ∈ rec ⁻¹' S := by simp only [mem_preimage] at h1 ⊢; rw [← h]; exact h1
  rw [hS] at h2
  exact h2.symm

variable {𝒞 : Type*} [Fintype 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]

omit [Fintype 𝒞] in
include hι in
/-- independence of the resampled cell: integrating `1_{cc(z̃) = c} g(ω)` against the coupling
gives the conditional cell probability times `g` -/
lemma lintegral_resample_cell {cc : Xs → 𝒞} (hcc : Measurable cc) (c : 𝒞) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, (cc ⁻¹' {c}).indicator 1 y.2 * g y.1 ∂(resampleMeasure ρ hι Hc) =
      ∫⁻ ω in ι ⁻¹' Hc, (hitLaw ρ ι Hc).condKernel (ι ω).1 (cc ⁻¹' {c}) * g ω ∂ρ := by
  have hm : MeasurableSet (cc ⁻¹' {c}) := hcc (measurableSet_singleton c)
  have hf : Measurable fun y : X × Xs => (cc ⁻¹' {c}).indicator (1 : Xs → ℝ≥0∞) y.2 * g y.1 :=
    ((measurable_one.indicator hm).comp measurable_snd).mul (hg.comp measurable_fst)
  rw [resampleMeasure, Measure.lintegral_compProd hf]
  refine lintegral_congr fun ω => ?_
  simp only [Kernel.comap_apply]
  rw [lintegral_mul_const _ (measurable_one.indicator hm), lintegral_indicator_one hm]

omit [StandardBorelSpace Xs] [Nonempty Xs] [IsFiniteMeasure ρ] in
include hι in
/-- the label law on the hit -/
lemma hitLaw_fst :
    (hitLaw ρ ι Hc).fst = (ρ.restrict (ι ⁻¹' Hc)).map (fun ω => (ι ω).1) := by
  show (hitLaw ρ ι Hc).map Prod.fst = _
  rw [hitLaw, Measure.map_map measurable_fst hι]
  rfl

include hι hHc in
/-- the core of `historyTV_of_resample`, for test functions that are measurable and constant on
the fibers of the record -/
theorem historyTV_core {θ : 𝒜 × Xs → X} (hθ : Measurable θ)
    (hθι : ∀ ω ∈ ι ⁻¹' Hc, θ (ι ω) = ω) (hιθ : ∀ p ∈ Hc, ι (θ p) = p)
    {C : X → 𝒞} (hC : Measurable C) {cc : Xs → 𝒞} (hcc : Measurable cc)
    (hCcc : ∀ ω ∈ ι ⁻¹' Hc, C ω = cc (ι ω).2)
    (huni : ∀ᵐ a ∂(hitLaw ρ ι Hc).fst, ∀ c, (hitLaw ρ ι Hc).condKernel a (cc ⁻¹' {c}) =
      (Fintype.card 𝒞 : ℝ≥0∞)⁻¹)
    {R : Type*} (rec : X → R) (g : 𝒞 → X → ℝ≥0∞) (hgm : ∀ c, Measurable (g c))
    (hg1 : ∀ c ω, g c ω ≤ 1) (hgrec : ∀ c ω ω', rec ω = rec ω' → g c ω = g c ω') :
    (∑ c, ∫⁻ ω in ι ⁻¹' Hc ∩ C ⁻¹' {c}, g c ω ∂ρ ≤
        (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ ω in ι ⁻¹' Hc, g c ω ∂ρ +
          resampleMeasure ρ hι Hc (resampleDiff ι θ rec)) ∧
    ((Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ ω in ι ⁻¹' Hc, g c ω ∂ρ ≤
        ∑ c, ∫⁻ ω in ι ⁻¹' Hc ∩ C ⁻¹' {c}, g c ω ∂ρ +
          resampleMeasure ρ hι Hc (resampleDiff ι θ rec)) := by
  classical
  set μ := resampleMeasure ρ hι Hc with hμ
  set Ψ : X × Xs → X := fun y => θ ((ι y.1).1, y.2) with hΨdef
  have hΨ : Measurable Ψ :=
    hθ.comp ((measurable_fst.comp (hι.comp measurable_fst)).prodMk measurable_snd)
  set D' := toMeasurable μ (resampleDiff ι θ rec) with hD'
  have hD'm : MeasurableSet D' := measurableSet_toMeasurable _ _
  have hD'μ : μ D' = μ (resampleDiff ι θ rec) := measure_toMeasurable _
  set ind : 𝒞 → Xs → ℝ≥0∞ := fun c => (cc ⁻¹' {c}).indicator 1 with hinddef
  have hind : ∀ c, Measurable (ind c) := fun c =>
    measurable_one.indicator (hcc (measurableSet_singleton c))
  -- (i) the cell masses, computed through the replacement trajectory
  have hA : ∀ c, ∫⁻ ω in ι ⁻¹' Hc ∩ C ⁻¹' {c}, g c ω ∂ρ =
      ∫⁻ y, ind c y.2 * g c (Ψ y) ∂μ := by
    intro c
    have hCc : MeasurableSet (C ⁻¹' {c}) := hC (measurableSet_singleton c)
    calc ∫⁻ ω in ι ⁻¹' Hc ∩ C ⁻¹' {c}, g c ω ∂ρ
        = ∫⁻ ω in ι ⁻¹' Hc, (C ⁻¹' {c}).indicator (g c) ω ∂ρ := by
          rw [lintegral_indicator hCc, Measure.restrict_restrict hCc, inter_comm]
      _ = ∫⁻ y, (C ⁻¹' {c}).indicator (g c) (Ψ y) ∂μ :=
          (lintegral_resample_θ ρ hι hHc hθ hθι ((hgm c).indicator hCc)).symm
      _ = ∫⁻ y, ind c y.2 * g c (Ψ y) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_resample_mem ρ hι hHc] with y hy
          have h1 : ι (Ψ y) = ((ι y.1).1, y.2) := hιθ _ hy
          have hΨH : Ψ y ∈ ι ⁻¹' Hc := by
            show ι (Ψ y) ∈ Hc
            rw [h1]; exact hy
          have hC' : C (Ψ y) = cc y.2 := by rw [hCcc _ hΨH, h1]
          by_cases hc : cc y.2 = c
          · simp [hinddef, indicator, hC', hc]
          · simp [hinddef, indicator, hC', hc]
  -- (ii) independence of the resampled cell
  have hB : ∀ c, ∫⁻ y, ind c y.2 * g c y.1 ∂μ =
      (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∫⁻ ω in ι ⁻¹' Hc, g c ω ∂ρ := by
    intro c
    rw [hμ, lintegral_resample_cell ρ hι hcc c (hgm c), ← lintegral_const_mul _ (hgm c)]
    refine lintegral_congr_ae ?_
    have h := ae_of_ae_map (hι.fst).aemeasurable (hitLaw_fst ρ hι (Hc := Hc) ▸ huni)
    filter_upwards [h] with ω hω
    rw [hω c]
  -- (iii) off the event `f_j ≠ f̃_j` the test functions agree
  have hpt : ∀ c y, ind c y.2 * g c (Ψ y) ≤ ind c y.2 * g c y.1 + ind c y.2 * D'.indicator 1 y ∧
      ind c y.2 * g c y.1 ≤ ind c y.2 * g c (Ψ y) + ind c y.2 * D'.indicator 1 y := by
    intro c y
    by_cases hy : y ∈ D'
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      exact ⟨le_add_left (mul_le_of_le_one_right' (hg1 c _)),
        le_add_left (mul_le_of_le_one_right' (hg1 c _))⟩
    · have hy' : y ∉ resampleDiff ι θ rec := fun h => hy (subset_toMeasurable μ _ h)
      simp only [resampleDiff, mem_ofPred_eq, not_not] at hy'
      rw [hgrec c _ _ hy']
      exact ⟨le_self_add, le_self_add⟩
  -- (iv) the error terms add up to the mass of the event
  have hsumD : ∑ c, ∫⁻ y, ind c y.2 * D'.indicator 1 y ∂μ = μ (resampleDiff ι θ rec) := by
    rw [← lintegral_finsetSum (f := fun c (y : X × Xs) => ind c y.2 * D'.indicator 1 y) _
      fun c _ => ((hind c).comp measurable_snd).mul (measurable_one.indicator hD'm)]
    have : ∀ y : X × Xs, ∑ c, ind c y.2 * D'.indicator 1 y = D'.indicator 1 y := by
      intro y
      rw [← Finset.sum_mul, Finset.sum_eq_single (cc y.2)]
      · simp [hinddef, indicator]
      · intro b _ hb
        simp [hinddef, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [this]
    rw [lintegral_indicator_one hD'm, hD'μ]
  have hm1 : ∀ c, Measurable fun y : X × Xs => ind c y.2 * g c (Ψ y) := fun c =>
    ((hind c).comp measurable_snd).mul ((hgm c).comp hΨ)
  have hm2 : ∀ c, Measurable fun y : X × Xs => ind c y.2 * g c y.1 := fun c =>
    ((hind c).comp measurable_snd).mul ((hgm c).comp measurable_fst)
  have hm3 : ∀ c, Measurable fun y : X × Xs => ind c y.2 * D'.indicator 1 y := fun c =>
    ((hind c).comp measurable_snd).mul (measurable_one.indicator hD'm)
  constructor
  · calc ∑ c, ∫⁻ ω in ι ⁻¹' Hc ∩ C ⁻¹' {c}, g c ω ∂ρ
        = ∑ c, ∫⁻ y, ind c y.2 * g c (Ψ y) ∂μ := Finset.sum_congr rfl fun c _ => hA c
      _ ≤ ∑ c, (∫⁻ y, ind c y.2 * g c y.1 ∂μ + ∫⁻ y, ind c y.2 * D'.indicator 1 y ∂μ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← lintegral_add_right _ (hm3 c)]
          exact lintegral_mono fun y => (hpt c y).1
      _ = (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ ω in ι ⁻¹' Hc, g c ω ∂ρ +
            μ (resampleDiff ι θ rec) := by
          rw [Finset.sum_add_distrib, hsumD, Finset.mul_sum]
          simp_rw [hB]
  · calc (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ ω in ι ⁻¹' Hc, g c ω ∂ρ
        = ∑ c, ∫⁻ y, ind c y.2 * g c y.1 ∂μ := by
          rw [Finset.mul_sum]; simp_rw [hB]
      _ ≤ ∑ c, (∫⁻ y, ind c y.2 * g c (Ψ y) ∂μ + ∫⁻ y, ind c y.2 * D'.indicator 1 y ∂μ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← lintegral_add_right _ (hm3 c)]
          exact lintegral_mono fun y => (hpt c y).2
      _ = ∑ c, ∫⁻ ω in ι ⁻¹' Hc ∩ C ⁻¹' {c}, g c ω ∂ρ + μ (resampleDiff ι θ rec) := by
          rw [Finset.sum_add_distrib, hsumD]
          simp_rw [hA]

include hι hHc in
/-- **Lemma 8.2, step "Comparison with the history alone", as a theorem.**  Paper (tex
3005–3016): "Represent a history by its record `f_j` in a standard Borel space.  On `H_j` keep the
label and replace `z` by an independent uniform `z̃ ∈ I`.  Transport this new earlier point
forward to time zero, and compute its whole history `f̃_j` afresh.  The two trajectories are
exchangeable for the restricted measure.  This follows by disintegration at this single hit ...
The cell `C̃_j` is independent of the original trajectory under the normalized hit distribution.
Hence `‖𝓛_{H_j}(C_j, f_j) - Unif_N ⊗ 𝓛_{H_j}(f_j)‖_TV ≤ Pr(H_j, f_j ≠ f̃_j)`."

The coupling is `resampleMeasure` (the hit, and an independent coordinate drawn from the
disintegration `Measure.condKernel` of the hit law at the label), the replacement trajectory is
`θ(a, z̃)`, and the conclusion is `HistoryTV` with error the mass of the event `f_j ≠ f̃_j`
(`resampleDiff`).  Hypotheses:
* `ι`, `θ`, `hθι`, `hιθ` (D): coordinates `ω = (a, x)` of a source at the hit and the transport
  back ("At a source `ω = (a,x)` the trajectory, hence its history, is determined by transport to
  time zero", tex 2910–2911);
* `C`, `cc`, `hCcc` (D): "Subdivide `I` into `N^p` equal cubes and call the cell at a hit `C_j`"
  (tex 2985): the cell is a function of the hit coordinate;
* `huni` (G): given the label, the hit coordinate is uniform on the equal cells ("replace `z` by
  an independent uniform `z̃ ∈ I`": flat section volume on the cube `I`);
* `rec`, `hFrec`, `hFle` (D): "Represent a history by its record `f_j`": the history σ-algebra is
  generated by (part of) the record. -/
theorem historyTV_of_resample {θ : 𝒜 × Xs → X} (hθ : Measurable θ)
    (hθι : ∀ ω ∈ ι ⁻¹' Hc, θ (ι ω) = ω) (hιθ : ∀ p ∈ Hc, ι (θ p) = p)
    {C : X → 𝒞} (hC : Measurable C) {cc : Xs → 𝒞} (hcc : Measurable cc)
    (hCcc : ∀ ω ∈ ι ⁻¹' Hc, C ω = cc (ι ω).2)
    (huni : ∀ᵐ a ∂(hitLaw ρ ι Hc).fst, ∀ c, (hitLaw ρ ι Hc).condKernel a (cc ⁻¹' {c}) =
      (Fintype.card 𝒞 : ℝ≥0∞)⁻¹)
    {R : Type*} [MeasurableSpace R] (rec : X → R) {ε : ℝ≥0∞}
    (hε : resampleMeasure ρ hι Hc (resampleDiff ι θ rec) ≤ ε) (F : MeasurableSpace X)
    (hFrec : F ≤ MeasurableSpace.comap rec inferInstance) (hFle : F ≤ m0) :
    HistoryTV F ρ (ι ⁻¹' Hc) C ε := by
  intro g hgF hg1
  have h1 : ∀ c, Measurable[m0] (g c) := fun c => (hgF c).mono hFle le_rfl
  have h2 : ∀ c ω ω', rec ω = rec ω' → g c ω = g c ω' := fun c _ _ h =>
    eq_of_rec_eq hFrec (hgF c) h
  clear hgF hFrec hFle
  clear F
  obtain ⟨k1, k2⟩ := historyTV_core ρ hι hHc hθ hθι hιθ hC hcc hCcc huni rec g h1 hg1 h2
  exact ⟨k1.trans (add_le_add le_rfl hε), k2.trans (add_le_add le_rfl hε)⟩

end Resample

/-! ## Lemma 8.7: the support step -/

section Support

variable {Ω 𝒞 𝒲 : Type*} [MeasurableSpace Ω] [Fintype 𝒞] [MeasurableSpace 𝒞]
  [MeasurableSingletonClass 𝒞] [MeasurableSpace 𝒲]

/-- **The support step of Lemma 8.7.**  Paper (tex 3316–3318): "For almost every `v` the
conditional probability measure is supported on the actual fiber, by countable separation of the
data space.  Each cell in `I(v)` then has an actual witness."  Here `I(v)` is the set of cells of
positive conditional density (`condDens`): for almost every data value `w`, every such cell has
an actual failing source-partner pair `q` with `W q = w` in that cell (in a prescribed conull set
`G0`, e.g. the hits).

Hypothesis `hnm` (D): the set of data values with a witness in the cell is measurable for the
completed law of the data.  This is the measurability of the image of a Borel set under a Borel
map into a standard Borel space (Lusin–Souslin: analytic sets are universally measurable), the
content of "by countable separation of the data space"; that theorem is not in this Mathlib. -/
theorem ae_witness_of_condDens_pos (μ : Measure Ω) [IsFiniteMeasure μ] {C : Ω → 𝒞}
    (hC : Measurable C) {W : Ω → 𝒲} (hW : Measurable W) {F : Set Ω} (hF : MeasurableSet F)
    (G0 : Set Ω) (hG0 : μ G0ᶜ = 0)
    (hnm : ∀ c, NullMeasurableSet (W '' (F ∩ G0 ∩ C ⁻¹' {c})) (μ.map W)) :
    ∀ᵐ w ∂(μ.map W), ∀ c, 0 < condDens μ C W F c w → ∃ q ∈ F ∩ G0, C q = c ∧ W q = w := by
  rw [ae_all_iff]
  intro c
  set lam := μ.map W with hlam
  set S := W '' (F ∩ G0 ∩ C ⁻¹' {c}) with hS
  have hFc : MeasurableSet (F ∩ C ⁻¹' {c}) := hF.inter (hC (measurableSet_singleton c))
  set ν := (μ.restrict (F ∩ C ⁻¹' {c})).map W with hν
  have hνle : ν ≤ lam := Measure.map_mono Measure.restrict_le_self hW
  have hac : ν ≪ lam := Measure.absolutelyContinuous_of_le hνle
  obtain ⟨T, hTS, hTm, hTae⟩ := (hnm c).exists_measurable_subset_ae_eq
  -- the failures in the cell avoid `Tᶜ` up to a null set
  have hST : lam (S \ T) = 0 := by
    have h := (ae_eq_set.1 hTae).2
    exact h
  have hνT : ν Tᶜ = 0 := by
    rw [hν, Measure.map_apply hW hTm.compl, Measure.restrict_apply (hW hTm.compl)]
    set N0 := toMeasurable lam (S \ T)
    have hN0 : lam N0 = 0 := by rw [measure_toMeasurable]; exact hST
    have hsub : W ⁻¹' Tᶜ ∩ (F ∩ C ⁻¹' {c}) ⊆ G0ᶜ ∪ W ⁻¹' N0 := by
      intro q ⟨hqT, hqF, hqc⟩
      by_cases hq : q ∈ G0
      · right
        refine subset_toMeasurable lam (S \ T) ⟨⟨q, ⟨⟨hqF, hq⟩, hqc⟩, rfl⟩, hqT⟩
      · left; exact hq
    refine measure_mono_null hsub (measure_union_null hG0 ?_)
    rw [← Measure.map_apply hW (measurableSet_toMeasurable _ _)]
    exact hN0
  -- the density vanishes almost everywhere off `T`
  have hf : ∀ᵐ w ∂lam, w ∈ Tᶜ → condDens μ C W F c w = 0 := by
    have hm : Measurable (condDens μ C W F c) := Measure.measurable_rnDeriv _ _
    rw [← setLIntegral_eq_zero_iff hTm.compl hm]
    have e : ∫⁻ w in Tᶜ, condDens μ C W F c w ∂lam = ν Tᶜ := by
      rw [← withDensity_apply _ hTm.compl]
      unfold condDens
      rw [Measure.withDensity_rnDeriv_eq _ _ hac]
    rw [e, hνT]
  filter_upwards [hf] with w hw hpos
  by_cases hwT : w ∈ T
  · obtain ⟨q, ⟨⟨hqF, hqG⟩, hqc⟩, hqw⟩ := hTS hwT
    exact ⟨q, ⟨hqF, hqG⟩, hqc, hqw⟩
  · exact absurd (hw hwT) hpos.ne'

end Support

/-! ## The forecasts (Section 8.4), with the support step proved and the row test added -/

/-- the graph-test alternative: exactly the hypotheses of `graph_test_cells_le` (Lemma 8.8, step
"Testing the graph increments") for the cells `A` of one alternative -/
def GraphAlt {Λ : Type*} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] {p N : ℕ}
    (σ κg θg δg ηg hg : ℝ) (A : Finset (Fin (p + 1) → Fin N)) : Prop :=
  ∃ (b₀ : Λ) (b : Fin (p + 1) → Λ),
    (σ ≤ ‖b₀‖ ∨ ∃ i, σ ≤ ‖b i‖) ∧ ∀ x ∈ remSet A b₀ b κg, ∃ T : ℝ → Λ →L[ℝ] Λ,
      (∀ v w : Λ, ‖v‖ + ‖w‖ = 1 →
        volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖T σ' (v + σ' • w)‖ < θg} ≤
          ENNReal.ofReal δg) ∧
      ∀ s ∈ Icc (-hg) hg, x + s • Pi.single 0 1 ∈ remSet A b₀ b κg →
        ‖T (s / hg) (affineCube b₀ b (x + s • Pi.single 0 1))‖ ≤ ηg

/-- the row-test alternative at `k = 2n` (step "Testing the second row at `k = 2n`" of
Lemma 8.8): exactly the hypotheses of `row_test_cells_le` for the cells `A` of one ball, together
with (D, order of choices: "`O_τ(ζ + N⁻¹)`", `ζ` small and `N` large) the bound `sR` for the
resulting proportion -/
def RowAlt (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] {p N : ℕ} (sR : ℝ)
    (A : Finset (Fin p → Fin N)) : Prop :=
  ∃ (Ω : V →L[ℝ] V →L[ℝ] ℝ) (Dp S : Submodule ℝ V) (y y' u e x₀ : V) (w : Fin p → V)
    (κ τ δ Cb r ζ : ℝ), y ∈ Dp ∧ u ∈ Dp ∧ y' = u + e ∧ 0 ≤ κ ∧ ‖e‖ ≤ δ ∧
    (∀ v ∈ Dp, ∃ x ∈ Dp, ‖x‖ ≤ 1 ∧ κ * infDist v (S : Set V) ≤ |Ω x v|) ∧
    τ ≤ infDist y' ((Submodule.span ℝ {y} ⊔ S : Submodule ℝ V) : Set V) ∧ 0 < Cb ∧
    (∀ x ∈ Dp, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (a : Fin p → ℝ),
      x = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb) ∧
    0 < κ * (τ - δ) - ‖Ω‖ * δ ∧ 0 ≤ ζ ∧ ζ ≤ 1 ∧
    (∀ c ∈ A, ∃ t ∈ gridCell N c, Ω (x₀ + ∑ i, t i • w i) y = 1 ∧
      0 < Ω (x₀ + ∑ i, t i • w i) y' ∧ |-Real.log (Ω (x₀ + ∑ i, t i • w i) y') - r| ≤ ζ) ∧
    (4 * (p : ℝ) + 4) * (2 * Real.exp (-r) * ζ +
        (∑ i, ‖Ω (w i) y' - Real.exp (-r) * Ω (w i) y‖) / N) /
      ((κ * (τ - δ) - ‖Ω‖ * δ) / Cb) ≤ sR

/-- **Lemma 8.8 for one alternative of either kind**: the proportion of the cells of a graph
alternative is at most `(4(p+1)+4)κ/σ + m h δ`, that of a row alternative at most `sR`. -/
theorem card_div_le_of_alt {Λ V : Type*} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p N : ℕ} (hN : 0 < N)
    {σ κg θg δg ηg hg : ℝ} (hσ : 0 < σ) (hκg : 0 < κg) (hhg : 0 < hg) (mg : ℕ)
    (hmg : 1 ≤ mg * hg) (hηg : ηg < κg * θg) {sR : ℝ} (A : Finset (Fin (p + 1) → Fin N))
    (hA : GraphAlt (Λ := Λ) σ κg θg δg ηg hg A ∨ RowAlt V sR A) :
    (A.card : ℝ≥0∞) / (Fintype.card (Fin (p + 1) → Fin N) : ℝ≥0∞) ≤
      max (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * κg / σ) + mg * ENNReal.ofReal (hg * δg))
        (ENNReal.ofReal sR) := by
  rcases hA with ⟨b₀, b, hbig, htest⟩ | ⟨Ω, Dp, S, y, y', u, e, x₀, w, κ, τ, δ, Cb, r, ζ, hy, hu,
    hy', hκ, he, hnd, hfail, hCb, hbasis, hσr, hζ0, hζ1, hAw, hsR⟩
  · exact (graph_test_cells_le hN b₀ b hσ hκg hbig hhg mg hmg hηg A htest).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    exact (row_test_cells_le Ω Dp S y y' u e hy hu hy' hκ he hnd hfail hN x₀ w hCb hbasis hσr
      hζ0 hζ1 A hAw).trans (ENNReal.ofReal_le_ofReal hsR)

/-! ## Remark 9.5: the graph frame -/

section GraphFrame

open Matrix

variable {d m : ℕ}

private lemma eucl_sq₂ (v : Fin d → ℝ) : eucl v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg' v)

private lemma eucl_le_of_dot_le {u v : Fin d → ℝ} (h : u ⬝ᵥ u ≤ v ⬝ᵥ v) : eucl u ≤ eucl v :=
  Real.sqrt_le_sqrt h

/-- the orthogonal-projection residual `u - P Pᵀ u` is orthogonal to the range of an orthonormal
frame `P` and realizes the distance to it -/
private lemma eucl_resid_le_distTo (P : Matrix (Fin d) (Fin m) ℝ) (hP : Pᵀ * P = 1)
    (u : Fin d → ℝ) :
    eucl (u - P *ᵥ (Pᵀ *ᵥ u)) ≤ distTo (LinearMap.range P.mulVecLin) u := by
  have hPt : ∀ s, Pᵀ *ᵥ (P *ᵥ s) = s := fun s => by rw [mulVec_mulVec, hP, one_mulVec]
  set a := u - P *ᵥ (Pᵀ *ᵥ u) with ha
  have hPa : Pᵀ *ᵥ a = 0 := by rw [ha, mulVec_sub, hPt, sub_self]
  have horth : ∀ s, a ⬝ᵥ (P *ᵥ s) = 0 := fun s => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPa, zero_dotProduct]
  refine le_distTo fun e he => ?_
  obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 he
  rw [mulVecLin_apply]
  have e1 : u - P *ᵥ t = a + P *ᵥ (Pᵀ *ᵥ u - t) := by
    rw [ha, mulVec_sub]; abel
  rw [e1]
  refine eucl_le_of_dot_le ?_
  have h2 : (P *ᵥ (Pᵀ *ᵥ u - t)) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact horth _
  rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, h2]
  have h3 : 0 ≤ (P *ᵥ (Pᵀ *ᵥ u - t)) ⬝ᵥ (P *ᵥ (Pᵀ *ᵥ u - t)) := dotProduct_self_nonneg' _
  linarith

/-- **The graph frame of Remark 9.5.**  If every vector of the plane `R` (orthonormal frame `Q`)
is within relative distance `g < 1` of the plane `D_i` (orthonormal frame `P`) — the gap bound
"The two graph cells give `gap(D_i, R) ≪ cD_j + c_r d`" of Lemma 8.8 through success — then `R`
is the graph over `D_i` of a map of norm at most `g / (1 - g)` into `D_i^⊥`: there are `N`, `G`
with `Pᵀ N = 0`, `P + N = Q G` and `‖N w‖ ≤ (g/(1-g)) ‖w‖`.  These are the data `P_i`, `N_i`,
`G`, `η` of `ChartGrid.PlaneInput` ("`R` is the graph over the plane `R_i` of a map of norm `≤ η`
into `R_i^⊥`").  The proof: `G = (PᵀQ)⁻¹` (invertible since a vector of `R` orthogonal to `D_i`
would be at relative distance one from it), `N = Q G - P`. -/
theorem exists_graph_frame (P Q : Matrix (Fin d) (Fin m) ℝ) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hnear : ∀ w : Fin m → ℝ,
      distTo (LinearMap.range P.mulVecLin) (Q *ᵥ w) ≤ g * eucl (Q *ᵥ w)) :
    ∃ (Nf : Matrix (Fin d) (Fin m) ℝ) (Gm : Matrix (Fin m) (Fin m) ℝ),
      Pᵀ * Nf = 0 ∧ P + Nf = Q * Gm ∧
        ∀ w : Fin m → ℝ, Nf *ᵥ w ⬝ᵥ Nf *ᵥ w ≤ (g / (1 - g)) ^ 2 * (w ⬝ᵥ w) := by
  have hPt : ∀ s, Pᵀ *ᵥ (P *ᵥ s) = s := fun s => by rw [mulVec_mulVec, hP, one_mulVec]
  set M : Matrix (Fin m) (Fin m) ℝ := Pᵀ * Q with hM
  -- `M = PᵀQ` is injective
  have hinj : Function.Injective M.mulVec := by
    intro x y hxy
    have hx0 : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    set u := Q *ᵥ (x - y) with hu
    have hPu : Pᵀ *ᵥ u = 0 := by rw [hu, mulVec_mulVec, ← hM, hx0]
    have h1 := (eucl_resid_le_distTo P hP u).trans (hnear (x - y))
    rw [← hu, hPu, mulVec_zero, sub_zero] at h1
    have h2 : eucl u = 0 := by
      have := eucl_nonneg u
      nlinarith
    have h3 : u = 0 := by
      have h4 : u ⬝ᵥ u = 0 := by rw [← eucl_sq₂, h2]; ring
      exact dotProduct_self_eq_zero.1 h4
    have h5 : x - y = Qᵀ *ᵥ u := by rw [hu, mulVec_mulVec, hQ, one_mulVec]
    rw [h3, mulVec_zero] at h5
    exact sub_eq_zero.1 h5
  have hU : IsUnit M := mulVec_injective_iff_isUnit.1 hinj
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hU
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M hdet
  refine ⟨Q * M⁻¹ - P, M⁻¹, ?_, by abel, fun w => ?_⟩
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hM, hMM, hP, sub_self]
  · set u := Q *ᵥ (M⁻¹ *ᵥ w) with hu
    have hPu : Pᵀ *ᵥ u = w := by
      rw [hu, mulVec_mulVec, ← hM, mulVec_mulVec, hMM, one_mulVec]
    have hNw : (Q * M⁻¹ - P) *ᵥ w = u - P *ᵥ (Pᵀ *ᵥ u) := by
      rw [hPu, sub_mulVec, hu, mulVec_mulVec]
    rw [hNw]
    set a := u - P *ᵥ (Pᵀ *ᵥ u) with ha
    have h1 : eucl a ≤ g * eucl u := (eucl_resid_le_distTo P hP u).trans (hnear _)
    have hPw : eucl (P *ᵥ w) = eucl w := by
      unfold eucl
      congr 1
      rw [dotProduct_mulVec, ← mulVec_transpose, hPt]
    have h2 : eucl u ≤ eucl w + eucl a := by
      have e : u = P *ᵥ w + a := by rw [ha, hPu]; abel
      rw [e, ← hPw]
      exact eucl_add_le _ _
    have h3 : eucl a ≤ g / (1 - g) * eucl w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have := eucl_nonneg a
      nlinarith
    have ha0 := eucl_nonneg a
    have hq0 : 0 ≤ g / (1 - g) * eucl w := ha0.trans h3
    rw [← eucl_sq₂, ← eucl_sq₂]
    calc eucl a ^ 2 ≤ (g / (1 - g) * eucl w) ^ 2 := pow_le_pow_left₀ ha0 h3 2
      _ = (g / (1 - g)) ^ 2 * eucl w ^ 2 := by ring

end GraphFrame

/-! ## Lemma 9.2, Lemma 9.6 and Remark 9.5 inputs of the chart grid -/

section GridInputs

open ExperimentCore DiscreteAssembly DiscreteLoss Matrix

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The incidence data of Lemma 9.2** at one experiment index `N`: exactly the hypotheses of
`ExperimentCore.hinc_of_incidence` (whose bound is `Incidence.incidence_ae`, Lemma 9.2 proved
abstractly), with the quotes and classification given there: sections `Sec a` with normal covector
`l a` (D), prescribed linear maps `M a T` with Jacobians `κ a T` (G), bounded terminal regions `U`
(G), retained-hit sets `H` (D), growth of the Jacobians `hgrowth` ("the Jacobian on `F` contracts
at the rate `Λ`"), conditional outer-label measures `L` (D), the comparison `hrep` (G/D, tex
3661–3666: "integrate first over the earlier section at a fixed plaque label"), and the order of
choices `hI`, `hCinc` (D). -/
structure IncInputs (S : Skeleton K p₀) (N : ℕ) (I γ : ℝ) where
  E : Type
  [nE : NormedAddCommGroup E]
  [sE : NormedSpace ℝ E]
  [mE : MeasurableSpace E]
  [bE : BorelSpace E]
  [fE : FiniteDimensional ℝ E]
  E' : Type
  [nE' : NormedAddCommGroup E']
  [sE' : NormedSpace ℝ E']
  [mE' : MeasurableSpace E']
  [bE' : BorelSpace E']
  [fE' : FiniteDimensional ℝ E']
  𝒜 : Type
  [m𝒜 : MeasurableSpace 𝒜]
  μ : Measure E
  μ' : Measure E'
  [hμ' : μ'.IsAddHaarMeasure]
  l : 𝒜 → E →L[ℝ] ℝ
  Sec : 𝒜 → Set E
  hSecm : ∀ a, MeasurableSet (Sec a)
  hSec : ∀ a, ∀ x ∈ Sec a, l a x = 1
  cn : 𝒜 → ℝ≥0∞
  c : ℝ≥0∞
  hc : ∀ a, cn a ≤ c
  M : 𝒜 → S.𝒯 → E ≃L[ℝ] E'
  κ : 𝒜 → S.𝒯 → ℝ≥0∞
  hκ : ∀ a t, μ.map (M a t) = κ a t • μ'
  l' : 𝒜 → S.𝒯 → ℕ → E' →L[ℝ] ℝ
  hll : ∀ a t j x, l' a t j (M a t x) = Real.exp (-(j : ℝ)) * l a x
  U : 𝒜 → S.𝒯 → ℕ → Set E'
  hUm : ∀ a t j, MeasurableSet (U a t j)
  V : ℝ≥0∞
  hUV : ∀ a t j, sectionMeasure μ' (l' a t j) (U a t j) ≤ V
  H : 𝒜 → S.𝒯 → ℕ → Set E
  hH : ∀ a t j, H a t j ⊆ Sec a ∩ {x | (Real.exp (-(j : ℝ)))⁻¹ • M a t x ∈ U a t j}
  C₁ : ℝ
  Λ : ℝ
  ε : ℝ
  hC₁ : 0 ≤ C₁
  hgrowth : ∀ a t j, (H a t j).Nonempty → κ a t ≤ ENNReal.ofReal (C₁ * Real.exp (-((Λ - ε) * j)))
  L : S.Ξ → Measure 𝒜
  hL : ∀ᵐ ζ ∂S.P, L ζ univ ≤ 1
  hrep : ∀ (T : S.𝒯) (j : ℕ), ∀ᵐ ζ ∂S.P, S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
    ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a T j) ∂(L ζ)
  hI : I - γ ≤ (Module.finrank ℝ E' : ℝ) + Λ - ε
  hCinc : c * V * ENNReal.ofReal C₁ ≤ ENNReal.ofReal K.Cinc

attribute [instance] IncInputs.nE IncInputs.sE IncInputs.mE IncInputs.bE IncInputs.fE
  IncInputs.nE' IncInputs.sE' IncInputs.mE' IncInputs.bE' IncInputs.fE' IncInputs.m𝒜
  IncInputs.hμ'

/-- **The field `hinc` (Lemma 9.2)** from the incidence data (`hinc_of_incidence`) -/
theorem IncInputs.hinc {S : Skeleton K p₀} {N : ℕ} {I γ : ℝ} (D : IncInputs S N I γ) :
    ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j))) :=
  hinc_of_incidence S N D.μ D.μ' D.l D.Sec D.hSecm D.hSec D.cn D.hc D.M D.κ D.hκ D.l' D.hll D.U
    D.hUm D.hUV D.H D.hH D.hC₁ D.hgrowth D.L D.hL D.hrep D.hI D.hCinc

/-- **The plane data of Lemma 9.4 at the ordinary steps** (tex 3779–3800), from which
`ChartGrid.PlaneInput` is derived (`planeInput_of_planeData`): for a finite list of candidates
with distinct matrices successful with one partner,
* a reference frame `Q` and point `b = y_0` (D: "choose one source as reference, with `b = y_0`
  and `R = D_0`");
* the row forecast through success (Lemma 8.8: "restrict to late visits where this bound is at most
  `ρ_b e^{-4h}`");
* at each candidate, an orthonormal frame `P_i` of `D_i` with the gap bound `gap(D_i, R) ≤ g < 1`
  (Lemma 8.8 through success: "The two graph cells give `gap(D_i,R) ≪ cD_j + c_r d`"), the chart
  norm bounds `a`, `b` of `A_i` (G), the smallness `a b g/(1-g) ≤ 1` at late visits (G/D), and the
  Jacobian at good blocks ("Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good blocks, using the
  backward estimates"). The graph representation of `R` over `D_i` (Remark 9.5) is **proved**
  (`exists_graph_frame`). -/
def PlaneData (S : Skeleton K p₀) (h : ℕ) (lamJ γ : ℝ) : Prop :=
  ∀ N ζ j m (T : Finset S.X),
    (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    Set.InjOn (fun ω => S.A (S.out N j (j + h) ω)) T →
    ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (T.Nonempty → ∃ ω₀ ∈ T, b = S.y N j ω₀) ∧
        ∀ ω ∈ T,
          (∃ w : Fin K.m → ℝ, nsq (b + Q *ᵥ w - S.y N j ω) ≤
            (K.C₀ * K.ρb * Real.exp (-(4 * h))) ^ 2) ∧
          ∃ (Pi : Matrix (Fin K.d) (Fin K.m) ℝ) (g an bn : ℝ), Pi.transpose * Pi = 1 ∧
            0 ≤ g ∧ g < 1 ∧
            (∀ w : Fin K.m → ℝ,
              distTo (LinearMap.range Pi.mulVecLin) (Q *ᵥ w) ≤ g * eucl (Q *ᵥ w)) ∧
            0 ≤ an ∧ 0 ≤ bn ∧
            (∀ v : Fin K.d → ℝ, nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ an ^ 2 * nsq v) ∧
            (∀ v : Fin K.d → ℝ, nsq v ≤ bn ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)) ∧
            an * bn * (g / (1 - g)) ≤ 1 ∧
            Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pi)) ≤
              K.KJ * Real.exp ((-lamJ + γ) * h)

/-- **`ChartGrid.PlaneInput` from the plane data** (Remark 9.5: the graph frame
`exists_graph_frame`, with `η = g / (1 - g)`) -/
theorem planeInput_of_planeData {S : Skeleton K p₀} {h : ℕ} {lamJ γ : ℝ}
    (hD : PlaneData S h lamJ γ) : ChartGrid.PlaneInput (S := S) (h := h) lamJ γ := by
  intro N ζ j m T hT hinj
  filter_upwards [hD N ζ j m T hT hinj] with a ha hsuc
  obtain ⟨Q, b, hQ, hb, hω⟩ := ha hsuc
  refine ⟨Q, b, hQ, hb, fun ω hωT => ?_⟩
  obtain ⟨hrow, Pi, g, an, bn, hPi, hg0, hg1, hnear, han, hbn, hA, hAi, hsm, hjac⟩ := hω ω hωT
  obtain ⟨Nf, Gm, h1, h2, h3⟩ := exists_graph_frame Pi Q hPi hQ hg0 hg1 hnear
  exact ⟨hrow, Pi, Nf, Gm, an, bn, g / (1 - g), hPi, h1, han, hbn,
    div_nonneg hg0 (by linarith), hA, hAi, h3, hsm, h2, hjac⟩

end GridInputs

/-! ## Proposition 9.8: the discrete experiment from the inputs -/

section Experiment

open ExperimentCore DiscreteAssembly DiscreteLoss

variable {X : Type} [mX : MeasurableSpace X] {ρ : Measure X} {W : ℕ → X → ℝ} {Bst : ℝ}

instance (ρ : Measure X) [IsFiniteMeasure ρ] (CI : ChartInputs ρ W Bst) :
    Nonempty CI.toChartData.Xs := CI.nXs

end Experiment

end StratumDisc

end RationalBilliards
