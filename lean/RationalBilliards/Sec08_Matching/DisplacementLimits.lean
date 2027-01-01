/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ParameterRange
import RationalBilliards.Sec08_Matching.ExceptionalPairs

/-!
# The displacement model from witnesses at terminal centres (limits at late times)

Paper, Lemma 8.8, tex 3353–3466.  `Disc38Repair.AltModelSE` is the model of the bounded list of
displacements.  Here it is constructed (`WitnessIn.toModel`) from data on **finite** witnesses:

* a compact family `Tc` of terminal centres ("Take a compact subset inside the graph of true
  conditional versions on the retained set of centers", tex 3359–3364) whose rays are nonzero,
  depend
  continuously on the point (vaguely) and have the common identity neighbourhood of the retention;
* for each datum `d` two rays `θ₁ d, θ₂ d` (functions of `V_j`, tex 3368–3374); a witness is a pair
  of terminal centres with parameters `(ξ, γ₁, γ₂, c_S)` in a compact box, and (8.scales) holds **at
  each witness**: `Θ_i = 𝒟_{γ_i} θ_i` as rays (tex 3383–3396);
* the flat geometry at limits of witnesses with errors tending to zero (`TermGeom`, tex 3415–3442).

The times of the witnesses may tend to infinity: the limit of the rays `θ_i(d_n)` is not assumed to
belong to a datum.  That the scales persist at the limit is proved (`rayRel_of_tendsto`: "by
compactness and continuity of push-forward", tex 3358–3359): the rays of a datum agree across its
witnesses ("because `V_j` agrees", tex 3464–3465), so all that is used of a datum is one witness.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology CompactlySupported

namespace RationalBilliards
namespace Sat8Limit

open StageTestsV4 StageForecastV3 DiscreteBuilder21 DiscreteBuilder23 WitnessLimits Meas77
  StageChartsV2 Disc38Repair Sat8OrigLimit

section Rays

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **push-forward is continuous**: if `μ_k → μ₀` vaguely and `p_k → p₀` in `𝒢`, then
`∫ f ∘ p_k dμ_k → ∫ f ∘ p₀ dμ₀` for compactly supported `f` -/
theorem tendsto_integral_gAct {μ : ℕ → Measure (ℝ × ℝ × Q)} {μ₀ : Measure (ℝ × ℝ × Q)}
    [∀ k, IsFiniteMeasureOnCompacts (μ k)] [IsFiniteMeasureOnCompacts μ₀]
    (hμ : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Tendsto (fun k => ∫ x, f x ∂(μ k)) atTop (𝓝 (∫ x, f x ∂μ₀)))
    {p : ℕ → ℝ × ℝ × ℝ × Q} {p₀ : ℝ × ℝ × ℝ × Q} (hp : Tendsto p atTop (𝓝 p₀))
    (ha₀ : p₀.2.1 ≠ 0) (ha : ∀ k, (p k).2.1 ≠ 0) (f : C_c(ℝ × ℝ × Q, ℝ)) :
    Tendsto (fun k => ∫ x, f (gAct (p k) x) ∂(μ k)) atTop (𝓝 (∫ x, f (gAct p₀ x) ∂μ₀)) := by
  -- one compact set contains all the supports
  have hinv : Tendsto (fun k => gInv (p k)) atTop (𝓝 (gInv p₀)) :=
    (continuousAt_gInv ha₀).tendsto.comp hp
  have hS : IsCompact (insert (gInv p₀) (range fun k => gInv (p k))) :=
    hinv.isCompact_insert_range
  set K : Set (ℝ × ℝ × Q) := (fun y : (ℝ × ℝ × ℝ × Q) × (ℝ × ℝ × Q) => gAct y.1 y.2) ''
    ((insert (gInv p₀) (range fun k => gInv (p k))) ×ˢ tsupport f) with hK
  have hKc : IsCompact K := (hS.prod f.hasCompactSupport).image continuous_gAct_uncurry
  have hoff : ∀ k x, x ∉ K → f (gAct (p k) x) = 0 := fun k x hx => by
    by_contra hne
    exact hx ⟨(gInv (p k), gAct (p k) x), ⟨Or.inr ⟨k, rfl⟩, subset_tsupport _ hne⟩,
      gAct_gInv (ha k) x⟩
  have hoff₀ : ∀ x, x ∉ K → f (gAct p₀ x) = 0 := fun x hx => by
    by_contra hne
    exact hx ⟨(gInv p₀, gAct p₀ x), ⟨Or.inl rfl, subset_tsupport _ hne⟩, gAct_gInv ha₀ x⟩
  -- the fixed test function at `p₀`
  have hF₀c : Continuous fun x => f (gAct p₀ x) := f.continuous.comp (continuous_gAct p₀)
  have hF₀s : HasCompactSupport fun x => f (gAct p₀ x) :=
    HasCompactSupport.intro hKc hoff₀
  let F₀ : C_c(ℝ × ℝ × Q, ℝ) := ⟨⟨fun x => f (gAct p₀ x), hF₀c⟩, hF₀s⟩
  -- a cut-off function
  obtain ⟨χ, hχ1, -, hχs, hχr⟩ := exists_continuous_one_zero_of_isCompact hKc isClosed_empty
    (disjoint_empty K)
  let X₀ : C_c(ℝ × ℝ × Q, ℝ) := ⟨χ, hχs⟩
  -- uniform convergence on `K`
  let G : C((ℝ × ℝ × ℝ × Q) × (ℝ × ℝ × Q), ℝ) :=
    ⟨fun y => f (gAct y.1 y.2), f.continuous.comp continuous_gAct_uncurry⟩
  have hunif : TendstoUniformlyOn (fun k x => f (gAct (p k) x)) (fun x => f (gAct p₀ x)) atTop K :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      ((G.curry.continuous.tendsto p₀).comp hp) K hKc
  have hdiff : Tendsto (fun k => ∫ x, f (gAct (p k) x) ∂(μ k) - ∫ x, F₀ x ∂(μ k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set B : ℝ := |∫ x, X₀ x ∂μ₀| + 1 with hB
    have hB0 : 0 < B := by positivity
    have h1 := Metric.tendstoUniformlyOn_iff.1 hunif (ε / (2 * B)) (by positivity)
    have h2 : ∀ᶠ k in atTop, ∫ x, X₀ x ∂(μ k) < B :=
      (hμ X₀).eventually_lt_const (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
    filter_upwards [h1, h2] with k hk1 hk2
    have hint1 : Integrable (fun x => f (gAct (p k) x)) (μ k) :=
      (f.continuous.comp (continuous_gAct (p k))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hKc (hoff k))
    have hint2 : Integrable (fun x => F₀ x) (μ k) := hF₀c.integrable_of_hasCompactSupport hF₀s
    have hint3 : Integrable (fun x => X₀ x) (μ k) :=
      χ.continuous.integrable_of_hasCompactSupport hχs
    rw [dist_zero_right, ← integral_sub hint1 hint2]
    have hle : ‖∫ x, (f (gAct (p k) x) - F₀ x) ∂(μ k)‖ ≤ ∫ x, ε / (2 * B) * X₀ x ∂(μ k) := by
      refine norm_integral_le_of_norm_le (hint3.const_mul _) (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ K
      · have h3 : X₀ x = 1 := hχ1 hx
        rw [h3, mul_one, ← dist_eq_norm, dist_comm]
        exact (hk1 x hx).le
      · have h3 : f (gAct (p k) x) - F₀ x = 0 := by
          rw [hoff k x hx]
          change 0 - f (gAct p₀ x) = 0
          rw [hoff₀ x hx, sub_zero]
        rw [h3, norm_zero]
        exact mul_nonneg (by positivity) (hχr x).1
    rw [integral_const_mul] at hle
    refine hle.trans_lt ?_
    calc ε / (2 * B) * ∫ x, X₀ x ∂(μ k) ≤ ε / (2 * B) * B :=
          mul_le_mul_of_nonneg_left hk2.le (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have h := hdiff.add (hμ F₀)
  rw [zero_add] at h
  refine h.congr fun k => ?_
  ring

/-- **The proportionality of rays is closed** ("For a compact ball each such test is closed on
nonzero rays, by compactness and continuity of push-forward", tex 3358–3359): if `μ_k → μ₀`,
`ν_k → ν₀` vaguely, `p_k → p₀` in `𝒢`, the limits are not zero and `p_k μ_k ∼ ν_k` for all `k`, then
`p₀ μ₀ ∼ ν₀` -/
theorem rayRel_of_tendsto {μ ν : ℕ → Measure (ℝ × ℝ × Q)} {μ₀ ν₀ : Measure (ℝ × ℝ × Q)}
    [∀ k, IsFiniteMeasureOnCompacts (μ k)] [IsFiniteMeasureOnCompacts μ₀]
    [∀ k, IsFiniteMeasureOnCompacts (ν k)] [IsFiniteMeasureOnCompacts ν₀]
    (hμ : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Tendsto (fun k => ∫ x, f x ∂(μ k)) atTop (𝓝 (∫ x, f x ∂μ₀)))
    (hν : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Tendsto (fun k => ∫ x, f x ∂(ν k)) atTop (𝓝 (∫ x, f x ∂ν₀)))
    (hμ0 : μ₀ ≠ 0) (hν0 : ν₀ ≠ 0)
    {p : ℕ → ℝ × ℝ × ℝ × Q} {p₀ : ℝ × ℝ × ℝ × Q} (hp : Tendsto p atTop (𝓝 p₀))
    (ha₀ : p₀.2.1 ≠ 0) (ha : ∀ k, (p k).2.1 ≠ 0)
    (h : ∀ k, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ (μ k).map (gAct (p k)) = c • ν k) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ₀.map (gAct p₀) = c • ν₀ := by
  have hlim := fun f : C_c(ℝ × ℝ × Q, ℝ) => tendsto_integral_gAct hμ hp ha₀ ha f
  have himap : ∀ (Θ : Measure (ℝ × ℝ × Q)) (q : ℝ × ℝ × ℝ × Q) (g : C_c(ℝ × ℝ × Q, ℝ)),
      ∫ x, g x ∂(Θ.map (gAct q)) = ∫ x, g (gAct q x) ∂Θ := fun Θ q g =>
    integral_map (measurable_gAct q).aemeasurable g.continuous.aestronglyMeasurable
  obtain ⟨t, ht⟩ : ∃ t : C_c(ℝ × ℝ × Q, ℝ), ∫ x, t x ∂ν₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hν0 (Measure.ext_of_integral_eq_on_compactlySupported fun f => by simp [hcon f])
  choose c _ _ hc using h
  have hS : ∀ k, ∀ g : C_c(ℝ × ℝ × Q, ℝ),
      ∫ x, g (gAct (p k) x) ∂(μ k) = (c k).toReal * ∫ x, g x ∂(ν k) := by
    intro k g
    rw [← himap, hc k, integral_smul_measure, smul_eq_mul]
  have h1 : ∀ g : C_c(ℝ × ℝ × Q, ℝ), (∫ x, g (gAct p₀ x) ∂μ₀) * ∫ x, t x ∂ν₀
      = (∫ x, t (gAct p₀ x) ∂μ₀) * ∫ x, g x ∂ν₀ := by
    intro g
    have e : (fun k => (∫ x, g (gAct (p k) x) ∂(μ k)) * ∫ x, t x ∂(ν k))
        = fun k => (∫ x, t (gAct (p k) x) ∂(μ k)) * ∫ x, g x ∂(ν k) := by
      funext k
      rw [hS k g, hS k t]
      ring
    have t1 := (hlim g).mul (hν t)
    rw [e] at t1
    exact tendsto_nhds_unique t1 ((hlim t).mul (hν g))
  have h2 : 0 ≤ (∫ x, t (gAct p₀ x) ∂μ₀) / ∫ x, t x ∂ν₀ := by
    refine ge_of_tendsto ((hlim t).div (hν t) ht) ?_
    filter_upwards [(hν t).eventually_ne ht] with k hk
    simp only [Pi.div_apply]
    rw [hS k t, mul_div_assoc, div_self hk, mul_one]
    exact ENNReal.toReal_nonneg
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (∫ x, t (gAct p₀ x) ∂μ₀) / ∫ x, t x ∂ν₀ := ⟨_, rfl⟩
  rw [← hc₀] at h2
  have hreg : (μ₀.map (gAct p₀)).Regular := Measure.Regular.map (gHomeo p₀ ha₀)
  have heq : μ₀.map (gAct p₀) = c₀.toNNReal • ν₀ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    rw [himap, integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ h2, smul_eq_mul,
      hc₀, div_mul_eq_mul_div, ← h1 g, mul_div_assoc, div_self ht, mul_one]
  refine ⟨(c₀.toNNReal : ℝ≥0∞), ?_, ENNReal.coe_ne_top, heq⟩
  intro h0
  have h0' : c₀.toNNReal = 0 := by exact_mod_cast h0
  rw [h0', zero_smul, Measure.map_eq_zero_iff (measurable_gAct _).aemeasurable] at heq
  exact hμ0 heq

end Rays

section Model

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p] {k : ℕ}

/-- **The flat geometry of a limit of witnesses** ((G) and as classified; tex 3419–3442), at the
two limiting terminal centres `q₁, q₂` and the limiting parameters: the fields of
`WitnessLimits.TerminalPair` without the scales.
* `hsame` (D/G): "Both are genuine centers of the same conditional measure" (tex 3432–3435);
* `h77`: formula (7.7) at the source centre;
* `hemb` (G): the coordinates at `q₂` are a complete parametrization;
* `A, b, hsub` (G): the substitution (eq:recenter) between the two centres, the second at
coordinates
  `𝒟_{γ₁} ξ` in the source terminal quotient (tex 3424–3430, 3435–3442). -/
structure TermGeom {Mc M : Type*} [MeasurableSpace M] {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M) (q₁ q₂ : Mc)
    (γ₁ : ℝ) {c : ℝ} (hc : c ≠ 0) (ξ : ℝ × ℝ × (Fin k → ℝ)) where
  hsame : lc q₂ = lc q₁
  h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
    lc q₁ = c₀ • ((theta77 φ (Ψ q₁) (lc q₁)).prod volume).map (Ψ q₁)
  hemb : MeasurableEmbedding (Ψ q₂)
  A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)
  hA : LinearMap.det A ≠ 0
  b : ℝ × ℝ × (Fin k → ℝ) → Fin w → ℝ
  hb : Measurable b
  hsub : ∀ v u, Ψ q₁ (v, u) = Ψ q₂ (recG (dScale γ₁ 1 ξ) c hc • v, A u + b v)

/-- a witness: the terminal centres of the source and of the partner, and the parameters
`(ξ, γ₁, γ₂, c_S)` in the box -/
abbrev WX (Tc : Type) (k : ℕ) (B g₀ c₀ : ℝ) : Type := Tc × Tc × ParX k B g₀ c₀

/-- **The displacement model from finite witnesses** (tex 3353–3466). (D) `Tc, c`: a compact
family of terminal centres, of sources and partners; `Gd, hgood`: the closed part of it allowed for
partners, with the common identity neighbourhood (radius `rT`: output of the retention, Lemma
7.17); `hne` "enlarged centered rays with zero in their supports" (tex 3361–3362), so nonzero;
`hcont` continuity of the rays on it (inner regularity, tex 3363–3364). (D) `B, g₀, c₀`: "The two
factors and their inverses are bounded" (tex 3395–3396), `ξ` bounded. (D) `E, l`: the error
thresholds; `V, θ₁, θ₂`: the data `V_j` with their two prescaled rays; `Wt e d`: the witnesses of
the datum `d` with errors at most `e`. (G) `hpin₁, hpin₂`: (8.scales) at a witness. (G) `hgeom`:
the position `TG` of the two centres at limits (on the stage it is `Sat10Geom.LimPair`, from which
the flat geometry `TermGeom` is proved). The fields from `ξ₂` on are those of
`Disc38Repair.AltModelSE`. -/
structure WitnessIn (rT : ℝ) (Bad : Set (D.𝒜 × D.Xs))
    (O : TestObj D) (T : TestPar) (srcC : ℕ → Z → Fin O.k → ℝ) (H : ℕ → Set Z)
    (v : ℕ → ℕ → Z → ℤ × 𝒜p) (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs)
    {Mc M : Type} [MeasurableSpace M] {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M)
    (Ret : ℕ → ℕ → Set Z) (hv : ∀ N j, Measurable (v N j))
    (κ : ℕ → ℕ → ProbabilityTheory.Kernel (ℤ × 𝒜p) D.𝒜)
    (TG : Mc → Mc → ℝ → ℝ → (ℝ × ℝ × (Fin k → ℝ)) → Prop) where
  Tc : Type
  [mT : PseudoMetricSpace Tc]
  [cT : CompactSpace Tc]
  c : Tc → Mc
  /-- (D) the centres allowed for partners, a closed part of the family: only there the common
  identity neighbourhood is asked (the family is chosen before `rT`, with the sources; the radius
  is an output of the retention of the partners) -/
  Gd : Set Tc
  hGd : IsClosed Gd
  hgood : ∀ t ∈ Gd, LocSymBall (theta77 φ (Ψ (c t)) (lc (c t))) rT
  hne : ∀ t, theta77 φ (Ψ (c t)) (lc (c t)) ≠ 0
  hcont : ∀ f : C_c(ℝ × ℝ × (Fin k → ℝ), ℝ),
    Continuous fun t => ∫ x, f x ∂(theta77 φ (Ψ (c t)) (lc (c t)))
  B : ℝ
  g₀ : ℝ
  c₀ : ℝ
  hg₀ : 0 < g₀
  hg₀1 : g₀ ≤ 1
  hc₀ : 0 < c₀
  /-- some configuration (used at data without a witness) -/
  x₀ : WX Tc k B g₀ c₀
  hx₀ : x₀.2.1 ∈ Gd
  E : Type
  V : Type
  l : Filter E
  [cl : l.IsCountablyGenerated]
  Wt : E → V → Set (WX Tc k B g₀ c₀)
  hWG : ∀ e d, ∀ x ∈ Wt e d, x.2.1 ∈ Gd
  θ₁ : V → RayQ (Fin k → ℝ)
  θ₂ : V → RayQ (Fin k → ℝ)
  hpin₁ : ∀ e d, ∀ x ∈ Wt e d, ray (theta77 φ (Ψ (c x.1)) (lc (c x.1))) =
    (dG x.2.2.g₁ (x.2.2.g₁_ne hg₀) : GPar (Fin k → ℝ)) • θ₁ d
  hpin₂ : ∀ e d, ∀ x ∈ Wt e d, ray (theta77 φ (Ψ (c x.2.1)) (lc (c x.2.1))) =
    (dG x.2.2.g₂ (x.2.2.g₂_ne hg₀) : GPar (Fin k → ℝ)) • θ₂ d
  hgeom : ∀ (e : ℕ → E) (d : ℕ → V) (x : ℕ → WX Tc k B g₀ c₀) (x₀ : WX Tc k B g₀ c₀),
    Tendsto e atTop l → (∀ n, x n ∈ Wt (e n) (d n)) → Tendsto x atTop (𝓝 x₀) →
    TG (c x₀.1) (c x₀.2.1) x₀.2.2.g₁ x₀.2.2.cS x₀.2.2.ξ
  ξ₂ : ℕ → ℕ → Z × D.𝒜 → ℝ
  /-- (D) the frame of `Q` of the ergodic label of a datum (tex 2538–2541) -/
  ιQ : V → (Fin k → ℝ) →L[ℝ] (Fin O.n → ℝ)
  /-- (C) a common bound of these frames -/
  Cι : ℝ
  /-- (C) -/
  hCι : 1 ≤ Cι
  /-- (D) -/
  hιQ : ∀ d q, ‖ιQ d q‖ ≤ Cι * ‖q‖
  vOf : (ℤ × 𝒜p) × D.𝒜 → V
  Exc : E → ℕ → ℕ → Set (Z × D.𝒜)
  hExc : ∀ e N j, MeasurableSet (Exc e N j)
  hemb : ∃ᶠ e in l,
    (∀ N j q, failQ O T H Φ Bad N j q → q ∉ Exc e N j → ∃ x ∈ Wt e (vOf (wq v N j q)),
      (x.2.2.ξ.1, x.2.2.ξ.2.1, ιQ (vOf (wq v N j q)) x.2.2.ξ.2.2) =
        xiOf O srcC ξ₂ N j q) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
        hitE ρ (fun N j => H j ∩ Ret N j) v hv κ N j (Exc e N j) ≤ ENNReal.ofReal (ε * N)

attribute [instance] WitnessIn.mT WitnessIn.cT WitnessIn.cl

namespace WitnessIn

variable {rT : ℝ} {Bad : Set (D.𝒜 × D.Xs)} {O : TestObj D}
  {T : TestPar} {srcC : ℕ → Z → Fin O.k → ℝ} {H : ℕ → Set Z} {v : ℕ → ℕ → Z → ℤ × 𝒜p}
  {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs} {Mc M : Type} [MeasurableSpace M] {w : ℕ}
  {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure M}
  {Ψ : Mc → (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M}
  {Ret : ℕ → ℕ → Set Z} {hv : ∀ N j, Measurable (v N j)}
  {κ : ℕ → ℕ → ProbabilityTheory.Kernel (ℤ × 𝒜p) D.𝒜}
  {TG : Mc → Mc → ℝ → ℝ → (ℝ × ℝ × (Fin k → ℝ)) → Prop}
  (I : WitnessIn rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ TG)

/-- the ray at a terminal centre of the family -/
noncomputable def Θ (t : I.Tc) : Measure (ℝ × ℝ × (Fin k → ℝ)) :=
  theta77 φ (Ψ (I.c t)) (lc (I.c t))

noncomputable instance (t : I.Tc) : IsFiniteMeasureOnCompacts (I.Θ t) := by
  unfold Θ; infer_instance

open Classical in
/-- one witness of the datum, if there is one -/
noncomputable def dat (d : I.V) : WX I.Tc k I.B I.g₀ I.c₀ :=
  if h : ∃ x, ∃ e, x ∈ I.Wt e d then h.choose else I.x₀

lemma dat_mem {d : I.V} {e : I.E} {x : WX I.Tc k I.B I.g₀ I.c₀} (hx : x ∈ I.Wt e d) :
    ∃ e', I.dat d ∈ I.Wt e' d := by
  classical
  have h : ∃ x, ∃ e, x ∈ I.Wt e d := ⟨x, e, hx⟩
  rw [dat, dite_eq_left h]
  exact h.choose_spec

lemma dat_good (d : I.V) : (I.dat d).2.1 ∈ I.Gd := by
  classical
  by_cases h : ∃ x, ∃ e, x ∈ I.Wt e d
  · rw [dat, dite_eq_left h]
    exact I.hWG _ _ _ h.choose_spec.choose_spec
  · rw [dat, dite_eq_right h]
    exact I.hx₀

omit [IsFiniteMeasure ρ] in
/-- the dilation as an element of `𝒢` -/
lemma smul_ray_dG (Θ : Measure (ℝ × ℝ × (Fin k → ℝ))) {γ : ℝ} (hγ : γ ≠ 0) :
    ray (Θ.map (dScale γ 1)) = (dG γ hγ : GPar (Fin k → ℝ)) • ray Θ := by
  rw [smul_ray]
  congr 2
  funext x
  simp only [dG, gAct, dScale, one_smul]
  ext <;> simp

/-- **the scale at the limit** (closedness of the proportionality of rays) for one of the two
centres: `t` the centre, `γ` the scale of a configuration, `θ` the ray of a datum -/
lemma scale_at_limit (t : WX I.Tc k I.B I.g₀ I.c₀ → I.Tc) (ht : Continuous t)
    (γ : WX I.Tc k I.B I.g₀ I.c₀ → ℝ) (hγ : Continuous γ) (hγ0 : ∀ x, γ x ≠ 0)
    (θ : I.V → RayQ (Fin k → ℝ))
    (hpin : ∀ e d, ∀ x ∈ I.Wt e d, ray (I.Θ (t x)) =
      (dG (γ x) (hγ0 x) : GPar (Fin k → ℝ)) • θ d)
    {e : ℕ → I.E} {d : ℕ → I.V} {x : ℕ → WX I.Tc k I.B I.g₀ I.c₀} {x₀ y₀ : WX I.Tc k I.B I.g₀ I.c₀}
    (hx : ∀ n, x n ∈ I.Wt (e n) (d n)) (hx₀ : Tendsto x atTop (𝓝 x₀))
    (hy₀ : Tendsto (fun n => I.dat (d n)) atTop (𝓝 y₀)) :
    ray (I.Θ (t x₀)) = (dG (γ x₀) (hγ0 x₀) : GPar (Fin k → ℝ)) •
      ray ((I.Θ (t y₀)).map (dScale (γ y₀)⁻¹ 1)) := by
  -- the group elements between the two centres
  let P : WX I.Tc k I.B I.g₀ I.c₀ → WX I.Tc k I.B I.g₀ I.c₀ → GPar (Fin k → ℝ) := fun a b =>
    dG (γ a) (hγ0 a) * (dG (γ b) (hγ0 b))⁻¹
  have hstep : ∀ n, P (x n) (I.dat (d n)) • ray (I.Θ (t (I.dat (d n)))) = ray (I.Θ (t (x n))) := by
    intro n
    obtain ⟨e', he'⟩ := I.dat_mem (hx n)
    rw [hpin _ _ _ he', hpin _ _ _ (hx n), mul_smul, inv_smul_smul]
  have hPc : Tendsto (fun n => (P (x n) (I.dat (d n))).1) atTop (𝓝 (P x₀ y₀).1) := by
    have h1 := ((continuous_dG hγ hγ0 (Q := Fin k → ℝ)).tendsto x₀).comp hx₀
    have h2 := ((continuous_dG hγ hγ0 (Q := Fin k → ℝ)).tendsto y₀).comp hy₀
    exact (continuous_subtypeVal.tendsto _).comp (h1.mul h2.inv)
  have hv1 : ∀ {z : ℕ → WX I.Tc k I.B I.g₀ I.c₀} {z₀}, Tendsto z atTop (𝓝 z₀) →
      ∀ f : C_c(ℝ × ℝ × (Fin k → ℝ), ℝ), Tendsto (fun n => ∫ y, f y ∂(I.Θ (t (z n)))) atTop
        (𝓝 (∫ y, f y ∂(I.Θ (t z₀)))) := fun hz f =>
    (((I.hcont f).comp ht).tendsto _).comp hz
  have hrel := rayRel_of_tendsto (hv1 hy₀) (hv1 hx₀) (I.hne _) (I.hne _) hPc (P x₀ y₀).2
    (fun n => (P (x n) (I.dat (d n))).2) (fun n => by
      have h := hstep n
      rw [smul_ray] at h
      exact Quotient.exact h)
  have hfin : P x₀ y₀ • ray (I.Θ (t y₀)) = ray (I.Θ (t x₀)) := by
    rw [smul_ray]
    exact Quotient.sound hrel
  have hinv : (dG (γ y₀) (hγ0 y₀) : GPar (Fin k → ℝ))⁻¹ =
      dG (γ y₀)⁻¹ (inv_ne_zero (hγ0 y₀)) := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    change gMul _ _ = gOne
    simp [dG, gMul, gOne, hγ0 y₀]
  rw [← hfin, smul_ray_dG _ (inv_ne_zero (hγ0 y₀)), ← hinv, mul_smul]

/-- **The displacement model of a patch from finite witnesses**, with limits at late times -/
noncomputable def toModel (hTG : ∀ q₁ q₂ γ c (hc : c ≠ 0) ξ, TG q₁ q₂ γ c ξ →
    Nonempty (TermGeom φ lc Ψ q₁ q₂ γ hc ξ)) :
    AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ where
  X := WX I.Tc k I.B I.g₀ I.c₀
  L := fun x => limG (x.2.2.g₁_ne I.hg₀) (x.2.2.g₂_ne I.hg₀) (x.2.2.cS_ne I.hc₀) x.2.2.ξ
  hL := continuous_limG (ParX.continuous_g₁.comp (continuous_snd.comp continuous_snd))
    (ParX.continuous_g₂.comp (continuous_snd.comp continuous_snd))
    (ParX.continuous_cS.comp (continuous_snd.comp continuous_snd))
    (ParX.continuous_ξ.comp (continuous_snd.comp continuous_snd)) _ _ _
  π := fun x => x.2.2.ξ
  hπ := ParX.continuous_ξ.comp (continuous_snd.comp continuous_snd)
  Y := WX I.Tc k I.B I.g₀ I.c₀
  Θ₁ := fun y => (I.Θ y.1).map (dScale (y.2.2.g₁)⁻¹ 1)
  Θ₂ := fun y => (I.Θ y.2.1).map (dScale (y.2.2.g₂)⁻¹ 1)
  KY := {y | y.2.1 ∈ I.Gd}
  hKY := (I.hGd.preimage (continuous_fst.comp continuous_snd)).isCompact
  zt := fun y => I.c y.2.1
  γt := fun y => (y.2.2.g₂)⁻¹
  σt := I.g₀
  hσt := I.hg₀
  hσt1 := I.hg₀1
  hzt := fun y hy => I.hgood _ hy
  hγt := fun y _ => by
    have h1 : |y.2.2.g₂| ≤ I.g₀⁻¹ := abs_le.2 (y.2.2.2.2.2.1.2)
    have h2 : 0 < |y.2.2.g₂| := abs_pos.2 (y.2.2.g₂_ne I.hg₀)
    rw [abs_inv, le_inv_comm₀ I.hg₀ h2]
    exact h1
  hΘ₂ := fun y _ => ⟨1, one_ne_zero, ENNReal.one_ne_top, by rw [one_smul]; rfl⟩
  E := I.E
  V := I.V
  l := I.l
  Wt := I.Wt
  dat := I.dat
  hdat := I.dat_good
  γ₁ := fun x => x.2.2.g₁
  γ₂ := fun x => x.2.2.g₂
  cS := fun x => x.2.2.cS
  hγ₁ := fun x => x.2.2.g₁_ne I.hg₀
  hγ₂ := fun x => x.2.2.g₂_ne I.hg₀
  hcS := fun x => x.2.2.cS_ne I.hc₀
  hLdef := fun _ => rfl
  hterm := fun e d x x₀ y₀ he hx hx₀ hy₀ => by
    obtain ⟨G⟩ := hTG _ _ _ _ (x₀.2.2.cS_ne I.hc₀) _ (I.hgeom e d x x₀ he hx hx₀)
    exact ⟨{ q₁ := I.c x₀.1
             q₂ := I.c x₀.2.1
             hsame := G.hsame
             h77 := G.h77
             hemb := G.hemb
             A := G.A
             hA := G.hA
             b := G.b
             hb := G.hb
             hsub := G.hsub
             hsc₁ := I.scale_at_limit (fun x => x.1) continuous_fst (fun x => x.2.2.g₁)
               (ParX.continuous_g₁.comp (continuous_snd.comp continuous_snd))
               (fun x => x.2.2.g₁_ne I.hg₀) I.θ₁ I.hpin₁ hx hx₀ hy₀
             hsc₂ := I.scale_at_limit (fun x => x.2.1) (continuous_fst.comp continuous_snd)
               (fun x => x.2.2.g₂)
               (ParX.continuous_g₂.comp (continuous_snd.comp continuous_snd))
               (fun x => x.2.2.g₂_ne I.hg₀) I.θ₂ I.hpin₂ hx hx₀ hy₀ }⟩
  ξ₂ := I.ξ₂
  ιQ := I.ιQ
  Cι := I.Cι
  hCι := I.hCι
  hιQ := I.hιQ
  vOf := I.vOf
  Exc := I.Exc
  hExc := I.hExc
  hemb := I.hemb

end WitnessIn

/-- **The inputs of Lemma 8.8 on one patch, the displacement model from finite witnesses**:
`Disc38Repair.DiscFcInputsLSzE` with the model `WitnessIn.toModel`, whose limits of witnesses are
proved to carry the rays -/
def DiscFcInputsW (H : ℕ → Set Z) (v : ℕ → ℕ → Z → ℤ × 𝒜p) (dP : ℕ)
    (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1)))
    (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs)) (rT : ℝ) (O : TestObj D)
    (T : TestPar)
    (srcC : ℕ → Z → Fin O.k → ℝ) {Mc M : Type} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × (Fin k → ℝ)) ×
      (Fin w → ℝ) → M)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hr : 0 < rT) (Ret : ℕ → ℕ → Set Z)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → ProbabilityTheory.Kernel (ℤ × 𝒜p) D.𝒜)
    [Nontrivial (D.𝒜 × D.Xs)] (gl : 𝒜p → D.𝒜)
    {TG : Mc → Mc → ℝ → ℝ → (ℝ × ℝ × (Fin k → ℝ)) → Prop}
    (hTG : ∀ q₁ q₂ γ c (hc : c ≠ 0) ξ, TG q₁ q₂ γ c ξ →
      Nonempty (TermGeom φ lc Ψ q₁ q₂ γ hc ξ)) : Prop :=
  ∃ I : WitnessIn rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ TG,
    PkgAt H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ (I.toModel hTG) gl

theorem DiscFcInputsW.toE {H : ℕ → Set Z} {v : ℕ → ℕ → Z → ℤ × 𝒜p} {dP : ℕ}
    {cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))}
    {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs} {Bad : Set (D.𝒜 × D.Xs)} {rT : ℝ} {O : TestObj D}
    {T : TestPar} {srcC : ℕ → Z → Fin O.k → ℝ} {Mc M : Type} [MeasurableSpace M] {w : ℕ}
    {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure M}
    {Ψ : Mc → (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M}
    {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1} {hr : 0 < rT} {Ret : ℕ → ℕ → Set Z}
    {hv : ∀ N j, Measurable (v N j)} {κ : ℕ → ℕ → ProbabilityTheory.Kernel (ℤ × 𝒜p) D.𝒜}
    [Nontrivial (D.𝒜 × D.Xs)] {gl : 𝒜p → D.𝒜}
    {TG : Mc → Mc → ℝ → ℝ → (ℝ × ℝ × (Fin k → ℝ)) → Prop}
    {hTG : ∀ q₁ q₂ γ c (hc : c ≠ 0) ξ, TG q₁ q₂ γ c ξ →
      Nonempty (TermGeom φ lc Ψ q₁ q₂ γ hc ξ)}
    (h : DiscFcInputsW H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ gl hTG) :
    DiscFcInputsLSzE H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ gl :=
  h.elim fun I hI => ⟨I.toModel hTG, hI⟩

end Model

end Sat8Limit
end RationalBilliards
