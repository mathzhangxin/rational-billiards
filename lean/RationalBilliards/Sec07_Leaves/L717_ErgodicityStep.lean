/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_FromBoxes
import RationalBilliards.Sec10_Mixed.Assembly
import RationalBilliards.Sec08_Matching.WitnessLimits

/-!
# The ergodicity step of Lemma 7.17

"The projected space is unchanged by (7.8) and by deck changes. Since `U` acts within the free
directions, it is constant almost surely, by ergodicity of `η`" (tex 2701–2704, 2735–2742):
`ae_eq_projAlg_family_ae`, from invariance almost everywhere; `ae_h77_fin`: (7.7) with a finite
constant at almost every centre.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace Top21

open StageForecastV3 Meas77 StratumExp ExperimentCore

section RayAlg

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- the coefficients of the conjugate `g ∘ F ∘ g⁻¹` of the field `F = (r, α, B, D)` by
`g = (r₀, a, b₀, w₀) ∈ 𝒢`: `(r, α, a B - α b₀, e^{-r₀} D + r w₀)` -/
noncomputable def adF (g F : ℝ × ℝ × ℝ × Q) : ℝ × ℝ × ℝ × Q :=
  (F.1, F.2.1, g.2.1 * F.2.2.1 - F.2.1 * g.2.2.1, Real.exp (-g.1) • F.2.2.2 + F.1 • g.2.2.2)

lemma prRA_adF (g F : ℝ × ℝ × ℝ × Q) : prRA (adF g F) = prRA F := rfl

/-- the flow of the conjugate field is the conjugate flow -/
theorem gAct_fieldFlow_adF (g F : ℝ × ℝ × ℝ × Q) (L : ℝ) (y : ℝ × ℝ × Q) :
    gAct (fieldFlow (adF g F) L) (gAct g y) = gAct g (gAct (fieldFlow F L) y) := by
  obtain ⟨r₀, a, b₀, w₀⟩ := g
  obtain ⟨r, α, B, D⟩ := F
  obtain ⟨h, t, z⟩ := y
  have h1 := mul_fInt_add_one α L
  have h2 := mul_fInt_add_one (-r) L
  simp only [gAct, fieldFlow, adF, Prod.mk.injEq]
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (-b₀ : ℝ) * h1
  · have e1 : Real.exp (-(r * L)) = 1 - r * fInt (-r) L := by
      rw [show -(r * L) = -r * L by ring]; linarith
    rw [e1]
    simp only [smul_add, smul_smul, sub_smul, one_smul]
    rw [Real.exp_neg r₀]
    module

variable [MeasurableSpace Q] [BorelSpace Q]

lemma measurable_gAct'' (p : ℝ × ℝ × ℝ × Q) : Measurable (gAct p) := measurable_gAct' p

/-- **A field of the ray algebra conjugated by an element of `𝒢` lies in the ray algebra of the
pushed measure** (the projection to `(r, α)` is unchanged, `prRA_adF`). -/
theorem adF_mem_rayAlgebra {Θ : Measure (ℝ × ℝ × Q)} {g F : ℝ × ℝ × ℝ × Q}
    (hF : F ∈ rayAlgebra Θ) : adF g F ∈ rayAlgebra (Θ.map (gAct g)) := by
  intro L
  obtain ⟨c, hc0, hct, hc⟩ := hF L
  refine ⟨c, hc0, hct, ?_⟩
  have hg := measurable_gAct'' g
  rw [Measure.map_map (measurable_gAct'' _) hg]
  have e : (gAct (fieldFlow (adF g F) L) ∘ gAct g) = gAct g ∘ gAct (fieldFlow F L) :=
    funext fun y => gAct_fieldFlow_adF g F L y
  rw [e, ← Measure.map_map hg (measurable_gAct'' _), hc, Measure.map_smul _ hg.aemeasurable]

/-- **The ray algebra of a positive finite multiple** is unchanged. -/
theorem rayAlgebra_smul (Θ : Measure (ℝ × ℝ × Q)) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    rayAlgebra (c • Θ) = rayAlgebra Θ := by
  ext F
  simp only [rayAlgebra, mem_ofPred_eq, PreservesRay]
  refine forall_congr' fun L => ?_
  have hm := measurable_gAct'' (fieldFlow F L)
  rw [Measure.map_smul _ hm.aemeasurable]
  constructor
  · rintro ⟨d, hd0, hdt, hd⟩
    refine ⟨d, hd0, hdt, ?_⟩
    have := congrArg (fun μ => c⁻¹ • μ) hd
    simp only [smul_smul] at this
    rwa [ENNReal.inv_mul_cancel hc0 hct, one_smul, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel hc0 hct, mul_one] at this
  · rintro ⟨d, hd0, hdt, hd⟩
    refine ⟨d, hd0, hdt, ?_⟩
    rw [hd, smul_smul, smul_smul, mul_comm]

lemma prRA_image_subset_map {Θ : Measure (ℝ × ℝ × Q)} (g : ℝ × ℝ × ℝ × Q) :
    prRA '' rayAlgebra Θ ⊆ prRA '' rayAlgebra (Θ.map (gAct g)) := by
  rintro _ ⟨F, hF, rfl⟩
  exact ⟨adF g F, adF_mem_rayAlgebra hF, prRA_adF g F⟩

/-- **The projected ray algebra depends only on the `𝒢`-orbit of the ray**: if
`ray Θ₂ = g • ray Θ₁` then the projections to `(r, α)` of the two ray algebras agree. -/
theorem prRA_image_eq_of_ray {Θ₁ Θ₂ : Measure (ℝ × ℝ × Q)} {g : GPar Q}
    (h : ray Θ₂ = g • ray Θ₁) : prRA '' rayAlgebra Θ₂ = prRA '' rayAlgebra Θ₁ := by
  rw [smul_ray] at h
  obtain ⟨c, hc0, hct, hc⟩ := Quotient.exact (s := raySetoid Q) h
  rw [hc, rayAlgebra_smul _ hc0 hct]
  refine Subset.antisymm ?_ (prRA_image_subset_map g.1)
  have e : (Θ₁.map (gAct g.1)).map (gAct (gInv g.1)) = Θ₁ := by
    rw [Measure.map_map (measurable_gAct'' _) (measurable_gAct'' _)]
    have : gAct (gInv g.1) ∘ gAct g.1 = id := funext fun x => gAct_gInv g.2 x
    rw [this, Measure.map_id]
  have := prRA_image_subset_map (Θ := Θ₁.map (gAct g.1)) (gInv g.1)
  rwa [e] at this

variable [FiniteDimensional ℝ Q]

/-- the same for the submodules `rayAlgSub` -/
theorem map_prRA_eq_of_ray {Θ₁ Θ₂ : Measure (ℝ × ℝ × Q)} [IsFiniteMeasureOnCompacts Θ₁]
    [IsFiniteMeasureOnCompacts Θ₂] {g : GPar Q} (h : ray Θ₂ = g • ray Θ₁) :
    (rayAlgSub Θ₂).map prRA = (rayAlgSub Θ₁).map prRA := by
  apply SetLike.coe_injective
  simp only [Submodule.map_coe, coe_rayAlgSub]
  exact prRA_image_eq_of_ray h

end RayAlg

section Theta

open WitnessLimits

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q] {M : Type*} [MeasurableSpace M] {w : ℕ}

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
lemma extract_smul (φ : (Fin w → ℝ) → ℝ≥0∞) (c : ℝ≥0∞)
    (lam : Measure ((ℝ × ℝ × Q) × (Fin w → ℝ))) :
    extract φ (c • lam) = c • extract φ lam := by
  simp only [extract, withDensity_smul_measure]
  rw [Measure.map_smul c measurable_fst.aemeasurable]

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- the extracted measure of a positive finite multiple of a leaf is the same multiple -/
lemma theta77_smul (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (l : Measure M) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    theta77 φ Ψ (c • l) = c • theta77 φ Ψ l := by
  unfold theta77
  rw [Measure.comap_smul, extract_smul]
  by_cases h : IsFiniteMeasureOnCompacts (extract φ (l.comap Ψ))
  · have h' : IsFiniteMeasureOnCompacts (c • extract φ (l.comap Ψ)) :=
      IsFiniteMeasureOnCompacts.smul _ hct
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ IsFiniteMeasureOnCompacts (c • extract φ (l.comap Ψ)) := by
      intro h'
      apply h
      have := IsFiniteMeasureOnCompacts.smul (c • extract φ (l.comap Ψ))
        (ENNReal.inv_ne_top.2 hc0)
      rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul] at this
    simp only [h, h', ↓reduceIte, smul_zero]

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
lemma ray_theta77_smul (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (l : Measure M) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    ray (theta77 φ Ψ (c • l)) = ray (theta77 φ Ψ l) := by
  rw [theta77_smul φ Ψ l hc0 hct]
  exact Quotient.sound (s := raySetoid Q) ⟨c, hc0, hct, rfl⟩

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- transporting a leaf and its coordinates by the same measurable equivalence does not change
the extracted measure -/
lemma theta77_map_comp (φ : (Fin w → ℝ) → ℝ≥0∞) {Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
    (hΨ : MeasurableEmbedding Ψ) (σ : M ≃ᵐ M) (l : Measure M) :
    theta77 φ (σ ∘ Ψ) (l.map σ) = theta77 φ Ψ l := by
  unfold theta77
  rw [← Measure.comap_comap (fun s hs => hΨ.measurableSet_image' hs) σ.injective
    (fun s hs => σ.measurableEmbedding.measurableSet_image' hs),
    σ.measurableEmbedding.comap_map]

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
/-- **The constant of (7.7) is finite** at a center whose leaf is finite on compact sets (Radon
leaves) and whose coordinates are continuous: an infinite constant would give infinite mass to
the compact image of a ball of positive measure. -/
lemma exists_const_ne_top [TopologicalSpace M] [T2Space M] [BorelSpace M]
    [ProperSpace Q] (φ : (Fin w → ℝ) → ℝ≥0∞) {Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
    (hΨc : Continuous Ψ) {l : Measure M} (hrad : ∀ K, IsCompact K → l K ≠ ⊤)
    (h : ∃ c : ℝ≥0∞, l = c • ((theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ) :
    ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      l = c₀ • ((theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ := by
  obtain ⟨c, hc⟩ := h
  by_cases hct : c = ⊤
  swap
  · exact ⟨c, hct, hc⟩
  set ν := ((theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ with hνdef
  by_cases hν : ν = 0
  · refine ⟨0, ENNReal.zero_ne_top, ?_⟩
    rw [zero_smul]
    rw [hc, hν, smul_zero]
  exfalso
  have hΨm : Measurable Ψ := hΨc.measurable
  set P := (theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))
  have hP : P univ ≠ 0 := by
    intro h0
    apply hν
    rw [hνdef, Measure.measure_univ_eq_zero.1 h0, Measure.map_zero]
  have hU : (univ : Set ((ℝ × ℝ × Q) × (Fin w → ℝ))) = ⋃ n : ℕ, Metric.closedBall 0 n := by
    ext x
    simp only [mem_univ, mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
    exact exists_nat_ge _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P (Metric.closedBall 0 n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (by rw [hU]; exact measure_iUnion_null hcon)
  have hK : IsCompact (Ψ '' Metric.closedBall 0 n) := (isCompact_closedBall _ _).image hΨc
  apply hrad _ hK
  rw [hc, hct, smul_apply, smul_eq_mul, hνdef, Measure.map_apply hΨm hK.isClosed.measurableSet]
  exact ENNReal.top_mul fun h0 => hn (measure_mono_null (subset_preimage_image _ _) h0)

/-- **Recentering by a deck change** (tex 2701–2704, "Use one version on each fiber and take the
common conull set for the countably many deck maps"): if the leaf at the second center is a
positive finite multiple of the transport `σ_* l` of the leaf `l` at the first center, and the
deck change acts on coordinates by `(v, u) ↦ (g v, A u + b v)` (G), then the centered ray at the
second center is `g` applied to the centered ray at the first.  Uses (7.7) at the first center
with a finite constant (`h77`). -/
theorem ray_theta77_deck (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ₁ : MeasurableEmbedding Ψ₁)
    (hΨ₂ : MeasurableEmbedding Ψ₂) {l l₂ : Measure M}
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ Ψ₁ l).prod volume).map Ψ₁)
    (σ : M ≃ᵐ M) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hl₂ : l₂ = c • l.map σ)
    (g : GPar Q) (A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (hA : LinearMap.det A ≠ 0)
    (b : ℝ × ℝ × Q → Fin w → ℝ) (hb : Measurable b)
    (hsub : ∀ v u, σ (Ψ₁ (v, u)) = Ψ₂ (g • v, A u + b v)) :
    ray (theta77 φ Ψ₂ l₂) = g • ray (theta77 φ Ψ₁ l) := by
  rw [hl₂, ray_theta77_smul φ Ψ₂ _ hc0 hct]
  have hth := theta77_map_comp φ hΨ₁ σ l
  obtain ⟨c₀, hc₀, hl⟩ := h77
  have h77' : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l.map σ =
      c₀ • ((theta77 φ (σ ∘ Ψ₁) (l.map σ)).prod volume).map (σ ∘ Ψ₁) := by
    refine ⟨c₀, hc₀, ?_⟩
    rw [hth]
    conv_lhs => rw [hl]
    rw [Measure.map_smul _ σ.measurable.aemeasurable, Measure.map_map σ.measurable hΨ₁.measurable]
  have h := ray_theta77_recenter φ hφ hφ1 hΨ₂ h77' g A hA b hb (fun v u => hsub v u)
  rw [h, hth]

end Theta

section Ergodic

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- elements of the horocycle group preserve a horocycle-invariant measure -/
lemma qmp_smul_horocycle (η : Measure (unitAreaLocus A))
    [SMulInvariantMeasure horocycleSubgroup (unitAreaLocus A) η] {h : SL(2, ℝ)}
    (hh : h ∈ horocycleSubgroup) :
    QuasiMeasurePreserving (fun x : unitAreaLocus A => h • x) η η := by
  have hm : Measurable fun x : unitAreaLocus A => h • x := (continuous_const_smul h).measurable
  refine ⟨hm.aemeasurable, (Measure.ext fun s hs => ?_).le.absolutelyContinuous⟩
  rw [Measure.map_apply hm hs]
  exact SMulInvariantMeasure.measure_preimage_smul (⟨h, hh⟩ : horocycleSubgroup) hs

/-- **Ergodicity of a label for almost invariant sets of base points**: a measurable set which is
invariant up to null sets under every `u_t` is null or conull (the a.e. form of
`horocycleFlow_ergodic`; the almost invariance passes to the generated group because its
elements preserve `η`). -/
lemma horocycle_ae_or (η : Measure (unitAreaLocus A))
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] {S : Set (unitAreaLocus A)}
    (hS : MeasurableSet S)
    (hinv : ∀ t : ℝ, (fun x : unitAreaLocus A => SL2.uSL t • x) ⁻¹' S =ᵐ[η] S) :
    η S = 0 ∨ η Sᶜ = 0 := by
  let H : Subgroup SL(2, ℝ) :=
    { carrier := {h | h ∈ horocycleSubgroup ∧ (fun x : unitAreaLocus A => h • x) ⁻¹' S =ᵐ[η] S}
      one_mem' := ⟨one_mem _, by simp only [one_smul, preimage_id']; rfl⟩
      mul_mem' := fun {a b} ha hb => by
        refine ⟨mul_mem ha.1 hb.1, ?_⟩
        have e : (fun x : unitAreaLocus A => (a * b) • x) ⁻¹' S =
            (fun x : unitAreaLocus A => b • x) ⁻¹' ((fun x : unitAreaLocus A => a • x) ⁻¹' S) := by
          ext x; simp [mul_smul]
        rw [e]
        exact ((qmp_smul_horocycle η hb.1).preimage_ae_eq ha.2).trans hb.2
      inv_mem' := fun {a} ha => by
        have ha1 : a⁻¹ ∈ horocycleSubgroup := inv_mem ha.1
        refine ⟨ha1, ?_⟩
        have h1 : (fun x : unitAreaLocus A => a⁻¹ • x) ⁻¹'
            ((fun x : unitAreaLocus A => a • x) ⁻¹' S) =ᵐ[η]
            (fun x : unitAreaLocus A => a⁻¹ • x) ⁻¹' S :=
          (qmp_smul_horocycle η ha1).preimage_ae_eq ha.2
        have e : (fun x : unitAreaLocus A => a⁻¹ • x) ⁻¹'
            ((fun x : unitAreaLocus A => a • x) ⁻¹' S) = S := by
          ext x; simp
        rw [e] at h1
        exact h1.symm }
  have hle : horocycleSubgroup ≤ H := (Subgroup.closure_le H).2 (range_subset_iff.2 fun t =>
    ⟨uSL_mem_horocycleSubgroup t, hinv t⟩)
  have h := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := horocycleSubgroup) (μ := η)
    hS fun g => (hle g.2).2
  rcases eventuallyEmptyOrUniv_iff'.1 h with h | h
  · exact Or.inl (ae_eq_empty.1 h)
  · exact Or.inr (ae_eq_univ.1 h)

/-- **The alternatives are null or conull, for sets which are invariant only almost surely**
(a.e. form of `Cover.lift_ae_or_of_invariant`, Corollary 7.15, tex 2617–2618 and the ergodicity
step of Lemma 7.17, tex 2741–2742): a measurable set of points of the cover which, for every `s`
and every deck map, is invariant up to a null set of the counting lift is null or conull.  Proof:
its deck saturation `T'` is strictly deck invariant and a.e. equal to it; the set of base points
whose chosen sheet lies in `T'` is a.e. `U`-invariant (the lifts of a.e. point avoid a null set,
`ae_lifts_notMem`); ergodicity of the label (`horocycle_ae_or`). -/
theorem lift_ae_or_of_ae_invariant (I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A))
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    {T : Set I.G.Mt} (hT : MeasurableSet T)
    (hu : ∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η), (SL2.uSL s • p ∈ T ↔ p ∈ T))
    (hdeck : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), (γ • p ∈ T ↔ p ∈ T)) :
    (∀ᵐ p ∂(I.G.lift η), p ∈ T) ∨ (∀ᵐ p ∂(I.G.lift η), p ∉ T) := by
  set T' : Set I.G.Mt := {p | ∀ γ : I.G.Γ, γ • p ∈ T} with hT'def
  have hT'm : MeasurableSet T' := by
    have e : T' = ⋂ γ : I.G.Γ, (fun p => γ • p) ⁻¹' T := by ext p; simp [hT'def]
    rw [e]
    exact MeasurableSet.iInter fun γ => (I.G.deck_cont γ).measurable hT
  have hT'd : ∀ (δ : I.G.Γ) p, δ • p ∈ T' ↔ p ∈ T' := by
    intro δ p
    constructor
    · intro h γ
      have := h (γ * δ⁻¹)
      rwa [mul_smul, inv_smul_smul] at this
    · intro h γ
      rw [← mul_smul]
      exact h _
  have hT'T : ∀ᵐ p ∂(I.G.lift η), (p ∈ T' ↔ p ∈ T) := by
    filter_upwards [ae_all_iff.2 hdeck] with p hp
    exact ⟨fun h => by simpa using h 1, fun h γ => (hp γ).2 h⟩
  have hT'u : ∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η), (SL2.uSL s • p ∈ T' ↔ p ∈ T') := by
    intro s
    have h1 : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), (SL2.uSL s • γ • p ∈ T ↔ γ • p ∈ T) :=
      fun γ => I.ae_deck_of_ae η γ (hu s)
    filter_upwards [ae_all_iff.2 h1] with p hp
    simp only [hT'def]
    refine forall_congr' fun γ => ?_
    rw [I.G.deck_comm]
    exact hp γ
  have hgm : MeasurableSet I.G.good :=
    I.G.measurableSet_Ωs.inter (Measure.isClosed_support (μ := μ)).measurableSet
  set Aset : Set (unitAreaLocus A) := {x | x ∈ I.G.good ∧ I.G.sec x ∈ T'} with hAdef
  have hA : MeasurableSet Aset := hgm.inter (I.G.sec_meas hT'm)
  have hinv : ∀ t : ℝ, (fun y : unitAreaLocus A => SL2.uSL t • y) ⁻¹' Aset =ᵐ[η] Aset := by
    intro t
    have hN : I.G.lift η {p | ¬ (SL2.uSL t • p ∈ T' ↔ p ∈ T')} = 0 := ae_iff.1 (hT'u t)
    filter_upwards [I.ae_lifts_notMem η hgood hN] with x hx
    simp only [hAdef, mem_preimage, mem_ofPred_eq, I.G.smul_mem_good_iff]
    refine and_congr_right fun hxg => ?_
    have hux : SL2.uSL t • x ∈ I.G.good := (I.G.smul_mem_good_iff _ x).2 hxg
    rw [← I.G.mem_iff_sec_mem hT'd hux (p := SL2.uSL t • I.G.sec x)
      (by rw [I.G.pr_smul, I.G.pr_sec x hxg.2])]
    have := hx (I.G.sec x) (I.G.pr_sec x hxg.2)
    simp only [not_not] at this
    exact this
  rcases horocycle_ae_or η hA hinv with h | h
  · right
    have h' : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → p ∉ T' := by
      filter_upwards [hgood, measure_eq_zero_iff_ae_notMem.1 h] with x hx hxA p hp hpT
      exact hxA ⟨hx, (I.G.mem_iff_sec_mem hT'd hx hp).1 hpT⟩
    filter_upwards [I.ae_lift_of_ae η h', hT'T] with p hp hp'
    exact fun hpT => hp (hp'.2 hpT)
  · left
    have h' : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → p ∈ T' := by
      filter_upwards [hgood, measure_eq_zero_iff_ae_notMem.1 h] with x hx hxA p hp
      refine (I.G.mem_iff_sec_mem hT'd hx hp).2 ?_
      by_contra hc
      exact hxA fun h2 => hc h2.2
    filter_upwards [I.ae_lift_of_ae η h', hT'T] with p hp hp'
    exact hp'.1 hp

/-- **Lemma 7.17, "it is constant almost surely, by ergodicity of `η`"** (tex 2739–2742), with the
invariance of the projected algebra under `u_s` and under the deck maps assumed only almost surely
(for each `s`, resp. each deck map); otherwise as for almost every label. -/
theorem ae_eq_projAlg_family_ae (I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A))
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (Θ : I.G.Mt → Measure (ℝ × ℝ × Q))
    [∀ p, IsFiniteMeasureOnCompacts (Θ p)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun p => ∫ z, f z ∂(Θ p))
    (hu : ∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η),
      (rayAlgSub (Θ (SL2.uSL s • p))).map prRA = (rayAlgSub (Θ p)).map prRA)
    (hdeckΘ : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η),
      (rayAlgSub (Θ (γ • p))).map prRA = (rayAlgSub (Θ p)).map prRA) :
    ∃ W₀ : Submodule ℝ (ℝ × ℝ), ∀ᵐ p ∂(I.G.lift η), (rayAlgSub (Θ p)).map prRA = W₀ := by
  obtain ⟨φ, hφ0, hdet⟩ := exists_determining_seq (E := ℝ × ℝ × Q)
  obtain ⟨qe, hqe⟩ := exists_surjective_nat ℚ
  exact ae_eq_projAlg (I.G.lift η)
    (fun T => (∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η), (SL2.uSL s • p ∈ T ↔ p ∈ T)) ∧
      (∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), (γ • p ∈ T ↔ p ∈ T)))
    (fun T hT hI => lift_ae_or_of_ae_invariant I η hgood hT hI.1 hI.2)
    (fun p F => fieldViol (Θ p) φ qe F) (fun F => measurable_fieldViol Θ hΘm φ qe F)
    (fun p => continuous_fieldViol (Θ p) φ qe) (fun p F => fieldViol_nonneg _ _ _ _)
    (fun p => rayAlgSub (Θ p))
    (fun p => by ext F; exact (fieldViol_eq_zero_iff (Θ p) φ hφ0 hdet hqe F).symm)
    (fun Pr => ⟨fun s => (hu s).mono fun p hp => by simp only [mem_ofPred_eq, hp],
      fun γ => (hdeckΘ γ).mono fun p hp => by simp only [mem_ofPred_eq, hp]⟩)

end Ergodic

end Top21

namespace Thm18
namespace StratumInputs

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox ExperimentCore StratumExp Glue18
  Meas77 RaysV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

variable {I : StratumInputs 𝔐 μ}

variable (I) in
/-- a deck map as a measurable equivalence of the marked cover -/
def deckEquiv (γ : I.G.Γ) : I.G.Mt ≃ᵐ I.G.Mt where
  toEquiv := MulAction.toPerm γ
  measurable_toFun := (I.G.deck_cont γ).measurable
  measurable_invFun := (I.G.deck_cont γ⁻¹).measurable

/-- the counting lift is invariant under the deck maps (`lift_preimage_deck`) -/
lemma map_lift_deckEquiv (η : Measure (unitAreaLocus A)) (γ : I.G.Γ) :
    (I.G.lift η).map (deckEquiv I γ) = I.G.lift η :=
  Measure.ext fun E hE => by
    rw [Measure.map_apply (deckEquiv I γ).measurable hE]
    exact I.lift_preimage_deck η γ hE

/-- a property of almost every point of the counting lift of a label holds at `u_s p` for
almost every `p` (the counting lift is `U`-invariant, `lift_map_uSL`) -/
lemma ae_uSL_of_ae (η : Measure (unitAreaLocus A))
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] (s : ℝ) {P : I.G.Mt → Prop}
    (h : ∀ᵐ p ∂(I.G.lift η), P p) : ∀ᵐ p ∂(I.G.lift η), P (SL2.uSL s • p) := by
  have hm : Measurable fun p : I.G.Mt => SL2.uSL s • p := (I.G.continuous_smul_const _).measurable
  have : ∀ᵐ p ∂((I.G.lift η).map fun p => SL2.uSL s • p), P p := by
    rw [I.lift_map_uSL (map_uSL_of_ergodic η) s]
    exact h
  exact ae_of_ae_map hm.aemeasurable this

/-- **(7.7) with a finite constant** at almost every center. -/
lemma ae_h77_fin {η : Measure (unitAreaLocus A)} {B : Type} [MeasurableSpace B]
    {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (Ψ p))
    (hrad : ∀ᵐ p ∂(I.G.lift η), ∀ K, IsCompact K → lcOf I qc η (qc p) K ≠ ∞)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lcOf I qc η (qc p) = c • ((theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p)) :
    ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      lcOf I qc η (qc p) = c₀ • ((theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p) := by
  filter_upwards [hΨc, hrad, h77] with p hc hr h
  exact Top21.exists_const_ne_top φ hc hr h

end StratumInputs
end Thm18

end RationalBilliards
