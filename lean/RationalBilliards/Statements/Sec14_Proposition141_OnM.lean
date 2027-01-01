/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec13_Lemmas131_132_OnM
import RationalBilliards.Statements.Sec14

/-!
# Proposition 14.1 with the paper's hypothesis

Paper v14, Proposition 14.1 (tex 5300–5328): "Suppose that the conclusion of Theorem 1.1 holds for
`Z`: the distributions of `a_t k Z`, for uniform rotations `k`, converge to `m`."  These are
distributions on `𝒵`, "the intrinsic orbit closure" of `Z`, that is, on the source of the immersion.
`Statements/Sec14.lean` has the proposition with the convergence in the level cover instead.  Here
the hypothesis is the convergence on `𝒵 = Sat22M.MSp`; the proof uses, as in the paper, that `m` is
the affine measure, and it does not use Theorem 1.1.

* `proposition_14_1_a_M`: situation (a), `𝒵` is the orbit closure of `X`, `ϖ` the immersion;
* `proposition_14_1_b_M`: situation (b), `𝒵` is the orbit closure of the triple cover `X̃`, and
  `ϖ = q` is the quotient map of Lemma 13.1 on `𝒵` (`IsQuotM`, `lemma_13_1_M`).

No `sorry`.  Cited theorems: [EMM15, Theorem 2.1] for `𝒵`, and [NRW20, Theorems 2.2 and 2.3] and
[Vo03, Theorem 1.3] as in the paper.
-/

open MeasureTheory Set Filter Topology Dynamics Metric
open scoped MatrixGroups ENNReal BoundedContinuousFunction Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat18Cnt Sat19 Sat20U Sat21 Sat22M

/-- change of variables under a proper map, for a function that is measurable upstairs -/
lemma lintegral_map_of_proper {N N' : Type*} [TopologicalSpace N] [T2Space N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    [Nonempty N] [TopologicalSpace N'] [T2Space N'] [MeasurableSpace N'] [BorelSpace N']
    {ϖ : N → N'} (hϖ : IsProperMap ϖ) (ν : Measure N) {f : N' → ℝ≥0∞}
    (hf : Measurable fun n => f (ϖ n)) : ∫⁻ Y, f Y ∂(ν.map ϖ) = ∫⁻ n, f (ϖ n) ∂ν := by
  obtain ⟨s, hs, hsi⟩ := exists_borel_section hϖ
  have hm := hϖ.continuous.measurable
  refine lintegral_map' ⟨fun Y => f (ϖ (s Y)), hf.comp hs, ?_⟩ hm.aemeasurable
  have h1 : ∀ᵐ Y ∂(ν.map ϖ), Y ∈ range ϖ :=
    (ae_map_iff hm.aemeasurable hϖ.isClosedMap.isClosed_range.measurableSet).2
      (Eventually.of_forall fun n => mem_range_self n)
  filter_upwards [h1] with Y hY
  rw [hsi Y hY]

variable {Z : MarkedSurface} {g : ℕ} {P : StratumPt g Z.κ}

/-- the conclusion of the proposition, from the counting theorem on `𝒵` -/
lemma conclusion_M (hP : P.IsPt Z) {g' m' : ℕ} {κ' : Fin m' → ℕ} {P' : StratumPt g' κ'}
    (ho : IsOrdinary g' κ') {ν : Measure (MSp P')} {X₀ : MSp P'} {ϖ : MSp P' → UStr P.𝔐}
    (hϖ : IsProperMap ϖ) (hX : ϖ X₀ = uproj P.𝔐 P.x)
    (h : ∃ c : ℝ, 0 < c ∧ (∀ E, MeasurableSet E → Measurable (fun n => xiU P (ϖ n) E) ∧
      ∫⁻ n, xiU P (ϖ n) E ∂ν = ENNReal.ofReal c * volume E) ∧ (∀ L, uN P.𝔐 (ϖ X₀) L < ⊤) ∧
      Tendsto (fun L : ℝ => ((uN P.𝔐 (ϖ X₀) L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c))) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c = ccyl (ν.map ϖ) (uN P.𝔐) ∧
      (∀ E, MeasurableSet E → ∫⁻ Y, xiU P Y E ∂(ν.map ϖ) = ENNReal.ofReal c * volume E) ∧
      (∀ L, Z.N L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c)) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  obtain ⟨i1, i2, i3, -⟩ := space P' ho
  have := t2Space_uStr P.cover.toCoverGeom
  have hne : Nonempty (MSp P') := ⟨X₀⟩
  have hN : ∀ L, uN P.𝔐 (ϖ X₀) L = Z.N L := fun L => by
    rw [hX, ← hP.count L]; exact uN_forget P.𝔐 P.pt L
  have hE : ∀ E, MeasurableSet E →
      ∫⁻ Y, xiU P Y E ∂(ν.map ϖ) = ENNReal.ofReal c * volume E := fun E hE => by
    rw [lintegral_map_of_proper hϖ ν (h1 E hE).1, (h1 E hE).2]
  refine ⟨c, hc, ?_, hE, fun L => by rw [← hN]; exact h2 L, by simpa only [hN] using h3⟩
  have h4 := hE (closedBall 0 1) isClosed_closedBall.measurableSet
  have hπ : ENNReal.ofReal π ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  simp only [xiU_closedBall] at h4
  rw [ccyl, h4, Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.mul_div_cancel_right hπ ENNReal.ofReal_ne_top).symm

/-- **Proposition 14.1 (counting from circle limits), situation (a)** (tex 5300–5328): "Every
obstacle of `X` is a zero and `X` has genus at least two.  Put `Z = X`, let `𝒵` be the intrinsic
orbit closure of `X` with its affine probability measure `m`, and let `ϖ` be the immersion of `𝒵` in
the stratum."

`X` is the marked surface `Z`, `P` a point of a level cover of its stratum; `𝒵 = MSp P`, `ϖ = imm`;
`m = ν` is the measure over the affine measure `μ` of the level cover (`Sat22M.measure`: there is
exactly one, and it is an ergodic probability measure of full support); `X₀` is any point of `𝒵`
over `X`.  "Suppose that the conclusion of Theorem 1.1 holds for `Z`" is `hlim`.  "Then the measure
`μ = ϖ_* m` satisfies `∫ ξ_Y dμ(Y) = c dv` for a constant `0 < c < ∞`, and `N_X(L) ~ π c L²`".
Added: the counts are finite, `c = c_cyl(μ)`, and `ϖ_* m` is `μ_X` (tex 5323–5328). -/
theorem proposition_14_1_a_M (hP : P.IsPt Z) (ho : IsOrdinary g Z.κ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g Z.κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) {X₀ : MSp P} (hX : X₀.imm = uproj P.𝔐 P.x)
    (hlim : ∀ φ : MSp P →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • X₀)) atTop (𝓝 (∫ n, φ n ∂ν))) :
    (∃ ρ : Measure P.𝔐.Stratum, IsMuX P ρ ∧ ν.map OrbitSrc.imm = ρ.map (forget P.𝔐)) ∧
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c = ccyl (ν.map OrbitSrc.imm) (uN P.𝔐) ∧
      (∀ E, MeasurableSet E →
        ∫⁻ Y, xiU P Y E ∂(ν.map OrbitSrc.imm) = ENNReal.ofReal c * volume E) ∧
      (∀ L, Z.N L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c)) := by
  have hm : Nonempty (Fin Z.m) := ⟨⟨0, P.admissible.2.1⟩⟩
  have hprop : IsProperMap (OrbitSrc.imm : MSp P → UStr P.𝔐) := (space P ho).2.2.2.2.2.1
  refine ⟨⟨μ.map P.𝔐.proj, Or.inl ⟨ho, μ, hμ, rfl⟩, ?_⟩, conclusion_M hP ho hprop hX ?_⟩
  · rw [hν, Measure.map_map (continuous_forget P.𝔐).measurable P.𝔐.measurable_proj]; rfl
  have hae : μ (closure (MulAction.orbit SL(2, ℝ) P.x))ᶜ = 0 := compl_null hμ.support
  refine counting_M (ϖ := OrbitSrc.imm) (S := id) P ho hμ hν hX hlim (fun n y _ h => h)
    (fun z _ h => smul_cylinders P.𝔐 z h)
    (fun z _ => persistAt_cylinders P.𝔐 (fun z _ => nonempty_cylinder P.𝔐 ho.1 ho.2 z) z) ?_
    (fun L => ⟨L, ((Z.m * (∑ i, Z.κ i + 1) : ℕ) : ℝ≥0∞), ENNReal.natCast_ne_top _, fun z _ => by
      have h := cylCount_le (α := P.𝔐.α (z : P.X)) P.𝔐.spec.1 L
      have h' := ENat.toENNReal_le.2 h
      rw [ENat.toENNReal_mul, mul_comm] at h'
      exact h'⟩) fun z _ => nonempty_cylinder P.𝔐 ho.1 ho.2 z
  filter_upwards [ae_upperAt_cylinders P.𝔐 (periodsLinear P.𝔐) μ hμ.affine
    fun z _ => nonempty_cylinder P.𝔐 ho.1 ho.2 z, measure_eq_zero_iff_ae_notMem.1 hae] with z h1 h2
  rw [notMem_compl_iff, ← hμ.support] at h2
  have h3 := h1 h2
  rwa [hμ.support] at h3

/-- **Proposition 14.1, situation (b)** (tex 5300–5328): "`X` has at least two obstacles.  Let
`Z = X̃` be a cover as in Section 13.1, let `𝒵` be the intrinsic orbit closure of `X̃` with its
affine probability measure `m = μ̃`, and let `ϖ = q` be the quotient map of Lemma 13.1."

`X̃ = P'` (`hc`), `𝒵 = MSp P'`, `m = ν`, and `q` is the map of `lemma_13_1_M`, on `𝒵` (`hq`).  The
hypothesis `hlim` and the conclusion are as in situation (a). -/
theorem proposition_14_1_b_M (hP : P.IsPt Z) (hm : 2 ≤ Z.m)
    {P' : StratumPt (upGenus g Z.m) (upOrder Z.κ)} (hc : Covers P.𝔐 P'.𝔐 P'.x P.x)
    {q : MSp P' → UStr P.𝔐} (hq : IsQuotM P P' q) {μ' : Measure (unitAreaLocus P'.A)}
    (hμ' : IsOrbitMeasure (upGenus g Z.m) (upOrder Z.κ) P'.x μ') {ν : Measure (MSp P')}
    (hν : ν.map OrbitSrc.imm = μ'.map (uproj P'.𝔐)) {X₀ : MSp P'}
    (hX : X₀.imm = uproj P'.𝔐 P'.x)
    (hlim : ∀ φ : MSp P' →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • X₀)) atTop (𝓝 (∫ n, φ n ∂ν))) :
    (∃ ρ : Measure P.𝔐.Stratum, IsMuX P ρ ∧ ν.map q = ρ.map (forget P.𝔐)) ∧
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c = ccyl (ν.map q) (uN P.𝔐) ∧
      (∀ E, MeasurableSet E → ∫⁻ Y, xiU P Y E ∂(ν.map q) = ENNReal.ofReal c * volume E) ∧
      (∀ L, Z.N L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c)) := by
  have ho' := isOrdinary_up P.admissible.1 hm (κ := Z.κ)
  obtain ⟨-, q₀, h₀⟩ := lemma131 hc
  refine ⟨definition_13_3_M hm hc hq hμ' hν,
    conclusion_M hP ho' (hq.isProperMap hμ' hc) (hq.base hc hX) ?_⟩
  have hm0 : Nonempty (Fin Z.m) := ⟨⟨0, by omega⟩⟩
  have hop : IsOpenMap P.𝔐.proj := fun s hs => P.cover.toCoverGeom.deckQuotient.isOpen_image hs
  set M := closure (MulAction.orbit SL(2, ℝ) P'.x) with hM
  have hsmM : ∀ (g' : SL(2, ℝ)) z, z ∈ M → g' • z ∈ M := fun g' z hz => smul_mem_orbCl g' hz
  -- the surface below
  have hbelow : ∀ z ∈ M, ∃ y, Covers P.𝔐 P'.𝔐 z y ∧ Qx q₀ z = P.𝔐.proj y := fun z hz => by
    obtain ⟨y, hy, hqy⟩ := h₀.quot ⟨z, hz⟩
    exact ⟨y, hy, (Qx_of_mem hz).trans hqy⟩
  have hQs : ∀ z ∈ M, ∀ g' : SL(2, ℝ), Qx q₀ (g' • z) = g' • Qx q₀ z := fun z hz g' => by
    rw [Qx_of_mem hz, Qx_of_mem (hsmM g' z hz)]
    exact h₀.equivariant g' ⟨z, hz⟩
  have hne : ∀ z ∈ M, Nonempty (CylS P.𝔐 (Qx q₀ z)) := fun z hz => by
    obtain ⟨y, ⟨pr, τ, hc⟩, hqy⟩ := hbelow z hz
    obtain ⟨c'⟩ := nonempty_cylinder P'.𝔐 ho'.1 ho'.2 z
    obtain ⟨c⟩ := nonempty_down hc c'
    obtain ⟨e, -⟩ := exists_cyl_equiv
      (TranslationStructure.IsMarkedDiffeoEquiv.symm (equiv_rep P.𝔐 hqy.symm))
    exact ⟨e c⟩
  have hcount : ∀ z ∈ M, ∀ L, cylN P.𝔐 (Qx q₀ z) L ≤ cylCount (P'.𝔐.α (z : P'.X)) (√3 * L) :=
      fun z hz L => by
    obtain ⟨y, ⟨pr, τ, hc⟩, hqy⟩ := hbelow z hz
    rw [hqy, cylN_proj]
    exact cylCount_le_up hc L
  -- heights below, from heights above
  have htall : ∀ z ∈ M, ∀ B r, 0 < r → (∀ 𝓛, IsNatural (P'.𝔐.α (z : P'.X)) 𝓛 →
      ∀ c : Cylinder (P'.𝔐.α (z : P'.X)), ‖c.vec‖ ≤ √3 * B → Tall 𝓛 c r) →
      TallS P.𝔐 B r (Qx q₀ z) := by
    intro z hz B r hr h 𝓛 h𝓛 c hcB
    obtain ⟨y, ⟨pr, τ, hc⟩, hqy⟩ := hbelow z hz
    obtain ⟨𝓛', h𝓛'⟩ := exists_natural (P'.𝔐.α (z : P'.X))
    obtain ⟨𝓛₁, h𝓛₁⟩ := exists_natural (P.𝔐.α (y : P.X))
    obtain ⟨e, he, heT⟩ := exists_cyl_equiv (equiv_rep P.𝔐 hqy.symm)
    obtain ⟨c', hA, hc'n⟩ := exists_above hc (e c)
    have h3 : ‖(e c).vec‖ = ‖c.vec‖ := by rcases he c with h | h <;> rw [h]; rw [norm_neg]
    refine heT h𝓛₁ h𝓛 c hr (hA.tall hc h𝓛' h𝓛₁ hr (h 𝓛' h𝓛' c' (hc'n.trans ?_)))
    rw [h3]
    exact mul_le_mul_of_nonneg_left hcB (Real.sqrt_nonneg _)
  have hpersS := persistAt_stratum P.𝔐 hop (M := range q₀) (fun z hz => by
    obtain ⟨v, rfl⟩ := hz
    have := hne v.1 v.2
    rwa [Qx_of_mem v.2] at this)
  have hQr : ∀ z ∈ M, Qx q₀ z ∈ range q₀ := fun z hz => ⟨⟨z, hz⟩, (Qx_of_mem hz).symm⟩
  refine counting_M (ϖ := q) (S := fun z => rep P.𝔐 (Qx q₀ z)) P' ho' hμ' hν hX hlim
    (fun n y hy h => ?_) (fun z hz g' => ?_) (fun z hz F ε hε => ?_) ?_ (fun L => ?_) hne
  · rw [hq.eq_forget h₀ ⟨y, hy⟩ h, ← Qx_of_mem (q := q₀) hy, ← forget_proj, proj_rep]
  · show ∃ e : CylS P.𝔐 (Qx q₀ (g' • z)) ≃ CylS P.𝔐 (Qx q₀ z), ∀ i : CylS P.𝔐 (Qx q₀ (g' • z)),
        i.vec = matAct g' (e i).vec ∨ i.vec = -matAct g' (e i).vec
    rw [hQs z hz g']; exact smul_cylS P.𝔐 _ g'
  · exact (tendsto_nhdsWithin_iff.2 ⟨tendsto_Qx h₀ hz,
      eventually_nhdsWithin_of_forall hQr⟩).eventually (hpersS (Qx q₀ z) F ε hε)
  · have hae : μ' Mᶜ = 0 := compl_null hμ'.support
    filter_upwards [ae_tall P'.𝔐 (periodsLinear P'.𝔐) μ' hμ'.affine,
      measure_eq_zero_iff_ae_notMem.1 hae] with z h1 h2
    rw [notMem_compl_iff] at h2
    rw [hμ'.support] at h1
    intro B ε hε
    obtain ⟨r, hr, hT⟩ := h1 h2 (√3 * B)
    filter_upwards [hT, self_mem_nhdsWithin,
      (tendsto_Qx h₀ h2).eventually (upper_stratum P.𝔐 hop (hne z h2) (B := B) hr hε)]
      with y k1 k2 k3
    exact k3 (htall y k2 B r hr k1)
  · refine ⟨√3 * L, ((Z.m * (∑ i, upOrder Z.κ i + 1) : ℕ) : ℝ≥0∞), ENNReal.natCast_ne_top _,
      fun z hz => ?_⟩
    have h := (hcount z hz L).trans
      (cylCount_le (α := P'.𝔐.α (z : P'.X)) P'.𝔐.spec.1 (√3 * L))
    have h' := ENat.toENNReal_le.2 h
    rw [ENat.toENNReal_mul, mul_comm] at h'
    exact h'

end Paper
end RationalBilliards
