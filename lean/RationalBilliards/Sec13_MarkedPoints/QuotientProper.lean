/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.FinitelyManyCovers
import RationalBilliards.Sec13_MarkedPoints.FiniteFibres

/-!
# Lemma 13.2 (ii) without the compactness criterion, and Section 13 together

"For properness, let `Ỹ_i ∈ M̃` with `q(Ỹ_i) → Y` in `H₁(κ)`.  Over a small marked chart at `Y`
there are only finitely many monodromies of the punctured surface into `ℤ/3`, and for each fixed
monodromy the cover varies continuously … Passing to a subsequence with constant monodromy, the
surfaces underlying the `Ỹ_i` converge in the upstairs stratum" (tex 5194–5200).

* `exists_conv_covers`: surfaces of the stratum upstairs that cover a convergent sequence have a
  convergent subsequence: the small change of the form below is pulled back, and the path of
  structures upstairs lifts to the stratum and ends at one of the finitely many covers of the limit;
* **`isProperMap_quot'`**, **`lemma132_ii`** (tex 5170, 5187–5200);
* **`section13`**: Lemmas 13.1 and 13.2 and Proposition 13.4 (i), (ii) from the triple cover and
  Theorem 1.1 at `X̃`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}

/-- a limit of covers of converging structures is a cover of the limit -/
lemma cover_limit {z : ℕ → X'} {z₀ : X'} (hz : Tendsto z atTop (𝓝 z₀))
    {b : ℕ → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {b₀ : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hb : Conv b b₀) (h : ∀ n, ∃ π τ, IsTripleCover (𝔐'.α (z n)) (b n) π τ) :
    ∃ π τ, IsTripleCover (𝔐'.α z₀) b₀ π τ := by
  obtain ⟨a, a₀, ha, hae, ha₀⟩ := exists_conv 𝔐' hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 hae
  have h1 : ∀ n, ∃ π τ, IsTripleCover (a (n + N)) (b (n + N)) π τ := fun n => by
    obtain ⟨π, τ, hc⟩ := h (n + N)
    exact hc.congr (hN _ (Nat.le_add_left N n)).symm (TranslationStructure.IsMarkedDiffeoEquiv.refl
        _)
  choose π τ hπ using h1
  obtain ⟨π₀, τ₀, h₀⟩ := (ha.subseq (tendsto_add_atTop_nat N)).triple_limit
    (hb.subseq (tendsto_add_atTop_nat N)) hπ
  exact h₀.congr ha₀ (TranslationStructure.IsMarkedDiffeoEquiv.refl _)

/-- **covers of a convergent sequence have a convergent subsequence** (tex 5194–5200) -/
theorem exists_conv_covers {z : ℕ → X'} {y : ℕ → X} {y₀ : X} (hy : Tendsto y atTop (𝓝 y₀))
    (hc : ∀ n, CovX 𝔐 𝔐' (z n) (y n)) :
    ∃ (w : X') (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 w) := by
  obtain ⟨C, -⟩ := exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) y₀)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) y₀)
  obtain ⟨θ, hθ, hdθ, -⟩ := exists_dual C
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β y₀) hθ
  obtain ⟨ε₁, hε₁, hbd⟩ := exists_bdd (C.β y₀) hθ (c := 1 / 10) (by norm_num)
  have hv : Tendsto (fun n => C.E (y n) - C.E y₀) atTop (𝓝 0) := by
    have := ((C.E_cont C.mem).tendsto.comp hy).sub_const (C.E y₀)
    rwa [sub_self] at this
  have h0 : ∀ r > 0, ∀ᶠ u in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖u‖ < r :=
    fun r hr => by
      filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hr] with v hv using mem_ball_zero_iff.1 hv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hv.eventually (rep_dual C hθ hdθ hB)).and
    (hy.eventually C.Z_E)).and (hv.eventually ((h0 _ hB.pos).and (h0 _ hε₁))))
  let u : ℕ → Fin (abelianPeriodDim g m) → ℂ := fun n => C.E (y (n + N)) - C.E y₀
  have hul : Tendsto u atTop (𝓝 0) := hv.comp (tendsto_add_atTop_nat N)
  have hu : ∀ n, (𝔐.α (y (n + N))).IsMarkedDiffeoEquiv (B (u n)) ∧ ‖u n‖ < ε ∧ ‖u n‖ < ε₁ :=
    fun n => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hN (n + N) (Nat.le_add_left N n)
      rw [a2] at a1
      exact ⟨a1, a3, a4⟩
  -- the parameters of the path below
  let p : ℕ → unitInterval → Fin (abelianPeriodDim g m) → ℂ := fun n s =>
    ((1 - (s : ℝ) : ℝ) : ℂ) • u n
  have hpn : ∀ n s, ‖p n s‖ ≤ ‖u n‖ := fun n s => by
    simp only [p]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])
  have hpε : ∀ n s, ‖p n s‖ < ε := fun n s => (hpn n s).trans_lt (hu n).2.1
  -- the paths upstairs
  have hpath : ∀ n, ∃ c : unitInterval → X', Continuous c ∧ c 0 = z (n + N) ∧
      ∀ s, ∃ π τ, IsTripleCover (𝔐'.α (c s)) (B (p n s)) π τ := by
    intro n
    obtain ⟨π, τ, hcov⟩ := hc (n + N)
    obtain ⟨π, τ, hcov⟩ := hcov.congr (TranslationStructure.IsMarkedDiffeoEquiv.refl _) (hu n).1
    have hψ := lin_mem hθ (u n)
    set ψ := lin θ (u n) with hψd
    have hcv : cv (B (u n)) = cv (C.β y₀) + ψ := hB.cv_eq _ (hu n).2.1
    have hb1 : Bdd (C.β y₀) (1 / 10) ψ := hbd _ (hu n).2.2
    have hb2 : Bdd (B (u n)) (1 / 9) ψ := fun x v => by
      have e1 := hb1 x v
      have e4 : cv (B (u n)) x v = cv (C.β y₀) x v + ψ x v :=
        congrArg (fun η : FF 𝔐.S₀ => η x v) hcv
      have e2 : ‖cv (C.β y₀) x v‖ ≤ ‖cv (B (u n)) x v‖ + ‖ψ x v‖ := by
        have e3 : cv (C.β y₀) x v = cv (B (u n)) x v - ψ x v := by rw [e4]; ring
        rw [e3]; exact norm_sub_le _ _
      linarith
    have hη : ∀ i : Fin 1, (fun _ : Fin 1 => up π ψ) i ∈ VF 𝔐'.p₀ := fun _ => hcov.up_mem hψ
    let v : unitInterval → Fin 1 → ℂ := fun t _ => ((-(t : ℝ) : ℝ) : ℂ)
    have hvs : ∀ t, Small (𝔐'.α (z (n + N))) (lin (fun _ : Fin 1 => up π ψ) (v t)) :=
      fun t x w => by
        rw [lin_apply, Fin.sum_univ_one, norm_mul]
        have e1 := hcov.up_bdd hb2 x w
        have e2 : ‖v t 0‖ ≤ 1 := by
          simp only [v]
          rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg t.2.1]; exact t.2.2
        have e3 := mul_le_mul e2 e1 (norm_nonneg _) zero_le_one
        have e4 := norm_nonneg (cv (𝔐'.α (z (n + N))) x w)
        linarith
    choose b hb using fun t =>
      exists_add 𝔐'.spec.1 (𝔐'.α (z (n + N))) (lin_mem hη (v t)) (hvs t)
    have hv0 : lin (fun _ : Fin 1 => up π ψ) (v 0) = 0 := by
      funext x; ext w; rw [lin_apply, Fin.sum_univ_one]; simp [v]
    obtain ⟨c, hcc, hc0, hce⟩ := 𝔐'.spec.2.2.2.2.2.1 (z (n + N)) b
      (family (𝔐'.α (z (n + N))) (fun i => (hη i).1) (g := v) (by simp only [v]; fun_prop) hb)
      (equiv_of_cv (by rw [hb, hv0, add_zero]))
    refine ⟨c, hcc, hc0, fun s => ?_⟩
    have h1 : lin (fun _ : Fin 1 => up π ψ) (v s) = up π (v s 0 • ψ) := by
      funext x; ext w
      rw [lin_apply, Fin.sum_univ_one]
      change v s 0 * (_ * ψ (π x) (dm π x w)) = _ * (v s 0 * ψ (π x) (dm π x w))
      ring
    have h2 : cv (B (p n s)) = cv (B (u n)) + v s 0 • ψ := by
      rw [hB.cv_eq _ (hpε n s), hcv]
      funext x; ext w
      change cv (C.β y₀) x w + lin θ (p n s) x w =
        cv (C.β y₀) x w + lin θ (u n) x w + v s 0 * lin θ (u n) x w
      have h3 : lin θ (p n s) x w = ((1 - (s : ℝ) : ℝ) : ℂ) * lin θ (u n) x w := by
        rw [lin_apply, lin_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [p, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [h3]; simp only [v]; push_cast; ring
    exact (hcov.add (by rw [hb s, h1]) h2).congr (hce s).symm
      (TranslationStructure.IsMarkedDiffeoEquiv.refl _)
  choose c hcc hc0 hcs using hpath
  have hpconv : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → unitInterval,
      Conv (fun n => B (p (φ n) (s n))) (C.β y₀) := fun φ hφ s =>
    hB.conv_zero (fun n => hpε _ _) (squeeze_zero_norm (fun n => hpn (φ n) (s n)) (by
      have := (hul.comp hφ).norm; rwa [norm_zero] at this))
  -- the ends of the paths
  have hF := finite_covers (𝔐 := 𝔐) (𝔐' := 𝔐') y₀
  have hend : ∀ n, c n 1 ∈ {w | CovX 𝔐 𝔐' w y₀} := fun n => by
    obtain ⟨π, τ, h⟩ := hcs n 1
    have h1 : p n 1 = 0 := by simp [p]
    rw [h1] at h
    exact h.congr (TranslationStructure.IsMarkedDiffeoEquiv.refl _)
      (hB.zero.trans (C.eqv _ C.mem))
  obtain ⟨w, hw⟩ : ∃ w, ∃ᶠ n in atTop, c n 1 = w := by
    by_contra hno
    push Not at hno
    have h1 : ∀ᶠ n in atTop, ∀ w ∈ {w | CovX 𝔐 𝔐' w y₀}, c n 1 ≠ w :=
      (Filter.eventually_all_finite hF).2 fun w _ => hno w
    obtain ⟨n, hn⟩ := h1.exists
    exact hn _ (hend n) rfl
  obtain ⟨φ, hφ, hφw⟩ := extraction_of_frequently_atTop hw
  refine ⟨w, fun n => φ n + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, fun O hO => ?_⟩
  change ∀ᶠ n in atTop, z (φ n + N) ∈ O
  -- an exit time
  have hO' : O ∩ ({w | CovX 𝔐 𝔐' w y₀} \ {w})ᶜ ∈ 𝓝 w :=
    inter_mem hO ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds hO'
  by_contra hcon
  have hex : ∀ n, z (φ n + N) ∉ O → ∃ s, c (φ n) s ∈ K \ interior K := by
    intro n hn
    by_contra hno
    push Not at hno
    obtain ⟨s, -, hs1, hs2⟩ := (isPreconnected_univ : IsPreconnected (univ : Set unitInterval))
      (c (φ n) ⁻¹' interior K) (c (φ n) ⁻¹' Kᶜ)
      (isOpen_interior.preimage (hcc _)) (hKc.isClosed.isOpen_compl.preimage (hcc _))
      (fun s _ => by
        by_cases hs : c (φ n) s ∈ K
        · by_contra hh
          exact hno s ⟨hs, fun h => hh (Or.inl h)⟩
        · exact Or.inr hs)
      ⟨1, mem_univ _, by rw [mem_preimage, hφw]; exact mem_interior_iff_mem_nhds.2 hK⟩
      ⟨0, mem_univ _, fun h => hn (hKO (hc0 (φ n) ▸ h)).1⟩
    exact hs2 (interior_subset hs1)
  classical
  let s : ℕ → unitInterval := fun n =>
    if h : ∃ s, c (φ n) s ∈ K \ interior K then h.choose else 0
  have hs : ∃ᶠ n in atTop, c (φ n) (s n) ∈ K \ interior K :=
    (not_eventually.1 hcon).mono fun n hn => by
      have h := hex n hn
      simp only [s, h, ↓reduceDIte]
      exact h.choose_spec
  obtain ⟨χ, hχ, hh⟩ := extraction_of_frequently_atTop hs
  obtain ⟨k, hk, ψ, hψ, hlk⟩ := (hKc.diff isOpen_interior).tendsto_subseq hh
  have h2 := cover_limit hlk
    (hpconv (fun n => φ (χ (ψ n))) (hφ.tendsto_atTop.comp (hχ.tendsto_atTop.comp hψ.tendsto_atTop))
      fun n => s (χ (ψ n))) fun n => hcs (φ (χ (ψ n))) (s (χ (ψ n)))
  obtain ⟨π, τ, h2⟩ := h2
  have h2' : CovX 𝔐 𝔐' k y₀ :=
    h2.congr (TranslationStructure.IsMarkedDiffeoEquiv.refl _) (C.eqv _ C.mem)
  have h3 : k = w := by
    by_contra hne
    exact (hKO hk.1).2 ⟨h2', hne⟩
  exact hk.2 (h3 ▸ mem_interior_iff_mem_nhds.2 hK)

variable {x' : unitAreaLocus A'} {x : unitAreaLocus A} {q : OrbCl x' → 𝔐.Stratum}

/-- the surfaces of the orbit closure that cover a surface of a compact set form a compact set -/
theorem isCompact_covers {K : Set (unitAreaLocus A)} (hK : IsCompact K) :
    IsCompact {u : OrbCl x' | ∃ k ∈ K, Covers 𝔐 𝔐' u.1 k} := by
  let _ : MetricSpace X' := TopologicalSpace.metrizableSpaceMetric X'
  have : IsQuadraticConeScaling A' := hS'.periodManifold.isQuadraticConeScaling
  refine IsSeqCompact.isCompact fun u hu => ?_
  choose k hkK hk using hu
  obtain ⟨y₀, hy₀, φ, hφ, hl⟩ := hK.tendsto_subseq hkK
  obtain ⟨w, ψ, hψ, hw⟩ := exists_conv_covers (𝔐 := 𝔐) (𝔐' := 𝔐')
    (z := fun n => ((u (φ n) : unitAreaLocus A') : X')) (y := fun n => (k (φ n) : X))
    ((continuous_subtypeVal.tendsto y₀).comp hl) fun n => hk (φ n)
  have hwA : w ∈ unitAreaLocus A' := (isClosed_unitAreaLocus A').mem_of_tendsto hw
    (Eventually.of_forall fun n => (u (φ (ψ n)) : unitAreaLocus A').2)
  have hw1 : Tendsto (fun n => (u (φ (ψ n)) : unitAreaLocus A')) atTop (𝓝 ⟨w, hwA⟩) :=
    tendsto_subtype_rng.2 hw
  have hwO : (⟨w, hwA⟩ : unitAreaLocus A') ∈ closure (MulAction.orbit SL(2, ℝ) x') :=
    isClosed_closure.mem_of_tendsto hw1 (Eventually.of_forall fun n => (u (φ (ψ n))).2)
  refine ⟨⟨_, hwO⟩, ⟨y₀, hy₀, ?_⟩, φ ∘ ψ, hφ.comp hψ, tendsto_subtype_rng.2 hw1⟩
  exact covers_of_tendsto hw1 (hl.comp hψ.tendsto_atTop) (Eventually.of_forall fun n => hk _)

/-- **`q` is proper** (Lemma 13.2 (ii), tex 5170, 5194–5200) -/
theorem isProperMap_quot' (G : 𝔐.CoverGeom) (hq : IsQuotMap 𝔐 𝔐' x' x q) : IsProperMap q := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have D := G.deckQuotient
  refine isProperMap_iff_ultrafilter.2 ⟨hq.continuous, fun 𝒰 z hz => ?_⟩
  obtain ⟨y, rfl⟩ := 𝔐.isQuotientMap_proj.surjective z
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
  have hV : 𝔐.proj '' interior K ∈ 𝓝 (𝔐.proj y) :=
    (D.isOpen_image isOpen_interior).mem_nhds ⟨y, mem_interior_iff_mem_nhds.2 hyK, rfl⟩
  have hSc := isCompact_covers (𝔐 := 𝔐) (𝔐' := 𝔐') (x' := x') hK
  have hS𝒰 : {u : OrbCl x' | ∃ k ∈ K, Covers 𝔐 𝔐' u.1 k} ∈ (𝒰 : Filter (OrbCl x')) := by
    filter_upwards [hz hV] with y' hy'
    obtain ⟨k, hk, hkq⟩ := hy'
    obtain ⟨w, ⟨π, τ, hc⟩, hqw⟩ := hq.quot y'
    exact ⟨k, interior_subset hk, hc.congr (TranslationStructure.IsMarkedDiffeoEquiv.refl _)
      (𝔐.proj_eq_proj_iff.1 (hqw.symm.trans hkq.symm))⟩
  obtain ⟨w, -, hw⟩ := hSc.ultrafilter_le_nhds' 𝒰 hS𝒰
  refine ⟨w, ?_, hw⟩
  -- limits in the stratum are unique
  have h2 : Tendsto q 𝒰 (𝓝 (q w)) := (hq.continuous.tendsto w).mono_left hw
  have : (Filter.comap 𝔐.proj (𝒰.map q : Filter 𝔐.Stratum)).NeBot :=
    (Ultrafilter.neBot _).comap_of_surj 𝔐.isQuotientMap_proj.surjective
  let 𝒱 : Ultrafilter (unitAreaLocus A) :=
    Ultrafilter.of (Filter.comap 𝔐.proj (𝒰.map q : Filter 𝔐.Stratum))
  have h3 : Tendsto 𝔐.proj 𝒱 (𝒰.map q : Filter 𝔐.Stratum) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  have hpr := (isProperMap_iff_ultrafilter.1 D.isProperMap).2
  obtain ⟨u₁, e₁, hu₁⟩ := hpr (h3.mono_right hz)
  obtain ⟨u₂, e₂, hu₂⟩ := hpr (h3.mono_right h2)
  rw [← e₁, ← e₂, tendsto_nhds_unique (f := id) hu₂ hu₁]

/-- **Lemma 13.2 (ii)** (tex 5170, proof 5187–5200): "`q` is proper and has finite fibres" -/
theorem lemma132_ii (G : 𝔐.CoverGeom) (hq : IsQuotMap 𝔐 𝔐' x' x q) : Lemma132_ii q :=
  ⟨isProperMap_quot' G hq, finite_fibres hq (isProperMap_quot' G hq)⟩

/-- **Section 13**: Lemma 13.1, Lemma 13.2 (i), (ii), (iii), Proposition 13.4 (i) with the affine
clause, and (ii), from the triple cover `X̃ → X`, the finite level cover downstairs and Theorem 1.1
at `X̃` (tex 5117–5262). -/
theorem section13 (h0 : Covers 𝔐 𝔐' x' x) (G : 𝔐.CoverGeom) {μ' : Measure (unitAreaLocus A')}
    (hμ : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ')
    (hlim : CircleLimit (upGenus g m) (upOrder κ) x' μ') :
    (∀ y' : OrbCl x', UniqueDeckThree (𝔐'.α ((y' : unitAreaLocus A') : X'))) ∧
    ∃ q : OrbCl x' → 𝔐.Stratum, IsQuotMap 𝔐 𝔐' x' x q ∧ Lemma132_i q 𝔐' ∧ Lemma132_ii q ∧
      range q = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) ∧
      ErgodicSMul SL(2, ℝ) 𝔐.Stratum (muX q μ') ∧
      (muX q μ').support = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) ∧
      LocallyAffine (muX q μ') ∧
      ∀ φ : 𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • 𝔐.proj x)) atTop
        (𝓝 (∫ z, φ z ∂(muX q μ'))) := by
  obtain ⟨h1, q, hq⟩ := lemma131 h0
  have hi := lemma132_i hq
  have h2 := lemma132_ii G hq
  obtain ⟨h3, h4⟩ := prop134_i hq h2.proper hμ
  exact ⟨h1, q, hq, hi, h2, lemma132_iii hq h2.proper, h3, h4, locallyAffine_muX hq hi h2 hμ,
    prop134_ii hq hμ hlim⟩

end Sec13
end RationalBilliards
