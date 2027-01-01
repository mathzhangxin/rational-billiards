/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ClosedRelation
import RationalBilliards.Sec13_MarkedPoints.PeriodsAlongPaths

/-!
# Lemma 13.2 (ii): the quotient map has finite fibres

`finite_fibres` (tex 5170, 5187–5194): if `q` is proper, its fibres are finite.  A fibre is compact;
if it is infinite, distinct surfaces `Ỹ_n` of the fibre converge to a surface `Ỹ_∞` of the fibre.
All are cyclic triple covers of one surface `Y`, and along an ultrafilter the projections converge
to that of `Ỹ_∞` (`Conv.triple_ultralimit`).  So the images in `Y` of an arc between zeros are close
and have the same ends, hence the same period (`period_close`); the `Ỹ_n` have the period
coordinates of `Ỹ_∞`, a contradiction.  (The paper counts the homomorphisms of the fundamental group
into `ℤ/3`.)

Lemma 13.2 (ii) itself is `lemma132_ii` (`Sec13_MarkedPoints/QuotientProper.lean`).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Moduli

section Surface

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}

/-- "Its periods are obtained by projecting … and rescaling" (tex 5154–5155): the period downstairs
of the image of a path is `√3` times the period upstairs -/
theorem IsTripleCover.pathPeriod {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀} (h : IsTripleCover α' α π τ)
    {γ : ℝ → T₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    α.pathPeriod (fun t => π (γ t)) = (√3 : ℝ) * α'.pathPeriod γ := by
  have h1 : ∀ t, pathVelocity α (fun t => π (γ t)) t = ((√3 : ℝ) : ℂ) * pathVelocity α' γ t :=
    fun t => h.velocity (hγ.mdifferentiable one_ne_zero t)
  have h2 : ∫ t in (0 : ℝ)..1, pathVelocity α (fun t => π (γ t)) t =
      ∫ t in (0 : ℝ)..1, ((√3 : ℝ) : ℂ) * pathVelocity α' γ t :=
    intervalIntegral.integral_congr fun t _ => h1 t
  rw [intervalIntegral.integral_const_mul] at h2
  exact h2

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma CConv.const {Y : Type*} [TopologicalSpace Y] {l : Filter ℕ} {f : Y → S₀}
    (hf : Continuous f) : CConv l (fun _ => f) f := fun x₀ =>
  (hf.tendsto x₀).comp tendsto_snd

lemma Conv.const (α : TranslationStructure S₀ p₀ κ) : Conv (fun _ => α) α :=
  fun _ _ _ _ _ ε hε => Eventually.of_forall fun _ _ _ v => by
    rw [sub_self, norm_zero]; positivity

/-- **the periods of converging covers of one surface are eventually constant** -/
theorem period_eventually_eq {a : ℕ → TranslationStructure T₀ q₀ (upOrder κ)}
    {a₀ : TranslationStructure T₀ q₀ (upOrder κ)} (h : Conv a a₀)
    (hc : ∀ n, ∃ π τ, IsTripleCover (a n) α π τ) {J : Type} [Finite J] {γ : J → ℝ → T₀}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 ∈ range q₀ ∧ γ j 1 ∈ range q₀) :
    ∃ᶠ n in atTop, ∀ j, (a n).pathPeriod (γ j) = a₀.pathPeriod (γ j) := by
  choose π τ hπ using hc
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨π₀, τ₀, h₀, hlim⟩ := h.triple_ultralimit (Conv.const α) hπ l hl
  have h1 : ∀ j, ∀ᶠ n in (l : Filter ℕ), (a n).pathPeriod (γ j) = a₀.pathPeriod (γ j) := by
    intro j
    obtain ⟨hs, ⟨i, hi⟩, ⟨i', hi'⟩⟩ := hγ j
    have h2 := period_close (a := fun _ => α) (l := (l : Filter ℕ))
      (δ := fun n t => π n (γ j t)) (δ₀ := fun t => π₀ (γ j t))
      (fun n => (hπ n).isScale.contMDiff.1.comp hs) (h₀.isScale.contMDiff.1.comp hs)
      (hlim.comp (CConv.const hs.continuous))
      (fun n => by simp only [← hi, (hπ n).map_marked, h₀.map_marked])
      (fun n => by simp only [← hi', (hπ n).map_marked, h₀.map_marked])
    filter_upwards [h2] with n hn
    rw [(hπ n).pathPeriod hs, h₀.pathPeriod hs] at hn
    exact mul_left_cancel₀ (by simp) hn
  exact (Filter.eventually_all.2 h1).frequently.filter_mono hl

end Surface

section Setting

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
  {x' : unitAreaLocus A'} {x : unitAreaLocus A} {q : OrbCl x' → 𝔐.Stratum}

/-- **covers of one surface do not accumulate** -/
theorem frequently_eq_of_covers {u : ℕ → X'} {u₀ : X'} (hu : Tendsto u atTop (𝓝 u₀))
    {α : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hc : ∀ n, ∃ π τ, IsTripleCover (𝔐'.α (u n)) α π τ) : ∃ᶠ n in atTop, u n = u₀ := by
  classical
  set e := chartAt (PeriodSpace (abelianPeriodDim (upGenus g m) m)) u₀ with he
  obtain ⟨U, β, γ, P, hUo, hxU, hUe, hfam, hβ, hγ, hper⟩ :=
    𝔐'.spec.2.2.2.2.1 e (chart_mem_atlas _ u₀) u₀ (mem_chart_source _ u₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hUo.mem_nhds hxU))
  let t : ℕ → U := fun n => ⟨u (n + N), hN _ (Nat.le_add_left N n)⟩
  have ht : Tendsto t atTop (𝓝 ⟨u₀, hxU⟩) :=
    tendsto_subtype_rng.2 (hu.comp (tendsto_add_atTop_nat N))
  have h1 := period_eventually_eq (Conv.of_family hfam ht) (fun n => by
    obtain ⟨π, τ, hn⟩ := hc (n + N)
    exact hn.congr (TranslationStructure.IsMarkedDiffeoEquiv.symm (hβ (t n)))
      (TranslationStructure.IsMarkedDiffeoEquiv.refl α)) hγ
  have h2 : ∃ᶠ n in atTop, u (n + N) = u₀ := h1.mono fun n hn => by
    refine e.injOn (hUe (t n).2) (hUe hxU) ?_
    have h3 : ∀ j, periodSpaceToComplex _ (e (u (n + N))) j = periodSpaceToComplex _ (e u₀) j :=
      fun j => ((hper (t n)).1 j).trans ((hn j).trans ((hper ⟨u₀, hxU⟩).1 j).symm)
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simpa using congrArg Complex.re (h3 j)
    · simpa using congrArg Complex.im (h3 j)
  exact (tendsto_add_atTop_nat N).frequently h2

/-- **the fibres of `q` are finite** (Lemma 13.2 (ii), tex 5170, 5187–5194) -/
theorem finite_fibres (hq : IsQuotMap 𝔐 𝔐' x' x q) (hp : IsProperMap q) (z : 𝔐.Stratum) :
    (q ⁻¹' {z}).Finite := by
  by_contra hinf
  have hK : IsCompact (q ⁻¹' {z}) := (isProperMap_iff_isClosedMap_and_compact_fibers.1 hp).2.2 z
  obtain ⟨u₀, -, hacc⟩ := (show (q ⁻¹' {z}).Infinite from hinf).exists_accPt_of_subset_isCompact
    hK subset_rfl
  have h1 : u₀ ∈ closure {y | y ≠ u₀ ∧ y ∈ q ⁻¹' {z}} :=
    mem_closure_iff_frequently.2 (accPt_iff_frequently.1 hacc)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 h1
  obtain ⟨y, rfl⟩ := 𝔐.isQuotientMap_proj.surjective z
  have h2 : Tendsto (fun n => (((u n : OrbCl x') : unitAreaLocus A') : X')) atTop
      (𝓝 ((u₀ : unitAreaLocus A') : X')) :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).tendsto u₀).comp hlim
  have h3 := frequently_eq_of_covers (𝔐 := 𝔐) (𝔐' := 𝔐') h2 (α := 𝔐.α (y : X)) fun n => by
    obtain ⟨w, ⟨π, τ, hw⟩, hqw⟩ := hq.quot (u n)
    have h4 : 𝔐.proj w = 𝔐.proj y := hqw.symm.trans (hu n).2
    exact hw.congr (TranslationStructure.IsMarkedDiffeoEquiv.refl _) (𝔐.proj_eq_proj_iff.1 h4)
  obtain ⟨n, hn⟩ := h3.exists
  exact (hu n).1 (Subtype.ext (Subtype.ext hn))

end Setting

end Sec13
end RationalBilliards
