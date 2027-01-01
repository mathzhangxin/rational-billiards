/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.LimitsOfMaps
import RationalBilliards.Sec13_MarkedPoints.QuotientDetermined

/-!
# Lemma 13.1: "Every surface of `M̃` has a unique such group"

* `limit_ne`: a limit of translation automorphisms of order three is not the identity;
* `Conv.deck_limit` (tex 5138–5146, "Persistence"): if the structures `a n` converge to `a₀` on one
  surface and each has a group of order three of translation automorphisms that fixes the marked
  points, so has `a₀`;
* `isClosed_deckLocus`, `smul_mem_deckLocus` (tex 5146–5150): "Since the action of `SL(2, ℝ)`
  preserves translation automorphisms, the surfaces with such a group form a closed invariant set";
* `uniqueDeckThree_orbCl` (tex 5119–5120): every surface of the orbit closure `M̃` of `X̃` has
  exactly one group of order three of translation automorphisms fixing the zeros.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Moduli

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

variable {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
  {τ : ℕ → S₀ ≃ₜ S₀}

omit [T2Space S₀] [CompactSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma exists_regular (p₀ : Fin m → S₀) : ∃ x, x ∉ range p₀ := by
  by_contra hcon
  push Not at hcon
  have hfin : (univ : Set S₀).Finite := (finite_range p₀).subset fun x _ => hcon x
  obtain ⟨x⟩ := (inferInstance : Nonempty S₀)
  exact infinite_of_mem_nhds _ ((chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
    ((hfin.image (chartAt ℂ x)).subset fun w hw => ⟨_, mem_univ _, (chartAt ℂ x).right_inv hw⟩)

/-- **a limit of automorphisms of order three is not the identity**: near the identity an
automorphism is a small translation in the developed coordinate at a regular point; if its cube is
the identity the translation is zero, and the automorphism is the identity -/
theorem limit_ne (h : Conv a a₀) (hτ : ∀ n, IsDeckThree (a n) (τ n)) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) : ¬ CConv l (fun n x => τ n x) (fun x : S₀ => x) := by
  intro hc
  obtain ⟨x, hx⟩ := exists_regular p₀
  set c := chartAt ℂ x with hcd
  have hca : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hxs : x ∈ c.source := mem_chart_source ℂ x
  set z₀ := c x with hz₀
  have hz₀t : z₀ ∈ c.target := c.map_source hxs
  have hxe : c.symm z₀ = x := c.left_inv hxs
  -- the form is almost constant near `z₀`
  obtain ⟨μ, hμ, hμK⟩ := exists_lower a₀ hca (isCompact_singleton (x := z₀))
    (singleton_subset_iff.2 hz₀t) (by rintro z rfl; rwa [hxe])
  have hcont : ∀ᶠ z in 𝓝 z₀, ‖cvL a₀ c z - cvL a₀ c z₀‖ < μ / 4 := by
    have h1 := ((continuousOn_cvL a₀ hca).continuousAt (c.open_target.mem_nhds hz₀t)).tendsto
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually (Iio_mem_nhds (div_pos hμ
      four_pos))
    exact h2
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((c.open_target.eventually_mem hz₀t).and hcont)
  have hbt : closedBall z₀ R ⊆ c.target := fun z hz => (hb hz).1
  choose Φ hΦ0 hΦ using fun n => exists_dev (a n) hca hR hbt
  -- the developed coordinate is injective on the disk
  have hinj : ∀ᶠ n in atTop, ∀ z ∈ ball z₀ R, ∀ z' ∈ ball z₀ R, Φ n z = Φ n z' → z = z' := by
    filter_upwards [h c hca _ hbt (isCompact_closedBall _ _) (μ / 4) (by positivity)]
      with n hn z hz z' hz' e
    have h1 := (convex_ball z₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := Φ n) (f' := cvL (a n) c) (φ := cvL a₀ c z₀) (C := μ / 2)
      (fun z hz => (hΦ n z hz).hasFDerivWithinAt) (fun z hz => by
        have h2 : ‖cvL (a n) c z - cvL a₀ c z‖ ≤ μ / 4 :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
            hn z (ball_subset_closedBall hz) v
        have h3 := (hb (ball_subset_closedBall hz)).2
        calc _ = ‖(cvL (a n) c z - cvL a₀ c z) + (cvL a₀ c z - cvL a₀ c z₀)‖ := by
              congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)) hz hz'
    rw [e, sub_self, zero_sub, norm_neg] at h1
    have h2 := hμK z₀ rfl (z' - z)
    have h3 : ‖z' - z‖ = 0 := by
      have := norm_nonneg (z' - z); nlinarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm
  -- a smaller disk
  have hO : c.source ∩ c ⁻¹' ball z₀ R ∈ 𝓝 x := inter_mem (c.open_source.mem_nhds hxs)
    ((c.continuousAt hxs).preimage_mem_nhds (ball_mem_nhds _ hR))
  obtain ⟨V, hV, hVn⟩ := hc.near x hO
  have hsymm : Tendsto c.symm (𝓝 z₀) (𝓝 x) := by
    have := (c.continuousAt_symm hz₀t).tendsto
    rwa [hxe] at this
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hsymm.eventually hV).and (ball_mem_nhds z₀ hR))
  have hmem : ∀ {z}, z ∈ ball z₀ r → z ∈ ball z₀ R := fun {z} hz => (hrb z hz).2
  have hbr : ball z₀ r ⊆ c.target := fun z hz => hbt (ball_subset_closedBall (hrb z hz).2)
  have hO' : c.source ∩ c ⁻¹' ball z₀ r ∈ 𝓝 x := inter_mem (c.open_source.mem_nhds hxs)
    ((c.continuousAt hxs).preimage_mem_nhds (ball_mem_nhds _ hr))
  have h1 := (hc.pointwise x).eventually hO'
  have h2 := ((hc.comp hc).pointwise x).eventually hO'
  obtain ⟨n, hn1, hn2, hnV, hni⟩ := (h1.and (h2.and (hVn.and (hl hinj)))).exists
  have hmap : ∀ z ∈ ball z₀ r, τ n (c.symm z) ∈ c.source ∧ c (τ n (c.symm z)) ∈ ball z₀ R :=
    fun z hz => hnV _ (hrb z hz).1
  have htr : ∀ z ∈ ball z₀ r, Φ n (c (τ n (c.symm z))) - Φ n z = Φ n (c (τ n x)) := fun z hz => by
    have := dev_translation (IsScale.of_affine (hτ n).aut) hca hca hbr
      (fun z hz => hΦ n z (hrb z hz).2) (hΦ n) hmap hz (mem_ball_self hr)
    rwa [hxe, hΦ0, mul_zero, sub_zero, Complex.ofReal_one, one_mul] at this
  -- the cube is the identity
  have t1 := htr _ hn1.2
  rw [c.left_inv hn1.1] at t1
  have t2 := htr _ hn2.2
  rw [c.left_inv hn2.1, (hτ n).cube, ← hz₀, hΦ0] at t2
  have t3 : Φ n (c (τ n x)) = 0 := by
    have : 3 * Φ n (c (τ n x)) = 0 := by linear_combination -t1 - t2
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)
  -- so the automorphism is the identity near `x`
  have hid : ∀ᶠ y in 𝓝 x, τ n y = y := by
    filter_upwards [hO'] with y hy
    have h3 := htr _ hy.2
    rw [c.left_inv hy.1, t3, sub_eq_zero] at h3
    have h4 := hmap _ hy.2
    rw [c.left_inv hy.1] at h4
    exact c.injOn h4.1 hy.1 (hni _ h4.2 _ (hmem hy.2) h3)
  obtain ⟨y, hy⟩ := (hτ n).ne
  exact hy (eq_id_of_germ (hτ n).aut hid y)

/-- **"In a convergent sequence in the upstairs stratum the actions persist"** (tex 5138–5146):
along an ultrafilter the deck transformations converge to a deck transformation -/
theorem Conv.deck_limit (h : Conv a a₀) (hτ : ∀ n, IsDeckThree (a n) (τ n)) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ τ₀ : S₀ ≃ₜ S₀, IsDeckThree a₀ τ₀ ∧ CConv (l : Filter ℕ) (fun n x => τ n x) τ₀ := by
  obtain ⟨f, hf, hc⟩ := exists_limit h h (F := fun n x => τ n x)
    (fun n => IsScale.of_affine (hτ n).aut) l hl
  have hcube : ∀ x, f (f (f x)) = x := fun x => by
    have h1 := (hc.comp (hc.comp hc)).pointwise x
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    exact ((hτ n).cube x).symm
  let τ₀ : S₀ ≃ₜ S₀ :=
    { toFun := f
      invFun := fun x => f (f x)
      left_inv := hcube
      right_inv := hcube
      continuous_toFun := hf
      continuous_invFun := hf.comp hf }
  have hmark : ∀ i, f (p₀ i) = p₀ i := fun i => by
    refine tendsto_nhds_unique (hc.pointwise (p₀ i)) (tendsto_const_nhds.congr fun n => ?_)
    exact ((hτ n).aut.map_marked i).symm
  have hreg : ∀ x, x ∉ range p₀ → f x ∉ range p₀ := by
    rintro x hx ⟨i, hi⟩
    exact hx ⟨i, by rw [← hcube x, ← hi, hmark, hmark]⟩
  have hloc := fun x (hx : x ∉ range p₀) =>
    limit_affine h h (F := fun n x => τ n x)
      (fun n => IsScale.of_affine (hτ n).aut) hl hf hc (hreg x hx)
  have hc2 : CConv (l : Filter ℕ) (fun n x => (τ n).symm x) (fun x => f (f x)) := by
    have := hc.comp hc
    refine fun x => (this x).congr fun q => ?_
    exact ((hτ q.1).symm_apply q.2).symm
  have hloc2 := fun x (hx : x ∉ range p₀) =>
    limit_affine h h (F := fun n x => (τ n).symm x)
      (fun n => IsScale.of_affine (hτ n).symm.aut) hl (hf.comp hf) hc2 (hreg _ (hreg x hx))
  refine ⟨τ₀, ⟨⟨hmark, fun x hx => (hloc x hx).1.contMDiffWithinAt,
    fun x hx => (hloc2 x hx).1.contMDiffWithinAt, fun x hx v => ?_⟩, hcube, ?_⟩, hc⟩
  · rw [Matrix.one_mulVec]
    have := (hloc x hx).2 v
    rw [Complex.ofReal_one, one_mul] at this
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def]
    exact congrArg (fun c : ℂ => ![c.re, c.im]) this
  · by_contra hcon
    push Not at hcon
    refine limit_ne h hτ hl ?_
    have : f = fun x => x := funext hcon
    rwa [this] at hc

/-- **persistence**, without the limit map -/
theorem Conv.isDeckThree (h : Conv a a₀) (hτ : ∀ n, IsDeckThree (a n) (τ n)) :
    ∃ τ₀, IsDeckThree a₀ τ₀ :=
  (h.deck_limit hτ (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)).imp fun _ h => h.1

/-- conjugation of the group by an affine homeomorphism -/
theorem IsDeckThree.conj {α β : TranslationStructure S₀ p₀ κ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit B.det) {φ : S₀ ≃ₜ S₀} (hφ : IsAffineHomeo α β B φ) {τ : S₀ ≃ₜ S₀}
    (h : IsDeckThree α τ) : IsDeckThree β ((φ.symm.trans τ).trans φ) where
  aut := by
    have := ((hφ.symm hB).trans h.aut).trans hφ
    rwa [Matrix.one_mul, Matrix.mul_nonsing_inv _ hB] at this
  cube x := by simp [h.cube]
  ne := by
    obtain ⟨x, hx⟩ := h.ne
    refine ⟨φ x, fun e => hx (φ.injective ?_)⟩
    simpa using e

end Surface

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- the surfaces with a group of order three of translation automorphisms fixing the zeros -/
def deckLocus : Set X := {x | ∃ τ, IsDeckThree (𝔐.α x) τ}

/-- **the locus is closed** (tex 5146–5150) -/
theorem isClosed_deckLocus : IsClosed (deckLocus 𝔐) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hx₀ := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) x
  obtain ⟨U, β, γ, P, hUo, hxU, -, hfam, hβ, -⟩ :=
    𝔐.spec.2.2.2.2.1 _ (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) x) x hx₀
  have h1 : x ∈ closure (deckLocus 𝔐 ∩ U) := by
    rw [inter_comm]
    exact hUo.inter_closure ⟨hxU, hx⟩
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 h1
  let y' : ℕ → U := fun n => ⟨y n, (hy n).2⟩
  have hlim' : Tendsto y' atTop (𝓝 ⟨x, hxU⟩) := tendsto_subtype_rng.2 hlim
  have hconv := Conv.of_family hfam hlim'
  have hdeck : ∀ n, ∃ τ, IsDeckThree (β (y' n)) τ := fun n => by
    obtain ⟨τ, hτ⟩ := (hy n).1
    obtain ⟨φ, hφ⟩ := IsAffineHomeo.of_markedDiffeo (hβ (y' n)).symm
    exact ⟨_, hτ.conj (by simp) hφ⟩
  choose τ hτ using hdeck
  obtain ⟨τ₀, hτ₀⟩ := hconv.isDeckThree hτ
  obtain ⟨φ, hφ⟩ := IsAffineHomeo.of_markedDiffeo (hβ ⟨x, hxU⟩)
  exact ⟨_, hτ₀.conj (by simp) hφ⟩

/-- **the locus is invariant**: "the action of `SL(2, ℝ)` preserves translation automorphisms" -/
theorem smul_mem_deckLocus (B : SL(2, ℝ)) {x : X} (hx : x ∈ deckLocus 𝔐) :
    B • x ∈ deckLocus 𝔐 := by
  obtain ⟨τ, hτ⟩ := hx
  obtain ⟨φ, hφ⟩ := 𝔐.spec.2.2.1 B x
  exact ⟨_, hτ.conj (by rw [B.2]; exact isUnit_one) hφ⟩

/-- **"Every surface `Ỹ ∈ M̃` has a unique such group"** (Lemma 13.1, tex 5119–5120), for the orbit
closure of any surface with such a group -/
theorem uniqueDeckThree_of_mem_orbCl {x₀ : unitAreaLocus A} {τ : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hx₀ : IsDeckThree (𝔐.α (x₀ : X)) τ) (y : OrbCl x₀) :
    UniqueDeckThree (𝔐.α ((y : unitAreaLocus A) : X)) := by
  have hcl : IsClosed {y : unitAreaLocus A | (y : X) ∈ deckLocus 𝔐} :=
    (isClosed_deckLocus 𝔐).preimage continuous_subtypeVal
  have hsub : MulAction.orbit SL(2, ℝ) x₀ ⊆ {y : unitAreaLocus A | (y : X) ∈ deckLocus 𝔐} := by
    rintro _ ⟨B, rfl⟩
    exact smul_mem_deckLocus 𝔐 B ⟨τ, hx₀⟩
  obtain ⟨σ, hσ⟩ : ((y : unitAreaLocus A) : X) ∈ deckLocus 𝔐 := closure_minimal hsub hcl y.2
  have : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  exact hσ.unique

end Stratum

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

/-- **the first clause of Lemma 13.1** (tex 5119–5120), from the triple cover `X̃ → X` alone -/
theorem uniqueDeckThree_orbCl {x' : unitAreaLocus A'} {x : unitAreaLocus A} (h : Covers 𝔐 𝔐' x' x)
    (y' : OrbCl x') : UniqueDeckThree (𝔐'.α ((y' : unitAreaLocus A') : X')) := by
  obtain ⟨π, τ, hc⟩ := h
  exact uniqueDeckThree_of_mem_orbCl 𝔐' hc.deck y'

end Setting

end Sec13
end RationalBilliards
