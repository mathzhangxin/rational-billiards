/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.ComponentsAndTightness

/-!
# Lemma 7.16, second half, on one box

Lemma 7.16 is "A translation line carries length" (tex 2634–2657). `Box716.leaf_box_bound`: the
estimate (7.6) on one leaf of a larger coset of the counting lift, on which the multiplier may be
exponential (tex 2638–2647); `Box716.FinCover`: finitely many inner boxes cover a compact set;
`Cover.lift_image_sheet`: the counting lift on a sheet over a box (tex 2186–2187).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Box716

section Leaf

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **(7.6) on one upstairs coset leaf** (tex 2638–2647).  `θ` is a larger-coset leaf in section
coordinates (locally finite; D: "work with ordinary Euclidean Radon measures", tex 2540–2541,
derived on the stratum by `ae_isLocallyFiniteMeasure_of_disint`); `hscal` is the scalar case on the
leaf (field 2 of `CosetData`, `cosetFieldsU`); `hmarg` says that translation by `± t0 e` maps the
(pulled-back) inner box into the outer box (G: "This stays in the outer chart", both signs since
the sign is chosen per leaf); `hlink` reads the multiplier per unit length `Λw` on the leaf ("the
absolute logarithmic multiplier per unit of Euclidean quotient length"; `t0 |λ| = δ Λw`).
Conclusion: `θ(Pw ∩ {Λw ≥ B0}) ≤ e^{-δ B0} θ(Qw)`.  Proof: "For a connected line the image
multiplier is exponential, by continuity" and "the sign that increases mass"
(`Cosets.exists_sign_multiplier`); then one translation. -/
theorem leaf_box_bound (θ : Measure V) [IsLocallyFiniteMeasure θ] (e : V)
    (hscal : ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧ θ.map (· + t • e) = ENNReal.ofReal c • θ)
    {δ t0 : ℝ} (hδ : 0 < δ) (ht0 : 0 < t0) (Pw Qw : Set V) (hQ : MeasurableSet Qw)
    (hmarg : ∀ w ∈ Pw, ∀ s : ℝ, (s = 1 ∨ s = -1) → w + (s * t0) • e ∈ Qw)
    (Λw : V → ℝ)
    (hlink : ∀ lam : ℝ, (∀ t : ℝ, θ.map (· + t • e) = ENNReal.ofReal (Real.exp (lam * t)) • θ) →
      ∀ᵐ w ∂θ, |lam| * t0 = δ * Λw w)
    (B0 : ℝ) :
    θ (Pw ∩ {w | B0 ≤ Λw w}) ≤ ENNReal.ofReal (Real.exp (-δ * B0)) * θ Qw := by
  by_cases h0 : θ = 0
  · simp [h0]
  obtain ⟨lam, s, hs, hexp, hsgn⟩ := Cosets.exists_sign_multiplier θ h0 e hscal
  have hl := hlink lam hexp
  set Λs : ℝ := |lam| * t0 / δ with hΛs
  by_cases hB : B0 ≤ Λs
  · have hsub : Pw ∩ {w | B0 ≤ Λw w} ⊆ (· + t0 • (s • e)) ⁻¹' Qw := by
      rintro w ⟨hw, -⟩
      have := hmarg w hw s hs
      simpa only [mem_preimage, smul_smul, mul_comm s t0] using this
    calc θ (Pw ∩ {w | B0 ≤ Λw w}) ≤ θ ((· + t0 • (s • e)) ⁻¹' Qw) := measure_mono hsub
      _ = (θ.map (· + t0 • (s • e))) Qw := (Measure.map_apply (measurable_add_const _) hQ).symm
      _ = ENNReal.ofReal (Real.exp (-(t0 * |lam|))) * θ Qw := by
          rw [hsgn t0, _root_.smul_apply, smul_eq_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-δ * B0)) * θ Qw := by
          gcongr
          have h1 : δ * B0 ≤ δ * Λs := mul_le_mul_of_nonneg_left hB hδ.le
          have h2 : δ * Λs = t0 * |lam| := by
            rw [hΛs]; field_simp
          linarith
  · push Not at hB
    have hnull : θ {w | B0 ≤ Λw w} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hl] with w hw hwB
      have hwB' : B0 ≤ Λw w := hwB
      have : Λw w = Λs := by
        rw [hΛs]; field_simp; linarith
      linarith
    calc θ (Pw ∩ {w | B0 ≤ Λw w}) ≤ θ {w | B0 ≤ Λw w} := measure_mono inter_subset_right
      _ = 0 := hnull
      _ ≤ _ := zero_le

end Leaf

end Box716
end RationalBilliards

namespace RationalBilliards
namespace Box716

section Contradiction

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- **The inner boxes cover `M` finitely on compact sets** ((G), tex 2638–2640: "Cover a compact
set of sufficiently high earlier mass by finitely many inner boxes"): the boxes are measurable and
every compact set `K` meets `M` in finitely many of them.

The boxes are *not* asked to be relatively open in `M`: a box carries one marked sheet, so near a
multiple-branch point of `M` (tex 1008–1012) it is the image of one branch, which is not a
neighbourhood in `M`.  With relatively open boxes, one marked section per box and a first-row
margin, two complete branches could not cross. -/
structure FinCover (M : Set Y) (inner : ℕ → Set Y) : Prop where
  /-- (G) the boxes are measurable -/
  meas : ∀ i, MeasurableSet (inner i)
  /-- (G) tex 2638–2640 -/
  fin : ∀ K : Set Y, IsCompact K → ∃ t : Finset ℕ, K ∩ M ⊆ ⋃ i ∈ t, inner i

end Contradiction

end Box716
end RationalBilliards

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli SectionToBox LabelMeas Centered

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **The counting lift on a marked sheet over a box** (tex 2186–2187 "Measures are lifted by
counting sheets", tex 2524): if `s` is a section of the covering
projection over `O` (the marked lift of a box), the counting lift gives `s(A)` the mass of `A`
for every Borel `A ⊆ O` whose image is Borel. -/
theorem lift_image_sheet (ρ : Measure (unitAreaLocus A)) {O E : Set (unitAreaLocus A)}
    (s : unitAreaLocus A → G.Mt) (hs : ∀ x ∈ O, G.pr (s x) = x) (hE : MeasurableSet E)
    (hEO : E ⊆ O) (hsE : MeasurableSet (s '' E)) : G.lift ρ (s '' E) = ρ E := by
  rw [G.lift_apply ρ _ hsE, ← lintegral_indicator_one hE]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, Pi.one_apply]
    have he : G.pr ⁻¹' {x} ∩ s '' E = {s x} := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image]
      constructor
      · rintro ⟨hq, a, ha, rfl⟩
        rw [hs a (hEO ha)] at hq
        rw [hq]
      · rintro rfl
        exact ⟨hs x (hEO hx), x, hx, rfl⟩
    rw [he, encard_singleton]
    rfl
  · rw [indicator_of_notMem hx]
    have he : G.pr ⁻¹' {x} ∩ s '' E = ∅ := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image, mem_empty_iff_false,
        iff_false, not_and, not_exists]
      rintro hq a ha rfl
      rw [hs a (hEO ha)] at hq
      exact hx (hq ▸ ha)
    rw [he, encard_empty]
    rfl

end Cover

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

variable {I}

/-- the lifts over almost every point lie on complete components: the incomplete locus is null
(from the almost sure form of Lemma 7.2) -/
lemma lift_incomplete_null (η : Measure (unitAreaLocus A))
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) :
    I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0 := by
  obtain ⟨Z, hZsub, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hcompl)
  refine measure_mono_null (fun p hp => ?_) (I.G.lift_preimage_null η hZm hZ0)
  show I.G.pr p ∈ Z
  exact hZsub fun h => hp (h p rfl)

end StratumInputs

end Thm18
end RationalBilliards
