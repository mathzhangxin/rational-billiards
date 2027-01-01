/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Marked points and ordinary strata (Section 13, abstract form)

Section 13 attaches to a marked surface `X` with at least two obstacles a cyclic triple cover `X̃`
in an ordinary stratum, its orbit closure `M̃` with its affine measure `μ̃`, and the map
`q : M̃ → H₁(κ)`, `q(X̃) = X`. For a proper equivariant map: `q(M̃)` is the orbit closure of `X`
(Lemma 13.2 (iii), `range_eq_closure_orbit`), and `μ_X = q_* μ̃` (`muX`, Definition 13.3) is
ergodic with that orbit closure as support (Proposition 13.4 (i)). The construction of the cover is
in `Sec13_MarkedPoints/CyclicCover.lean` and the files after it.
-/

open MeasureTheory Filter Topology Set
open scoped MatrixGroups Function

namespace RationalBilliards

namespace MarkedPoints

/-! ### Lemma 13.2 (iii): the image of the quotient map -/

section Image

variable {G Z Y : Type*} [Group G] [TopologicalSpace Z] [TopologicalSpace Y]
  [MulAction G Z] [MulAction G Y]

/-- **Lemma 13.2 (iii)**: `q(M̃)` is the orbit closure of `X = q(X̃)`.  `Z` is the intrinsic orbit
closure `M̃` of `X̃ = z₀` (the orbit of `z₀` is dense in it); `q` is continuous and equivariant
(Lemma 13.1) and proper, hence closed (Lemma 13.2 (ii)). -/
theorem range_eq_closure_orbit (q : Z → Y) (hq : Continuous q)
    (hqe : ∀ (g : G) (z : Z), q (g • z) = g • q z) (hclosed : IsClosedMap q) (z₀ : Z)
    (hdense : Dense (range fun g : G => g • z₀)) :
    range q = closure (range fun g : G => g • q z₀) := by
  have horbit : (range fun g : G => g • q z₀) = q '' range fun g : G => g • z₀ := by
    ext y
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g • z₀, ⟨g, rfl⟩, hqe g z₀⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, (hqe g z₀).symm⟩
  apply Subset.antisymm
  · -- continuity and equivariance
    rw [← image_univ, ← hdense.closure_eq, horbit]
    exact image_closure_subset_closure_image hq
  · -- `q(M̃)` is closed because `q` is proper, and it contains the orbit of `X`
    refine closure_minimal ?_ (by rw [← image_univ]; exact hclosed _ isClosed_univ)
    rintro _ ⟨g, rfl⟩
    exact ⟨g • z₀, hqe g z₀⟩

/-- A closed map whose fibre over `y` lies in an open set `U`: some open neighbourhood of `y` has
its preimage in `U` (used in the proof of Proposition 13.4 (i): "a sufficiently small
neighborhood of `Y` has preimage contained in a union of small charts around the points of the
fibre"). -/
theorem exists_open_preimage_subset {q : Z → Y} (hclosed : IsClosedMap q) {y : Y} {U : Set Z}
    (hU : IsOpen U) (hy : q ⁻¹' {y} ⊆ U) : ∃ O, IsOpen O ∧ y ∈ O ∧ q ⁻¹' O ⊆ U := by
  refine ⟨(q '' Uᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl, ?_, fun z hz => ?_⟩
  · rintro ⟨z, hz, hzy⟩
    exact hz (hy hzy)
  · by_contra h
    exact hz ⟨z, h, rfl⟩

end Image

/-! ### Definition 13.3 and Proposition 13.4 (i): invariance, ergodicity, support -/

section Measure

variable {G Z Y : Type*} [Group G] [MeasurableSpace Z] [MeasurableSpace Y]
  [MulAction G Z] [MulAction G Y]

/-- **Definition 13.3**: `μ_X = q_* μ̃`. -/
noncomputable def muX (q : Z → Y) (m : Measure Z) : Measure Y := m.map q

omit [MeasurableSpace Z] [MeasurableSpace Y] in
lemma preimage_smul_preimage {q : Z → Y} (hqe : ∀ (g : G) (z : Z), q (g • z) = g • q z)
    (g : G) (s : Set Y) : (g • ·) ⁻¹' (q ⁻¹' s) = q ⁻¹' ((g • ·) ⁻¹' s) := by
  ext z
  simp [hqe]

/-- **Proposition 13.4 (i), invariance**: "Invariance and ergodicity pass to the image under the
equivariant map `q`."  Invariance. -/
theorem smulInvariantMeasure_muX {q : Z → Y} (hq : Measurable q)
    (hqe : ∀ (g : G) (z : Z), q (g • z) = g • q z) (hY : ∀ g : G, Measurable (g • · : Y → Y))
    (m : Measure Z) [SMulInvariantMeasure G Z m] : SMulInvariantMeasure G Y (muX q m) := by
  refine ⟨fun g s hs => ?_⟩
  rw [muX, Measure.map_apply hq (hY g hs), Measure.map_apply hq hs,
    ← preimage_smul_preimage hqe]
  exact SMulInvariantMeasure.measure_preimage_smul g (hq hs)

/-- **Proposition 13.4 (i), ergodicity**: an `SL(2, ℝ)`-ergodic measure has ergodic images under
equivariant maps. -/
theorem ergodicSMul_muX {q : Z → Y} (hq : Measurable q)
    (hqe : ∀ (g : G) (z : Z), q (g • z) = g • q z) (hY : ∀ g : G, Measurable (g • · : Y → Y))
    (m : Measure Z) [ErgodicSMul G Z m] : ErgodicSMul G Y (muX q m) := by
  have := smulInvariantMeasure_muX hq hqe hY m
  refine ⟨fun {s} hs hinv => ?_⟩
  -- pull back the almost invariant set
  have hinv' : ∀ g : G, (g • ·) ⁻¹' (q ⁻¹' s) =ᵐ[m] q ⁻¹' s := fun g => by
    rw [preimage_smul_preimage hqe]
    have h := hinv g
    have hgs : MeasurableSet ((g • ·) ⁻¹' s) := hY g hs
    rw [muX, ae_eq_set, Measure.map_apply hq (hgs.diff hs),
      Measure.map_apply hq (hs.diff hgs)] at h
    rw [ae_eq_set]
    exact h
  have h := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (hq hs) hinv'
  rw [eventuallyEmptyOrUniv_iff'] at h ⊢
  rcases h with h | h
  · left
    rw [ae_eq_empty] at h ⊢
    rw [muX, Measure.map_apply hq hs]
    exact h
  · right
    rw [ae_eq_univ] at h ⊢
    rw [muX, Measure.map_apply hq hs.compl]
    exact h

/-- **Proposition 13.4 (i), support**: "Since `μ̃` has full support on `M̃`, an open set `O` has
positive measure for `μ_X` exactly when `q⁻¹(O)` is nonempty.  So the support is the closure of
`q(M̃)`." -/
theorem support_muX [TopologicalSpace Z] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {q : Z → Y} (hq : Continuous q) (hqm : Measurable q) (m : Measure Z) [m.IsOpenPosMeasure] :
    (muX q m).support = closure (range q) := by
  ext y
  rw [Measure.mem_support_iff_forall, mem_closure_iff]
  constructor
  · intro h o ho hyo
    by_contra hne
    have h0 : muX q m o = 0 := by
      rw [muX, Measure.map_apply hqm ho.measurableSet]
      convert measure_empty (μ := m)
      ext z
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun hz => hne ⟨q z, hz, z, rfl⟩
    exact (h o (ho.mem_nhds hyo)).ne' h0
  · intro h U hU
    obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.1 hU
    obtain ⟨_, hz, z, rfl⟩ := h V hV hyV
    have hpos : 0 < m (q ⁻¹' V) := (hV.preimage hq).measure_pos m ⟨z, hz⟩
    calc 0 < m (q ⁻¹' V) := hpos
      _ = muX q m V := by rw [muX, Measure.map_apply hqm hV.measurableSet]
      _ ≤ muX q m U := measure_mono hVU

/-- **Proposition 13.4 (i), support**: the support of `μ_X` is the orbit closure of `X`
(`support_muX` and Lemma 13.2 (iii)).  Hypotheses as in `range_eq_closure_orbit`, and `μ̃` has
full support on `M̃` (an affine measure on an orbit closure, (E)/(D)). -/
theorem support_muX_eq_closure_orbit [TopologicalSpace Z] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {q : Z → Y} (hq : Continuous q) (hqm : Measurable q)
    (hqe : ∀ (g : G) (z : Z), q (g • z) = g • q z) (hclosed : IsClosedMap q) (z₀ : Z)
    (hdense : Dense (range fun g : G => g • z₀)) (m : Measure Z) [m.IsOpenPosMeasure] :
    (muX q m).support = closure (range fun g : G => g • q z₀) := by
  rw [support_muX hq hqm m, range_eq_closure_orbit q hq hqe hclosed z₀ hdense, closure_closure]

end Measure

end MarkedPoints

end RationalBilliards
