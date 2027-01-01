/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.StratumUnlabelledZeros
import RationalBilliards.Sec13_MarkedPoints.LiftOfMeasure
import RationalBilliards.Sec01_Theorems.IntrinsicOrbitClosure

/-!
# "The source of its proper immersion into the stratum"

Paper v14, tex 227–228, 749–756, 1005–1012: `M` is the source of the proper immersion of the orbit
closure into the stratum, an orbifold.  In Lean the marked cover `M̃` of the orbit closure (tex
2184–2187) is constructed over the closure of the orbit in the finite *level cover* of the stratum;
the orbit space `M̃/Γ` of its deck group `Γ` (`CoverProper.OrbitSp`) is the source of the immersion
into the level cover.  It is a finite cover of `M`: "a finite manifold cover of `M` given by a
normal torsion-free level structure with labelled zeros" (tex 752–754).  So `M` lies between `M̃/Γ`
and the stratum: the immersion of `M̃/Γ` is the composition `M̃/Γ → M → H₁(κ)`.

`Source G N` says that a space `N` lies between them in this sense.  It asks for the two maps and
nothing about their fibres, so it holds for more spaces than `M`; the theorems hold for all of them:

* `Source.self`, `Source.level`, `Source.labelled`, `Source.stratum`: `M̃/Γ` itself, the level
  cover, the stratum with labelled zeros, the stratum `UStr 𝔐` of the paper;
* `Source.circle`, `Source.arcs`: Theorem 1.1 and Corollary 1.2 for functions on `N`;
* **`Source.backward`**: Theorem 1.10 for measures on `N`: a `U`-invariant measure on `N` lifts to a
  `U`-invariant measure on `M̃/Γ` (`Sat21.exists_uSL_lift`), whose image in the level cover is `μ`
  (`Sat20U.theorem_1_10_unlabelled`), and only one measure on `M̃/Γ` has the image `μ`
  (`Sat20.lift_unique`).

The orbifold `M` of [EMM15, Definitions 1.1–1.2] is constructed in `OrbitClosure/Branches.lean`, and it
is such a space (`Sat22M.source`, `OrbitClosure/Space.lean`).
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal MatrixGroups BoundedContinuousFunction Dynamics

namespace RationalBilliards
namespace Sat21

open Moduli Thm18 CoverProper Sat19 Sec13 Sat18Cnt

section General

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- the action of `SL(2, ℝ)` on `M̃/Γ` -/
instance (G : Cover (g := g) (κ := κ) μ) : MulAction SL(2, ℝ) (OrbitSp G) where
  smul h := Quotient.map (fun p : G.Mt => h • p) fun p q hpq => by
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 hpq
    exact MulAction.orbitRel_apply.2 ⟨γ, by
      change γ • h • q = h • p
      rw [G.deck_comm]; exact congrArg (h • ·) hγ⟩
  one_smul n := Quotient.inductionOn n fun p => congrArg (Quotient.mk _) (one_smul _ p)
  mul_smul a b n := Quotient.inductionOn n fun p => congrArg (Quotient.mk _) (mul_smul a b p)

lemma smul_mk (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (p : G.Mt) :
    h • (Quotient.mk _ p : OrbitSp G) = Quotient.mk _ (h • p) := rfl

lemma prQ_smul (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (n : OrbitSp G) :
    prQ G (h • n) = h • prQ G n := by
  induction n using Quotient.inductionOn with
  | h p => exact G.pr_smul h p

lemma mk_openQuot (G : Cover (g := g) (κ := κ) μ) :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G.Γ G.Mt)) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- the action on `M̃/Γ` is jointly continuous -/
lemma continuous_orbitSp (G : Cover (g := g) (κ := κ) μ) :
    Continuous fun q : SL(2, ℝ) × OrbitSp G => q.1 • q.2 := by
  rw [(IsOpenQuotientMap.id.prodMap (mk_openQuot G)).isQuotientMap.continuous_iff]
  exact (mk_openQuot G).continuous.comp G.act_cont

/-- `M̃/Γ` is a Hausdorff space -/
theorem t2Space_orbitSp (G : Cover (g := g) (κ := κ) μ) : T2Space (OrbitSp G) := by
  have := G.locallyCompactSpace_Mt
  have := Thm18.Sat8.properDisc G
  infer_instance

/-- the immersion of `M̃/Γ` into the level cover is proper -/
theorem isProperMap_prQ (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) :
    IsProperMap (prQ G) :=
  isProperMap_iff_isCompact_preimage.2 ⟨continuous_prQ G, orbitProper_of_properModDeck G hG⟩

/-- (D) **`N` lies between `M̃/Γ`, the source of the immersion of the orbit closure into the level
cover, and the stratum `UStr 𝔐`**: the immersion of `M̃/Γ` into the stratum factors through `N`,
continuously and equivariantly.  The source `M` of "the proper immersion into the stratum" (tex
227–228, 749–756) is such an `N`. -/
structure Source (𝔐 : SurfaceModel g κ A) (G : Cover (g := g) (κ := κ) μ) (N : Type*)
    [TopologicalSpace N] [MulAction SL(2, ℝ) N] where
  /-- the map `M̃/Γ → N`; for the `M` of the paper it is the finite covering map (tex 752–754) -/
  π : OrbitSp G → N
  continuous_π : Continuous π
  π_smul : ∀ (h : SL(2, ℝ)) (e : OrbitSp G), π (h • e) = h • π e
  /-- the map `N → H₁(κ)`; for the `M` of the paper it is the immersion (tex 227–228) -/
  j : N → UStr 𝔐
  continuous_j : Continuous j
  /-- together they are the immersion of `M̃/Γ` -/
  j_π : ∀ p : G.Mt, j (π (Quotient.mk _ p)) = uproj 𝔐 (G.pr p)

variable (𝔐 : SurfaceModel g κ A) (G : Cover (g := g) (κ := κ) μ)

/-- `M̃/Γ` itself -/
def Source.self : Source 𝔐 G (OrbitSp G) where
  π := id
  continuous_π := continuous_id
  π_smul _ _ := rfl
  j := uproj 𝔐 ∘ prQ G
  continuous_j := (continuous_uproj 𝔐).comp (continuous_prQ G)
  j_π _ := rfl

/-- the level cover -/
def Source.level : Source 𝔐 G (unitAreaLocus A) where
  π := prQ G
  continuous_π := continuous_prQ G
  π_smul := prQ_smul G
  j := uproj 𝔐
  continuous_j := continuous_uproj 𝔐
  j_π _ := rfl

/-- the stratum with labelled zeros -/
def Source.labelled : Source 𝔐 G 𝔐.Stratum where
  π := 𝔐.proj ∘ prQ G
  continuous_π := 𝔐.continuous_proj.comp (continuous_prQ G)
  π_smul h e := by rw [Function.comp_apply, prQ_smul, 𝔐.proj_smul]; rfl
  j := Quotient.lift (uproj 𝔐) fun _ _ h => (uproj_eq_iff 𝔐).2 (Sat20U.UEquiv.of_equiv h)
  continuous_j := (continuous_uproj 𝔐).quotient_lift _
  j_π _ := rfl

/-- the stratum of the paper -/
def Source.stratum : Source 𝔐 G (UStr 𝔐) where
  π := uproj 𝔐 ∘ prQ G
  continuous_π := (continuous_uproj 𝔐).comp (continuous_prQ G)
  π_smul h e := by rw [Function.comp_apply, prQ_smul, uproj_smul]; rfl
  j := id
  continuous_j := continuous_id
  j_π _ := rfl

namespace Source

variable {𝔐 G} {N : Type*} [TopologicalSpace N] [MulAction SL(2, ℝ) N] (S : Source 𝔐 G N)

/-- (D) **the measure `μ` on `N`**: the image of the affine measure `μ` of the orbit closure in the
level cover under `x ↦ π [sec x]`, where `sec x ∈ M̃` is a point over `x`.  For `μ`-almost every `x`
the point `[sec x] ∈ M̃/Γ` does not depend on the choice (`Sat20.single_branch`). -/
noncomputable def meas [MeasurableSpace N] : Measure N :=
  μ.map fun x => S.π (Quotient.mk _ (G.sec x))

lemma measurable_lift [MeasurableSpace N] [BorelSpace N] :
    Measurable fun x => S.π (Quotient.mk _ (G.sec x)) :=
  (S.continuous_π.comp (mk_openQuot G).continuous).measurable.comp G.sec_meas

lemma isProbabilityMeasure_meas [MeasurableSpace N] [BorelSpace N] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure S.meas :=
  (Measure.isProbabilityMeasure_map_iff S.measurable_lift.aemeasurable).2 inferInstance

/-- on the stratum it is the image of `μ` -/
theorem meas_stratum : (Source.stratum 𝔐 G).meas = μ.map (uproj 𝔐) :=
  Measure.map_congr ((Sat20.prQ_sec G).mono fun _ hx => congrArg (uproj 𝔐) hx)

/-- on the level cover it is `μ` -/
theorem meas_level : (Source.level 𝔐 G).meas = μ :=
  (Measure.map_congr (g := id) ((Sat20.prQ_sec G).mono fun _ hx => hx)).trans Measure.map_id

/-- on the stratum with labelled zeros it is the image of `μ` -/
theorem meas_labelled : (Source.labelled 𝔐 G).meas = μ.map 𝔐.proj :=
  Measure.map_congr ((Sat20.prQ_sec G).mono fun _ hx => congrArg 𝔐.proj hx)

/-- the image of `M̃/Γ` in the level cover is the support of `μ` -/
theorem range_level (G : Cover (g := g) (κ := κ) μ) : range (Source.level 𝔐 G).π = μ.support := by
  refine subset_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨n, rfl⟩
    induction n using Quotient.inductionOn with
    | h p => exact G.pr_mem p
  · obtain ⟨p, hp⟩ := G.pr_surj x hx
    exact ⟨Quotient.mk _ p, hp⟩

/-- the image of `M̃/Γ` in the stratum is the orbit closure -/
theorem range_stratum (H : 𝔐.CoverGeom) {x₀ : unitAreaLocus A}
    (hs : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) :
    range (Source.stratum 𝔐 G).π = closure (MulAction.orbit SL(2, ℝ) (uproj 𝔐 x₀)) := by
  have h1 : range (prQ G) = μ.support := range_level (𝔐 := 𝔐) G
  have h2 : range (Source.stratum 𝔐 G).π = uproj 𝔐 '' μ.support := by
    rw [← h1, ← range_comp]; rfl
  rw [h2, hs]
  refine subset_antisymm ?_ (closure_minimal ?_ ((isProperMap_uproj H).isClosedMap _
    isClosed_closure))
  · refine (image_closure_subset_closure_image (continuous_uproj 𝔐)).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro _ ⟨h, rfl⟩
    exact ⟨h • x₀, subset_closure ⟨h, rfl⟩, rfl⟩

/-- the covering map is proper -/
theorem isProperMap_π [T2Space N] (hG : Sat7.ProperMod G) (H : 𝔐.CoverGeom) :
    IsProperMap S.π := by
  refine isProperMap_of_comp_of_t2 S.continuous_π S.continuous_j ?_
  have h1 : S.j ∘ S.π = uproj 𝔐 ∘ prQ G := by
    funext n
    induction n using Quotient.inductionOn with
    | h p => exact S.j_π p
  rw [h1]
  exact (isProperMap_uproj H).comp (isProperMap_prQ G hG)

end Source

/-- (D) **the hypotheses of Theorem 1.10** (tex 472–478) on a measure `ν` on a space `N` with a map
`j : N → H₁(κ)`: `ν` is `U`-invariant, and for `ν_j = (a_{-j})_* ν`, `j ≥ 0`,
`sup_j ∫ sys^{-3/2} dν_j < ∞` and `sup_j ∫ f_N dν_j < ∞` for every `N ∈ A_M`: `∅` and the affine
invariant manifolds of the stratum that do not contain the image of `M` (tex 466–468), which is the
closure of the orbit of the point `z₀` of the stratum. -/
def BackwardMoments {N : Type*} [MeasurableSpace N] [MulAction SL(2, ℝ) N] (j : N → UStr 𝔐)
    (f : Set (UStr 𝔐) → UStr 𝔐 → ℝ≥0∞) (z₀ : UStr 𝔐) (ν : Measure N) : Prop :=
  (∀ s : ℝ, ν.map (fun n => SL2.uSL s • n) = ν) ∧
  (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k : ℕ, ∫⁻ n, (ENNReal.ofReal (usys 𝔐 (j n)))⁻¹ ^ (3 / 2 : ℝ)
    ∂(ν.map fun n => SL2.aSL (-(k : ℝ)) • n) ≤ C) ∧
  ∀ L ∈ Loci 𝔐, ¬ closure (MulAction.orbit SL(2, ℝ) z₀) ⊆ L →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k : ℕ,
      ∫⁻ n, f L (j n) ∂(ν.map fun n => SL2.aSL (-(k : ℝ)) • n) ≤ C

end General

/-! ### The theorems of the introduction on `N` -/

namespace Source

variable {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
  {G : Cover (g := g) (κ := κ) μ} {N : Type*} [TopologicalSpace N] [MulAction SL(2, ℝ) N]

/-- **Theorem 1.1 on `N`** (tex 230–237) -/
theorem circle (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hμ : IsOrbitMeasure g κ P.x μ)
    (hG : Sat7.ProperMod G) (S : Source P.𝔐 G N) [MeasurableSpace N] [BorelSpace N]
    {p₀ : G.Mt} (hp₀ : G.pr p₀ = P.x) (φ : N →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      φ ((SL2.aSL t * SL2.rSL θ) • S.π (Quotient.mk _ p₀))) atTop (𝓝 (∫ n, φ n ∂S.meas)) := by
  have h := Sat8.theorem_1_1_intrinsic_X38 hg hκ hμ.affine hμ.ergodic G hG p₀
    (by rw [hp₀]; exact hμ.support) (P.allInputs hg hκ _ μ)
    (φ.compContinuous ⟨S.π, S.continuous_π⟩)
  rw [meas, integral_map S.measurable_lift.aemeasurable
    φ.continuous.measurable.aestronglyMeasurable]
  simp only [← S.π_smul, smul_mk]
  exact h

/-- **Corollary 1.2 on `N`** (tex 246–252): `w` is the density on the arc `s ↦ k s`, `k = r` or
`k = u` -/
theorem arcs (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hμ : IsOrbitMeasure g κ P.x μ)
    (hG : Sat7.ProperMod G) (S : Source P.𝔐 G N) [MeasurableSpace N] [BorelSpace N]
    {p₀ : G.Mt} (hp₀ : G.pr p₀ = P.x) {α β : ℝ} (hαβ : α < β) {w : ℝ → ℝ} (hw0 : ∀ s, 0 ≤ w s)
    (hwi : IntervalIntegrable w volume α β) (hw1 : ∫ s in α..β, w s = 1) {k : ℝ → SL(2, ℝ)}
    (hk : k = SL2.rSL ∧ β ≤ α + 2 * Real.pi ∨ k = SL2.uSL) (φ : N →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ∫ s in α..β, w s * φ ((SL2.aSL t * k s) • S.π (Quotient.mk _ p₀)))
      atTop (𝓝 (∫ n, φ n ∂S.meas)) := by
  have := hμ.affine.isProbabilityMeasure
  have H := P.inputs hg hκ P.x μ
  have h1 : ∀ φ : unitAreaLocus P.A →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ s in α..β,
      w s * φ ((SL2.aSL t * k s) • P.x)) atTop (𝓝 (∫ y, φ y ∂μ)) := by
    rcases hk with ⟨rfl, hβ⟩ | rfl
    · exact corollary_1_2_circle_X38 hg hκ P.x μ hμ.affine hμ.ergodic hμ.support H hαβ hβ w hw0
        hwi hw1
    · exact corollary_1_2_horocycle_X38 hg hκ P.x μ hμ.affine hμ.ergodic hμ.support H hαβ w hw0
        hwi hw1
  have hkc : Continuous k := by
    rcases hk with ⟨rfl, -⟩ | rfl
    · exact SL2.continuous_rSL
    · exact SL2.continuous_uSL
  have h := Sat20.arcs_intrinsic G hG p₀ hkc hαβ hw0 hwi hw1 (by rw [hp₀]; exact h1)
    (φ.compContinuous ⟨S.π, S.continuous_π⟩)
  rw [meas, integral_map S.measurable_lift.aemeasurable
    φ.continuous.measurable.aestronglyMeasurable]
  simp only [← S.π_smul, smul_mk]
  exact h

/-- the heights on the stratum, read on the level cover, are heights for the loci there -/
theorem isUHeight_of {f : Set (UStr P.𝔐) → UStr P.𝔐 → ℝ≥0∞}
    (hf : ∀ L ∈ Loci P.𝔐, IsRegularHeight L (f L)) :
    Sat20U.IsUHeight P.𝔐 fun L => f (uproj P.𝔐 '' L) ∘ uproj P.𝔐 := by
  have H := P.cover.toCoverGeom
  have hq := isProperMap_uproj H
  intro L hL
  change IsRegularHeight L (f (uproj P.𝔐 '' L) ∘ uproj P.𝔐) ∧ _
  refine ⟨?_, fun x y h => congrArg (f _) ((uproj_eq_iff P.𝔐).2 (Sat20U.UEquiv.of_equiv h))⟩
  rcases hL with rfl | ⟨y, rfl⟩
  · have h1 := isRegularHeight_comp hq (uproj_smul P.𝔐) (hf ∅ (Or.inl rfl))
    rw [preimage_empty] at h1
    rw [image_empty]; exact h1
  · rw [← uproj_preimage_closure H y,
      image_preimage_eq _ (isQuotientMap_uproj P.𝔐).surjective]
    exact isRegularHeight_comp hq (uproj_smul P.𝔐) (hf _ (Or.inr ⟨_, rfl⟩))

lemma measurable_usys (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) :
    Measurable fun z => (ENNReal.ofReal (usys P.𝔐 z))⁻¹ ^ (3 / 2 : ℝ) := by
  have h1 : LowerSemicontinuous fun z => (ENNReal.ofReal (usys P.𝔐 z))⁻¹ ^ (3 / 2 : ℝ) := by
    refine lowerSemicontinuous_iff_isOpen_preimage.2 fun c => ?_
    rw [← (isQuotientMap_uproj P.𝔐).isOpen_preimage]
    exact (P.𝔐.lowerSemicontinuous_sysInv hg hκ (by norm_num : (0 : ℝ) ≤ 3 / 2)).isOpen_preimage c
  exact h1.measurable

/-- **Theorem 1.10 (Backward moment criterion) on `N`** (tex 471–480) -/
theorem backward [T2Space N] [ContinuousConstSMul SL(2, ℝ) N] [MeasurableSpace N] [BorelSpace N]
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hμ : IsOrbitMeasure g κ P.x μ) (hG : Sat7.ProperMod G)
    (S : Source P.𝔐 G N) {f : Set (UStr P.𝔐) → UStr P.𝔐 → ℝ≥0∞}
    (hf : ∀ L ∈ Loci P.𝔐, IsRegularHeight L (f L)) (ν : Measure N) [IsProbabilityMeasure ν]
    (hν : ν (range S.π)ᶜ = 0) (hb : BackwardMoments P.𝔐 S.j f (uproj P.𝔐 P.x) ν) :
    ν = S.meas := by
  have H := P.cover.toCoverGeom
  have := t2Space_orbitSp G
  have := G.locallyCompactSpace_Mt
  have : SecondCountableTopology (OrbitSp G) := (mk_openQuot G).secondCountableTopology
  have : LocallyCompactSpace (OrbitSp G) := (mk_openQuot G).locallyCompactSpace
  let _ : MeasurableSpace (OrbitSp G) := borel _
  have _ : BorelSpace (OrbitSp G) := ⟨rfl⟩
  obtain ⟨hU, ⟨C, hC, hs⟩, hh⟩ := hb
  have hact := continuous_orbitSp G
  have hq := continuous_prQ G
  -- the lift to `M̃/Γ`
  obtain ⟨ρ, hρ, hρU, hρν⟩ := exists_uSL_lift (π := S.π)
    (hact.comp ((SL2.continuous_uSL.comp continuous_fst).prodMk continuous_snd))
    (S.isProperMap_π hG H) S.π_smul (fun s => (continuous_const_smul _).measurable) hν hU
  -- integrals on the level cover and on `N`
  have hmom : ∀ F : UStr P.𝔐 → ℝ≥0∞, Measurable F → ∀ h : SL(2, ℝ),
      ∫⁻ y, F (uproj P.𝔐 y) ∂((ρ.map (prQ G)).map fun y => h • y) =
        ∫⁻ n, F (S.j n) ∂(ν.map fun n => h • n) := fun F hF h => by
    have hF1 := hF.comp (continuous_uproj P.𝔐).measurable
    have hF2 := hF.comp S.continuous_j.measurable
    have m1 : Measurable fun y : unitAreaLocus P.A => h • y := measurable_const_smul h
    have m2 : Measurable fun n : N => h • n := (continuous_const_smul h).measurable
    rw [Measure.map_map m1 hq.measurable, ← hρν, Measure.map_map m2 S.continuous_π.measurable]
    refine (lintegral_map hF1 (m1.comp hq.measurable)).trans (Eq.trans ?_
      (lintegral_map hF2 (m2.comp S.continuous_π.measurable)).symm)
    refine lintegral_congr fun e => congrArg F ?_
    simp only [Function.comp_apply, ← prQ_smul, ← S.π_smul]
    generalize h • e = e'
    induction e' using Quotient.inductionOn with
    | h p => exact (S.j_π p).symm
  have hp1 : IsProbabilityMeasure (ρ.map (prQ G)) :=
    (Measure.isProbabilityMeasure_map_iff hq.measurable.aemeasurable).2 hρ
  have key : ρ.map (prQ G) = μ := by
    refine Sat20U.theorem_1_10_unlabelled P hg hκ hμ (isUHeight_of P hf) _ ?_ (fun s => ?_)
      ⟨C, hC, fun k => ?_⟩ fun L hL => ?_
    · rw [Measure.map_apply hq.measurable isClosed_closure.isOpen_compl.measurableSet]
      convert measure_empty (μ := ρ)
      refine eq_empty_of_forall_notMem fun n hn => hn ?_
      induction n using Quotient.inductionOn with
      | h p => rw [← hμ.support]; exact G.pr_mem p
    · have m1 : Measurable fun y : unitAreaLocus P.A => SL2.uSL s • y := measurable_const_smul _
      have m2 : Measurable fun n : OrbitSp G => SL2.uSL s • n :=
        (hact.comp (continuous_const.prodMk continuous_id)).measurable
      conv_rhs => rw [← hρU s]
      rw [Measure.map_map m1 hq.measurable, Measure.map_map hq.measurable m2]
      exact congrArg (fun q => ρ.map q) (funext fun n => (prQ_smul G (SL2.uSL s) n).symm)
    · exact (hmom _ (measurable_usys P hg hκ) _).trans_le (hs k)
    · have hL' : uproj P.𝔐 '' L ∈ Loci P.𝔐 ∧
          ¬ closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) ⊆ uproj P.𝔐 '' L := by
        rcases hL with rfl | ⟨⟨y, rfl⟩, h2⟩
        · rw [image_empty]
          exact ⟨Or.inl rfl, fun h => h (subset_closure (MulAction.mem_orbit_self _))⟩
        · rw [← uproj_preimage_closure H y] at h2 ⊢
          rw [image_preimage_eq _ (isQuotientMap_uproj P.𝔐).surjective]
          refine ⟨Or.inr ⟨_, rfl⟩, fun h => h2 ?_⟩
          refine subset_trans ?_ (preimage_mono h)
          rw [uproj_preimage_closure H]
          exact fun x hx => ⟨x, hx, .of_equiv (.refl _ _)⟩
      obtain ⟨C', hC', h⟩ := hh _ hL'.1 hL'.2
      exact ⟨C', hC', fun k => (hmom _ (hf _ hL'.1).lsc.measurable _).trans_le (h k)⟩
  have h1 := Sat20.lift_unique G ρ key
  rw [← hρν, h1]
  exact Measure.map_map S.continuous_π.measurable
    ((mk_openQuot G).continuous.measurable.comp G.sec_meas)

end Source

end Sat21
end RationalBilliards
