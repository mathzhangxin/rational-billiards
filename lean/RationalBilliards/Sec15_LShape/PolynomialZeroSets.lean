/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.CountingFromCircles
import RationalBilliards.Sec15_LShape.DiagramsAndOrbits
import RationalBilliards.Sec14_Billiards.WeakMoments
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.TietzeExtension

/-!
# Zero sets of polynomials, and Lemma 15.5 from the cusps

`PolyNull.volume_zeroSet`: the zero set of a nonzero real polynomial is Lebesgue-null (used for the
step "Continuity" of Proposition 14.1). `lemma155_of_cusps`: Lemma 15.5, by adding the
contributions of the cusps in Veech's lattice orbit formula (`CuspGeom`).
-/

open MeasureTheory Set
open scoped MatrixGroups ENNReal

namespace RationalBilliards
namespace PolyNull

/-- **The zero set of a nonzero real polynomial in `n` variables is Lebesgue-null.** -/
theorem volume_zeroSet : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
    volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      apply hp
      apply MvPolynomial.funext
      intro y
      have hy : y = x := Subsingleton.elim _ _
      rw [hy, hx, map_zero]
    rw [this, measure_empty]
  | n + 1, p, hp => by
    set q := MvPolynomial.finSuccEquiv ℝ n p with hq
    have hq0 : q ≠ 0 := by
      have := (MvPolynomial.finSuccEquiv ℝ n).injective.ne hp
      rwa [map_zero] at this
    set c := q.leadingCoeff with hc
    have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
    have hN := volume_zeroSet n c hc0
    set Z : Set (ℝ × (Fin n → ℝ)) :=
      {w | MvPolynomial.eval (Fin.cons w.1 w.2 : Fin (n + 1) → ℝ) p = 0} with hZ
    have hZm : MeasurableSet Z := by
      have hcont : Continuous fun w : ℝ × (Fin n → ℝ) =>
          MvPolynomial.eval (Fin.cons w.1 w.2 : Fin (n + 1) → ℝ) p := by
        have h1 : Continuous fun w : ℝ × (Fin n → ℝ) => (Fin.cons w.1 w.2 : Fin (n + 1) → ℝ) := by
          refine continuous_pi fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using continuous_fst
          · simp only [Fin.cons_succ]
            exact (continuous_apply j).comp continuous_snd
        exact (MvPolynomial.continuous_eval p).comp h1
      exact (isClosed_eq hcont continuous_const).measurableSet
    have hpre : {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0} =
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 ⁻¹' Z := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, hZ, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, Fin.cons_self_tail]
    rw [hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage
      hZm.nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hZm]
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_right hZm)]
    have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℝ)), MvPolynomial.eval s c ≠ 0 := by
      rw [ae_iff]; simpa using hN
    filter_upwards [hae] with s hs
    have hmap : Polynomial.map (MvPolynomial.eval s) q ≠ 0 := by
      intro h0
      apply hs
      have := congrArg (fun f : Polynomial ℝ => f.coeff q.natDegree) h0
      simpa [Polynomial.coeff_map, hc] using this
    have hsub : (fun y : ℝ => (y, s)) ⁻¹' Z ⊆
        ((Polynomial.map (MvPolynomial.eval s) q).roots.toFinset : Set ℝ) := by
      intro y hy
      simp only [mem_preimage, hZ, mem_ofPred_eq] at hy
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at hy
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hmap).2 hy
    exact measure_mono_null hsub ((Finset.finite_toSet _).measure_zero _)

/-- A **polynomial function** on a real vector space: a polynomial in finitely many linear
coordinates. -/
def IsPolyFun {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∃ (k : ℕ) (L : E →ₗ[ℝ] (Fin k → ℝ)) (p : MvPolynomial (Fin k) ℝ),
    ∀ x, f x = MvPolynomial.eval (L x) p

lemma IsPolyFun.comp_linear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {f : E → ℝ} (hf : IsPolyFun f) (T : F →ₗ[ℝ] E) : IsPolyFun (f ∘ T) := by
  obtain ⟨k, L, p, hp⟩ := hf
  exact ⟨k, L.comp T, p, fun x => hp (T x)⟩

/-- On `ℝⁿ`, a polynomial function is the evaluation of one polynomial. -/
lemma IsPolyFun.exists_mvPolynomial {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsPolyFun f) :
    ∃ q : MvPolynomial (Fin n) ℝ, ∀ y, f y = MvPolynomial.eval y q := by
  obtain ⟨k, L, p, hp⟩ := hf
  let lin : Fin k → MvPolynomial (Fin n) ℝ := fun i =>
    ∑ j : Fin n, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j
  refine ⟨MvPolynomial.aeval lin p, fun y => ?_⟩
  have h := MvPolynomial.comp_aeval_apply (f := lin) (MvPolynomial.aeval y) p
  rw [MvPolynomial.aeval_eq_eval] at h
  rw [hp, h, MvPolynomial.aeval_eq_eval]
  congr 2
  funext i
  simp only [lin, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  conv_lhs => rw [show y = ∑ j : Fin n, y j • (Pi.single j 1 : Fin n → ℝ) by
    ext a; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul, Finset.sum_apply, mul_comm]

/-- **Transfer to Haar measures.**  The zero set of a polynomial function on a finite-dimensional
real vector space that is not identically zero is null for every additive Haar measure. -/
theorem IsPolyFun.addHaar_zeroSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : IsPolyFun f) (hne : ∃ x, f x ≠ 0) :
    μ {x | f x = 0} = 0 := by
  set n := Module.finrank ℝ E
  let φ : E ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofFinrankEq E (Fin n → ℝ) (by simp [n])).toContinuousLinearEquiv
  obtain ⟨q, hq⟩ := (hf.comp_linear (φ.symm : (Fin n → ℝ) →ₗ[ℝ] E)).exists_mvPolynomial
  have hq' : ∀ x, f x = MvPolynomial.eval (φ x) q := fun x => by
    rw [← hq]; simp
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hne
    exact hx (by rw [hq' x]; simp)
  have hS := volume_zeroSet n q hq0
  have hpre : {x | f x = 0} = φ ⁻¹' {y | MvPolynomial.eval y q = 0} := by
    ext x; simp [hq' x]
  rw [hpre]
  have hm : μ.map φ {y | MvPolynomial.eval y q = 0} = μ (φ ⁻¹' {y | MvPolynomial.eval y q = 0}) :=
    φ.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) _
  rw [← hm]
  have : (μ.map φ).IsAddHaarMeasure := φ.isAddHaarMeasure_map μ
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ _ hS

end PolyNull

/-! ### Zero sets of polynomials in periods are null for affine measures -/

section AffineNull

open Dynamics Topology Filter PolyNull

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsIntegralPeriodManifold d X A]

/-- **The zero set of a homogeneous polynomial in periods is null for an affine measure**, at the
points where it is a limit of non-zeros (proof of Proposition 14.1, step "Continuity": "The
determinant vanishes at the limit but is nonzero at the approximating points on the same local
branch. Its zero set is thus null for the affine volume, by homogeneity on the cone and
polynomiality in periods.").  `Φ` is defined on a radially invariant set `O`, is homogeneous of
degree two, and is a polynomial in the period coordinates of every chart. -/
theorem measure_polyZero_null (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure d A μ) (O : Set X)
    (hO : ∀ (r : {r : ℝ // 0 < r}) (x : X), x ∈ O → r • x ∈ O) (Φ : X → ℝ)
    (hΦ : ∀ (r : {r : ℝ // 0 < r}) (x : X), x ∈ O → Φ (r • x) = (r : ℝ) ^ 2 * Φ x)
    (hpoly : ∀ x ∈ O, ∀ e ∈ atlas (PeriodSpace d) X, x ∈ e.source →
      ∃ U ∈ 𝓝 x, ∃ f : PeriodSpace d → ℝ, IsPolyFun f ∧ ∀ y ∈ U, Φ y = f (e y)) :
    μ {z | z ∈ μ.support ∧ (z : X) ∈ O ∧ Φ z = 0 ∧
      z ∈ closure {y | y ∈ μ.support ∧ (y : X) ∈ O ∧ Φ y ≠ 0}} = 0 := by
  have hQ : IsQuadraticConeScaling A :=
    IsIntegralPeriodManifold.isQuadraticConeScaling (d := d) (A := A)
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  obtain ⟨-, hprob, -, -, m', hm1, -, hloc⟩ := hμ
  set M := μ.support with hMdef
  set Cone : Set X := radialConeMap A '' (univ ×ˢ M) with hCone
  set Aset : Set X := {x | x ∈ Cone ∧ x ∈ O ∧ Φ x ≠ 0} with hAset
  set Tc : Set X := {x | x ∈ O ∧ Φ x = 0 ∧ x ∈ closure Aset} with hTc
  set T := {z : unitAreaLocus A | z ∈ M ∧ (z : X) ∈ O ∧ Φ z = 0 ∧
      z ∈ closure {y | y ∈ M ∧ (y : X) ∈ O ∧ Φ y ≠ 0}} with hT
  set ν := homogeneousConeMeasure A m' μ with hν
  -- the cone over `M` is closed
  have hConeC : IsClosed Cone := by
    have := (radialConeHomeomorph A).isClosedMap _
      (isClosed_univ.prod (Measure.isClosed_support (μ := μ)))
    simpa [radialConeHomeomorph_def] using this
  -- Step A: the truncated cone over `T` lies in `Tc`
  have hA : truncatedCone A 1 T ⊆ Tc := by
    rintro x ⟨r, -, y, ⟨hyM, hyO, hy0, hycl⟩, rfl⟩
    refine ⟨hO r _ hyO, by rw [hΦ r _ hyO, hy0, mul_zero], ?_⟩
    have hψ : Continuous fun y : unitAreaLocus A => r • (y : X) :=
      continuous_const.smul continuous_subtypeVal
    refine closure_mono ?_ (image_closure_subset_closure_image hψ ⟨y, hycl, rfl⟩)
    rintro _ ⟨y', ⟨hy'M, hy'O, hy'0⟩, rfl⟩
    refine ⟨⟨(r, y'), ⟨trivial, hy'M⟩, rfl⟩, hO r _ hy'O, ?_⟩
    rw [hΦ r _ hy'O]
    exact mul_ne_zero (pow_ne_zero _ r.2.ne') hy'0
  -- Step B: local nullity of `Tc`
  have hB : ∀ x0 ∈ Tc, ∃ W : Set X, IsOpen W ∧ x0 ∈ W ∧ ν (Tc ∩ W) = 0 := by
    intro x0 hx0
    have hx0C : x0 ∈ Cone := hConeC.closure_subset_iff.2 (fun x (hx : x ∈ Aset) => hx.1) hx0.2.2
    obtain ⟨e, he, hx0e, k, V, U, c, μV, -, hdim, hUo, hx0U, hUe, hc, hbranch, hmap⟩ :=
      hloc x0 hx0C
    obtain ⟨U1, hU1, f, hf, hΦf⟩ := hpoly x0 hx0.1 e he hx0e
    refine ⟨interior U1 ∩ U, isOpen_interior.inter hUo, ⟨mem_interior_iff_mem_nhds.2 hU1, hx0U⟩,
      ?_⟩
    set W := interior U1 ∩ U with hW
    have hWU : W ⊆ U := inter_subset_right
    have hWU1 : W ⊆ U1 := fun x hx => interior_subset hx.1
    have hWo : IsOpen W := isOpen_interior.inter hUo
    set cV : Fin k → Submodule ℝ (PeriodSpace d) := fun j => complexifiedSubspace (V j)
    set Bad : Set (Fin k) := {i | ∃ q ∈ cV i, f q ≠ 0}
    -- every point of `e '' (Tc ∩ W)` is a zero of `f` on a branch where `f` is not zero
    have hkey : ∀ x ∈ Tc ∩ W, f (e x) = 0 ∧ ∃ i ∈ Bad, e x ∈ cV i := by
      rintro x ⟨⟨hxO, hx0', hxcl⟩, hxW⟩
      refine ⟨by rw [← hΦf x (hWU1 hxW)]; exact hx0', ?_⟩
      have hxe : x ∈ e.source := hUe (hWU hxW)
      have h1 : x ∈ closure (W ∩ Aset) := hWo.inter_closure ⟨hxW, hxcl⟩
      have h2 : e x ∈ closure (e '' (W ∩ Aset)) := mem_closure_image (e.continuousAt hxe) h1
      have h3 : e '' (W ∩ Aset) ⊆ ⋃ i ∈ Bad, (cV i : Set (PeriodSpace d)) := by
        rintro _ ⟨y, ⟨hyW, hyC, hyO, hy0⟩, rfl⟩
        have hy : e y ∈ e '' (U ∩ Cone) := ⟨y, ⟨hWU hyW, hyC⟩, rfl⟩
        rw [hbranch] at hy
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy.2
        refine mem_biUnion (x := i) ⟨e y, hi, ?_⟩ hi
        rw [← hΦf y (hWU1 hyW)]; exact hy0
      have h4 : IsClosed (⋃ i ∈ Bad, (cV i : Set (PeriodSpace d))) :=
        (Set.toFinite Bad).isClosed_biUnion fun i _ => Submodule.isClosed_of_finiteDimensional _
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h4.closure_subset_iff.2 h3 h2)
      exact ⟨i, hi, hxi⟩
    -- the nullity for each branch measure
    have hnull : ∀ j, μV j (Subtype.val ⁻¹' (e '' (Tc ∩ W))) = 0 := by
      intro j
      have : (μV j).IsAddHaarMeasure := (hc j).2.2
      set S1 : Set (cV j) := {q | f q = 0 ∧ ∃ i ∈ Bad, cV i = cV j}
      set S2 : Fin k → Set (cV j) := fun i => {q | cV i ≠ cV j ∧ (q : PeriodSpace d) ∈ cV i}
      have hsub : Subtype.val ⁻¹' (e '' (Tc ∩ W)) ⊆ S1 ∪ ⋃ i, S2 i := by
        rintro q ⟨x, hx, hxq⟩
        obtain ⟨hf0, i, hi, hxi⟩ := hkey x hx
        rw [hxq] at hf0 hxi
        by_cases hij : cV i = cV j
        · exact Or.inl ⟨hf0, i, hi, hij⟩
        · exact Or.inr (mem_iUnion.2 ⟨i, hij, hxi⟩)
      refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun i => ?_))
      · by_cases hex : ∃ i ∈ Bad, cV i = cV j
        · obtain ⟨i, ⟨q', hq', hfq'⟩, hij⟩ := hex
          have hpf : IsPolyFun (f ∘ (cV j).subtype) := hf.comp_linear _
          refine measure_mono_null (t := {q : cV j | (f ∘ (cV j).subtype) q = 0})
            (fun q hq => hq.1) ?_
          have hq'' : q' ∈ cV j := by rw [← hij]; exact hq'
          have := IsPolyFun.addHaar_zeroSet (μV j) hpf ⟨⟨q', hq''⟩, hfq'⟩
          simpa using this
        · exact measure_mono_null (t := ∅) (fun q hq => (hex hq.2).elim) measure_empty
      · by_cases hij : cV i = cV j
        · exact measure_mono_null (t := ∅) (fun q hq => (hq.1 hij).elim) measure_empty
        · have hne : (cV i).comap (cV j).subtype ≠ ⊤ := by
            intro htop
            apply hij
            have hle : cV j ≤ cV i := by
              intro q hq
              have : (⟨q, hq⟩ : cV j) ∈ (cV i).comap (cV j).subtype := by rw [htop]; trivial
              simpa using this
            refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
            simp only [cV, finrank_complexifiedSubspace, hdim]
          refine measure_mono_null (fun q hq => ?_) (Measure.addHaar_submodule (μV j) _ hne)
          exact hq.2
    -- transfer through the chart
    have hae : AEMeasurable e (ν.restrict U) :=
      (e.continuousOn.mono hUe).aemeasurable hUo.measurableSet
    have h1 : ν (Tc ∩ W) ≤ (ν.restrict U) (Tc ∩ W) := by
      have := Measure.le_restrict_apply (μ := ν) U (Tc ∩ W)
      rwa [inter_eq_left.2 (inter_subset_right.trans hWU)] at this
    have h2 : (ν.restrict U) (Tc ∩ W) ≤ Measure.map e (ν.restrict U) (e '' (Tc ∩ W)) :=
      (measure_mono (subset_preimage_image _ _)).trans (Measure.le_map_apply hae _)
    have h3 : Measure.map e (ν.restrict U) (e '' (Tc ∩ W)) = 0 := by
      rw [hmap]
      refine Finset.sum_induction _ (fun ρ : Measure (PeriodSpace d) => ρ (e '' (Tc ∩ W)) = 0)
        (fun a b ha hb => by simp [ha, hb]) (by simp)
        fun j _ => ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine mul_eq_zero_of_right _ (nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans
        (le_of_eq ?_)))
      have hemb : MeasurableEmbedding (Subtype.val : complexifiedSubspace (V j) → PeriodSpace d) :=
        MeasurableEmbedding.subtypeVal (Submodule.isClosed_of_finiteDimensional
          (complexifiedSubspace (V j))).measurableSet
      rw [hemb.map_apply]
      exact hnull j
    exact le_antisymm (h1.trans (h2.trans h3.le)) bot_le
  -- countable subcover
  choose! W hWo hxW hWnull using hB
  obtain ⟨T0, hT0c, hT0⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Tc => W x) fun x => hWo x x.2
  have hTc0 : ν Tc = 0 := by
    have hcov : Tc ⊆ ⋃ x ∈ T0, Tc ∩ W x := by
      intro x hx
      have : x ∈ ⋃ y : Tc, W y := mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩
      rw [← hT0] at this
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 this
      exact mem_iUnion₂.2 ⟨y, hy, hx, hxy⟩
    refine measure_mono_null hcov ((measure_biUnion_null_iff hT0c).2 fun y _ => hWnull y y.2)
  refine nonpos_iff_eq_zero.1 ?_
  calc μ T = ν (truncatedCone A 1 T) := (homogeneousConeMeasure_truncatedCone_one A hm1 μ T).symm
    _ ≤ ν Tc := measure_mono hA
    _ = 0 := hTc0

end AffineNull

end RationalBilliards

open Filter Topology Real

namespace RationalBilliards

open Squeeze

/-! ### Vectors on the boundary of the window -/

section Boundary

/-- The five lines containing `±∂W`. -/
def windowLines : Set ℂ :=
  {u | u = 0 ∨ u.im = 1 ∨ u.im = -1 ∨ u.re = u.im ∨ u.re = -u.im}

lemma neg_mem_windowLines {u : ℂ} (hu : -u ∈ windowLines) : u ∈ windowLines := by
  rcases hu with h | h | h | h | h
  · exact Or.inl (neg_eq_zero.1 h)
  · simp only [Complex.neg_im] at h; exact Or.inr (Or.inr (Or.inl (by linarith)))
  · simp only [Complex.neg_im] at h; exact Or.inr (Or.inl (by linarith))
  · simp only [Complex.neg_re, Complex.neg_im] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  · simp only [Complex.neg_re, Complex.neg_im] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))

/-- The boundary of the window `W = {0 < v₂ ≤ 1, |v₁| ≤ v₂}` lies on five lines. -/
lemma frontier_window_subset : frontier window ⊆ windowLines := by
  have hcl : closure window ⊆ {u : ℂ | 0 ≤ u.im ∧ u.im ≤ 1 ∧ |u.re| ≤ u.im} := by
    refine closure_minimal (fun u hu => ⟨hu.1.le, hu.2.1, hu.2.2⟩) ?_
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le Complex.continuous_im continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_re) Complex.continuous_im))
  have hint : {u : ℂ | 0 < u.im ∧ u.im < 1 ∧ |u.re| < u.im} ⊆ interior window := by
    refine interior_maximal (fun u hu => ⟨hu.1, hu.2.1.le, hu.2.2.le⟩) ?_
    show IsOpen ({u : ℂ | (0 : ℝ) < u.im} ∩ ({u : ℂ | u.im < (1 : ℝ)} ∩ {u : ℂ | |u.re| < u.im}))
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_re) Complex.continuous_im))
  intro u hu
  obtain ⟨h0, h1, h2⟩ := hcl hu.1
  have hni : u ∉ interior window := hu.2
  have hnot : ¬ (0 < u.im ∧ u.im < 1 ∧ |u.re| < u.im) := fun h => hni (hint h)
  rcases h0.lt_or_eq with h0' | h0'
  · rcases h1.lt_or_eq with h1' | h1'
    · have h2' : |u.re| = u.im := le_antisymm h2 (not_lt.1 fun h => hnot ⟨h0', h1', h⟩)
      rcases abs_eq (h0'.le) |>.1 h2' with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h1')
  · have hre : u.re = 0 := abs_nonpos_iff.1 (h0' ▸ h2)
    exact Or.inl (Complex.ext hre h0'.symm)

/-- The diagonal flow acts on the plane by `aAct`. -/
lemma matAct_aSL (t : ℝ) (w : ℂ) : matAct (SL2.aSL t) w = aAct t w := by
  have h0 : SL2.rSL 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SL2.rSL, SL2.r]
  simpa [h0] using matAct_circle t 0 w

private lemma subsingleton_exp_eq {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    {t : ℝ | Real.exp t * a = Real.exp (-t) * b}.Subsingleton := by
  intro t₁ h₁ t₂ h₂
  simp only [mem_ofPred_eq] at h₁ h₂
  have e₁ : Real.exp t₁ * Real.exp t₁ * a = b := by
    have := congrArg (· * Real.exp t₁) h₁
    rw [mul_assoc (Real.exp (-t₁)), mul_comm b, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at this
    linarith
  have e₂ : Real.exp t₂ * Real.exp t₂ * a = b := by
    have := congrArg (· * Real.exp t₂) h₂
    rw [mul_assoc (Real.exp (-t₂)), mul_comm b, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at this
    linarith
  have ha : a ≠ 0 := by
    rintro rfl
    rcases h with h | h
    · exact h rfl
    · exact h (by simpa using e₁.symm)
  have : Real.exp t₁ * Real.exp t₁ = Real.exp t₂ * Real.exp t₂ :=
    mul_right_cancel₀ ha (e₁.trans e₂.symm)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp] at this
  linarith

private lemma subsingleton_exp_eq_const {b c : ℝ} (hc : c ≠ 0) :
    {t : ℝ | Real.exp (-t) * b = c}.Subsingleton := by
  intro t₁ h₁ t₂ h₂
  simp only [mem_ofPred_eq] at h₁ h₂
  have hb : b ≠ 0 := by rintro rfl; simp at h₁; exact hc h₁.symm
  have : Real.exp (-t₁) = Real.exp (-t₂) := mul_right_cancel₀ hb (h₁.trans h₂.symm)
  rw [Real.exp_eq_exp] at this
  linarith

/-- For a nonzero vector `v`, the times `t` with `a_t v` on one of the five lines are
countable (at most five). -/
lemma countable_aAct_mem_windowLines {v : ℂ} (hv : v ≠ 0) :
    {t : ℝ | aAct t v ∈ windowLines}.Countable := by
  have hvv : v.re ≠ 0 ∨ v.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Complex.ext h.1 h.2)
  have hsub : {t : ℝ | aAct t v ∈ windowLines} ⊆ {t | aAct t v = 0} ∪
      {t | Real.exp (-t) * v.im = 1} ∪ {t | Real.exp (-t) * v.im = -1} ∪
      {t | Real.exp t * v.re = Real.exp (-t) * v.im} ∪
      {t | Real.exp t * v.re = Real.exp (-t) * (-v.im)} := by
    intro t ht
    rcases ht with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · refine Or.inr ?_
      simp only [mem_ofPred_eq]
      have : (aAct t v).re = -(aAct t v).im := h
      simp only [aAct] at this
      linarith
  have h0 : {t : ℝ | aAct t v = 0} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [aAct, Complex.zero_re, Complex.zero_im, mul_eq_zero, Real.exp_ne_zero,
      false_or] at h1 h2
    exact hv (Complex.ext h1 h2)
  refine Countable.mono hsub ?_
  rw [h0, empty_union]
  refine ((((subsingleton_exp_eq_const one_ne_zero).countable).union
    (subsingleton_exp_eq_const (by norm_num)).countable).union
    (subsingleton_exp_eq hvv).countable).union (subsingleton_exp_eq ?_).countable
  rcases hvv with h | h
  · exact Or.inl h
  · exact Or.inr (neg_ne_zero.2 h)

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

/-- **Vectors on the boundary of the window cost zero measure** (proof of Proposition 14.1, step
"Continuity": "First exclude vectors on `∂W`. This costs zero measure, by rotation invariance,
countability and the fact that a circle of positive radius meets finitely many line segments in a
null set of angles").  Here the invariance under the diagonal flow `a_t` is used in place of the
rotations (an orbit `t ↦ a_t v`, `v ≠ 0`, meets each of the finitely many lines carrying `±∂W`
at most once); otherwise the argument is the same: Fubini on `[0, 1] × Y`. -/
theorem measure_boundary_null (μ : Measure Y) [SFinite μ] [SMulInvariantMeasure SL(2, ℝ) Y μ]
    (M : Set Y) (hμM : μ Mᶜ = 0) (Cyl : Y → Type) (vec : ∀ z, Cyl z → ℂ)
    (hvec0 : ∀ z i, vec z i ≠ 0) (hcount : ∀ z ∈ M, Countable (Cyl z))
    (hsmul : ∀ z ∈ M, ∀ g : SL(2, ℝ), ∃ e : Cyl (g • z) ≃ Cyl z, ∀ i,
      vec (g • z) i = matAct g (vec z (e i)) ∨ vec (g • z) i = -matAct g (vec z (e i)))
    (E : Set Y) (hE : MeasurableSet E)
    (hEsub : E ⊆ {z | ∃ i, vec z i ∈ frontier window ∨ -vec z i ∈ frontier window}) :
    μ E = 0 := by
  set ν : Measure ℝ := volume.restrict (Icc 0 1) with hν
  have hact : Continuous fun p : ℝ × Y => SL2.aSL p.1 • p.2 :=
    (SL2.continuous_aSL.comp continuous_fst).smul continuous_snd
  set S : Set (ℝ × Y) := (fun p : ℝ × Y => SL2.aSL p.1 • p.2) ⁻¹' E with hS
  have hSm : MeasurableSet S := hact.measurable hE
  have hone : ν univ = 1 := by
    rw [hν, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  -- first computation: `(ν × μ)(S) = μ(E)`
  have h1 : (ν.prod μ) S = μ E := by
    rw [Measure.prod_apply hSm]
    have : ∀ t : ℝ, μ (Prod.mk t ⁻¹' S) = μ E := fun t => by
      have : Prod.mk t ⁻¹' S = (fun z => SL2.aSL t • z) ⁻¹' E := rfl
      rw [this, measure_preimage_smul]
    simp_rw [this]
    rw [lintegral_const, hone, mul_one]
  -- second computation: almost every vertical slice is countable
  have h2 : (ν.prod μ) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)).2 ?_
    have hM : ∀ᵐ z ∂μ, z ∈ M := by
      rw [ae_iff]; exact hμM
    filter_upwards [hM] with z hz
    have := hcount z hz
    have hsub : (fun t => (t, z)) ⁻¹' S ⊆
        ⋃ i : Cyl z, {t : ℝ | aAct t (vec z i) ∈ windowLines} := by
      intro t ht
      obtain ⟨i', hi'⟩ := hEsub ht
      obtain ⟨e, he⟩ := hsmul z hz (SL2.aSL t)
      refine mem_iUnion.2 ⟨e i', ?_⟩
      simp only [mem_ofPred_eq]
      rw [← matAct_aSL]
      have hb : ∀ w : ℂ, w ∈ frontier window → w ∈ windowLines := fun w hw =>
        frontier_window_subset hw
      rcases he i' with h | h <;> rw [h] at hi' <;> rcases hi' with hi' | hi'
      · exact hb _ hi'
      · exact neg_mem_windowLines (hb _ hi')
      · exact neg_mem_windowLines (hb _ hi')
      · rw [neg_neg] at hi'; exact hb _ hi'
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => ?_
    exact nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans
      ((countable_aAct_mem_windowLines (hvec0 z i)).measure_zero _).le)
  rw [← h1, h2]

end Boundary

/-! ### Weak convergence of measures carried by a closed set -/

section Within

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A probability measure carried by the measurable set `M`, as a probability measure on `M`. -/
noncomputable def probOn (M : Set Y) (hM : MeasurableSet M) (ν : ProbabilityMeasure Y)
    (hν : (ν : Measure Y) Mᶜ = 0) : ProbabilityMeasure M :=
  ⟨Measure.comap Subtype.val (ν : Measure Y), ⟨by
    rw [(MeasurableEmbedding.subtypeVal hM).comap_apply, image_univ, Subtype.range_coe]
    exact (prob_compl_eq_zero_iff hM).1 hν⟩⟩

omit [TopologicalSpace Y] [BorelSpace Y] in
lemma lintegral_comap_val {M : Set Y} (hM : MeasurableSet M) (ν : Measure Y) (hν : ν Mᶜ = 0)
    (F : Y → ℝ≥0∞) : ∫⁻ y, F y ∂(Measure.comap Subtype.val ν : Measure M) = ∫⁻ z, F z ∂ν := by
  have he := MeasurableEmbedding.subtypeVal hM
  have hae : ∀ᵐ z ∂ν, z ∈ M := by rw [ae_iff]; exact hν
  rw [← he.lintegral_map (fun z => F z), he.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem hae]

omit [TopologicalSpace Y] [BorelSpace Y] in
lemma integral_comap_val {M : Set Y} (hM : MeasurableSet M) (ν : Measure Y) (hν : ν Mᶜ = 0)
    (F : Y → ℝ) : ∫ y, F y ∂(Measure.comap Subtype.val ν : Measure M) = ∫ z, F z ∂ν := by
  have he := MeasurableEmbedding.subtypeVal hM
  have hae : ∀ᵐ z ∂ν, z ∈ M := by rw [ae_iff]; exact hν
  rw [← he.integral_map (fun z => F z), he.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem hae]

/-- Weak convergence of probability measures carried by a closed set `M` of a normal space is
weak convergence on `M` (Tietze extension of bounded continuous functions). -/
lemma tendsto_probOn [NormalSpace Y] {ι : Type*} {l : Filter ι} {M : Set Y} (hMc : IsClosed M)
    {νs : ι → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (hνs : ∀ i, (νs i : Measure Y) Mᶜ = 0) (hν : (ν : Measure Y) Mᶜ = 0)
    (h : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun i => probOn M hMc.measurableSet (νs i) (hνs i)) l
      (𝓝 (probOn M hMc.measurableSet ν hν)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
  intro f
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding f
    hMc.isClosedEmbedding_subtypeVal
  have hfg : ∀ y : M, f y = g y := fun y => (congrFun hg y).symm
  have key : ∀ ρ : Measure Y, ρ Mᶜ = 0 →
      ∫ y, f y ∂(Measure.comap Subtype.val ρ : Measure M) = ∫ z, g z ∂ρ := by
    intro ρ hρ
    simp_rw [hfg]
    exact integral_comap_val hMc.measurableSet ρ hρ (fun z => g z)
  have e1 : ∀ i, ∫ y, f y ∂(probOn M hMc.measurableSet (νs i) (hνs i) : Measure M) =
      ∫ z, g z ∂(νs i : Measure Y) := fun i => key _ (hνs i)
  have e2 : ∫ y, f y ∂(probOn M hMc.measurableSet ν hν : Measure M) = ∫ z, g z ∂(ν : Measure Y) :=
    key _ hν
  simp_rw [e1, e2]
  exact h g

variable [NormalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

/-- **Proposition 14.1, the asymptotic, with continuity within the orbit closure.**  `Ξ` need only
be continuous *within* a closed invariant set `M` containing `z₀` and carrying the limit measure,
at almost every point (the step "Continuity" is about the topology of `𝒵`: "convergence of surfaces
means convergence of the corresponding points of `𝒵`").  The circle measures and the limit are
carried by `M`; weak convergence on `M` follows by Tietze extension (`tendsto_probOn`), and the
convergence of first moments is applied on `M`. -/
theorem count_tendsto_of_circle_limit_within (z₀ : Y) (m : ProbabilityMeasure Y)
    (hlim : Tendsto (fun t : ℝ => circleProb t z₀) atTop (𝓝 m))
    (M : Set Y) (hMc : IsClosed M) (hMinv : ∀ g : SL(2, ℝ), g • z₀ ∈ M)
    (hmM : (m : Measure Y) Mᶜ = 0)
    {ι : Type*} (v : ι → ℂ) (hv0 : ∀ i, v i ≠ 0) (hfin : ∀ L : ℝ, {i | ‖v i‖ ≤ L}.Finite)
    (Ξ : Y → ℝ≥0∞) (hΞ : Measurable Ξ)
    (hcont : ∀ᵐ z ∂(m : Measure Y), ContinuousWithinAt Ξ M z)
    (hequiv : ∀ t θ : ℝ, Ξ ((SL2.aSL t * SL2.rSL θ) • z₀) =
      ENNReal.ofReal (xi fun i => aAct t (Complex.exp (θ * Complex.I) * v i)))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmom : ∀ t : ℝ, 1 ≤ t → ∫⁻ z, Ξ z ^ p ∂(circleProb t z₀ : Measure Y) ≤ C) :
    ∫⁻ z, Ξ z ∂(m : Measure Y) ≠ ⊤ ∧
      Tendsto (fun L => count v L / L ^ 2) atTop
        (𝓝 (π * (∫⁻ z, Ξ z ∂(m : Measure Y)).toReal)) := by
  have hMm := hMc.measurableSet
  have hcirc : ∀ t : ℝ, (circleProb t z₀ : Measure Y) Mᶜ = 0 := fun t =>
    circleMeasure_compl_eq_zero hMm hMinv t
  set νs : ℝ → ProbabilityMeasure M := fun t =>
    probOn M hMm (circleProb (max t 1) z₀) (hcirc _) with hνs
  set m' : ProbabilityMeasure M := probOn M hMm m hmM with hm'
  have hlim' : Tendsto (fun t : ℝ => circleProb (max t 1) z₀) atTop (𝓝 m) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [max_eq_left ht]
  have hlimM : Tendsto νs atTop (𝓝 m') :=
    tendsto_probOn hMc (fun t => hcirc _) hmM hlim'
  set F : M → ℝ≥0∞ := fun y => Ξ y with hF
  have hFm : Measurable F := hΞ.comp measurable_subtypeVal
  have hFcont : ∀ᵐ y ∂(m' : Measure M), ContinuousAt F y := by
    have he := MeasurableEmbedding.subtypeVal hMm
    rw [ae_iff]
    change Measure.comap Subtype.val (m : Measure Y) _ = 0
    rw [he.comap_apply]
    refine measure_mono_null ?_ (ae_iff.1 hcont)
    rintro _ ⟨y, hy, rfl⟩ hy'
    exact hy ((continuousWithinAt_iff_continuousAt_domRestrict _ y.2).1 hy')
  have hmom' : ∀ t, ∫⁻ y, F y ^ p ∂(νs t : Measure M) ≤ C := by
    intro t
    change ∫⁻ y : M, Ξ y ^ p ∂(Measure.comap Subtype.val (circleProb (max t 1) z₀ : Measure Y))
      ≤ C
    rw [lintegral_comap_val hMm _ (hcirc _) (fun z => Ξ z ^ p)]
    exact hmom _ (le_max_right _ _)
  obtain ⟨hmp, hconv⟩ := tendsto_lintegral_of_moment_bound hlimM F hFm hFcont hp hC hmom'
  have hconv' : Tendsto (fun t => ∫⁻ z, Ξ z ∂(circleProb (max t 1) z₀ : Measure Y)) atTop
      (𝓝 (∫⁻ z, Ξ z ∂(m : Measure Y))) := by
    have e1 : ∀ t, ∫⁻ y, F y ∂(νs t : Measure M) =
        ∫⁻ z, Ξ z ∂(circleProb (max t 1) z₀ : Measure Y) := fun t =>
      lintegral_comap_val hMm _ (hcirc _) Ξ
    have e2 : ∫⁻ y, F y ∂(m' : Measure M) = ∫⁻ z, Ξ z ∂(m : Measure Y) :=
      lintegral_comap_val hMm _ hmM Ξ
    simp_rw [e1, e2] at hconv
    exact hconv
  have hI : ∫⁻ z, Ξ z ∂(m : Measure Y) ≠ ⊤ := by
    have hmp' : ∫⁻ z, Ξ z ^ p ∂(m : Measure Y) ≤ C := by
      rwa [show ∫⁻ y, F y ^ p ∂(m' : Measure M) = ∫⁻ z, Ξ z ^ p ∂(m : Measure Y) from
        lintegral_comap_val hMm _ hmM (fun z => Ξ z ^ p)] at hmp
    have hle : ∀ z, Ξ z ≤ 1 + Ξ z ^ p := fun z => by
      rcases le_total (Ξ z) 1 with h | h
      · exact h.trans le_self_add
      · exact (ENNReal.le_rpow_self_of_one_le h hp.le).trans le_add_self
    have hbound : ∫⁻ z, Ξ z ∂(m : Measure Y) ≤ 1 + C :=
      calc ∫⁻ z, Ξ z ∂(m : Measure Y) ≤ ∫⁻ z, (1 + Ξ z ^ p) ∂(m : Measure Y) := lintegral_mono hle
        _ = 1 + ∫⁻ z, Ξ z ^ p ∂(m : Measure Y) := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ 1 + C := by gcongr
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩) hbound
  refine ⟨hI, tendsto_count_of_circleMean v hv0 hfin ?_⟩
  have h1 := (ENNReal.tendsto_toReal hI).comp (hconv'.comp Real.tendsto_log_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with L hL
  have hlog : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 1) hL
    rwa [Real.log_exp] at this
  simp only [Function.comp_apply]
  rw [max_eq_left hlog, circleMean_eq_toReal_lintegral z₀ v Ξ hΞ hequiv]
  rfl

end Within

end RationalBilliards

/-! ### Proposition 14.1, step "Continuity", on an ordinary stratum -/

namespace RationalBilliards

open MeasureTheory Filter Topology Set Real Squeeze PolyNull
open scoped ENNReal MatrixGroups Manifold

section Xi

/-- `ξ(W)` in `[0, ∞]`, as a sum of weights: each vector and its opposite in `W` count `1/2`. -/
noncomputable def winW (u : ℂ) : ℝ≥0∞ := window.indicator 1 u + window.indicator 1 (-u)

lemma winW_neg (u : ℂ) : winW (-u) = winW u := by
  rw [winW, winW, neg_neg, add_comm]

lemma measurableSet_window : MeasurableSet window := by
  have e : window = {u : ℂ | (0 : ℝ) < u.im} ∩ ({u : ℂ | u.im ≤ (1 : ℝ)} ∩
      {u : ℂ | |u.re| ≤ u.im}) := rfl
  rw [e]
  exact (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_le Complex.measurable_im measurable_const).inter
      (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable
        Complex.measurable_im))

lemma measurable_winW : Measurable winW :=
  (measurable_one.indicator measurableSet_window).add
    ((measurable_one.indicator measurableSet_window).comp measurable_neg)

private lemma tsum_indicator_eq_ncard {ι : Type*} {s : Set ι} (hs : s.Finite) :
    ∑' i, s.indicator (1 : ι → ℝ≥0∞) i = (s.ncard : ℝ≥0∞) := by
  have : Fintype s := hs.fintype
  rw [← tsum_subtype s (1 : ι → ℝ≥0∞), tsum_fintype]
  simp [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- `ξ(W)` of a locally finite family, as a sum of weights. -/
lemma ofReal_xi_eq_tsum {ι : Type*} (w : ι → ℂ) (hfin : ∀ L : ℝ, {i | ‖w i‖ ≤ L}.Finite) :
    ENNReal.ofReal (xi w) = (∑' i, winW (w i)) / 2 := by
  have h1 : {i | w i ∈ window}.Finite :=
    (hfin 2).subset fun i hi => norm_le_two_of_mem_window hi
  have h2 : {i | -w i ∈ window}.Finite :=
    (hfin 2).subset fun i hi => by
      have := norm_le_two_of_mem_window hi; rwa [norm_neg] at this
  have e : ∑' i, winW (w i) = ({i | w i ∈ window}.ncard : ℝ≥0∞) + {i | -w i ∈ window}.ncard := by
    rw [← tsum_indicator_eq_ncard h1, ← tsum_indicator_eq_ncard h2, ← tsum_add]
    rfl
  rw [e, xi, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

end Xi

section Stratum

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]

/-- **The presented surface `P` as seen from an ordinary stratum, with the geometry of the step
"Continuity" of Proposition 14.1** (situations (a) and (b) of Proposition 14.1). The conclusion of
the step "Continuity" is not among the data; in its place are the flat-geometry facts of that step:
the local enumeration of cylinders by integral classes, the equivariance of the cylinder vectors,
the determinants `det(hol γ, hol β)` (homogeneous polynomials in periods), and the statement that
every discontinuity of `z ↦ ξ_{ϖ(z)}(W)` on `𝒵` is a vector on `∂W` or a zero of such a determinant
that is a limit of non-zeros. The measure-theoretic part of the step is proved below
(`StratumCylindersG.measurable_Ξ'`, `measure_boundary_null`, `measure_polyZero_null`,
`StratumCylindersG.ae_continuousWithinAt`). `M = closure (SL(2, ℝ) • x₀)` plays the role of `𝒵`.
-/
structure StratumCylindersG {ι : Type*} [Finite ι] (P : PolySystem ι) (A : X → ℝ)
    [IsAbelianStratum g κ A] where
  /-- (G) Section 13.1 / situation (a): genus at least two. -/
  hg : 2 ≤ g
  /-- (G) All marked points are genuine zeros. -/
  hκ : ∀ i, 1 ≤ κ i
  /-- (D) A surface model of the stratum. -/
  𝔐 : SurfaceModel g κ A
  /-- (G) The point `Z` (= `X_P` or `X̃`), normalized to area one. -/
  x₀ : unitAreaLocus A
  /-- (D) The cylinders of `ϖ(z)`. -/
  Cyl : unitAreaLocus A → Type
  /-- (D) "For a cylinder `𝒞` let `v_𝒞` be either primitive core vector" (Section 14.1). -/
  vec : ∀ z, Cyl z → ℂ
  /-- (D) Core vectors are nonzero. -/
  vec_ne : ∀ z i, vec z i ≠ 0
  /-- (G) Proposition 14.1, step "Local finiteness". -/
  vec_fin : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite
  /-- (D) `Ξ z = ξ_{ϖ(z)}(W)`. -/
  Ξ : unitAreaLocus A → ℝ≥0∞
  /-- (G) Definition of `ξ` and its equivariance `ξ_{gY} = g_* ξ_Y`, with `ϖ(g z) = g ϖ(z)`. -/
  Ξ_smul : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), ∀ g' : SL(2, ℝ),
    Ξ (g' • z) = ENNReal.ofReal (xi fun i => matAct g' (vec z i))
  /-- (G) The equivariance of the cylinders themselves ("Equivariance and invariance of `μ` make
  that measure invariant", Section 14.1: `ξ_{gY} = g_* ξ_Y`): the cylinders of `g ϖ(z)` are the
  images of those of `ϖ(z)`, with core vectors `± g v_𝒞`. -/
  vec_smul : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), ∀ g' : SL(2, ℝ),
    ∃ e : Cyl (g' • z) ≃ Cyl z, ∀ i,
      vec (g' • z) i = matAct g' (vec z (e i)) ∨ vec (g' • z) i = -matAct g' (vec z (e i))
  /-- (D) Countably many chart neighbourhoods ("Countably many charts … suffice"). -/
  K : Type
  K_count : Countable K
  /-- (G) The chart neighbourhoods, open, covering `𝒵`. -/
  chart : K → Set (unitAreaLocus A)
  chart_open : ∀ k, IsOpen (chart k)
  chart_cover : closure (MulAction.orbit SL(2, ℝ) x₀) ⊆ ⋃ k, chart k
  /-- (D) The integral (relative) homology classes of the chart (countably many). -/
  J : K → Type
  J_count : ∀ k, Countable (J k)
  /-- (G) "existence of a cylinder in a given unoriented simple free homotopy class in the
  punctured surface is an open condition": the set where the class carries a cylinder. -/
  dom : ∀ k, J k → Set (unitAreaLocus A)
  dom_meas : ∀ k j, MeasurableSet (dom k j)
  /-- (G) The holonomy of the class (linear in periods, hence measurable). -/
  hol : ∀ k, J k → unitAreaLocus A → ℂ
  hol_meas : ∀ k j, Measurable (hol k j)
  /-- (G) "This also shows measurability of the count, by enumerating classes locally": on a
  chart, the cylinders of `ϖ(z)` correspond to the classes carrying a cylinder ("Two different
  maximal cylinders cannot represent that same class"), with core vector `± hol`. -/
  enum : ∀ k, ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), z ∈ chart k →
    ∃ e : Cyl z ≃ {j : J k // z ∈ dom k j}, ∀ i,
      vec z i = hol k (e i) z ∨ vec z i = -hol k (e i) z
  /-- (D) Countably many charts and pairs of classes `(γ, β)` ("Countably many charts and pairs of
  classes suffice"). -/
  N : Type
  N_count : Countable N
  /-- (G) The cone over the chart neighbourhood where the classes `γ, β` are defined. -/
  O : N → Set X
  O_cone : ∀ n (r : {r : ℝ // 0 < r}) (x : X), x ∈ O n → r • x ∈ O n
  /-- (G) `Φ n = det(hol γ, hol β)` (in situation (b) pulled back by `q`, "which is linear on each
  branch"). -/
  Φ : N → X → ℝ
  /-- (G) "by homogeneity on the cone": holonomies scale linearly, so the determinant is
  homogeneous of degree two. -/
  Φ_hom : ∀ n (r : {r : ℝ // 0 < r}) (x : X), x ∈ O n → Φ n (r • x) = (r : ℝ) ^ 2 * Φ n x
  /-- (G) "polynomiality in periods": in any period chart the holonomies are linear in the period
  coordinates, so the determinant is a polynomial in them. -/
  Φ_poly : ∀ n, ∀ x ∈ O n, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, x ∈ e.source →
    ∃ U ∈ 𝓝 x, ∃ f : PeriodSpace (abelianPeriodDim g m) → ℝ, IsPolyFun f ∧
      ∀ y ∈ U, Φ n y = f (e y)
  /-- (G) The flat geometry of the step "Continuity" (paragraphs "Suppose that cylinders of
  bounded circumference …" to "… taking `B` strictly larger than the radii in the window"): at a
  point of `𝒵` with no core vector on `∂W`, a discontinuity of `z ↦ ξ_{ϖ(z)}(W)` along `𝒵` comes
  from cylinders in fixed classes `γ, β` whose heights tend to zero; then "The determinant
  vanishes at the limit but is nonzero at the approximating points".  Otherwise "the remaining
  configurations converge with multiplicity". -/
  cont : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀),
    (∀ i, vec z i ∉ frontier window ∧ -vec z i ∉ frontier window) →
    (∀ n, ¬ ((z : X) ∈ O n ∧ Φ n z = 0 ∧
      z ∈ closure {y | y ∈ closure (MulAction.orbit SL(2, ℝ) x₀) ∧ (y : X) ∈ O n ∧ Φ n y ≠ 0})) →
    ContinuousWithinAt Ξ (closure (MulAction.orbit SL(2, ℝ) x₀)) z
  /-- (G) The cylinders of `ϖ(x₀) = X_P` are the families of `P`. -/
  fam : P.Family ≃ Cyl x₀
  /-- (G) The normalization of lengths. -/
  s : ℝ
  s_pos : 0 < s
  /-- (G) Lengths of families and circumferences of cylinders. -/
  fam_len : ∀ (F : P.Family) (L : ℝ), F ∈ P.familiesUpTo L ↔ ‖vec x₀ (fam F)‖ ≤ s * L
  /-- (G) Proposition 14.1, step "Integrability" (charging to saddle connections). -/
  charge : ∃ (R : ℝ) (K : ℝ≥0∞), K ≠ ⊤ ∧ ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀),
    Ξ z ≤ K * ((saddleHol (𝔐.α (z : X)) ∩ Metric.closedBall 0 R).encard : ℝ≥0∞)
  /-- (G) "since finitely many further marks leave a subband". -/
  cyl_of_geodesic : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀),
    HasClosedGeodesic (𝔐.α (z : X)) → Nonempty (Cyl z)

variable {A : X → ℝ} [hS : IsAbelianStratum g κ A]

namespace StratumCylindersG

variable {ι : Type*} [Finite ι] {P : PolySystem ι} (I : StratumCylindersG (g := g) (κ := κ) P A)

/-- The orbit closure `𝒵 = closure (SL(2, ℝ) • x₀)`. -/
def M : Set (unitAreaLocus A) := closure (MulAction.orbit SL(2, ℝ) I.x₀)

lemma isClosed_M : IsClosed I.M := isClosed_closure

lemma smul_mem_M {z : unitAreaLocus A} (hz : z ∈ I.M) (g' : SL(2, ℝ)) : g' • z ∈ I.M :=
  map_mem_closure (continuous_const_smul g') hz fun y ⟨h, hh⟩ =>
    ⟨g' * h, by rw [← hh]; exact mul_smul g' h I.x₀⟩

lemma x₀_mem_M : I.x₀ ∈ I.M := subset_closure (MulAction.mem_orbit_self _)

/-- `Ξ` on `𝒵`, extended by zero. -/
noncomputable def Ξ' : unitAreaLocus A → ℝ≥0∞ := I.M.indicator I.Ξ

lemma Ξ'_eq {z : unitAreaLocus A} (hz : z ∈ I.M) : I.Ξ' z = I.Ξ z := indicator_of_mem hz _

lemma countable_Cyl {z : unitAreaLocus A} (hz : z ∈ I.M) : Countable (I.Cyl z) := by
  have h : (⋃ n : ℕ, {i | ‖I.vec z i‖ ≤ n}) = univ := by
    ext i
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact exists_nat_ge _
  have hc : (⋃ n : ℕ, {i | ‖I.vec z i‖ ≤ n}).Countable :=
    countable_iUnion fun n => (I.vec_fin z hz n).countable
  rw [h] at hc
  exact countable_univ_iff.1 hc

/-- `Ξ` on a chart, by enumerating classes. -/
noncomputable def Ξloc (k : I.K) (z : unitAreaLocus A) : ℝ≥0∞ :=
  (∑' j : I.J k, (I.dom k j).indicator (fun y => winW (I.hol k j y)) z) / 2

lemma measurable_Ξloc (k : I.K) : Measurable (I.Ξloc k) := by
  have := I.J_count k
  refine Measurable.div_const (Measurable.tsum fun j => ?_) _
  exact (measurable_winW.comp (I.hol_meas k j)).indicator (I.dom_meas k j)

lemma Ξ_eq_Ξloc {k : I.K} {z : unitAreaLocus A} (hz : z ∈ I.M) (hk : z ∈ I.chart k) :
    I.Ξ z = I.Ξloc k z := by
  have := I.J_count k
  have h1 := I.Ξ_smul z hz 1
  simp only [one_smul, matAct_one] at h1
  rw [h1, ofReal_xi_eq_tsum _ (I.vec_fin z hz), Ξloc]
  congr 1
  obtain ⟨e, he⟩ := I.enum k z hz hk
  rw [← e.symm.tsum_eq]
  have hR : ∑' j, (I.dom k j).indicator (fun y => winW (I.hol k j y)) z =
      ∑' j, {j | z ∈ I.dom k j}.indicator (fun j => winW (I.hol k j z)) j :=
    tsum_congr fun j => by simp only [Set.indicator, mem_ofPred_eq]
  rw [hR, ← tsum_subtype {j | z ∈ I.dom k j} (fun j => winW (I.hol k j z))]
  refine tsum_congr fun j => ?_
  have := he (e.symm j)
  rw [e.apply_symm_apply] at this
  rcases this with h | h <;> rw [h]
  rw [winW_neg]

/-- **Measurability of the count** (step "Continuity": "This also shows measurability of the
count, by enumerating classes locally"). -/
theorem measurable_Ξ' : Measurable I.Ξ' := by
  have := I.K_count
  intro B hB
  have heq : I.Ξ' ⁻¹' B = (⋃ k, (I.M ∩ I.chart k) ∩ I.Ξloc k ⁻¹' B) ∪
      (I.Mᶜ ∩ (fun _ => (0 : ℝ≥0∞)) ⁻¹' B) := by
    ext z
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases hz : z ∈ I.M
    · rw [I.Ξ'_eq hz]
      constructor
      · intro hB'
        obtain ⟨k, hk⟩ := mem_iUnion.1 (I.chart_cover hz)
        exact Or.inl ⟨k, ⟨hz, hk⟩, by rwa [← I.Ξ_eq_Ξloc hz hk]⟩
      · rintro (⟨k, ⟨-, hk⟩, hB'⟩ | ⟨h, -⟩)
        · rwa [I.Ξ_eq_Ξloc hz hk]
        · exact absurd hz h
    · rw [Ξ', indicator_of_notMem hz]
      constructor
      · intro h; exact Or.inr ⟨hz, h⟩
      · rintro (⟨k, ⟨h, -⟩, -⟩ | ⟨-, h⟩)
        · exact absurd h hz
        · exact h
  rw [heq]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k => ?_) ?_
  · exact (I.isClosed_M.measurableSet.inter (I.chart_open k).measurableSet).inter
      (I.measurable_Ξloc k hB)
  · exact I.isClosed_M.measurableSet.compl.inter (measurable_const hB)

/-- The points of `𝒵` with a core vector on `∂W`. -/
def Ebd : Set (unitAreaLocus A) :=
  {z | z ∈ I.M ∧ ∃ i, I.vec z i ∈ frontier window ∨ -I.vec z i ∈ frontier window}

lemma measurableSet_Ebd : MeasurableSet I.Ebd := by
  have := I.K_count
  set B : Set ℂ := frontier window ∪ Neg.neg ⁻¹' frontier window with hB
  have hBm : MeasurableSet B :=
    isClosed_frontier.measurableSet.union (measurable_neg isClosed_frontier.measurableSet)
  have heq : I.Ebd = I.M ∩ ⋃ k, I.chart k ∩ ⋃ j : I.J k, I.dom k j ∩ I.hol k j ⁻¹' B := by
    ext z
    simp only [Ebd, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨hz, i, hi⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (I.chart_cover hz)
      obtain ⟨e, he⟩ := I.enum k z hz hk
      refine ⟨hz, k, hk, (e i).1, (e i).2, ?_⟩
      rcases he i with h | h <;> rw [h] at hi
      · exact hi
      · rw [neg_neg] at hi; exact hi.symm
    · rintro ⟨hz, k, hk, j, hj, hb⟩
      obtain ⟨e, he⟩ := I.enum k z hz hk
      refine ⟨hz, e.symm ⟨j, hj⟩, ?_⟩
      have := he (e.symm ⟨j, hj⟩)
      rw [e.apply_symm_apply] at this
      rcases this with h | h <;> rw [h]
      · exact hb
      · rw [neg_neg]; exact hb.symm
  rw [heq]
  refine I.isClosed_M.measurableSet.inter (MeasurableSet.iUnion fun k => ?_)
  have := I.J_count k
  exact (I.chart_open k).measurableSet.inter (MeasurableSet.iUnion fun j =>
    (I.dom_meas k j).inter (I.hol_meas k j hBm))

/-- **Proposition 14.1, step "Continuity"** (measure-theoretic part): for every affine measure `μ`
with support `𝒵`, the function `z ↦ ξ_{ϖ(z)}(W)` is continuous along `𝒵` at `μ`-almost every
point.  The exceptional set is the union of the points with a core vector on `∂W` (null by
invariance, `measure_boundary_null`) and of the zeros of the determinants that are limits of
non-zeros (null by homogeneity and polynomiality, `measure_polyZero_null`). -/
theorem ae_continuousWithinAt (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hsupp : μ.support = I.M) : ∀ᵐ z ∂μ, ContinuousWithinAt I.Ξ' I.M z := by
  have := I.N_count
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) μ := hμ.smulInvariantMeasure_sl2
  have hMc : μ I.Mᶜ = 0 := by rw [← hsupp]; exact Measure.measure_compl_support
  -- vectors on the boundary of the window
  have hbd : μ I.Ebd = 0 :=
    measure_boundary_null μ I.M hMc I.Cyl I.vec I.vec_ne (fun z hz => I.countable_Cyl hz)
      (fun z hz g' => I.vec_smul z hz g') I.Ebd I.measurableSet_Ebd (fun z hz => hz.2)
  -- zeros of the determinants
  have hdet : ∀ n, μ {z | z ∈ I.M ∧ (z : X) ∈ I.O n ∧ I.Φ n z = 0 ∧
      z ∈ closure {y | y ∈ I.M ∧ (y : X) ∈ I.O n ∧ I.Φ n y ≠ 0}} = 0 := by
    intro n
    have := measure_polyZero_null μ hμ (I.O n) (I.O_cone n) (I.Φ n) (I.Φ_hom n) (I.Φ_poly n)
    rwa [hsupp] at this
  have hae : ∀ᵐ z ∂μ, z ∈ I.M ∧ z ∉ I.Ebd ∧ ∀ n, ¬ (z ∈ I.M ∧ (z : X) ∈ I.O n ∧
      I.Φ n z = 0 ∧ z ∈ closure {y | y ∈ I.M ∧ (y : X) ∈ I.O n ∧ I.Φ n y ≠ 0}) := by
    refine (ae_iff.2 hMc).and ((measure_eq_zero_iff_ae_notMem.1 hbd).and ?_)
    rw [ae_all_iff]
    intro n
    exact measure_eq_zero_iff_ae_notMem.1 (hdet n)
  filter_upwards [hae] with z ⟨hz, hzb, hzd⟩
  have hc := I.cont z hz (fun i => ⟨fun h => hzb ⟨hz, i, Or.inl h⟩,
    fun h => hzb ⟨hz, i, Or.inr h⟩⟩) (fun n h => hzd n ⟨hz, h⟩)
  exact hc.congr (fun y hy => I.Ξ'_eq hy) (I.Ξ'_eq hz)

end StratumCylindersG

end Stratum

end RationalBilliards

open Filter Topology Set Real

namespace RationalBilliards

/-! ### Lemma 15.4 -/

section Birth

/-- Finitely many nonzero linear functionals on `ℝ⁴` have a common non-root (the union of their
kernels is a finite union of proper subspaces, hence Lebesgue-null). -/
lemma exists_forall_dual_ne_zero {N : ℕ} (ℓ : Fin N → Module.Dual ℝ (Fin 4 → ℝ))
    (hℓ : ∀ P, ℓ P ≠ 0) : ∃ u : Fin 4 → ℝ, ∀ P, ℓ P u ≠ 0 := by
  have hnull : volume (⋃ P, ((LinearMap.ker (ℓ P) : Submodule ℝ (Fin 4 → ℝ)) :
      Set (Fin 4 → ℝ))) = 0 := by
    refine measure_iUnion_null fun P => Measure.addHaar_submodule _ _ ?_
    intro htop
    apply hℓ P
    refine LinearMap.ext fun u => ?_
    have : u ∈ LinearMap.ker (ℓ P) := by rw [htop]; trivial
    simpa using this
  have hne : (⋃ P, ((LinearMap.ker (ℓ P) : Submodule ℝ (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))) ≠
      univ := by
    intro h
    rw [h, Measure.measure_univ_eq_zero] at hnull
    exact (NeZero.ne (volume : Measure (Fin 4 → ℝ))) hnull
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  refine ⟨u, fun P hP => hu (mem_iUnion.2 ⟨P, ?_⟩)⟩
  simpa using hP

/-- **One common sign realizes at least half of the pairs.** -/
lemma exists_sign_half {N : ℕ} (a : Fin N → ℝ) (ha : ∀ P, a P ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (N : ℝ) ≤ 2 * ({P | 0 < s * a P}.ncard : ℝ) := by
  classical
  have hsplit : ({P | 0 < 1 * a P}.ncard : ℝ) + {P | 0 < -1 * a P}.ncard = N := by
    have hdisj : Disjoint {P | 0 < 1 * a P} {P | 0 < -1 * a P} := by
      rw [Set.disjoint_left]
      intro P h1 h2
      simp only [mem_ofPred_eq] at h1 h2
      linarith
    have hun : {P | 0 < 1 * a P} ∪ {P | 0 < -1 * a P} = univ := by
      ext P
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true, one_mul, neg_one_mul,
        Left.neg_pos_iff]
      exact (ha P).lt_or_gt.symm
    have := Set.ncard_union_eq hdisj (toFinite _) (toFinite _)
    rw [hun, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this.symm
  by_cases h : (N : ℝ) ≤ 2 * ({P | 0 < 1 * a P}.ncard : ℝ)
  · exact ⟨1, Or.inl rfl, h⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

variable (I2 : ∀ z (hz : z ∈ lParams), LDiagInputs z hz)

end Birth

/-! ### Lemma 15.5 -/

section Cusps

/-- If `f(L)/L² → c` then `f(L - 1)/L² → c`. -/
lemma tendsto_comp_sub_one_div_sq {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto (fun L => f L / L ^ 2) atTop (𝓝 c)) :
    Tendsto (fun L => f (L - 1) / L ^ 2) atTop (𝓝 c) := by
  have h1 : Tendsto (fun L : ℝ => L - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h2 : Tendsto (fun L : ℝ => ((L - 1) / L) ^ 2) atTop (𝓝 1) := by
    have : Tendsto (fun L : ℝ => 1 - 1 / L) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at this
    have h3 := this.pow 2
    rw [one_pow] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    field_simp
  have := (hf.comp h1).mul h2
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  have hL0 : L ≠ 0 := by linarith
  have hL1 : L - 1 ≠ 0 := by linarith
  simp only [Function.comp_apply]
  field_simp

variable (D : STData)

/-- The surfaces of the orbit `O` of `n`-square surfaces. -/
noncomputable def STData.orbSet (n : ℕ) (O : D.Orb) : Finset D.Surf :=
  filterProp (fun Y => D.orbit Y = O) (D.surfs n)

/-- **The data of Lemma 15.5** for one model: an area-one representative `X` of the orbit `𝒪` of
`n`-square surfaces, after a fixed determinant-one diagonal map, at the parameters `z0`. Proof of
Lemma 15.5 (lines 5778–5790): "Send a primitive lattice direction to the horizontal by an integral
unimodular matrix. Each width or pair sum `r` imposes the cutoff `√n L/r` on the primitive vector.
The lattice orbit formula of Veech, as in [Le06, Lemma 2 and its proof], gives unoriented density
`3/π` per squared radius, split among cusps in proportion to cusp width. These widths count the
horizontal twist orbits by their sizes. The same formula for a conjugated stabilizer handles the
diagonal map. Omitting the axes costs `O(1)`, and squeezing gives strict cutoffs." -/
structure CuspGeom (n : ℕ) (O : D.Orb) (z0 : ℝ × ℝ) (aug : ℝ × ℝ → ℝ → ℝ) where
  /-- (D) `n ≥ 1` squares. -/
  n_pos : 0 < n
  /-- (D) The cusps of the Veech group of `X` (the `Γ`-classes of periodic directions). -/
  Cusp : Type
  [fin : Fintype Cusp]
  /-- (G) A surface of `𝒪` whose horizontal direction represents the cusp ("Send a primitive
  lattice direction to the horizontal by an integral unimodular matrix"). -/
  rep : Cusp → D.Surf
  /-- (G) The cusp of the horizontal direction of a surface of `𝒪`. -/
  cuspOf : D.Surf → Cusp
  /-- (G) The horizontal twist preserves the horizontal cylinders and loops, so `S` and `P` are
  constant on twist orbits, i.e. on the fibres of `cuspOf`. -/
  S_const : ∀ Y ∈ D.orbSet n O, D.S Y = D.S (rep (cuspOf Y))
  /-- (G) Same for `P`. -/
  P_const : ∀ Y ∈ D.orbSet n O, D.P Y = D.P (rep (cuspOf Y))
  /-- (D) The horizontal cylinder circumferences of `rep c`, in tile units. -/
  nw : Cusp → ℕ
  wd : ∀ c, Fin (nw c) → ℝ
  wd_pos : ∀ c i, 0 < wd c i
  /-- (D) "`S(Y)` the sum of `w^{-2}` over the horizontal cylinder circumferences `w`". -/
  S_rep : ∀ c, D.S (rep c) = ∑ i, (wd c i)⁻¹ ^ 2
  /-- (D) The pair sums `u + v` of loop lengths of `rep c` (none if two horizontal cylinders). -/
  np : Cusp → ℕ
  ps : ∀ c, Fin (np c) → ℝ
  ps_pos : ∀ c j, 0 < ps c j
  /-- (D) "`P(Y)` the sum of `(u+v)^{-2}` over the three pairs of loop lengths". -/
  P_rep : ∀ c, D.P (rep c) = ∑ j, (ps c j)⁻¹ ^ 2
  /-- (D) `N c R`: the number of unoriented primitive vectors `v` of the cusp `c` (the orbit of
  the horizontal direction of `rep c` under the Veech group) with `|D v| ≤ R`, `D` the diagonal
  map. -/
  N : Cusp → ℝ → ℝ
  /-- (D) The index of the Veech group in `SL₂(ℤ)` and the widths of the cusps. -/
  index : ℕ
  width : Cusp → ℕ
  /-- **Veech's lattice orbit formula** ([Le06, Lemma 2 and its proof], for the conjugated
  stabilizer): "unoriented density `3/π` per squared radius, split among cusps in proportion to
  cusp width". -/
  veech : ∀ c, Tendsto (fun R => N c R / R ^ 2) atTop (𝓝 (3 / π * ((width c : ℝ) / index)))
  /-- (G) Orbit–stabilizer: the index of the Veech group is the size of the orbit. -/
  index_eq : index = (D.orbSet n O).card
  /-- (G) "These widths count the horizontal twist orbits by their sizes." -/
  width_eq : ∀ c, width c = (filterProp (fun Y => cuspOf Y = c) (D.orbSet n O)).card
  /-- (G) The augmented count is the sum over the cusps of the vector counts with the cutoffs
  `√n L/r` ("Each width or pair sum `r` imposes the cutoff `√n L/r` on the primitive vector"),
  pairs with weight `1/2`, up to `O(1)` ("Omitting the axes costs `O(1)`") … -/
  K : ℝ
  aug_le : ∀ L, aug z0 L ≤ ∑ c, (∑ i, N c (√n * L / wd c i) +
    (1 / 2) * ∑ j, N c (√n * L / ps c j)) + K
  /-- (G) … and with strict cutoffs ("squeezing gives strict cutoffs"): a vector of length at
  most `√n L'/r` with `L' < L` is counted with the strict cutoff `L`. -/
  aug_ge : ∀ L' L, L' < L → ∑ c, (∑ i, N c (√n * L' / wd c i) +
    (1 / 2) * ∑ j, N c (√n * L' / ps c j)) - K ≤ aug z0 L

attribute [instance] CuspGeom.fin

/-- The data of Lemma 15.5 for every model. -/
def CuspInputs (IsModel : ℕ → ℝ × ℝ → D.Orb → Prop) (aug : ℝ × ℝ → ℝ → ℝ) : Type 1 :=
  ∀ n z0 O, IsModel n z0 O → CuspGeom D n O z0 aug

variable {D}

/-- The algebra of Lemma 15.5: the sum over cusps of the limits is `(3/π) B(𝒪)`. -/
lemma CuspGeom.limit_eq {n : ℕ} {O : D.Orb} {z0 : ℝ × ℝ} {aug : ℝ × ℝ → ℝ → ℝ}
    (G : CuspGeom D n O z0 aug) :
    (∑ c, (∑ i, (√n / G.wd c i) ^ 2 * (3 / π * ((G.width c : ℝ) / G.index)) +
      (1 / 2) * ∑ j, (√n / G.ps c j) ^ 2 * (3 / π * ((G.width c : ℝ) / G.index)))) =
      3 / π * D.B n O := by
  classical
  have hn : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hB : D.B n O = n / (D.orbSet n O).card * ∑ Y ∈ D.orbSet n O, (D.S Y + D.P Y / 2) := rfl
  -- regroup the orbit along the cusps
  have hfib : ∑ Y ∈ D.orbSet n O, (D.S Y + D.P Y / 2) =
      ∑ c, (G.width c : ℝ) * (D.S (G.rep c) + D.P (G.rep c) / 2) := by
    rw [← Finset.sum_fiberwise (D.orbSet n O) G.cuspOf]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hf : (D.orbSet n O).filter (fun Y => G.cuspOf Y = c) =
        filterProp (fun Y => G.cuspOf Y = c) (D.orbSet n O) := by
      ext Y; rw [mem_filterProp, Finset.mem_filter]
    rw [hf, G.width_eq c, ← nsmul_eq_mul]
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun Y hY => ?_
    rw [mem_filterProp] at hY
    rw [G.S_const Y hY.1, G.P_const Y hY.1, hY.2]
  rw [hB, hfib, ← G.index_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [G.S_rep, G.P_rep, Finset.sum_div, mul_add, mul_add, mul_add]
  simp only [Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> rw [div_pow, hn] <;> ring

/-- The sum over cusps of the counts at cutoffs `a L`, divided by `L²`, converges. -/
lemma CuspGeom.tendsto_sum {n : ℕ} {O : D.Orb} {z0 : ℝ × ℝ} {aug : ℝ × ℝ → ℝ → ℝ}
    (G : CuspGeom D n O z0 aug) (sh : ℝ → ℝ) (hsh : ∀ f : ℝ → ℝ, ∀ c : ℝ,
      Tendsto (fun L => f L / L ^ 2) atTop (𝓝 c) →
        Tendsto (fun L => f (sh L) / L ^ 2) atTop (𝓝 c)) :
    Tendsto (fun L => (∑ c, (∑ i, G.N c (√n * sh L / G.wd c i) +
      (1 / 2) * ∑ j, G.N c (√n * sh L / G.ps c j))) / L ^ 2) atTop
      (𝓝 (3 / π * D.B n O)) := by
  rw [← G.limit_eq]
  have hterm : ∀ c (r : ℝ), 0 < r → Tendsto (fun L => G.N c (√n * sh L / r) / L ^ 2) atTop
      (𝓝 ((√n / r) ^ 2 * (3 / π * ((G.width c : ℝ) / G.index)))) := by
    intro c r hr
    have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast G.n_pos)
    have h1 := tendsto_comp_mul_div_sq (div_pos hsqrt hr) (G.veech c)
    have h2 := hsh _ _ h1
    refine h2.congr fun L => ?_
    congr 2
    ring
  refine (tendsto_finsetSum _ fun c _ =>
    ((tendsto_finsetSum _ fun i _ => hterm c _ (G.wd_pos c i)).add
      ((tendsto_finsetSum _ fun j _ => hterm c _ (G.ps_pos c j)).const_mul (1 / 2)))).congr
      fun L => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [add_div, Finset.sum_div, mul_div_assoc, Finset.sum_div]

/-- **Lemma 15.5**, from the assembly over cusps around Veech's lattice orbit formula: "For any
area-one representative of `𝒪`, also after a fixed determinant-one diagonal map, the augmented
count is `(3/π) B(𝒪) L² + o(L²)`". -/
theorem lemma155_of_cusps {IsModel : ℕ → ℝ × ℝ → D.Orb → Prop} {aug : ℝ × ℝ → ℝ → ℝ}
    (C : CuspInputs D IsModel aug) : D.Lemma155 IsModel aug := by
  intro n z0 O hmod
  set G := C n z0 O hmod
  have hup := G.tendsto_sum id (fun f c h => h)
  have hlo := G.tendsto_sum (fun L => L - 1) (fun f c h => tendsto_comp_sub_one_div_sq h)
  have hK : Tendsto (fun L : ℝ => G.K / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hup' := hup.add hK
  have hlo' := hlo.sub hK
  rw [add_zero] at hup'
  rw [sub_zero] at hlo'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hup' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (G.aug_ge (L - 1) L (by linarith)) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [← add_div]
    exact div_le_div_of_nonneg_right (G.aug_le L) (by positivity)

end Cusps

end RationalBilliards
