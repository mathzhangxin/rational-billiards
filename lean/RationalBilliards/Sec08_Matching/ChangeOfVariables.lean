/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.AtlasOfStage
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The change of variables of Lemma 8.5

Paper, tex 3224–3252.  "Fix `a, a', m`.  For the sources in the branch `T` let `Φ_T` be the
projective section map above.  It is one-to-one, by the displayed inverse.  The images of the
retained domains for distinct `T` are disjoint. … The change of variables at fixed `a, a', m` gives
a density relative to `ℓ_{a'}` bounded by `C₁ ∑_T 1_{Φ_T(D_{m,T}(a,a'))}(x')`, which is at most
`C₁`";
tex 3230–3231: "If charts overlap, use separate chart pairs and sum their bounds".

* `ExpandsOn R Φ n C`: the set `R` of sources is covered by `n` families (chart pairs) of countably
  many Borel sets (branches); in one family the images of different branches are disjoint, and on
  each branch `Φ` has a `C`-Lipschitz inverse;
* `condKernel_eq_volume`: the normalized section volumes `ℓ_a` are the volume of the unit cube, for
  almost every label, if the cube coordinate is uniform given the label (`GeomAtlas.FlatLaw`);
* `branch_of_expandsOn`: the branch cover `hbranch` of `DiscreteBuilder22.PatchBranch`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace RationalBilliards
namespace Sat12Rel

open StratumSkel StratumDisc GeomAtlas

/-- **The map `Φ` expands on the branches of `R`** (tex 3224–3252), see the head of the file -/
def ExpandsOn {p : ℕ} (R : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → Fin p → ℝ) (n : ℕ) (C : ℝ≥0) :
    Prop :=
  ∃ Dm : Fin n → ℕ → Set (Fin p → ℝ), (∀ u T, MeasurableSet (Dm u T)) ∧ (R ⊆ ⋃ u, ⋃ T, Dm u T) ∧
    (∀ u T T', ∀ x ∈ Dm u T, ∀ x' ∈ Dm u T', Φ x = Φ x' → T = T') ∧
    ∀ u T, ∀ x ∈ Dm u T, ∀ x' ∈ Dm u T, dist x x' ≤ C * dist (Φ x) (Φ x')

/-- one branch: the volume of the part of the source that goes to `E` -/
theorem volume_branch_le {p : ℕ} {D : Set (Fin p → ℝ)} (hD : MeasurableSet D)
    {Φ : (Fin p → ℝ) → Fin p → ℝ} (hΦ : Measurable Φ) {C : ℝ≥0}
    (h : ∀ x ∈ D, ∀ x' ∈ D, dist x x' ≤ C * dist (Φ x) (Φ x')) {E : Set (Fin p → ℝ)}
    (hE : MeasurableSet E) :
    MeasurableSet (Φ '' (D ∩ Φ ⁻¹' E)) ∧
      volume (D ∩ Φ ⁻¹' E) ≤ (C : ℝ≥0∞) ^ p * volume (Φ '' (D ∩ Φ ⁻¹' E)) := by
  classical
  have hinj : InjOn Φ (D ∩ Φ ⁻¹' E) := fun x hx x' hx' he => by
    have h1 := h x hx.1 x' hx'.1
    rw [he, dist_self, mul_zero] at h1
    exact dist_le_zero.1 h1
  refine ⟨(hD.inter (hΦ hE)).image_of_measurable_injOn hΦ hinj, ?_⟩
  set g := Function.invFunOn Φ (D ∩ Φ ⁻¹' E) with hg
  have hgi : ∀ x ∈ D ∩ Φ ⁻¹' E, g (Φ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hL : LipschitzOnWith C g (Φ '' (D ∩ Φ ⁻¹' E)) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    rw [hgi x hx, hgi x' hx']
    exact h x hx.1 x' hx'.1
  have him : g '' (Φ '' (D ∩ Φ ⁻¹' E)) = D ∩ Φ ⁻¹' E := by
    rw [image_image]
    exact (image_congr hgi).trans (image_id' _)
  have h1 := hL.hausdorffMeasure_image_le (d := (Fintype.card (Fin p) : ℝ)) (Nat.cast_nonneg _)
  rw [him, hausdorffMeasure_pi_real, Fintype.card_fin, ENNReal.rpow_natCast] at h1
  exact h1

/-- **The change of variables of Lemma 8.5** (tex 3224–3252) -/
theorem ExpandsOn.volume_le {p : ℕ} {R : Set (Fin p → ℝ)} {Φ : (Fin p → ℝ) → Fin p → ℝ} {n : ℕ}
    {C : ℝ≥0} (h : ExpandsOn R Φ n C) (hΦ : Measurable Φ) {E : Set (Fin p → ℝ)}
    (hE : MeasurableSet E) :
    volume (R ∩ Φ ⁻¹' E) ≤ (n : ℝ≥0∞) * (C : ℝ≥0∞) ^ p * volume E := by
  obtain ⟨Dm, hDm, hcov, hdis, hexp⟩ := h
  have key : ∀ u, volume (⋃ T, Dm u T ∩ Φ ⁻¹' E) ≤ (C : ℝ≥0∞) ^ p * volume E := fun u => by
    calc _ ≤ ∑' T, volume (Dm u T ∩ Φ ⁻¹' E) := measure_iUnion_le _
      _ ≤ ∑' T, (C : ℝ≥0∞) ^ p * volume (Φ '' (Dm u T ∩ Φ ⁻¹' E)) :=
          tsum_le_tsum fun T => (volume_branch_le (hDm u T) hΦ (hexp u T) hE).2
      _ = (C : ℝ≥0∞) ^ p * ∑' T, volume (Φ '' (Dm u T ∩ Φ ⁻¹' E)) := ENNReal.tsum_mul_left
      _ = (C : ℝ≥0∞) ^ p * volume (⋃ T, Φ '' (Dm u T ∩ Φ ⁻¹' E)) := by
          rw [measure_iUnion ?_ fun T => (volume_branch_le (hDm u T) hΦ (hexp u T) hE).1]
          intro T T' hTT'
          refine Set.disjoint_left.2 ?_
          rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
          exact hTT' (hdis u T T' x hx.1 x' hx'.1 he.symm)
      _ ≤ _ := by
          gcongr
          refine iUnion_subset fun T => ?_
          rintro _ ⟨x, hx, rfl⟩
          exact hx.2
  calc volume (R ∩ Φ ⁻¹' E) ≤ volume (⋃ u, ⋃ T, Dm u T ∩ Φ ⁻¹' E) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨u, hu⟩ := mem_iUnion.1 (hcov hx.1)
        obtain ⟨T, hT⟩ := mem_iUnion.1 hu
        exact mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨T, hT, hx.2⟩⟩
    _ ≤ ∑ u, volume (⋃ T, Dm u T ∩ Φ ⁻¹' E) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _u : Fin n, (C : ℝ≥0∞) ^ p * volume E := Finset.sum_le_sum fun u _ => key u
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

section Law

variable {X 𝒜 : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] {p : ℕ}

/-- **the normalized section volumes are the volume of the cube** (tex 2894–2897, 2945), for almost
every label, on the hits `O` of a patch -/
theorem condKernel_eq_volume {ρ : Measure X} [IsFiniteMeasure ρ] {ι : X → 𝒜 × (Fin p → ℝ)}
    (hι : Measurable ι) {O : Set (𝒜 × (Fin p → ℝ))} (hO : MeasurableSet O)
    (hf : FlatLaw (ρ.restrict (ι ⁻¹' O)) (fun ω => (ι ω).1) fun ω => (ι ω).2) :
    ∀ᵐ a ∂(outerLaw ρ ι O).fst, (outerLaw ρ ι O).condKernel a =
      volume.restrict (Icc (0 : Fin p → ℝ) 1) := by
  have h0 : outerLaw ρ ι O = (ρ.restrict (ι ⁻¹' O)).map ι := Measure.restrict_map hι hO
  have hp : IsProbabilityMeasure (volume.restrict (Icc (0 : Fin p → ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]; simp⟩
  have h1 : (outerLaw ρ ι O).fst = (ρ.restrict (ι ⁻¹' O)).map fun ω => (ι ω).1 := by
    rw [h0, Measure.fst, Measure.map_map measurable_fst hι]; rfl
  have h2 : outerLaw ρ ι O = (outerLaw ρ ι O).fst ⊗ₘ
      Kernel.const 𝒜 (volume.restrict (Icc (0 : Fin p → ℝ) 1)) := by
    rw [Measure.compProd_const, h1, ← hf, h0]
  filter_upwards [eq_condKernel_of_measure_eq_compProd _ h2] with a ha
  rw [← ha, Kernel.const_apply]

variable [StandardBorelSpace 𝒜] [Nonempty 𝒜] {𝒲 : Type} [MeasurableSpace 𝒲]
  [StandardBorelSpace 𝒲]

omit [StandardBorelSpace 𝒲] in
/-- **The branch cover of Lemma 8.5 from the expansion of the section map** (tex 3224–3252), for
the hits `O` of a patch with uniform cube coordinate; the constant is `n C^p`.  `hin`: the corrected
partner of a retained source lies in the cube of the partner's label (margin of the retained
domain, tex 3211–3212, 2950–2955) -/
theorem branch_of_expandsOn {ρ : Measure X} [IsFiniteMeasure ρ] {ι : X → 𝒜 × (Fin p → ℝ)}
    (hι : Measurable ι) {O : Set (𝒜 × (Fin p → ℝ))} (hO : MeasurableSet O)
    (hf : FlatLaw (ρ.restrict (ι ⁻¹' O)) (fun ω => (ι ω).1) fun ω => (ι ω).2) {ψ : 𝒜 → 𝒲}
    (hψ : Measurable ψ) {Rs : Set (𝒜 × (Fin p → ℝ))}
    {Φc : (𝒜 × (Fin p → ℝ)) × 𝒜 → Fin p → ℝ} (hΦc : Measurable Φc) {n : ℕ} {C : ℝ≥0}
    (h : ∀ᵐ q ∂((outerLaw ρ ι O).fst ⊗ₘ matchKernel (outerLaw ρ ι O).fst hψ),
      ExpandsOn {x | (q.1, x) ∈ Rs} (fun x => Φc ((q.1, x), q.2)) n C ∧
        ∀ x, (q.1, x) ∈ Rs → Φc ((q.1, x), q.2) ∈ Icc (0 : Fin p → ℝ) 1) :
    ∀ᵐ q ∂((outerLaw ρ ι O).fst ⊗ₘ matchKernel (outerLaw ρ ι O).fst hψ),
      ∃ (Dom : Unit → Set (Fin p → ℝ)) (Φb : Unit → (Fin p → ℝ) → Fin p → ℝ)
        (Im : Unit → Set (Fin p → ℝ)), (∀ T, MeasurableSet (Im T)) ∧
        Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
        (∀ T (E : Set (Fin p → ℝ)), MeasurableSet E →
          (outerLaw ρ ι O).condKernel q.1 (Dom T ∩ Φb T ⁻¹' E) ≤
            ((n : ℝ≥0∞) * (C : ℝ≥0∞) ^ p) * (outerLaw ρ ι O).condKernel q.2 E) ∧
        ∀ x, (q.1, x) ∈ Rs → ∃ T, x ∈ Dom T ∧ Φc ((q.1, x), q.2) = Φb T x := by
  set L := (outerLaw ρ ι O).fst with hL
  have hv := condKernel_eq_volume hι hO hf
  have h1 : ∀ᵐ q ∂(L ⊗ₘ matchKernel L hψ), (outerLaw ρ ι O).condKernel q.1 =
      volume.restrict (Icc (0 : Fin p → ℝ) 1) := by
    have e : (L ⊗ₘ matchKernel L hψ).map Prod.fst = L := Measure.fst_compProd _ _
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [e]; exact hv)
  have h2 : ∀ᵐ q ∂(L ⊗ₘ matchKernel L hψ), (outerLaw ρ ι O).condKernel q.2 =
      volume.restrict (Icc (0 : Fin p → ℝ) 1) := by
    have e : (L ⊗ₘ matchKernel L hψ).map Prod.snd = L := by
      have := Measure.snd_compProd L (matchKernel L hψ)
      rw [bind_matchKernel L hψ] at this
      exact this
    exact ae_of_ae_map measurable_snd.aemeasurable (by rw [e]; exact hv)
  filter_upwards [h, h1, h2] with q ⟨h3, h4⟩ h5 h6
  have hm : Measurable fun x => Φc ((q.1, x), q.2) :=
    hΦc.comp (measurable_prodMk_left.prodMk measurable_const)
  refine ⟨fun _ => {x | (q.1, x) ∈ Rs}, fun _ x => Φc ((q.1, x), q.2), fun _ => univ,
    fun _ => MeasurableSet.univ, fun T T' hTT' => absurd (Subsingleton.elim T T') hTT',
    fun _ x _ => mem_univ _, fun _ E hE => ?_, fun x hx => ⟨(), hx, rfl⟩⟩
  rw [h5, h6, Measure.restrict_apply hE]
  have h7 : {x | (q.1, x) ∈ Rs} ∩ (fun x => Φc ((q.1, x), q.2)) ⁻¹' E ⊆
      {x | (q.1, x) ∈ Rs} ∩ (fun x => Φc ((q.1, x), q.2)) ⁻¹' (E ∩ Icc (0 : Fin p → ℝ) 1) :=
    fun x hx => ⟨hx.1, hx.2, h4 x hx.1⟩
  exact (Measure.restrict_apply_le _ _).trans ((measure_mono h7).trans
    (h3.volume_le hm (hE.inter measurableSet_Icc)))

/-- a countable family of measurable maps, evaluated along a measurable index -/
theorem measurable_diagZ {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {F : ℤ → Y → Z}
    (hF : ∀ m, Measurable (F m)) {τ : Y → ℤ} (hτ : Measurable τ) :
    Measurable fun y => F (τ y) y := by
  have h1 : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  exact h1.comp (hτ.prodMk measurable_id)

/-- the kernel of (label code, integer, cell) of a patch: "the associated outer label measure"
(tex 3684–3689), at each integer the conditional law given the bins -/
noncomputable def cellKernel (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : ℤ → 𝒜 → ℝ × ℤ × ℕ) :
    Kernel (ℝ × ℤ × ℕ) 𝒜 where
  toFun q := condBin L (ψ q.2.1) q
  measurable' := measurable_diagZ (F := fun m q => condBin L (ψ m) q)
    (fun m => (condBin L (ψ m)).measurable) (measurable_fst.comp measurable_snd)

instance (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : ℤ → 𝒜 → ℝ × ℤ × ℕ) :
    IsMarkovKernel (cellKernel L ψ) :=
  ⟨fun q => by
    change IsProbabilityMeasure (condBin L (ψ q.2.1) q)
    infer_instance⟩

/-- it gives the kernel of the experiment (8.1) at bins that contain the integer -/
theorem comap_cellKernel (L : Measure 𝒜) [IsFiniteMeasure L] {ψ : ℤ → 𝒜 → ℝ × ℤ × ℕ}
    (hψ : ∀ m, Measurable (ψ m)) (hm : ∀ m a, (ψ m a).2.1 = m) {f : ℤ × 𝒜 → ℝ × ℤ × ℕ}
    (hf : Measurable f) (hfe : ∀ m a, f (m, a) = ψ m a) :
    (cellKernel L ψ).comap f hf = expKernel L ψ hψ := by
  ext q : 1
  obtain ⟨m, a⟩ := q
  rw [Kernel.comap_apply, expKernel_apply, hfe]
  change condBin L (ψ (ψ m a).2.1) (ψ m a) = condBin L (ψ m) (ψ m a)
  rw [hm]

end Law

end Sat12Rel
end RationalBilliards
