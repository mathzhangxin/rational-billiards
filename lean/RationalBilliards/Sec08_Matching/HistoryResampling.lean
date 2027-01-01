/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.VisitHistory
import RationalBilliards.Sec08_Matching.PatchesCoverHits

/-!
# The comparison with the history alone (first step of Lemma 8.2, tex 3006–3041)

"On `H_j` keep the label and replace `z` by an independent uniform `z̃ ∈ I`. …  The two
trajectories are exchangeable for the restricted measure.  This follows by disintegration at this
single hit" (tex 3006–3012).  This file proves

* `measurePreserving_swap`: the exchangeability;
* `resampleDiff_le`: `Pr(H_j, f_j ≠ f̃_j) ≪ Σ_{l ≥ b} (e^{-cl} + N e^{-δl}) ≪ N^{-2}`
  (tex 3034–3041), from the contraction of the section between two visits (`SecContr`: the content
  of Lemma `yperp` and of the section transport, tex 3018–3028) and the uniform law of the hit
  coordinate.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace RationalBilliards
namespace Sat10Res

open StratumDisc StratumSkel PatchCharts DiscreteLoss Sat8Depth GeomPatches

section Swap

variable {X 𝒜 Xs : Type*} [m0 : MeasurableSpace X] [MeasurableSpace 𝒜]
  [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs]
  (ρ : Measure X) [IsFiniteMeasure ρ] {ι : X → 𝒜 × Xs} (hι : Measurable ι)
  {Hc : Set (𝒜 × Xs)}

/-- the law of (label, coordinate, fresh coordinate): given the label the two coordinates are
independent with the same law -/
lemma lintegral_triple {g : 𝒜 × Xs × Xs → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g ((ι y.1).1, (ι y.1).2, y.2) ∂(resampleMeasure ρ hι Hc) =
      ∫⁻ a, ∫⁻ z, ∫⁻ s, g (a, z, s) ∂((hitLaw ρ ι Hc).condKernel a)
        ∂((hitLaw ρ ι Hc).condKernel a) ∂(hitLaw ρ ι Hc).fst := by
  set J := hitLaw ρ ι Hc with hJ
  have hg1 : Measurable fun y : X × Xs => g ((ι y.1).1, (ι y.1).2, y.2) :=
    hg.comp ((measurable_fst.comp (hι.comp measurable_fst)).prodMk
      ((measurable_snd.comp (hι.comp measurable_fst)).prodMk measurable_snd))
  have hg2 : Measurable fun q : 𝒜 × Xs => ∫⁻ s, g (q.1, q.2, s) ∂(J.condKernel q.1) := by
    have h := Measurable.lintegral_kernel_prod_right' (κ := J.condKernel.comap
      (fun q : 𝒜 × Xs => q.1) measurable_fst) (f := fun q : (𝒜 × Xs) × Xs => g (q.1.1, q.1.2, q.2))
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    simpa only [Kernel.comap_apply] using h
  have h3 : ∀ G : 𝒜 × Xs → ℝ≥0∞, Measurable G → ∫⁻ ω in ι ⁻¹' Hc, G (ι ω) ∂ρ =
      ∫⁻ a, ∫⁻ z, G (a, z) ∂(J.condKernel a) ∂J.fst := fun G hG => by
    have h4 := congrArg (fun m => ∫⁻ q, G q ∂m) (Measure.disintegrate J J.condKernel)
    rw [Measure.lintegral_compProd hG] at h4
    rw [h4]
    exact (lintegral_map hG hι).symm
  rw [resampleMeasure, Measure.lintegral_compProd hg1]
  simp only [Kernel.comap_apply]
  exact h3 _ hg2

/-- **the exchange of the two trajectories** -/
def swapT (ι : X → 𝒜 × Xs) (θ : 𝒜 × Xs → X) (y : X × Xs) : X × Xs :=
  (θ ((ι y.1).1, y.2), (ι y.1).2)

include hι in
omit [StandardBorelSpace Xs] [Nonempty Xs] in
lemma measurable_swapT {θ : 𝒜 × Xs → X} (hθ : Measurable θ) : Measurable (swapT ι θ) :=
  (hθ.comp ((measurable_fst.comp (hι.comp measurable_fst)).prodMk measurable_snd)).prodMk
    (measurable_snd.comp (hι.comp measurable_fst))

/-- **"The two trajectories are exchangeable for the restricted measure.  This follows by
disintegration at this single hit"** (tex 3009–3012) -/
theorem measurePreserving_swap (hHc : MeasurableSet Hc) {θ : 𝒜 × Xs → X} (hθ : Measurable θ)
    (hθι : ∀ ω ∈ ι ⁻¹' Hc, θ (ι ω) = ω) :
    MeasurePreserving (swapT ι θ) (resampleMeasure ρ hι Hc) (resampleMeasure ρ hι Hc) := by
  have hm := measurable_swapT hι hθ
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm]
  have e1 : ∫⁻ y, f (swapT ι θ y) ∂(resampleMeasure ρ hι Hc) = _ :=
    lintegral_triple ρ hι (Hc := Hc) (g := fun q => f (θ (q.1, q.2.2), q.2.1))
      (hf.comp ((hθ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd)))
  have hg2 : Measurable fun q : 𝒜 × Xs × Xs => f (θ (q.1, q.2.1), q.2.2) :=
    hf.comp ((hθ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have e2 := lintegral_triple ρ hι (Hc := Hc) hg2
  have e3 : ∫⁻ y, f (θ ((ι y.1).1, (ι y.1).2), y.2) ∂(resampleMeasure ρ hι Hc) =
      ∫⁻ y, f y ∂(resampleMeasure ρ hι Hc) := by
    refine lintegral_congr_ae ?_
    have h1 : ∀ᵐ y ∂(resampleMeasure ρ hι Hc), y.1 ∈ ι ⁻¹' Hc :=
      Measure.ae_compProd_of_ae_ae (measurable_fst (hι hHc))
        ((ae_restrict_mem (hι hHc)).mono fun ω hω => Eventually.of_forall fun _ => hω)
    filter_upwards [h1] with y hy
    show f (θ (ι y.1), y.2) = f y
    rw [hθι _ hy]
  rw [e1, ← e3, e2]
  refine lintegral_congr fun a => ?_
  refine lintegral_lintegral_swap ?_
  exact (hf.comp ((hθ.comp (measurable_const.prodMk measurable_snd)).prodMk
    measurable_fst)).aemeasurable

omit [IsFiniteMeasure ρ] in
include hι in
/-- the first marginal of the coupling is the restricted measure -/
lemma measure_fst_le [IsFiniteMeasure ρ] (B : Set X) :
    resampleMeasure ρ hι Hc {y | y.1 ∈ B} ≤ ρ B := by
  have hB := measurableSet_toMeasurable ρ B
  calc resampleMeasure ρ hι Hc {y | y.1 ∈ B}
      ≤ resampleMeasure ρ hι Hc (Prod.fst ⁻¹' toMeasurable ρ B) :=
        measure_mono fun y hy => subset_toMeasurable ρ B hy
    _ = (resampleMeasure ρ hι Hc).fst (toMeasurable ρ B) := (Measure.fst_apply hB).symm
    _ = ρ.restrict (ι ⁻¹' Hc) (toMeasurable ρ B) := by
        rw [resampleMeasure, Measure.fst_compProd]
    _ ≤ ρ (toMeasurable ρ B) := Measure.restrict_apply_le _ _
    _ = ρ B := measure_toMeasurable B

end Swap

section Faces

variable {d : ℕ}

/-- within `η` of a face of the grid of `(N+1)^d` equal cubes, "including the faces of `I`"
(tex 3030) -/
def nearFace (d N : ℕ) (η : ℝ) : Set (Fin d → ℝ) :=
  {t | ∃ k, ∃ m : Fin (N + 2), |t k - (m : ℝ) / ((N : ℝ) + 1)| ≤ η}

lemma measurableSet_nearFace (N : ℕ) (η : ℝ) : MeasurableSet (nearFace d N η) := by
  have e : nearFace d N η = ⋃ k, ⋃ m : Fin (N + 2),
      {t : Fin d → ℝ | |t k - (m : ℝ) / ((N : ℝ) + 1)| ≤ η} := by
    ext t; simp [nearFace]
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m => ?_
  exact measurableSet_le ((continuous_abs.comp ((continuous_apply k).sub
    continuous_const)).measurable) measurable_const

lemma volume_slab_le (k : Fin d) (a η : ℝ) :
    volume (Icc (0 : Fin d → ℝ) 1 ∩ {t | |t k - a| ≤ η}) ≤ ENNReal.ofReal (2 * η) := by
  classical
  have h1 : Icc (0 : Fin d → ℝ) 1 ∩ {t | |t k - a| ≤ η} ⊆
      Set.pi univ (Function.update (fun _ => Icc (0 : ℝ) 1) k (Icc (a - η) (a + η))) := by
    intro t ht i _
    by_cases hi : i = k
    · subst hi
      have h : -η ≤ t i - a ∧ t i - a ≤ η := abs_le.1 ht.2
      simp only [Function.update_self]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · simp only [Function.update_of_ne hi]
      exact ⟨ht.1.1 i, ht.1.2 i⟩
  refine (measure_mono h1).trans ?_
  rw [volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Real.volume_Icc]
  rw [Finset.prod_eq_one fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Real.volume_Icc]; simp]
  rw [mul_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- "uniform section volume": the mass near the faces -/
theorem volume_nearFace_le (N : ℕ) (η : ℝ) :
    volume.restrict (Icc (0 : Fin d → ℝ) 1) (nearFace d N η) ≤
      ENNReal.ofReal (2 * d * (N + 2) * η) := by
  rw [Measure.restrict_apply (measurableSet_nearFace N η)]
  have e : nearFace d N η ∩ Icc (0 : Fin d → ℝ) 1 ⊆ ⋃ q : Fin d × Fin (N + 2),
      Icc (0 : Fin d → ℝ) 1 ∩ {t | |t q.1 - (q.2 : ℝ) / ((N : ℝ) + 1)| ≤ η} := by
    rintro t ⟨⟨k, m, h⟩, h1⟩
    exact mem_iUnion.2 ⟨(k, m), h1, h⟩
  calc volume (nearFace d N η ∩ Icc (0 : Fin d → ℝ) 1)
      ≤ ∑ q : Fin d × Fin (N + 2),
          volume (Icc (0 : Fin d → ℝ) 1 ∩ {t | |t q.1 - (q.2 : ℝ) / ((N : ℝ) + 1)| ≤ η}) :=
        (measure_mono e).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _q : Fin d × Fin (N + 2), ENNReal.ofReal (2 * η) :=
        Finset.sum_le_sum fun q _ => volume_slab_le q.1 _ η
    _ = ENNReal.ofReal (2 * d * (N + 2) * η) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
            (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring

lemma cell_eq_of_near {N : ℕ} {η x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ m : Fin (N + 2), η < |x - (m : ℝ) / ((N : ℝ) + 1)|) (h : |x' - x| ≤ η) :
    x' ∈ Icc (0 : ℝ) 1 ∧ StageChartsV2.cubeCell N x' = StageChartsV2.cubeCell N x := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h' := abs_le.1 h
  have h0 := hf 0
  have h1 := hf (Fin.last (N + 1))
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, sub_zero, Fin.val_last] at h0 h1
  rw [abs_of_nonneg hx.1] at h0
  have e1 : ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 := by push_cast; exact div_self hN.ne'
  rw [e1, abs_of_nonpos (by linarith [hx.2])] at h1
  have hx' : x' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h'.1], by linarith [h'.2]⟩
  refine ⟨hx', ?_⟩
  have hη : 0 ≤ η := (abs_nonneg _).trans h
  have hx1 : x < 1 := by linarith
  have hx0 : (0 : ℝ) ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx.1
  have hfl : ⌊((N : ℝ) + 1) * x'⌋₊ = ⌊((N : ℝ) + 1) * x⌋₊ := by
    set m := ⌊((N : ℝ) + 1) * x⌋₊ with hm
    have h2 : (m : ℝ) ≤ ((N : ℝ) + 1) * x := Nat.floor_le hx0
    have h3 : ((N : ℝ) + 1) * x < m + 1 := Nat.lt_floor_add_one _
    have hmN : m < N + 1 := (Nat.floor_lt hx0).2 (by push_cast; nlinarith)
    have h4 := hf ⟨m, by omega⟩
    have h5 := hf ⟨m + 1, by omega⟩
    simp only at h4 h5
    have h6 : (m : ℝ) / ((N : ℝ) + 1) ≤ x := by
      rw [div_le_iff₀ hN]; linarith
    have h7 : x < ((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) := by
      rw [lt_div_iff₀ hN]; push_cast; linarith
    rw [abs_of_nonneg (by linarith)] at h4
    rw [abs_of_nonpos (by linarith)] at h5
    refine (Nat.floor_eq_iff (mul_nonneg hN.le hx'.1)).2 ⟨?_, ?_⟩
    · have h8 : (m : ℝ) / ((N : ℝ) + 1) ≤ x' := by linarith [h'.1]
      rw [div_le_iff₀ hN] at h8; linarith
    · have h8 : x' < ((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) := by linarith [h'.2]
      rw [lt_div_iff₀ hN] at h8; push_cast at h8; linarith
  unfold StageChartsV2.cubeCell
  simp only [hfl]

/-- "A changed hit or a changed old cell therefore requires proximity to a face of the old grid,
including the faces of `I`" (tex 3028–3030) -/
theorem cells_eq_of_near {N : ℕ} {η : ℝ} {t t' : Fin d → ℝ} (ht : t ∈ Icc (0 : Fin d → ℝ) 1)
    (hf : t ∉ nearFace d N η) (h : ∀ k, |t' k - t k| ≤ η) :
    t' ∈ Icc (0 : Fin d → ℝ) 1 ∧ cubeCells N t' = cubeCells N t := by
  have h1 : ∀ k, t' k ∈ Icc (0 : ℝ) 1 ∧
      StageChartsV2.cubeCell N (t' k) = StageChartsV2.cubeCell N (t k) := fun k =>
    cell_eq_of_near ⟨ht.1 k, ht.2 k⟩ (fun m => not_le.1 fun hm => hf ⟨k, m, hm⟩) (h k)
  exact ⟨⟨fun k => (h1 k).1.1, fun k => (h1 k).1.2⟩, funext fun k => (h1 k).2⟩

end Faces

section Contraction

variable {X 𝒜p Xs : Type} [mX : MeasurableSpace X] [MeasurableSpace 𝒜p]
  [Nonempty 𝒜p] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] {n : ℕ}

/-- **The transport matrices compose** (tex 2994, 3033–3034: "by composing the matrices to the
present"): on the stage a theorem for the flat
transport (`Sat8Depth.flatTr_mul`, `Sat8Depth.flatTr_isUnit`) -/
structure IsCoc (Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ) (H : ℕ → Set X) : Prop where
  mul : ∀ j i J, j ≤ i → i ≤ J → ∀ ω ∈ H j, ω ∈ H i → ω ∈ H J →
    Tm J j ω = Tm i j ω * Tm J i ω
  unit : ∀ j i, j ≤ i → ∀ ω ∈ H j, ω ∈ H i → IsUnit (Tm i j ω)

omit mX in
lemma IsCoc.mono {Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ} {H H' : ℕ → Set X}
    (h : IsCoc Tm H) (hH : ∀ j, H' j ⊆ H j) : IsCoc Tm H' where
  mul j i J h1 h2 ω a b c := h.mul j i J h1 h2 ω (hH j a) (hH i b) (hH J c)
  unit j i h1 ω a b := h.unit j i h1 ω (hH j a) (hH i b)

/-- **The inputs of the comparison with the history alone** (tex 2937–2945, 3018–3028), for the
readings `ι`, the hit regions `Hc`, the transports to time zero `θ` and the matrices `Tm` of a
patch.  The estimate `Pr(H_j, f_j ≠ f̃_j) ≪ N^{-2}` is **proved** from them (`resampleDiff_le`). -/
structure SecContr (ρ : Measure X) [IsFiniteMeasure ρ] (Bst : ℝ) (ι : ℕ → X → 𝒜p × Xs)
    (hι : ∀ j, Measurable (ι j)) (Hc : ℕ → Set (𝒜p × Xs)) (θ : ℕ → 𝒜p × Xs → X)
    (Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ) (d : ℕ) where
  /-- (D) the cube coordinate `z ∈ I = [0,1)^p` of a hit (tex 2938–2942) -/
  zc : Xs → Fin d → ℝ
  /-- (D) -/
  hzc : Measurable zc
  /-- (G) "Given the label at a hit, `z` is uniform on `I`" (tex 2945) -/
  huni : ∀ j, ∀ᵐ a ∂(hitLaw ρ (ι j) (Hc j)).fst,
    ((hitLaw ρ (ι j) (Hc j)).condKernel a).map zc = volume.restrict (Icc (0 : Fin d → ℝ) 1)
  /-- (Lemma `yperp`) the constants of the contraction (tex 1856–1864) -/
  Cy : ℝ
  cy : ℝ
  δy : ℝ
  /-- (D) a number -/
  hCy : 0 ≤ Cy
  /-- (D) a number -/
  hcy : 0 < cy
  /-- (D) a number -/
  hδy : 0 < δy
  /-- (D) "by fixing `B_* > max(2/c, 3/δ)`" (tex 3041) -/
  hBc : 2 / cy < Bst
  /-- (D) the same -/
  hBδ : 3 / δy < Bst
  /-- (Lemma `yperp`) the exceptional sources of the pair `(j, j + l)`: "outside mass `C e^{-cl}`"
  (tex 3020, 1862) -/
  Ey : ℕ → ℕ → Set X
  /-- Their mass (tex 1862, 3020) -/
  hEy : ∀ j l, 1 ≤ l → ρ (Ey j l) ≤ ENNReal.ofReal (Cy * Real.exp (-(cy * l)))
  /-- **The section between the two current points, at the older visit** (tex 3018–3029), at a hit
  there by the original trajectory: "(eq:yperp) sends the whole segment at time `-(j+l)` to within
  `C e^{-δl}` of that older point in the enlarged chart": `z'` is the coordinate of the replacement
  there.  "At both ends of the segment the old label is identical …  The matrix between that hit
  and the present hit is also unchanged."  So when `z'` lies in the cube the replacement hits
  there, with the same label, the coordinate `z'` and the same matrix.  Nothing is said about a hit
  by the replacement alone, about cells, or about the matrices between two older hits: these are
  proved. -/
  hsec : ∀ j l, 1 ≤ l → ∀ᵐ y ∂(resampleMeasure ρ (hι j) (Hc j)), y.1 ∉ Ey j l →
    y.1 ∈ patchHs ι Hc (j + l) → ∃ z' : Fin d → ℝ,
      (∀ k, |z' k - zc (ι (j + l) y.1).2 k| ≤ Cy * Real.exp (-(δy * l))) ∧
      (z' ∈ Icc (0 : Fin d → ℝ) 1 →
        θ j ((ι j y.1).1, y.2) ∈ patchHs ι Hc (j + l) ∧
        (ι (j + l) (θ j ((ι j y.1).1, y.2))).1 = (ι (j + l) y.1).1 ∧
        zc (ι (j + l) (θ j ((ι j y.1).1, y.2))).2 = z' ∧
        Tm (j + l) j (θ j ((ι j y.1).1, y.2)) = Tm (j + l) j y.1)

variable {ρ : Measure X} [IsFiniteMeasure ρ] {Bst : ℝ} {ι : ℕ → X → 𝒜p × Xs}
  {hι : ∀ j, Measurable (ι j)} {Hc : ℕ → Set (𝒜p × Xs)} {θ : ℕ → 𝒜p × Xs → X}
  {Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ} {d : ℕ}

omit mX [MeasurableSpace 𝒜p] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] in
/-- two sources with the same hits, labels, cells and matrices have the same record -/
lemma recP_congr {cc : (N : ℕ) → ℕ → Xs → (Fin d → Fin (N + 1))} {N c j : ℕ} {ω ω' : X}
    (hH : ∀ i ∈ cls (nb Bst N) N c, j ≤ i → (ω ∈ patchHs ι Hc i ↔ ω' ∈ patchHs ι Hc i))
    (hl : ∀ i ∈ cls (nb Bst N) N c, j ≤ i → ω ∈ patchHs ι Hc i → (ι i ω).1 = (ι i ω').1)
    (hc : ∀ i ∈ cls (nb Bst N) N c, j < i → ω ∈ patchHs ι Hc i →
      cc N i (ι i ω).2 = cc N i (ι i ω').2)
    (hT : ∀ J ∈ cls (nb Bst N) N c, ∀ i ∈ cls (nb Bst N) N c, j ≤ i → i ≤ J →
      ω ∈ patchHs ι Hc i → ω ∈ patchHs ι Hc J → Tm J i ω = Tm J i ω') :
    recP Bst ι Hc cc Tm N c j ω = recP Bst ι Hc cc Tm N c j ω' := by
  classical
  unfold recP recS
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (funext fun J => funext fun i => ?_))
  · simp only [Finset.mem_filter]
    by_cases hi : i ∈ cls (nb Bst N) N c ∧ j ≤ i
    · by_cases h : ω ∈ patchHs ι Hc i
      · have h' := (hH i hi.1 hi.2).1 h
        simp only [hi, h, h', and_self, ↓reduceIte, hl i hi.1 hi.2 h]
      · have h' : ω' ∉ patchHs ι Hc i := fun h1 => h ((hH i hi.1 hi.2).2 h1)
        simp only [h, h', and_false, ↓reduceIte]
    · simp only [hi, false_and, ↓reduceIte]
  · simp only [Finset.mem_filter]
    by_cases hi : i ∈ cls (nb Bst N) N c ∧ j < i
    · by_cases h : ω ∈ patchHs ι Hc i
      · have h' := (hH i hi.1 hi.2.le).1 h
        simp only [hi, h, h', and_self, ↓reduceIte, cellP, hc i hi.1 hi.2 h]
      · have h' : ω' ∉ patchHs ι Hc i := fun h1 => h ((hH i hi.1 hi.2.le).2 h1)
        simp only [h, h', and_false, ↓reduceIte]
    · simp only [hi, false_and, ↓reduceIte]
  · simp only [Finset.mem_filter]
    by_cases hi : (J ∈ cls (nb Bst N) N c ∧ j ≤ J) ∧ (i ∈ cls (nb Bst N) N c ∧ j ≤ i) ∧ i ≤ J
    · by_cases h : ω ∈ patchHs ι Hc J ∧ ω ∈ patchHs ι Hc i
      · have h' : ω' ∈ patchHs ι Hc J ∧ ω' ∈ patchHs ι Hc i :=
          ⟨(hH J hi.1.1 hi.1.2).1 h.1, (hH i hi.2.1.1 hi.2.1.2).1 h.2⟩
        simp only [hi, h, h', and_self, ↓reduceIte,
          hT J hi.1.1 i hi.2.1.1 hi.2.1.2 hi.2.2 h.2 h.1]
      · have h' : ¬(ω' ∈ patchHs ι Hc J ∧ ω' ∈ patchHs ι Hc i) := fun h1 =>
          h ⟨(hH J hi.1.1 hi.1.2).2 h1.1, (hH i hi.2.1.1 hi.2.1.2).2 h1.2⟩
        simp only [h, h', and_false, ↓reduceIte]
    · simp only [hi, false_and, ↓reduceIte]

namespace SecContr

omit [Nonempty 𝒜p]

variable (S : SecContr ρ Bst ι hι Hc θ Tm d)

/-- the mass of the hits with coordinate in `U` ("Here one bounds the joint event by the
unrestricted older marginal", tex 3031–3032) -/
lemma hit_mass_le (i : ℕ) {U : Set (Fin d → ℝ)}
    (hU : MeasurableSet U) : ρ {ω | ω ∈ patchHs ι Hc i ∧ S.zc (ι i ω).2 ∈ U} ≤
      volume.restrict (Icc (0 : Fin d → ℝ) 1) U * ρ univ := by
  set J := hitLaw ρ (ι i) (Hc i) with hJ
  have hm : MeasurableSet {q : 𝒜p × Xs | S.zc q.2 ∈ U} := (S.hzc.comp measurable_snd) hU
  have e : ρ {ω | ω ∈ patchHs ι Hc i ∧ S.zc (ι i ω).2 ∈ U} = J {q | S.zc q.2 ∈ U} := by
    rw [hJ, hitLaw, Measure.map_apply (hι i) hm, Measure.restrict_apply ((hι i) hm), inter_comm]
    rfl
  have e2 : J {q | S.zc q.2 ∈ U} =
      ∫⁻ a, J.condKernel a (Prod.mk a ⁻¹' {q | S.zc q.2 ∈ U}) ∂J.fst := by
    have h4 := congrArg (fun m => m {q : 𝒜p × Xs | S.zc q.2 ∈ U})
      (Measure.disintegrate J J.condKernel)
    rw [Measure.compProd_apply hm] at h4
    exact h4.symm
  have e3 : ∀ᵐ a ∂J.fst, J.condKernel a (Prod.mk a ⁻¹' {q | S.zc q.2 ∈ U}) =
      volume.restrict (Icc (0 : Fin d → ℝ) 1) U := by
    filter_upwards [S.huni i] with a ha
    rw [← ha, Measure.map_apply S.hzc hU]
    rfl
  rw [e, e2, lintegral_congr_ae e3, lintegral_const]
  refine mul_le_mul_right ?_ _
  rw [Measure.fst_univ, hJ, hitLaw, Measure.map_apply (hι i) MeasurableSet.univ]
  exact Measure.restrict_apply_le _ _

/-- the coordinates of the hits lie in the cube -/
lemma ae_mem_cube (i j : ℕ) :
    ∀ᵐ y ∂(resampleMeasure ρ (hι j) (Hc j)), y.1 ∈ patchHs ι Hc i →
      S.zc (ι i y.1).2 ∈ Icc (0 : Fin d → ℝ) 1 := by
  have h1 := S.hit_mass_le i (U := (Icc (0 : Fin d → ℝ) 1)ᶜ) measurableSet_Icc.compl
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty,
    zero_mul] at h1
  have h2 := (measure_fst_le ρ (hι j) (Hc := Hc j) _).trans h1
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) (le_antisymm h2 zero_le)
  simp only [mem_ofPred_eq, Classical.not_imp] at hy
  exact hy

/-- the bad pairs of an older visit `i`: exceptional sources, or a hit near a face -/
def bad (N j i : ℕ) : Set (X × Xs) :=
  {y | y.1 ∈ S.Ey j (i - j)} ∪ {y | y.1 ∈ {ω | ω ∈ patchHs ι Hc i ∧
    S.zc (ι i ω).2 ∈ nearFace d N (S.Cy * Real.exp (-(S.δy * ((i - j : ℕ) : ℝ))))}}

lemma measure_bad_le {N j i : ℕ} (hji : j < i) :
    resampleMeasure ρ (hι j) (Hc j) (S.bad N j i) ≤
      ENNReal.ofReal (S.Cy * Real.exp (-(S.cy * ((i - j : ℕ) : ℝ))) +
        2 * d * (N + 2) * (S.Cy * Real.exp (-(S.δy * ((i - j : ℕ) : ℝ)))) * (ρ univ).toReal) := by
  have hC := S.hCy
  have h1 := (measure_fst_le ρ (hι j) (Hc := Hc j) (S.Ey j (i - j))).trans
    (S.hEy j (i - j) (by omega))
  have h2 := (measure_fst_le ρ (hι j) (Hc := Hc j) _).trans
    ((S.hit_mass_le i (measurableSet_nearFace (d := d) N
      (S.Cy * Real.exp (-(S.δy * ((i - j : ℕ) : ℝ)))))).trans
      (mul_le_mul_left (volume_nearFace_le N _) (ρ univ)))
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ univ), ← ENNReal.ofReal_mul (by positivity)]
    at h2
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- one direction: off the bad pairs a hit by the original trajectory is a hit by the replacement
with the same label, cell and matrix -/
lemma step {N j i : ℕ} {y : X × Xs} (hy : y ∉ S.bad N j i)
    (h1 : y.1 ∉ S.Ey j (i - j) → y.1 ∈ patchHs ι Hc i → ∃ z' : Fin d → ℝ,
      (∀ k, |z' k - S.zc (ι i y.1).2 k| ≤ S.Cy * Real.exp (-(S.δy * ((i - j : ℕ) : ℝ)))) ∧
      (z' ∈ Icc (0 : Fin d → ℝ) 1 →
        θ j ((ι j y.1).1, y.2) ∈ patchHs ι Hc i ∧
        (ι i (θ j ((ι j y.1).1, y.2))).1 = (ι i y.1).1 ∧
        S.zc (ι i (θ j ((ι j y.1).1, y.2))).2 = z' ∧
        Tm i j (θ j ((ι j y.1).1, y.2)) = Tm i j y.1))
    (h2 : y.1 ∈ patchHs ι Hc i → S.zc (ι i y.1).2 ∈ Icc (0 : Fin d → ℝ) 1)
    (h : y.1 ∈ patchHs ι Hc i) :
    θ j ((ι j y.1).1, y.2) ∈ patchHs ι Hc i ∧
      (ι i (θ j ((ι j y.1).1, y.2))).1 = (ι i y.1).1 ∧
      cubeCells N (S.zc (ι i (θ j ((ι j y.1).1, y.2))).2) = cubeCells N (S.zc (ι i y.1).2) ∧
      Tm i j (θ j ((ι j y.1).1, y.2)) = Tm i j y.1 := by
  obtain ⟨z', hz', H⟩ := h1 (fun h3 => hy (Or.inl h3)) h
  obtain ⟨h4, h5⟩ := cells_eq_of_near (h2 h) (fun h3 => hy (Or.inr ⟨h, h3⟩)) hz'
  obtain ⟨a, b, c, e⟩ := H h4
  exact ⟨a, b, by rw [c, h5], e⟩

/-- **the changed histories are carried by the bad pairs and their exchanges** ("For a hit by the
replacement alone use exchangeability and the very same bound", tex 3032–3033) -/
theorem ae_mem_bad [Nonempty 𝒜p] (hHc : ∀ j, MeasurableSet (Hc j)) (hθm : ∀ j, Measurable (θ j))
    (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω) (hιθ : ∀ j, ∀ q ∈ Hc j, ι j (θ j q) = q)
    (hco : IsCoc Tm (patchHs ι Hc)) (N j : ℕ) :
    ∀ᵐ y ∂(resampleMeasure ρ (hι j) (Hc j)), y ∈ resampleDiff (ι j) (θ j)
      (recP Bst ι Hc (fun N _ s => cubeCells N (S.zc s)) Tm N (j % nb Bst N) j) →
      ∃ i ∈ (cls (nb Bst N) N (j % nb Bst N)).filter (j < ·),
        y ∈ S.bad N j i ∨ swapT (ι j) (θ j) y ∈ S.bad N j i := by
  have hsw := (measurePreserving_swap ρ (hι j) (hHc j) (hθm j) (hθ j)).quasiMeasurePreserving
  have g1 : ∀ᵐ y ∂(resampleMeasure ρ (hι j) (Hc j)), ∀ i, j < i →
      y.1 ∉ S.Ey j (i - j) → y.1 ∈ patchHs ι Hc i → ∃ z' : Fin d → ℝ,
      (∀ k, |z' k - S.zc (ι i y.1).2 k| ≤ S.Cy * Real.exp (-(S.δy * ((i - j : ℕ) : ℝ)))) ∧
      (z' ∈ Icc (0 : Fin d → ℝ) 1 →
        θ j ((ι j y.1).1, y.2) ∈ patchHs ι Hc i ∧
        (ι i (θ j ((ι j y.1).1, y.2))).1 = (ι i y.1).1 ∧
        S.zc (ι i (θ j ((ι j y.1).1, y.2))).2 = z' ∧
        Tm i j (θ j ((ι j y.1).1, y.2)) = Tm i j y.1) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : j < i
    · filter_upwards [S.hsec j (i - j) (by omega)] with y hy _
      rw [Nat.add_sub_cancel' hi.le] at hy
      exact hy
    · exact Eventually.of_forall fun y h => absurd h hi
  have g2 : ∀ᵐ y ∂(resampleMeasure ρ (hι j) (Hc j)), ∀ i, y.1 ∈ patchHs ι Hc i →
      S.zc (ι i y.1).2 ∈ Icc (0 : Fin d → ℝ) 1 := ae_all_iff.2 fun i => S.ae_mem_cube i j
  have g3 : ∀ᵐ y ∂(resampleMeasure ρ (hι j) (Hc j)), y.1 ∈ patchHs ι Hc j :=
    Measure.ae_compProd_of_ae_ae (measurable_fst (hι j (hHc j)))
      ((ae_restrict_mem (hι j (hHc j))).mono fun ω hω => Eventually.of_forall fun _ => hω)
  filter_upwards [g1, g2, g3, ae_resample_mem ρ (hι j) (hHc j), hsw.ae g1, hsw.ae g2]
    with y h1 h2 h3 h4 h5 h6 hy
  by_contra hcon
  push Not at hcon
  refine hy ?_
  set ω' := θ j ((ι j y.1).1, y.2) with hω'
  have hr : ι j ω' = ((ι j y.1).1, y.2) := hιθ j _ h4
  have h3' : ω' ∈ patchHs ι Hc j := by
    show ι j ω' ∈ Hc j
    rw [hr]; exact h4
  -- the exchange of the exchange
  have hback : θ j ((ι j (swapT (ι j) (θ j) y).1).1, (swapT (ι j) (θ j) y).2) = y.1 := by
    show θ j ((ι j ω').1, (ι j y.1).2) = y.1
    rw [hr]
    exact hθ j _ h3
  have A : ∀ i ∈ cls (nb Bst N) N (j % nb Bst N), j < i → y.1 ∈ patchHs ι Hc i → _ :=
    fun i hi hji h => S.step (hcon i (Finset.mem_filter.2 ⟨hi, hji⟩)).1 (h1 i hji) (h2 i) h
  have B : ∀ i ∈ cls (nb Bst N) N (j % nb Bst N), j < i → ω' ∈ patchHs ι Hc i →
      y.1 ∈ patchHs ι Hc i := fun i hi hji h => by
    have h7 := (S.step (y := swapT (ι j) (θ j) y) (hcon i (Finset.mem_filter.2 ⟨hi, hji⟩)).2
      (h5 i hji) (h6 i) h).1
    rwa [hback] at h7
  have hH : ∀ i ∈ cls (nb Bst N) N (j % nb Bst N), j ≤ i →
      (y.1 ∈ patchHs ι Hc i ↔ ω' ∈ patchHs ι Hc i) := fun i hi hji => by
    rcases hji.eq_or_lt with rfl | hji
    · exact ⟨fun _ => h3', fun _ => h3⟩
    · exact ⟨fun h => (A i hi hji h).1, B i hi hji⟩
  -- the matrices to the present
  have hjj : ∀ ω ∈ patchHs ι Hc j, Tm j j ω = 1 := fun ω hω => by
    have e := hco.mul j j j le_rfl le_rfl ω hω hω hω
    have hu := hco.unit j j le_rfl ω hω hω
    exact (hu.mul_left_cancel (by rw [mul_one]; exact e)).symm
  have hT0 : ∀ i ∈ cls (nb Bst N) N (j % nb Bst N), j ≤ i → y.1 ∈ patchHs ι Hc i →
      Tm i j y.1 = Tm i j ω' := fun i hi hji h => by
    rcases hji.eq_or_lt with rfl | hji
    · rw [hjj _ h3, hjj _ h3']
    · exact (A i hi hji h).2.2.2.symm
  refine recP_congr hH (fun i hi hji h => ?_) (fun i hi hji h => (A i hi hji h).2.2.1.symm)
    fun J hJ i hi hji hiJ h hh => ?_
  · rcases hji.eq_or_lt with rfl | hji
    · exact (congrArg Prod.fst hr).symm
    · exact (A i hi hji h).2.1.symm
  · have h' := (hH i hi hji).1 h
    have hh' := (hH J hJ (hji.trans hiJ)).1 hh
    have e1 := hco.mul j i J hji hiJ _ h3 h hh
    have e2 := hco.mul j i J hji hiJ _ h3' h' hh'
    rw [← hT0 i hi hji h, ← hT0 J hJ (hji.trans hiJ) hh, e1] at e2
    exact (hco.unit j i hji _ h3 h).mul_left_cancel e2

/-- the constant of the comparison -/
noncomputable def Chist : ℝ :=
  2 * (S.Cy / (1 - Real.exp (-S.cy)) +
    2 * d * S.Cy * (ρ univ).toReal / (1 - Real.exp (-S.δy)))

omit [MeasurableSpace 𝒜p] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] mX in
lemma exp_lt_one' {x : ℝ} (h : x < 0) : Real.exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

/-- `Σ_{l ≥ b} e^{-cl}` over the older visits of the class -/
lemma sum_exp_le {T : Finset ℕ} {j b : ℕ} (hT : ∀ i ∈ T, j + b ≤ i) {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ T, Real.exp (-(c * ((i - j : ℕ) : ℝ))) ≤ Real.exp (-(c * b)) / (1 - Real.exp (-c)) := by
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := exp_lt_one' (by linarith)
  have hpow : ∀ m : ℕ, Real.exp (-(c * m)) = r ^ m := fun m => by
    rw [hr, ← Real.exp_natCast_mul]; congr 1; ring
  have hinj : Set.InjOn (fun i => i - j - b) (T : Set ℕ) := fun i hi i' hi' h => by
    have h1 := hT i hi
    have h2 := hT i' hi'
    simp only at h
    omega
  calc ∑ i ∈ T, Real.exp (-(c * ((i - j : ℕ) : ℝ)))
      = ∑ i ∈ T, r ^ b * r ^ (i - j - b) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have h1 := hT i hi
        rw [hpow, ← pow_add]
        congr 1; omega
    _ = r ^ b * ∑ m ∈ T.image (fun i => i - j - b), r ^ m := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ r ^ b * ∑' m : ℕ, r ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun m _ => pow_nonneg hr0 m
    _ = Real.exp (-(c * b)) / (1 - r) := by
        rw [tsum_geometric_of_lt_one hr0 hr1, hpow, div_eq_mul_inv]

omit [MeasurableSpace 𝒜p] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] mX in
/-- "by fixing `B_* > max(2/c, 3/δ)`" (tex 3041): `e^{-cb} ≤ (N+2)^{-m}` when `m/c ≤ B_*` -/
lemma exp_nb_le {c : ℝ} (hc : 0 < c) {m : ℕ} (h : (m : ℝ) / c ≤ Bst) (N : ℕ) :
    Real.exp (-(c * nb Bst N)) ≤ 1 / ((N : ℝ) + 2) ^ m := by
  have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have h1 : Bst * Real.log ((N : ℝ) + 2) ≤ nb Bst N := Nat.le_ceil _
  have h2 := log_N2_pos N
  have h3 : (m : ℝ) ≤ Bst * c := (div_le_iff₀ hc).1 h
  have h4 : (m : ℝ) * Real.log ((N : ℝ) + 2) ≤ c * nb Bst N := by nlinarith
  calc Real.exp (-(c * nb Bst N)) ≤ Real.exp (-((m : ℝ) * Real.log ((N : ℝ) + 2))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 / ((N : ℝ) + 2) ^ m := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hN, one_div]

lemma Chist_nonneg : 0 ≤ S.Chist := by
  have hC := S.hCy
  have h1 : 0 < 1 - Real.exp (-S.cy) := sub_pos.2 (exp_lt_one' (by linarith [S.hcy]))
  have h2 : 0 < 1 - Real.exp (-S.δy) := sub_pos.2 (exp_lt_one' (by linarith [S.hδy]))
  unfold Chist
  positivity

/-- **"Comparison with the history alone"** (tex 3006–3041):
`Pr(H_j, f_j ≠ f̃_j) ≪ Σ_{l ≥ b} (e^{-cl} + N e^{-δl}) ≪ N^{-2}`, uniformly in `j` -/
theorem resampleDiff_le [Nonempty 𝒜p] (hHc : ∀ j, MeasurableSet (Hc j))
    (hθm : ∀ j, Measurable (θ j)) (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω)
    (hιθ : ∀ j, ∀ q ∈ Hc j, ι j (θ j q) = q) (hco : IsCoc Tm (patchHs ι Hc)) (N j : ℕ)
    (hN : 1 ≤ N) :
    resampleMeasure ρ (hι j) (Hc j) (resampleDiff (ι j) (θ j)
      (recP Bst ι Hc (fun N _ s => cubeCells N (S.zc s)) Tm N (j % nb Bst N) j)) ≤
      ENNReal.ofReal (S.Chist / N ^ 2) := by
  have hC := S.hCy
  set T := (cls (nb Bst N) N (j % nb Bst N)).filter (j < ·) with hT
  have hTj : ∀ i ∈ T, j < i := fun i hi => (Finset.mem_filter.1 hi).2
  have hTb : ∀ i ∈ T, j + nb Bst N ≤ i := fun i hi => by
    have h1 : i % nb Bst N = j % nb Bst N :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
    have h2 := (Nat.modEq_iff_dvd' (hTj i hi).le).1 h1.symm
    have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt (hTj i hi)) h2
    have := hTj i hi
    omega
  set t : ℕ → ℝ := fun i => S.Cy * Real.exp (-(S.cy * ((i - j : ℕ) : ℝ))) +
    2 * d * (N + 2) * (S.Cy * Real.exp (-(S.δy * ((i - j : ℕ) : ℝ)))) * (ρ univ).toReal with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => by positivity
  have hmp := measurePreserving_swap ρ (hι j) (hHc j) (hθm j) (hθ j)
  have h1 : ∀ i ∈ T, resampleMeasure ρ (hι j) (Hc j)
      (S.bad N j i ∪ swapT (ι j) (θ j) ⁻¹' S.bad N j i) ≤ ENNReal.ofReal (2 * t i) := by
    intro i hi
    have h2 := S.measure_bad_le (N := N) (hTj i hi)
    have h3 : resampleMeasure ρ (hι j) (Hc j) (swapT (ι j) (θ j) ⁻¹' S.bad N j i) ≤
        resampleMeasure ρ (hι j) (Hc j) (S.bad N j i) := by
      set R := resampleMeasure ρ (hι j) (Hc j)
      calc R (swapT (ι j) (θ j) ⁻¹' S.bad N j i)
          ≤ R (swapT (ι j) (θ j) ⁻¹' toMeasurable R (S.bad N j i)) :=
            measure_mono (preimage_mono (subset_toMeasurable _ _))
        _ = R (toMeasurable R (S.bad N j i)) :=
            hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
        _ = R (S.bad N j i) := measure_toMeasurable _
    refine (measure_union_le _ _).trans ((add_le_add h2 (h3.trans h2)).trans ?_)
    rw [← ENNReal.ofReal_add (ht0 i) (ht0 i), ← two_mul]
  have h4 : resampleMeasure ρ (hι j) (Hc j) (resampleDiff (ι j) (θ j)
      (recP Bst ι Hc (fun N _ s => cubeCells N (S.zc s)) Tm N (j % nb Bst N) j)) ≤
      ENNReal.ofReal (∑ i ∈ T, 2 * t i) := by
    calc _ ≤ resampleMeasure ρ (hι j) (Hc j)
          (⋃ i ∈ T, (S.bad N j i ∪ swapT (ι j) (θ j) ⁻¹' S.bad N j i)) := by
          refine measure_mono_ae ?_
          filter_upwards [S.ae_mem_bad hHc hθm hθ hιθ hco N j] with y hy h
          obtain ⟨i, hi, h5⟩ := hy h
          exact mem_iUnion₂.2 ⟨i, hi, h5⟩
      _ ≤ ∑ i ∈ T, ENNReal.ofReal (2 * t i) :=
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h1)
      _ = ENNReal.ofReal (∑ i ∈ T, 2 * t i) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by linarith [ht0 i]).symm
  refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have q1 : 0 < 1 - Real.exp (-S.cy) := sub_pos.2 (exp_lt_one' (by linarith [S.hcy]))
  have q2 : 0 < 1 - Real.exp (-S.δy) := sub_pos.2 (exp_lt_one' (by linarith [S.hδy]))
  have s1 := (sum_exp_le hTb S.hcy).trans (div_le_div_of_nonneg_right
    (exp_nb_le (m := 2) S.hcy (by exact_mod_cast S.hBc.le) N) q1.le)
  have s2 := (sum_exp_le hTb S.hδy).trans (div_le_div_of_nonneg_right
    (exp_nb_le (m := 3) S.hδy (by exact_mod_cast S.hBδ.le) N) q2.le)
  have e : ∑ i ∈ T, 2 * t i = 2 * (S.Cy * ∑ i ∈ T, Real.exp (-(S.cy * ((i - j : ℕ) : ℝ))) +
      2 * d * (N + 2) * S.Cy * (ρ univ).toReal *
        ∑ i ∈ T, Real.exp (-(S.δy * ((i - j : ℕ) : ℝ)))) := by
    simp only [ht, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e]
  have hM : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
  calc 2 * (S.Cy * ∑ i ∈ T, Real.exp (-(S.cy * ((i - j : ℕ) : ℝ))) +
      2 * d * (N + 2) * S.Cy * (ρ univ).toReal *
        ∑ i ∈ T, Real.exp (-(S.δy * ((i - j : ℕ) : ℝ))))
      ≤ 2 * (S.Cy * (1 / ((N : ℝ) + 2) ^ 2 / (1 - Real.exp (-S.cy))) +
        2 * d * (N + 2) * S.Cy * (ρ univ).toReal *
          (1 / ((N : ℝ) + 2) ^ 3 / (1 - Real.exp (-S.δy)))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left s1 hC)
          (mul_le_mul_of_nonneg_left s2 (by positivity))) (by norm_num)
    _ = S.Chist / ((N : ℝ) + 2) ^ 2 := by
        unfold Chist
        field_simp
    _ ≤ S.Chist / N ^ 2 :=
        div_le_div_of_nonneg_left S.Chist_nonneg (by positivity) (by gcongr; linarith)

end SecContr

end Contraction

end Sat10Res
end RationalBilliards
