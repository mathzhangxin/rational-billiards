/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.AtlasOfStage

/-!
# Uniformity of the hit coordinate on a patch

In a flat chart the hit coordinate of a plaque cube is `z = fract(⟨fr, w⟩ / L) ∈ I = [0,1)^p`
(`zf`). For a measure invariant under the translations along the plaque it is uniform and
independent of the base point (`rect`): "Given the label at a hit, `z` is uniform on `I`" (Section
8.2, tex 2936–2955).
-/

open MeasureTheory Set
open scoped ENNReal

namespace RationalBilliards
namespace GeomCharts

/-! ## 1. Plaque coordinates of a flat chart -/

section Plaque

variable {n p : ℕ} (fr : Fin p → Fin n → ℝ) (L : ℝ)

/-- the plaque coordinates `⟨fr_k, w⟩ / L` of a section coordinate `w` -/
noncomputable def cf (w : Fin n → ℝ) : Fin p → ℝ := fun k => (fr k ⬝ᵥ w) / L
/-- **the hit coordinate** `fract(⟨fr_k, w⟩ / L) ∈ [0, 1)` (as `GeomAtlas.AtlasData.zq`) -/
noncomputable def zf (w : Fin n → ℝ) : Fin p → ℝ := fun k => Int.fract (cf fr L w k)
/-- the integer part of the plaque coordinates -/
noncomputable def nf (w : Fin n → ℝ) : Fin p → ℤ := fun k => ⌊cf fr L w k⌋
/-- the base point of the plaque cube (as `GeomAtlas.AtlasData.w0q`) -/
noncomputable def w0f (w : Fin n → ℝ) : Fin n → ℝ := w - L • ∑ k, zf fr L w k • fr k
/-- the orthogonal projection onto the complement of the plane -/
noncomputable def πf (w : Fin n → ℝ) : Fin n → ℝ := w - ∑ k, (fr k ⬝ᵥ w) • fr k
/-- the translation vector `L Σ t_k fr_k` along the plane -/
noncomputable def sh (t : Fin p → ℝ) : Fin n → ℝ := L • ∑ k, t k • fr k

/-- the unit cube `[0,1)^p` -/
def Ib (p : ℕ) : Set (Fin p → ℝ) := Set.pi univ fun _ => Ico (0 : ℝ) 1

variable {fr L}

theorem dot_lc (horth : ∀ k l, fr k ⬝ᵥ fr l = if k = l then 1 else 0) (c : Fin p → ℝ)
    (l : Fin p) : fr l ⬝ᵥ (∑ k, c k • fr k) = c l := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

theorem cf_add_sh (horth : ∀ k l, fr k ⬝ᵥ fr l = if k = l then 1 else 0) (hL : L ≠ 0)
    (w : Fin n → ℝ) (t : Fin p → ℝ) : cf fr L (w + sh fr L t) = cf fr L w + t := by
  funext k
  simp only [cf, sh, Pi.add_apply, dotProduct_add, dotProduct_smul, dot_lc horth, smul_eq_mul]
  field_simp

theorem πf_add_sh (horth : ∀ k l, fr k ⬝ᵥ fr l = if k = l then 1 else 0)
    (w : Fin n → ℝ) (t : Fin p → ℝ) : πf fr (w + sh fr L t) = πf fr w := by
  simp only [πf, sh, dotProduct_add, dot_lc horth, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  abel

theorem w0f_eq (hL : L ≠ 0) (w : Fin n → ℝ) :
    w0f fr L w = πf fr w + sh fr L (fun k => (nf fr L w k : ℝ)) := by
  have h : ∀ k, fr k ⬝ᵥ w = L * (nf fr L w k : ℝ) + L * zf fr L w k := by
    intro k
    simp only [nf, zf]
    rw [← mul_add, Int.floor_add_fract, cf]
    field_simp
  simp only [w0f, πf, sh, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  abel

theorem measurable_cf : Measurable (cf fr L) := by
  refine measurable_pi_iff.2 fun k => ?_
  exact (Continuous.measurable (by fun_prop : Continuous fun w : Fin n → ℝ => fr k ⬝ᵥ w)).div_const
    L

theorem measurable_zf : Measurable (zf fr L) :=
  measurable_pi_iff.2 fun k => measurable_fract.comp ((measurable_pi_apply k).comp measurable_cf)

theorem measurable_πf : Measurable (πf fr) :=
  Continuous.measurable (by unfold πf; fun_prop)

theorem measurable_w0f : Measurable (w0f fr L) := by
  unfold w0f
  have h : Measurable fun w : Fin n → ℝ => ∑ k, zf fr L w k • fr k :=
    Finset.measurable_sum (f := fun k (w : Fin n → ℝ) => zf fr L w k • fr k) Finset.univ
      fun k _ => ((measurable_pi_apply k).comp measurable_zf).smul_const _
  exact measurable_id.sub (h.const_smul L)

theorem zf_mem (w : Fin n → ℝ) : zf fr L w ∈ Ib p := fun _ _ =>
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `cf w - m ∈ C ⊆ [0,1)^p` iff `nf w = m` and `zf w ∈ C` -/
theorem cf_sub_mem_iff {C : Set (Fin p → ℝ)} (hC : C ⊆ Ib p) (w : Fin n → ℝ) (m : Fin p → ℤ) :
    cf fr L w - (fun k => (m k : ℝ)) ∈ C ↔ nf fr L w = m ∧ zf fr L w ∈ C := by
  constructor
  · intro h
    have hI := hC h
    have hn : nf fr L w = m := by
      funext k
      have hk := hI k (mem_univ _)
      simp only [Pi.sub_apply] at hk
      simp only [nf]
      rw [Int.floor_eq_iff]
      constructor <;> linarith [hk.1, hk.2]
    refine ⟨hn, ?_⟩
    have : zf fr L w = cf fr L w - (fun k => (m k : ℝ)) := by
      funext k
      simp only [zf, Pi.sub_apply, Int.fract, ← hn]
      rfl
    rw [this]; exact h
  · rintro ⟨hn, hz⟩
    have : zf fr L w = cf fr L w - (fun k => (m k : ℝ)) := by
      funext k
      simp only [zf, Pi.sub_apply, Int.fract, ← hn]
      rfl
    rw [← this]; exact hz

/-! ## 2. The rectangle identity -/

section Meas

variable {θ : Measure (Fin n → ℝ)}

theorem lam_invariant (horth : ∀ k l, fr k ⬝ᵥ fr l = if k = l then 1 else 0) (hL : L ≠ 0)
    (hinv : ∀ t : Fin p → ℝ, θ.map (· + sh fr L t) = θ) {P : Set (Fin n → ℝ)}
    (hP : MeasurableSet P) (a : Fin p → ℝ) :
    ((θ.restrict (πf fr ⁻¹' P)).map (cf fr L)).map (a + ·) =
      (θ.restrict (πf fr ⁻¹' P)).map (cf fr L) := by
  conv_rhs => rw [← hinv a]
  rw [Measure.map_map (measurable_const_add a) measurable_cf,
    Measure.restrict_map (measurable_add_const _) (measurable_πf hP)]
  have h1 : (· + sh fr L a) ⁻¹' (πf fr ⁻¹' P) = πf fr ⁻¹' P := by
    ext w; simp only [mem_preimage, πf_add_sh horth]
  rw [h1, Measure.map_map measurable_cf (measurable_add_const _)]
  congr 1
  funext w
  simp only [Function.comp_apply, cf_add_sh horth hL, add_comm]

/-- integer translate of a set of plaque coordinates -/
def Tr (m : Fin p → ℤ) (D : Set (Fin p → ℝ)) : Set (Fin p → ℝ) :=
  (fun t => t - (fun k => (m k : ℝ))) ⁻¹' D

/-- the slices `{w0 ∈ B} ∩ {z ∈ C}` by the integer part -/
theorem w0f_zf_eq_iUnion (hL : L ≠ 0) (B : Set (Fin n → ℝ)) {C : Set (Fin p → ℝ)} (hC : C ⊆ Ib p) :
    w0f fr L ⁻¹' B ∩ zf fr L ⁻¹' C = ⋃ m : Fin p → ℤ,
      πf fr ⁻¹' ((· + sh fr L (fun k => (m k : ℝ))) ⁻¹' B) ∩ cf fr L ⁻¹' Tr m C := by
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_iUnion, Tr]
  constructor
  · rintro ⟨hB, hz⟩
    refine ⟨nf fr L w, ?_, (cf_sub_mem_iff hC w _).2 ⟨rfl, hz⟩⟩
    rw [← w0f_eq hL]; exact hB
  · rintro ⟨m, hB, hc⟩
    obtain ⟨hn, hz⟩ := (cf_sub_mem_iff hC w m).1 hc
    refine ⟨?_, hz⟩
    rw [w0f_eq hL, hn]; exact hB

theorem volume_Ib : volume (Ib p) = 1 := by
  rw [Ib, volume_pi_pi]; simp [Real.volume_Ico]

theorem volume_Tr (m : Fin p → ℤ) (D : Set (Fin p → ℝ)) : volume (Tr m D) = volume D := by
  have : Tr m D = (fun t => t + -(fun k => (m k : ℝ))) ⁻¹' D := by
    ext t; simp [Tr, sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

/-- every compact set of plaque coordinates lies in finitely many integer translates of `I` -/
theorem compact_subset_Tr {K : Set (Fin p → ℝ)} (hK : IsCompact K) :
    ∃ S : Finset (Fin p → ℤ), K ⊆ ⋃ m ∈ S, Tr m (Ib p) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-⌈R⌉ - 1) ⌈R⌉, fun t ht => ?_⟩
  have hb : ∀ k, |t k| ≤ R := by
    intro k
    have h1 := hR ht
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact (norm_le_pi_norm t k).trans h1
  simp only [mem_iUnion, Fintype.mem_piFinset, Finset.mem_Icc, exists_prop]
  refine ⟨fun k => ⌊t k⌋, fun k => ⟨?_, ?_⟩, fun k _ => ?_⟩
  · have h1 := Int.lt_floor_add_one (t k)
    have h2 := Int.le_ceil R
    have h3 := (abs_le.1 (hb k)).1
    have : ((-⌈R⌉ - 1 : ℤ) : ℝ) ≤ (⌊t k⌋ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h1 := Int.floor_le (t k)
    have h2 := Int.le_ceil R
    have h3 := (abs_le.1 (hb k)).2
    have : (⌊t k⌋ : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
    exact_mod_cast this
  · simp only [Pi.sub_apply]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- **The rectangle identity**: for a measure invariant under the translations along the plane
spanned by the orthonormal frame `fr`, finite on `{w₀ ∈ A}`, the hit coordinate is uniform on
`I` and independent of the base point of the plaque cube. -/
theorem rect (horth : ∀ k l, fr k ⬝ᵥ fr l = if k = l then 1 else 0) (hL : L ≠ 0)
    (hinv : ∀ t : Fin p → ℝ, θ.map (· + sh fr L t) = θ) {A : Set (Fin n → ℝ)}
    (hfin : θ (w0f fr L ⁻¹' A) ≠ ∞) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) (hBA : B ⊆ A)
    {C : Set (Fin p → ℝ)} (hC : MeasurableSet C) :
    θ (w0f fr L ⁻¹' B ∩ zf fr L ⁻¹' C) = θ (w0f fr L ⁻¹' B) * volume (C ∩ Ib p) := by
  have hIb : MeasurableSet (Ib p) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  set Bm : (Fin p → ℤ) → Set (Fin n → ℝ) :=
    fun m => (· + sh fr L (fun k => (m k : ℝ))) ⁻¹' B with hBm
  have hBmm : ∀ m, MeasurableSet (Bm m) := fun m => (measurable_add_const _) hB
  set lam : (Fin p → ℤ) → Measure (Fin p → ℝ) :=
    fun m => (θ.restrict (πf fr ⁻¹' Bm m)).map (cf fr L) with hlam
  have hlamD : ∀ m D, MeasurableSet D → lam m D = θ (πf fr ⁻¹' Bm m ∩ cf fr L ⁻¹' D) := by
    intro m D hD
    rw [hlam, Measure.map_apply measurable_cf hD, Measure.restrict_apply (measurable_cf hD),
      inter_comm]
  have hTrm : ∀ (m : Fin p → ℤ) (D : Set (Fin p → ℝ)), MeasurableSet D →
      MeasurableSet (Tr m D) := fun m D hD =>
    (measurable_sub_const (fun k => (m k : ℝ)) : Measurable fun t : Fin p → ℝ => t - _) hD
  -- the pieces of `{w₀ ∈ B}`
  have hsplit := fun {C' : Set (Fin p → ℝ)} (h : C' ⊆ Ib p) => w0f_zf_eq_iUnion (fr := fr) hL B h
  have hdisj : ∀ C' : Set (Fin p → ℝ), C' ⊆ Ib p → Pairwise (Function.onFun Disjoint
      fun m : Fin p → ℤ => πf fr ⁻¹' Bm m ∩ cf fr L ⁻¹' Tr m C') := by
    intro C' hC' m m' hmm'
    refine Set.disjoint_left.2 fun w hw hw' => hmm' ?_
    rw [← ((cf_sub_mem_iff hC' w m).1 hw.2).1, ← ((cf_sub_mem_iff hC' w m').1 hw'.2).1]
  have hsum : ∀ C' : Set (Fin p → ℝ), MeasurableSet C' → C' ⊆ Ib p →
      θ (w0f fr L ⁻¹' B ∩ zf fr L ⁻¹' C') = ∑' m, lam m (Tr m C') := by
    intro C' hC'm hC'
    rw [hsplit hC', measure_iUnion (hdisj C' hC') fun m =>
      (measurable_πf (hBmm m)).inter (measurable_cf (hTrm m C' hC'm))]
    exact tsum_congr fun m => (hlamD m _ (hTrm m C' hC'm)).symm
  -- each slice measure is a multiple of Lebesgue measure
  have hhaar : ∀ m, ∃ c : NNReal, lam m = c • volume := by
    intro m
    have hinvm : (lam m).IsAddLeftInvariant :=
      ⟨fun a => lam_invariant horth hL hinv (hBmm m) a⟩
    have hcube : lam m (Tr m (Ib p)) < ∞ := by
      rw [hlamD m _ (hTrm m _ hIb)]
      refine lt_of_le_of_lt (measure_mono ?_) hfin.lt_top
      intro w hw
      have h1 : w ∈ w0f fr L ⁻¹' B ∩ zf fr L ⁻¹' Ib p := by
        rw [hsplit le_rfl]; exact mem_iUnion.2 ⟨m, hw⟩
      exact hBA h1.1
    have htr : ∀ m', lam m (Tr m' (Ib p)) = lam m (Tr m (Ib p)) := by
      intro m'
      have he : Tr m' (Ib p) = ((fun k => ((m k : ℝ) - (m' k : ℝ))) + ·) ⁻¹' Tr m (Ib p) := by
        ext t; simp only [Tr, mem_preimage]
        congr! 1; funext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [he, ← Measure.map_apply (measurable_const_add _) (hTrm m _ hIb),
        lam_invariant horth hL hinv (hBmm m)]
    have hfc : IsFiniteMeasureOnCompacts (lam m) := by
      refine ⟨fun K hK => ?_⟩
      obtain ⟨S, hS⟩ := compact_subset_Tr hK
      calc lam m K ≤ lam m (⋃ m' ∈ S, Tr m' (Ib p)) := measure_mono hS
        _ ≤ ∑ m' ∈ S, lam m (Tr m' (Ib p)) := measure_biUnion_finset_le _ _
        _ = ∑ _m' ∈ S, lam m (Tr m (Ib p)) := Finset.sum_congr rfl fun m' _ => htr m'
        _ < ∞ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hcube
    have := hfc
    have := hinvm
    exact ⟨_, Measure.isAddLeftInvariant_eq_smul (lam m) volume⟩
  have hslice : ∀ m D, lam m (Tr m D) = lam m (Tr m (Ib p)) * volume D := by
    intro m D
    obtain ⟨c, hc⟩ := hhaar m
    rw [hc]
    simp only [smul_apply, smul_eq_mul, ENNReal.smul_def, volume_Tr, volume_Ib, mul_one]
  have hCI : MeasurableSet (C ∩ Ib p) := hC.inter hIb
  have hpre : zf fr L ⁻¹' C = zf fr L ⁻¹' (C ∩ Ib p) := by
    ext w; simp only [mem_preimage, mem_inter_iff, zf_mem w, and_true]
  have hpreI : w0f fr L ⁻¹' B = w0f fr L ⁻¹' B ∩ zf fr L ⁻¹' Ib p := by
    ext w; simp only [mem_inter_iff, mem_preimage, zf_mem w, and_true]
  rw [hpre, hsum _ hCI inter_subset_right, hpreI, hsum _ hIb le_rfl, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun m => hslice m _

end Meas

end Plaque

/-! ## 3. Rectangle form of `hflat`, mixtures, change of time -/

section Rect

open GeomAtlas

variable {Ω 𝒱 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒱] {d : ℕ}

theorem volume_inter_Icc_eq (t : Set (Fin d → ℝ)) :
    volume (t ∩ Icc (0 : Fin d → ℝ) 1) = volume (t ∩ Ib d) := by
  have hsub : Ib d ⊆ Icc (0 : Fin d → ℝ) 1 := by
    rw [← pi_univ_Icc]; exact pi_mono fun _ _ => Ico_subset_Icc_self
  have hIb : MeasurableSet (Ib d) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h0 : volume (Icc (0 : Fin d → ℝ) 1 \ Ib d) = 0 := by
    rw [measure_sdiff hsub hIb.nullMeasurableSet (by rw [volume_Ib]; exact ENNReal.one_ne_top),
      volume_Ib, Real.volume_Icc_pi]
    simp
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ hsub))
  calc volume (t ∩ Icc (0 : Fin d → ℝ) 1)
      ≤ volume (t ∩ Ib d ∪ Icc (0 : Fin d → ℝ) 1 \ Ib d) := by
        refine measure_mono fun x hx => ?_
        by_cases h : x ∈ Ib d
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨hx.2, h⟩
    _ ≤ volume (t ∩ Ib d) + volume (Icc (0 : Fin d → ℝ) 1 \ Ib d) := measure_union_le _ _
    _ = volume (t ∩ Ib d) := by rw [h0, add_zero]

end Rect

/-! ## 4. The counting lift on the marked lift of a box -/

section Box

open Dynamics Moduli Thm18 StratumCharts PlaqueLabel GeomAtlas
open scoped MatrixGroups

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- a set of points of `M` that is `η`-null has a `pr`-null lift -/
theorem lift_pr_null (G : Cover (g := g) (κ := κ) μ) (η : Measure (unitAreaLocus A))
    {N : Set (unitAreaLocus A)} (hN : MeasurableSet N) (h0 : η N = 0) :
    G.lift η (G.pr ⁻¹' N) = 0 := by
  rw [G.lift_apply η _ (G.pr_cont.measurable hN)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  have he : G.pr ⁻¹' {x} ∩ G.pr ⁻¹' N = ∅ := by
    ext q; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl; exact hx
  simp [he]

end Box

/-! ## 5. One label: the hit coordinate of the lifted label is uniform on plaque cubes -/

section OneLabel

open Dynamics Moduli Thm18 StratumCharts PlaqueLabel GeomAtlas
open scoped MatrixGroups

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the plaque datum of a point of the complete component `b` with label `η` and base point
`w₀` of its plaque cube -/
noncomputable def datum {G : Cover (g := g) (κ := κ) μ}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : AtlasData G lab Wst p) (η : Measure (unitAreaLocus A)) (b : G.Cmp)
    (w0 : Fin (G.V.dV - 1) → ℝ) : Code G :=
  (cmpCode G D.hstd b, w0, D.LC.code η, 0, 0)

theorem measurable_datum {G : Cover (g := g) (κ := κ) μ}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : AtlasData G lab Wst p) (η : Measure (unitAreaLocus A)) (b : G.Cmp) :
    Measurable (datum D η b) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

/-- **The reading of a point of a complete component carrying a probability label `η`**: its
plaque datum is `datum η b (w₀)` and its hit coordinate is `zf`, both computed from its section
coordinate `w` with the stage frame `𝖴(η, b)` and the side `L`. -/
theorem rd_Φ {G : Cover (g := g) (κ := κ) μ}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : AtlasData G lab Wst p) {η : Measure (unitAreaLocus A)} [IsProbabilityMeasure η]
    {b : G.Cmp} (hb : b ∈ G.completeC) {w : Fin (G.V.dV - 1) → ℝ}
    (hl : lab (G.pr (G.Φ b w)) = η) :
    D.rd (G.Φ b w) = (datum D η b (w0f (D.F.fr η b) D.L w), zf (D.F.fr η b) D.L w) := by
  classical
  have hc : G.comp (G.Φ b w) = b := G.comp_Φ b hb w
  have hcq : G.comp (G.Φ b w) ∈ G.completeC := by rw [hc]; exact hb
  have hw : D.wq (G.Φ b w) = w := D.wq_eq hcq (by rw [hc])
  have hfr : D.frq (G.Φ b w) = D.F.fr η b := by
    simp only [AtlasData.frq, hl, hc]
  have hz : D.zq (G.Φ b w) = zf (D.F.fr η b) D.L w := by
    funext k
    simp only [AtlasData.zq, AtlasData.zfull, hfr, hw, zf, cf]
  have h1 : lab (G.pr (G.Φ b w)) univ = 1 := by rw [hl]; exact measure_univ
  rw [D.rd_of_complete hcq, hz]
  congr 1
  have h1' : η univ = 1 := measure_univ
  simp only [AtlasData.codeOf, datum, hc, AtlasData.w0q, hw, hz, hfr, w0f, hl, h1', ↓reduceIte]

end OneLabel

end GeomCharts
end RationalBilliards
