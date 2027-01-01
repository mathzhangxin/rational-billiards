/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.TerminalVector
import RationalBilliards.Sec08_Matching.FlatLineData

/-!
# The flag planes of the visits are read off the plaque labels

`F_k(x)` is the point `F_k` of the flat bundle at the marked lift (`flatPlaneAt_UB`), and
`F_{2n-k} = F_k^⊥` for the intersection form (`UB_perp`). Hence `P = πD = F^⊥` at a positive and at
a negative stage (`annJ_pos`, tex 2465; `annJ_neg`, tex 2497), so that `F` and `G` are functions of
the plaque label.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

section Planes

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)

/-- the plane `F_k(x)` of the canonical flag, in the flat absolute coordinates at `sec x` -/
noncomputable def UB (k : ℕ) (x : unitAreaLocus A) : Submodule ℝ (Fin I.G.V.N → ℝ) :=
  LinearMap.range (I.G.bframe (I.G.sec x) * I.canonFrames FI Fl k x).mulVecLin

lemma mem_UB {k : ℕ} {x : unitAreaLocus A} {u : Fin I.G.V.N → ℝ} :
    u ∈ UB I FI Fl k x ↔ ∃ c, I.G.bframe (I.G.sec x) *ᵥ (I.canonFrames FI Fl k x *ᵥ c) = u := by
  simp only [UB, LinearMap.mem_range, mulVecLin_apply, mulVec_mulVec]

lemma canonFrames_eq {k : ℕ} (hk : k ≤ I.G.V.N - 2) (x : unitAreaLocus A) :
    I.canonFrames FI Fl k x = (orthB FI x).transpose * frS FI k (Fl k hk (τB FI x)).1 := by
  simp only [canonFrames, hk, ↓reduceDIte]
  rfl

/-- **`F_k(x)` is the point `F_k` of the flat bundle at `sec x`** -/
theorem flatPlaneAt_UB (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) {k : ℕ} (hk : k ≤ I.G.V.N - 2)
    (x : unitAreaLocus A) :
    FlatPlaneAt FI (Fl k hk (τB FI x)).1 (I.G.sec x) (UB I FI Fl k x) := by
  obtain ⟨U, hU⟩ := exists_flatPlaneAt (p := I.G.sec x) (hπ k hk (τB FI x))
  have hO : orthB FI x * (orthB FI x).transpose = 1 := orthB_mul_transpose FI x
  have hρ : I.G.ρabs (dkB FI (I.G.sec x))⁻¹ * I.G.ρabs (dkB FI (I.G.sec x)) = 1 := by
    rw [← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one]
  -- a vector of `B` at `sec x` in the frame at the bundle section
  have hvec : ∀ α : Fin (I.G.V.N - 2) → ℝ, I.G.ρabs (dkB FI (I.G.sec x))⁻¹ *ᵥ
      (I.G.bframe (secB FI (toBase FI (I.G.sec x))) *ᵥ (orthB FI x *ᵥ α)) =
        I.G.bframe (I.G.sec x) *ᵥ α := fun α => by
    have h1 := bframe_mul_orthB FI x
    rw [τB] at h1
    rw [mulVec_mulVec (M := I.G.bframe _), h1, mulVec_mulVec, ← Matrix.mul_assoc, hρ,
      Matrix.one_mul]
  have hiff : ∀ α : Fin (I.G.V.N - 2) → ℝ, I.G.bframe (I.G.sec x) *ᵥ α ∈ U ↔
      ∃ c, α = I.canonFrames FI Fl k x *ᵥ c := fun α => by
    rw [← hvec α, hU.mem_iff, canonFrames_eq I FI Fl hk]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← mulVec_mulVec, ← hc, mulVec_mulVec, orthB_orth, one_mulVec]
    · rintro ⟨c, rfl⟩
      exact ⟨c, by rw [mulVec_mulVec, ← Matrix.mul_assoc, hO, Matrix.one_mul]⟩
  have e : U = UB I FI Fl k x := by
    refine le_antisymm (fun u hu => ?_) (fun u hu => ?_)
    · obtain ⟨Q, hQ, hUQ⟩ := id hU
      have hB : I.G.planeInB (I.G.sec x, Q) :=
        (mem_bSub_mk FI k (I.G.sec x, Q)).1 (by rw [hQ]; exact (Fl k hk (τB FI x)).2)
      have hin : I.G.inB (I.G.sec x) u := by
        rw [hUQ] at hu
        obtain ⟨v, rfl⟩ := hu
        exact hB v
      have hp := I.G.bframe_proj hin
      rw [← hp] at hu ⊢
      obtain ⟨c, hc⟩ := (hiff _).1 hu
      rw [hc]
      exact (mem_UB I FI Fl).2 ⟨c, rfl⟩
    · obtain ⟨c, rfl⟩ := (mem_UB I FI Fl).1 hu
      exact (hiff _).2 ⟨c, rfl⟩
  exact e ▸ hU

/-- `F_{2n-k} ⊥ F_k` at `x` in the frames: what `F_k^{⊥_B} = F_{2n-k}` gives -/
def PerpAt (k : ℕ) (hk : k ≤ I.G.V.N - 2) (x : unitAreaLocus A) : Prop :=
  perpB FI k (Fl k hk (τB FI x)) = Fl (I.G.V.N - 2 - k) (Nat.sub_le _ _) (τB FI x)

variable {I FI Fl}

lemma dotJ_anti (u v : Fin I.G.V.N → ℝ) : u ⬝ᵥ (I.G.V.J *ᵥ v) = -(v ⬝ᵥ (I.G.V.J *ᵥ u)) := by
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, I.G.V.J_anti,
    neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- **the two planes are orthogonal for the intersection form** -/
theorem UB_perp {k : ℕ} {hk : k ≤ I.G.V.N - 2} {x : unitAreaLocus A} (h : PerpAt I FI Fl k hk x)
    {u v : Fin I.G.V.N → ℝ} (hu : u ∈ UB I FI Fl (I.G.V.N - 2 - k) x) (hv : v ∈ UB I FI Fl k x) :
    u ⬝ᵥ (I.G.V.J *ᵥ v) = 0 := by
  obtain ⟨a, rfl⟩ := (mem_UB I FI Fl).1 hu
  obtain ⟨b, rfl⟩ := (mem_UB I FI Fl).1 hv
  have h1 := perpB_orth FI k hk (Fl k hk (τB FI x))
  rw [h] at h1
  have h2 := congrArg Matrix.transpose (I.orthB_Jb FI x)
  have h3 : (I.canonFrames FI Fl (I.G.V.N - 2 - k) x).transpose * I.G.V.Jb *
      I.canonFrames FI Fl k x = 0 := by
    rw [canonFrames_eq I FI Fl (Nat.sub_le _ _), canonFrames_eq I FI Fl hk, transpose_mul,
      transpose_transpose]
    calc _ = (frS FI (I.G.V.N - 2 - k) (Fl (I.G.V.N - 2 - k) (Nat.sub_le _ _) (τB FI
        x)).1).transpose
          * (orthB FI x * I.G.V.Jb * (orthB FI x).transpose) * frS FI k (Fl k hk (τB FI x)).1 := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [I.orthB_Jb FI x]; exact h1
  have h4 := I.G.bframe_symp (I.G.sec x)
  have h5 : (I.G.bframe (I.G.sec x) * I.canonFrames FI Fl (I.G.V.N - 2 - k) x).transpose *
      I.G.V.J * (I.G.bframe (I.G.sec x) * I.canonFrames FI Fl k x) = 0 := by
    rw [transpose_mul]
    calc _ = (I.canonFrames FI Fl (I.G.V.N - 2 - k) x).transpose *
          ((I.G.bframe (I.G.sec x)).transpose * I.G.V.J * I.G.bframe (I.G.sec x)) *
            I.canonFrames FI Fl k x := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h4, h3]
  have h6 := Sat10Mix.dot_zero_of_mat h5 a b
  rwa [← mulVec_mulVec a, ← mulVec_mulVec b] at h6

lemma finrank_UB {k : ℕ} (hk : k ≤ I.G.V.N - 2) (x : unitAreaLocus A) :
    Module.finrank ℝ (UB I FI Fl k x) = k := by
  have hinj : Function.Injective (I.G.bframe (I.G.sec x) * I.canonFrames FI Fl k x).mulVecLin := by
    intro a b hab
    simp only [mulVecLin_apply, ← mulVec_mulVec] at hab
    exact I.canonFrames_injective FI Fl hk x (I.G.bframe_injective _ hab)
  rw [UB, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

lemma UB_inB {k : ℕ} {x : unitAreaLocus A} {u : Fin I.G.V.N → ℝ} (hu : u ∈ UB I FI Fl k x) :
    I.G.V.absP (I.G.dev (I.G.sec x)).1 ⬝ᵥ (I.G.V.J *ᵥ u) = 0 ∧
      I.G.V.absP (I.G.dev (I.G.sec x)).2 ⬝ᵥ (I.G.V.J *ᵥ u) = 0 := by
  obtain ⟨c, rfl⟩ := (mem_UB I FI Fl).1 hu
  exact I.G.bframe_perp _ _

/-- **The annihilator of a plane of a stage** (tex 2465, 2497: `P = F^⊥`): if `P` is orthogonal to
`F_t(x)` and contains `πx`, `πy` and `F_{2n-t}(x)`, then `F_t(x)` is the annihilator of `P`. -/
theorem annih_iff {t : ℕ} {ht : t ≤ I.G.V.N - 2} {x : unitAreaLocus A} (h : PerpAt I FI Fl t ht x)
    {P : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (h1 : ∀ p ∈ P, ∀ u ∈ UB I FI Fl t x, p ⬝ᵥ (I.G.V.J *ᵥ u) = 0)
    (hx : I.G.V.absP (I.G.dev (I.G.sec x)).1 ∈ P) (hy : I.G.V.absP (I.G.dev (I.G.sec x)).2 ∈ P)
    (h2 : UB I FI Fl (I.G.V.N - 2 - t) x ≤ P) (u : Fin I.G.V.N → ℝ) :
    u ∈ UB I FI Fl t x ↔ ∀ p ∈ P, p ⬝ᵥ (I.G.V.J *ᵥ u) = 0 := by
  refine ⟨fun hu p hp => h1 p hp u hu, fun hu => ?_⟩
  have harea : I.G.V.absP (I.G.dev (I.G.sec x)).1 ⬝ᵥ
      (I.G.V.J *ᵥ I.G.V.absP (I.G.dev (I.G.sec x)).2) = 1 := I.G.dev_area _
  have hN : t + (I.G.V.N - 2 - t) + 2 = I.G.V.N := by
    have := I.G.finrank_ker_bPair (I.G.sec x)
    omega
  obtain ⟨a, b, e, he, hue⟩ := Sat10Mix.mem_of_annih I.G.V.J_orth dotJ_anti harea
    (E := UB I FI Fl t x) (F := UB I FI Fl (I.G.V.N - 2 - t) x)
    (fun e he => by rw [dotJ_anti, (UB_inB he).1, neg_zero])
    (fun e he => by rw [dotJ_anti, (UB_inB he).2, neg_zero])
    (fun f hf => (UB_inB hf).1) (fun f hf => (UB_inB hf).2)
    (fun e he f hf => by rw [dotJ_anti, UB_perp h hf he, neg_zero])
    (by rw [finrank_UB ht, finrank_UB (Nat.sub_le _ _)]; exact hN)
    (v := u) (fun f hf => by rw [dotJ_anti, hu f (h2 hf), neg_zero])
  have hself : ∀ w, w ⬝ᵥ (I.G.V.J *ᵥ w) = 0 := fun w => by have := dotJ_anti (I := I) w w; linarith
  have hb : b = 0 := by
    have h3 := hu _ hx
    rw [hue, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, mulVec_smul, mulVec_smul,
      dotProduct_smul, dotProduct_smul, hself, harea, (UB_inB he).1] at h3
    simpa using h3
  have ha : a = 0 := by
    have h3 := hu _ hy
    rw [hue, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, mulVec_smul, mulVec_smul,
      dotProduct_smul, dotProduct_smul, hself, dotJ_anti, harea, (UB_inB he).2] at h3
    simpa using h3
  rw [hue, ha, hb, zero_smul, zero_smul, zero_add, zero_add]
  exact he

end Planes

/-! ## 2. The planes of the visits -/

section Visits

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- `F_k^{⊥_B} = F_{2n-k}` almost surely (tex 1731; `Cover.FlatBundle.ae_perpB_eq`) -/
theorem ae_perpAt [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFl : I.IsCanonFlag FI ν Fl) (k : ℕ) (hk : k ≤ I.G.V.N - 2) :
    ∀ᵐ x ∂ν, PerpAt I FI Fl k hk x := by
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgoodν hU hheight
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hperp := ae_perpB_eq FI k (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hk (ν.map (τB FI)) (hm _ hk) (hπ _ hk) (hFU _ hk)
    (hm _ (Nat.sub_le _ _)) (hπ _ (Nat.sub_le _ _)) (hun _ (Nat.sub_le _ _))
  exact ae_of_ae_map (measurable_τB FI).aemeasurable hperp

/-- the flag is nested almost surely (tex 1716–1720) -/
theorem ae_nestB [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFl : I.IsCanonFlag FI ν Fl) (r : ℕ) (hr : r + 1 ≤ I.G.V.N - 2) :
    ∀ᵐ x ∂ν, ∃ c, frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI x)).1 =
      frS FI (r + 1) (Fl (r + 1) hr (τB FI x)).1 * c := by
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgoodν hU hheight
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hnest := ae_nested_stratum FI r (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hr Cb hCb (ν.map (τB FI)) hρ hHB (hm r (Nat.le_of_succ_le hr))
    (hπ r (Nat.le_of_succ_le hr)) (hun r (Nat.le_of_succ_le hr))
    (hm _ hr) (hπ _ hr) (hun _ hr)
  exact ae_of_ae_map (measurable_τB FI).aemeasurable hnest

/-- the height moments of an earlier law -/
lemma heights_earlier {hg : 2 ≤ g} {hκ : ∀ i, 1 ≤ κ i} {x₀ : unitAreaLocus A}
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) (i : ℕ) :
    ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂((ν.map fun y => SL2.aSL (-(i : ℝ)) • y).map
        fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C := by
  intro N hN
  obtain ⟨C, hC, h⟩ := hheight N hN
  refine ⟨C, hC, fun j => ?_⟩
  have e : ((ν.map fun y => SL2.aSL (-(i : ℝ)) • y).map fun y => SL2.aSL (-(j : ℝ)) • y) =
      ν.map fun y => SL2.aSL (-((i + j : ℕ) : ℝ)) • y := by
    rw [Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    congr 1
    funext y
    simp only [Function.comp_apply, smul_smul, SL2.aSL_mul]
    congr 2
    push_cast
    ring
  rw [e]
  exact h _

end Visits

/-! ## 3. The annihilators of the planes of a stage -/

section Annihilators

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

variable (I) in
/-- the annihilator of a plane of the absolute space for the pairing `u ↦ J u` -/
def annJ (P : Submodule ℝ (Fin I.G.V.N → ℝ)) : Submodule ℝ (Fin I.G.V.N → ℝ) where
  carrier := {u | ∀ p ∈ P, p ⬝ᵥ (I.G.V.J *ᵥ u) = 0}
  add_mem' hu hv p hp := by rw [mulVec_add, dotProduct_add, hu p hp, hv p hp, add_zero]
  zero_mem' p _ := by rw [mulVec_zero, dotProduct_zero]
  smul_mem' c u hu p hp := by rw [mulVec_smul, dotProduct_smul, hu p hp, smul_zero]

lemma mem_annJ {P : Submodule ℝ (Fin I.G.V.N → ℝ)} {u : Fin I.G.V.N → ℝ} :
    u ∈ annJ I P ↔ ∀ p ∈ P, p ⬝ᵥ (I.G.V.J *ᵥ u) = 0 := Iff.rfl

lemma annJ_sup (P Q : Submodule ℝ (Fin I.G.V.N → ℝ)) : annJ I (P ⊔ Q) = annJ I P ⊓ annJ I Q := by
  ext u
  simp only [Submodule.mem_inf, mem_annJ]
  refine ⟨fun h => ⟨fun p hp => h p (Submodule.mem_sup_left hp),
    fun p hp => h p (Submodule.mem_sup_right hp)⟩, fun h p hp => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
  rw [add_dotProduct, h.1 a ha, h.2 b hb, add_zero]

/-- the absolute part of the lifted flag plane at the section point -/
lemma absP_ptLift_sec {k : ℕ} {y : unitAreaLocus A} (hy : y ∈ I.G.good) (hys : y ∈ μ.support)
    (u : Fin k → ℝ) : I.G.V.absP (I.ptLift FI Fl k (I.G.sec y) *ᵥ u) =
      I.G.bframe (I.G.sec y) *ᵥ (I.canonFrames FI Fl k y *ᵥ u) := by
  have hpr : I.G.pr (I.G.sec y) = y := I.G.pr_sec y hys
  have hγ : I.G.repElt (I.G.sec y) = 1 :=
    I.G.repElt_unique (by rw [hpr]; exact hy) (by rw [hpr, one_smul])
  rw [I.ptLift_mulVec, hγ, I.G.absP_ρ, I.G.ρabs_one, one_mulVec, harmVec, VModel.absP_vec, hpr]

/-- the absolute part of `ℝy + Ê_i` at the section point -/
lemma map_relPl_sec {i : ℕ} {y : unitAreaLocus A} (hy : y ∈ I.G.good) (hys : y ∈ μ.support) :
    (LinearMap.range (I.relPl FI Fl i (I.G.sec y)).mulVecLin).map I.G.V.absP =
      UB I FI Fl i y ⊔ Submodule.span ℝ {I.G.V.absP (I.G.dev (I.G.sec y)).2} := by
  have h : ∀ c : Fin (i + 1) → ℝ, I.G.V.absP (I.relPl FI Fl i (I.G.sec y) *ᵥ c) =
      I.G.bframe (I.G.sec y) *ᵥ (I.canonFrames FI Fl i y *ᵥ fun k => c k.castSucc) +
        c (Fin.last i) • I.G.V.absP (I.G.dev (I.G.sec y)).2 := fun c => by
    rw [relPl, CD2.snocCol_mulVec, map_add, map_smul, absP_ptLift_sec hy hys]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [mulVecLin_apply, h]
    exact Submodule.add_mem_sup ((mem_UB I FI Fl).2 ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · intro u hu
    obtain ⟨c, rfl⟩ := (mem_UB I FI Fl).1 hu
    refine ⟨_, ⟨Fin.snoc (α := fun _ => ℝ) c 0, rfl⟩, ?_⟩
    rw [mulVecLin_apply, h]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨_, ⟨Fin.snoc (α := fun _ => ℝ) 0 1, rfl⟩, ?_⟩
    rw [mulVecLin_apply, h]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
    rw [show (fun k : Fin i => (0 : Fin i → ℝ) k) = 0 from rfl, mulVec_zero, mulVec_zero, zero_add]

/-- **`P = πD = F^⊥` at a positive stage** (tex 2465): the annihilator of the absolute part of
`ℝx + T + ℝy + Ê_i`, `T ⊂ K`, is `F_{2n-i}` -/
theorem annJ_pos {i : ℕ} (hi : i ≤ I.G.V.N - 2) {y : unitAreaLocus A} (hy : y ∈ I.G.good)
    (hys : y ∈ μ.support) (hp : ∀ k hk, PerpAt I FI Fl k hk y)
    {T : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hT : T ≤ I.G.V.K) :
    annJ I ((Submodule.span ℝ {(I.G.dev (I.G.sec y)).1} ⊔
      (T ⊔ LinearMap.range (I.relPl FI Fl i (I.G.sec y)).mulVecLin)).map I.G.V.absP) =
        UB I FI Fl (I.G.V.N - 2 - i) y := by
  have hT0 : T.map I.G.V.absP = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap]; exact hT
  rw [Submodule.map_sup, Submodule.map_sup, hT0, bot_sup_eq, map_relPl_sec hy hys,
    Submodule.map_span, image_singleton]
  have e : I.G.V.N - 2 - (I.G.V.N - 2 - i) = i := by omega
  ext u
  refine (annih_iff (t := I.G.V.N - 2 - i) (hp _ (Nat.sub_le _ _)) ?_ ?_ ?_ ?_ u).symm
  · intro p hpP u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hpP
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨t', rfl⟩ := Submodule.mem_span_singleton.1 hd
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, (UB_inB hu).1,
      (UB_inB hu).2, dotJ_anti, UB_perp (hp i hi) hu hc]
    simp
  · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rw [e]
    exact le_sup_left.trans le_sup_right

/-- **`P = πD = F^⊥` at a negative stage** (tex 2497): the annihilator of the absolute part of
`ℝx + (ℝy + Ê_k)^⊥` is `F_k` -/
theorem annJ_neg {k : ℕ} (hk : k ≤ I.G.V.N - 2) {y : unitAreaLocus A} (hy : y ∈ I.G.good)
    (hys : y ∈ μ.support) (hp : ∀ k hk, PerpAt I FI Fl k hk y) :
    annJ I ((Submodule.span ℝ {(I.G.dev (I.G.sec y)).1} ⊔
      I.omegaPerp (LinearMap.range (I.relPl FI Fl k (I.G.sec y)).mulVecLin)).map I.G.V.absP) =
        UB I FI Fl k y := by
  have hpr : I.G.pr (I.G.sec y) = y := I.G.pr_sec y hys
  have hrel := map_relPl_sec (FI := FI) (Fl := Fl) (i := k) hy hys
  rw [Submodule.map_sup, Submodule.map_span, image_singleton]
  ext u
  refine (annih_iff (t := k) (hp _ hk) ?_ ?_ ?_ ?_ u).symm
  · intro p hpP u hu
    obtain ⟨a, ha, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hpP
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have hu' : u ∈ (LinearMap.range (I.relPl FI Fl k (I.G.sec y)).mulVecLin).map I.G.V.absP := by
      rw [hrel]; exact Submodule.mem_sup_left hu
    obtain ⟨f, hf, rfl⟩ := hu'
    rw [add_dotProduct, smul_dotProduct, (UB_inB hu).1, smul_zero, zero_add]
    exact hw f hf
  · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · exact Submodule.mem_sup_right ⟨_, I.dev_snd_mem_omegaPerp FI Fl k (by rw [hpr]; exact hy), rfl⟩
  · intro e he
    refine Submodule.mem_sup_right ⟨I.G.V.vec e 0, fun f hf => ?_, I.G.V.absP_vec e 0⟩
    have hf' : I.G.V.absP f ∈ UB I FI Fl k y ⊔
        Submodule.span ℝ {I.G.V.absP (I.G.dev (I.G.sec y)).2} := by
      rw [← hrel]; exact ⟨f, hf, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hf'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [VModel.Ωf_apply, I.G.V.absP_vec, ← hab, mulVec_add, dotProduct_add, UB_perp (hp k hk) he ha,
      mulVec_smul, dotProduct_smul, dotJ_anti, (UB_inB he).2]
    simp

/-- nested frames give nested planes -/
theorem UB_mono {r : ℕ} {hr : r + 1 ≤ I.G.V.N - 2} {y : unitAreaLocus A}
    (h : ∃ c, frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI y)).1 =
      frS FI (r + 1) (Fl (r + 1) hr (τB FI y)).1 * c) :
    UB I FI Fl r y ≤ UB I FI Fl (r + 1) y := by
  intro u hu
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, rfl⟩ := (mem_UB I FI Fl).1 hu
  refine (mem_UB I FI Fl).2 ⟨c *ᵥ a, ?_⟩
  rw [canonFrames_eq I FI Fl hr, canonFrames_eq I FI Fl (Nat.le_of_succ_le hr), hc]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

end Annihilators

end Sat13Disc
end RationalBilliards
