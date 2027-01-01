/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.AtlasPatches
import RationalBilliards.Sec10_Mixed.EnlargedIncidenceRetained
import RationalBilliards.Sec09_Counting.PatchIndexFinite
import RationalBilliards.Sec08_Matching.ExpansionLemma

/-!
# Small patches of plaque labels

Paper, tex 2943–2957: "The entire closed cube has a fixed margin inside the chart.  … A finite
family suffices on the retained compact sets, using frame patches of compact closure"; tex 3101,
4785: "Use a common small second-row patch".

* `mem_closed_cube`: a label of `cubesIn D Kb` has its whole closed cube over `Kb`;
* `exists_lab_index`: for a finite open cover of `Kb` there are `δ` and a Borel index of the labels
  with finitely many values such that, for two labels of one index and two cube coordinates at
  distance at most `δ`, the two points lie in one member of the cover;
* `rowX_bounds`: the plaques of one atlas are parametrized with constants;
* `exists_patch85`: **the patches of Lemma 8.5**: the margin `ρ`, the constants `δ₀, c₁, C₂` first
  (they depend on the atlas and `Kb`), then, for every size `r`, finitely many Borel sets of labels
  that cover all labels, two labels over `Kb` of one set satisfying `PairBd`.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StageCodingV3 StratumExp ExperimentCore

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the half-open unit cube is dense in the closed one, up to a null set -/
lemma mem_of_ae_cube {Y : Type*} [TopologicalSpace Y] {f : (Fin p → ℝ) → Y} (hf : Continuous f)
    {K : Set Y} (hK : IsClosed K) (h : volume {z | z ∈ Ib p ∧ f z ∉ K} = 0) :
    ∀ z ∈ Icc (0 : Fin p → ℝ) 1, f z ∈ K := by
  have hO : IsOpen (Set.pi univ (fun _ : Fin p => Ioo (0 : ℝ) 1) ∩ f ⁻¹' Kᶜ) :=
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).inter (hK.isOpen_compl.preimage hf)
  have hsub : Set.pi univ (fun _ : Fin p => Ioo (0 : ℝ) 1) ∩ f ⁻¹' Kᶜ ⊆ {z | z ∈ Ib p ∧ f z ∉ K} :=
    fun z hz => ⟨fun k hk => ⟨(hz.1 k hk).1.le, (hz.1 k hk).2⟩, hz.2⟩
  have he := (hO.measure_eq_zero_iff (μ := volume)).1 (measure_mono_null hsub h)
  have hin : Set.pi univ (fun _ : Fin p => Ioo (0 : ℝ) 1) ⊆ f ⁻¹' K := fun z hz => by
    by_contra hn
    have : z ∈ (∅ : Set (Fin p → ℝ)) := by rw [← he]; exact ⟨hz, hn⟩
    exact this
  intro z hz
  have h1 : Icc (0 : Fin p → ℝ) 1 ⊆ closure (Set.pi univ (fun _ : Fin p => Ioo (0 : ℝ) 1)) := by
    rw [closure_pi_set]
    intro z hz k _
    rw [closure_Ioo zero_ne_one]
    exact ⟨hz.1 k, hz.2 k⟩
  exact closure_minimal hin (hK.preimage hf) (h1 hz)

lemma continuous_plqPt (I7 : Sec7Inputs I.G) (D : AtlasData I.G lab Wst p) {a : Code I.G}
    (ha : D.cmpOf a ∈ I.G.completeC) : Continuous fun z => plqPt D z a :=
  (I7.continuous_Φ _ ha).comp (continuous_const.add
    (LinearMap.continuous_of_finiteDimensional (D.Lsec a)))

/-- **the whole closed cube lies over `Kb`** (tex 2943–2944) -/
theorem mem_closed_cube (I7 : Sec7Inputs I.G) (D : AtlasData I.G lab Wst p) {Kb : Set I.G.Mt}
    (hKb : IsClosed Kb) {a : Code I.G} (ha : a ∈ cubesIn D Kb) :
    ∀ z ∈ Icc (0 : Fin p → ℝ) 1, plqPt D z a ∈ Kb :=
  mem_of_ae_cube (continuous_plqPt I7 D ha.1.1) hKb ha.2

lemma plqPt_add (D : AtlasData I.G lab Wst p) (a : Code I.G) (z z' : Fin p → ℝ) :
    plqPt D z' a = I.G.Φ (D.cmpOf a) (a.2.1 + D.Lsec a z + D.Lsec a (z' - z)) := by
  show I.G.Φ _ (a.2.1 + D.Lsec a z') = _
  rw [map_sub, add_assoc, add_sub_cancel]

/-- **a Borel index of the labels with finitely many values** (tex 2943–2957): see the head of the
file.  `W`: a finite open cover of `Kb` -/
theorem exists_lab_index (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (D : AtlasData I.G lab Wst p)
    {Kb : Set I.G.Mt} (hKb : IsCompact Kb) {n : ℕ} {W : Fin n → Set I.G.Mt}
    (hW : ∀ i, IsOpen (W i)) (hKW : Kb ⊆ ⋃ i, W i) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ idx : Code I.G → ℕ, Measurable idx ∧ (Set.range idx).Finite ∧
      ∀ a ∈ cubesIn D Kb, ∀ a' ∈ cubesIn D Kb, idx a = idx a' →
        ∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∀ z', dist z z' ≤ δ →
          ∃ i, plqPt D z a ∈ W i ∧ plqPt D z' a' ∈ W i := by
  classical
  obtain ⟨T, hT, hTW, hKT⟩ := exists_shrink hKb hW hKW
  -- the margins
  obtain ⟨δ₀, hδ₀, hm₀⟩ := exists_margin_sub I.G I7.continuous_Φ hKb
    (isOpen_iUnion fun i => isOpen_interior (s := T i)) hKT
  have hm : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ I.G.completeC, ∀ w, I.G.Φ b w ∈ T i → ∀ v,
      ‖I.G.secι b v‖ ≤ δ → I.G.Φ b (w + v) ∈ W i := fun i =>
    exists_margin_sub I.G I7.continuous_Φ (hT i) (hW i) (hTW i)
  choose η hη hmi using hm
  obtain ⟨δ', hδ', hle⟩ : ∃ δ' > 0, δ' ≤ δ₀ ∧ ∀ i, δ' ≤ η i := by
    rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h | h
    · exact ⟨δ₀, hδ₀, le_rfl, fun i => absurd (Finset.mem_univ i) (by simp [h])⟩
    · refine ⟨min δ₀ (Finset.univ.inf' h η), lt_min hδ₀ ((Finset.lt_inf'_iff _).2 fun i _ => hη i),
        min_le_left _ _, fun i => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))⟩
  obtain ⟨c, hcι⟩ := hι _ hKb
  have hd : 0 < |c| * p + 1 := by positivity
  set δ := min 1 (δ' / (|c| * p + 1) / D.L / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (half_pos (div_pos (div_pos hδ' hd) D.hL))
  have hδL : D.L * (2 * δ) * (|c| * p + 1) ≤ δ' := by
    have h1 : 2 * δ ≤ δ' / (|c| * p + 1) / D.L := by
      have := min_le_right 1 (δ' / (|c| * p + 1) / D.L / 2)
      rw [← hδ] at this; linarith
    rw [le_div_iff₀ D.hL, le_div_iff₀ hd] at h1
    calc _ = 2 * δ * D.L * (|c| * p + 1) := by ring
      _ ≤ δ' := h1
  -- small displacements on a plaque over `Kb`
  have hsm : ∀ a ∈ cubesIn D Kb, ∀ t : Fin p → ℝ, (∀ k, |t k| ≤ 2 * δ) →
      ‖I.G.secι (D.cmpOf a) (D.Lsec a t)‖ ≤ δ' := fun a ha t ht => by
    have hc0 : (0 : Fin p → ℝ) ∈ Icc (0 : Fin p → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hq := mem_closed_cube I7 D hKb.isClosed ha 0 hc0
    have hqc : I.G.comp (plqPt D 0 a) = D.cmpOf a := I.G.comp_Φ _ ha.1.1 _
    have h2δ : 0 < 2 * δ := by linarith
    have e : D.Lsec a t = sh (D.frm a) (D.L * (2 * δ)) (fun k => t k / (2 * δ)) := by
      rw [D.Lsec_apply]
      simp only [sh, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      field_simp
    have h1 := hcι _ hq (by rw [hqc]; exact ha.1.1) (D.Lsec a t)
    rw [hqc] at h1
    have h0 : 0 < D.L * (2 * δ) := mul_pos D.hL h2δ
    have h2 : ‖D.Lsec a t‖ ≤ D.L * (2 * δ) * p := by
      rw [e]
      refine EnlIn.norm_sh_le (norm_le_one_of_orth (D.F.orth (D.lbl a) (D.cmpOf a))) h0.le
        fun k => ?_
      rw [abs_div, abs_of_pos h2δ]
      exact (div_le_one h2δ).2 (ht k)
    calc _ ≤ c * ‖D.Lsec a t‖ := h1
      _ ≤ |c| * (D.L * (2 * δ) * p) :=
        mul_le_mul (le_abs_self c) h2 (norm_nonneg _) (abs_nonneg _)
      _ ≤ δ' := by nlinarith
  -- the finitely many corners
  set M : ℕ := ⌈1 / δ⌉₊ with hM
  let cor : (Fin p → Fin (M + 1)) → Fin p → ℝ := fun u k => (u k : ℕ) * δ
  have hcor : ∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∃ u, ∀ k, |cor u k - z k| ≤ δ := by
    intro z hz
    refine ⟨fun k => ⟨⌊z k / δ⌋₊, Nat.lt_succ_of_le ((Nat.floor_le_floor
      (div_le_div_of_nonneg_right (hz.2 k) hδ0.le)).trans (Nat.floor_le_ceil _))⟩, fun k => ?_⟩
    show |((⌊z k / δ⌋₊ : ℕ) : ℝ) * δ - z k| ≤ δ
    have h0 : 0 ≤ z k / δ := div_nonneg (hz.1 k) hδ0.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one (z k / δ)
    rw [le_div_iff₀ hδ0] at h1
    rw [div_lt_iff₀ hδ0] at h2
    rw [abs_le]; constructor <;> nlinarith
  -- a corner near a point of the cube is in one of the interiors
  have h1 : ∀ a ∈ cubesIn D Kb, ∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∀ u, (∀ k, |cor u k - z k| ≤ δ) →
      ∃ i, a ∈ plqPt D (cor u) ⁻¹' interior (T i) := fun a ha z hz u hu => by
    have h2 := hm₀ (D.cmpOf a) ha.1.1 (a.2.1 + D.Lsec a z) (mem_closed_cube I7 D hKb.isClosed ha z
        hz)
      (D.Lsec a (cor u - z)) ((hsm a ha _ fun k => (hu k).trans (by linarith)).trans hle.1)
    rw [← plqPt_add] at h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exact ⟨i, hi⟩
  -- and conversely
  have h4 : ∀ a ∈ cubesIn D Kb, ∀ z u, (∀ k, |z k - cor u k| ≤ 2 * δ) → ∀ i,
      a ∈ plqPt D (cor u) ⁻¹' interior (T i) → plqPt D z a ∈ W i := fun a ha z u hu i hi => by
    rw [plqPt_add D a (cor u) z]
    exact hmi i _ ha.1.1 _ (interior_subset hi) _ ((hsm a ha _ hu).trans (hle.2 i))
  -- the index: the first patches of all corners
  obtain ⟨code, hcode⟩ := exists_injective_nat ((Fin p → Fin (M + 1)) → ℕ)
  let fc : Code I.G → (Fin p → Fin (M + 1)) → ℕ := fun a u =>
    Sat7DiscMsg.firstCode (fun i => plqPt D (cor u) ⁻¹' interior (T i))
      (fun _ _ => ((0 : ℤ), 0)) a
  have hfc : Measurable fc := measurable_pi_iff.2 fun u =>
    Sat7DiscMsg.measurable_firstCode (fun i => measurable_plqPt D (cor u)
      isOpen_interior.measurableSet) fun _ => measurable_const
  refine ⟨δ, hδ0, fun a => code (fc a), (Measurable.of_discrete (f := code)).comp hfc, ?_,
    fun a ha a' ha' he z hz z' hzz => ?_⟩
  · have hfin : {v : (Fin p → Fin (M + 1)) → ℕ | ∀ u, v u ≤ Sat13Com.firstBd n}.Finite :=
      (Set.Finite.pi' fun _ => Set.finite_Iic (Sat13Com.firstBd n)).subset fun v hv u => hv u
    refine (hfin.image code).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨fc a, fun u => Sat13Com.firstCode_le _ a, rfl⟩
  · obtain ⟨u, hu⟩ := hcor z hz
    have he' := congrFun (hcode he) u
    obtain ⟨i, hi, hi'⟩ := common_of_firstCode _ (h1 a ha z hz u hu) he' (h1 a' ha' z hz u hu)
    refine ⟨i, h4 a ha z u (fun k => ?_) i hi, h4 a' ha' z' u (fun k => ?_) i hi'⟩
    · rw [abs_sub_comm]; exact (hu k).trans (by linarith)
    · have h5 : |z k - z' k| ≤ δ := (dist_le_pi_dist z z' k).trans hzz
      have h6 := abs_le.1 (hu k)
      have h7 := abs_le.1 h5
      rw [abs_le]; constructor <;> linarith

/-- **the plaques are parametrized with constants** (tex 2937–2945, 2964: `𝖴(a)` is an isometric
frame), in the sup norm -/
theorem rowX_bounds (hιs : Sat11Mix.SecIso I.G) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {a : Code I.G}
    (ha : D.cmpOf a ∈ I.G.completeC) (z z' : Fin p → ℝ) :
    D.L / (I.G.V.dV + 1) * dist z z' ≤ ‖rowX (atl D Wf) a z - rowX (atl D Wf) a z'‖ ∧
      ‖rowX (atl D Wf) a z - rowX (atl D Wf) a z'‖ ≤ D.L * (p + 1) * dist z z' := by
  have e : rowX (atl D Wf) a z - rowX (atl D Wf) a z' =
      I.G.secι (D.cmpOf a) (D.Lsec a (z - z')) := by
    have h := fun z => (cubeReadD D).row a ha z
    show (I.G.dev ((cubeReadD D).ev (a, z))).1 - (I.G.dev ((cubeReadD D).ev (a, z'))).1 = _
    have h1 : ∀ z, (I.G.dev ((cubeReadD D).ev (a, z))).1 =
        I.G.secX (D.cmpOf a) + I.G.secι (D.cmpOf a) (a.2.1 + D.Lsec a z) := fun z => by
      show (I.G.dev (I.G.Φ (D.cmpOf a) (a.2.1 + D.Lsec a z))).1 = _
      rw [(I.G.sec_spec ha).2.2.2]
    rw [h1, h1, map_sub (D.Lsec a), map_sub (I.G.secι _), map_add, map_add]
    abel
  have hn : nsq (I.G.secι (D.cmpOf a) (D.Lsec a (z - z'))) = D.L ^ 2 * nsq (z - z') := by
    show _ ⬝ᵥ _ = _
    rw [hιs _ ha, D.Lsec_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    congr 1
    have ho : ∀ k l, D.frm a k ⬝ᵥ D.frm a l = if k = l then 1 else 0 :=
      D.F.orth (D.lbl a) (D.cmpOf a)
    rw [sum_dotProduct]
    show _ = ∑ k, (z - z') k * (z - z') k
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single k]
    · rw [smul_dotProduct, dotProduct_smul, ho k k]
      simp
    · intro l _ hl
      rw [smul_dotProduct, dotProduct_smul, ho k l]
      simp [hl.symm]
    · exact fun h => absurd (Finset.mem_univ k) h
  rw [e, dist_eq_norm]
  set v := I.G.secι (D.cmpOf a) (D.Lsec a (z - z')) with hv
  have hdV : (0 : ℝ) ≤ I.G.V.dV := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hL := D.hL
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 := nsq_le_norm_sq v
    have h2 := norm_sq_le_nsq (z - z')
    rw [hn] at h1
    calc (D.L * ‖z - z'‖) ^ 2 = D.L ^ 2 * ‖z - z'‖ ^ 2 := by ring
      _ ≤ D.L ^ 2 * nsq (z - z') := by gcongr
      _ ≤ I.G.V.dV * ‖v‖ ^ 2 := h1
      _ ≤ (I.G.V.dV + 1) ^ 2 * ‖v‖ ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h1 := norm_sq_le_nsq v
    have h2 := nsq_le_norm_sq (z - z')
    rw [hn] at h1
    calc ‖v‖ ^ 2 ≤ D.L ^ 2 * nsq (z - z') := h1
      _ ≤ D.L ^ 2 * (p * ‖z - z'‖ ^ 2) := by gcongr
      _ ≤ D.L ^ 2 * ((p + 1) ^ 2 * ‖z - z'‖ ^ 2) := by gcongr; nlinarith
      _ = _ := by ring

/-- **The patches of Lemma 8.5** (C, constructed; tex 2943–2957, 3101, 4785), see the head of the
file.  Order: the atlas (with the side of its cubes) and `Kb`; the margin `ρ` of the sheets, the
constants `c₁, C₂` of the plaques and `δ₀`; the margin `δ ≤ δ₀` of the cube coordinates; the size
`r`; the patches `B`. -/
theorem exists_patch85 (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {Kb : Set I.G.Mt} (hKb : IsCompact Kb) :
    ∃ ρ > 0, ∃ δ₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, ∀ δ ≤ δ₀, ∀ r > 0,
      ∃ (Kp : ℕ) (B : Fin Kp → Set (Code I.G)), (∀ i, MeasurableSet (B i)) ∧ ⋃ i, B i = univ ∧
        ∀ i, ∀ a ∈ B i ∩ cubesIn D Kb, ∀ a' ∈ B i ∩ cubesIn D Kb,
          PairBd (atl D Wf) Kb ρ r δ c₁ C₂ a a' := by
  classical
  obtain ⟨ρ, hρ, hp⟩ := exists_patches I.G hKb
  obtain ⟨n₁, W₁, hW₁, hKW₁, hWs₁⟩ := hp 1 one_pos
  obtain ⟨δ₀, hδ₀, idx₁, hm₁, hf₁, hi₁⟩ := exists_lab_index I7 hι D hKb hW₁ hKW₁
  refine ⟨ρ, hρ, δ₀, hδ₀, D.L / (I.G.V.dV + 1), div_pos D.hL (by positivity), D.L * (p + 1),
    mul_pos D.hL (by positivity), fun δ hδ r hr => ?_⟩
  obtain ⟨n₂, W₂, hW₂, hKW₂, hWs₂⟩ := hp r hr
  obtain ⟨δ₂, hδ₂, idx₂, hm₂, hf₂, hi₂⟩ := exists_lab_index I7 hι D hKb hW₂ hKW₂
  have hfin : (range fun a => (idx₁ a, idx₂ a)).Finite :=
    (hf₁.prod hf₂).subset (by rintro _ ⟨a, rfl⟩; exact ⟨mem_range_self _, mem_range_self _⟩)
  set F := hfin.toFinset with hF
  refine ⟨F.card, fun i => (fun a => (idx₁ a, idx₂ a)) ⁻¹' {((F.equivFin.symm i : F) : ℕ × ℕ)},
    fun i => (hm₁.prodMk hm₂) (measurableSet_singleton _), eq_univ_of_forall fun a => ?_,
    fun i a ha a' ha' => ?_⟩
  · have h1 : (idx₁ a, idx₂ a) ∈ F := hfin.mem_toFinset.2 (mem_range_self a)
    exact mem_iUnion.2 ⟨F.equivFin ⟨_, h1⟩, by simp⟩
  · have he : (idx₁ a, idx₂ a) = (idx₁ a', idx₂ a') := (show _ = _ from ha.1).trans
      (show _ = _ from ha'.1).symm
    have he₁ : idx₁ a = idx₁ a' := congrArg Prod.fst he
    have he₂ : idx₂ a = idx₂ a' := congrArg Prod.snd he
    exact {
      cmpl := ha.2.1.1
      cmpl' := ha'.2.1.1
      mem := fun z hz => mem_closed_cube I7 D hKb.isClosed ha.2 z hz
      near := fun z hz => by
        obtain ⟨i, h1, h2⟩ := hi₂ a ha.2 a' ha'.2 he₂ z hz z (by rw [dist_self]; exact hδ₂.le)
        exact hWs₂ i _ h1 _ h2
      sheet := fun z hz z' hzz => by
        obtain ⟨i, h1, h2⟩ := hi₁ a ha.2 a' ha'.2 he₁ z hz z' (hzz.trans hδ)
        exact ⟨1, hWs₁ i _ h1 _ h2⟩
      lo := fun z z' => (rowX_bounds hιs D Wf ha.2.1.1 z z').1
      lo' := fun z z' => (rowX_bounds hιs D Wf ha'.2.1.1 z z').1
      up' := fun z z' => (rowX_bounds hιs D Wf ha'.2.1.1 z z').2 }

end Sat15Com
end RationalBilliards
