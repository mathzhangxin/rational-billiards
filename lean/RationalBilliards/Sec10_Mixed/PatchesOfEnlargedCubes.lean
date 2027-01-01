/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.SmallPatches
import RationalBilliards.Sec10_Mixed.EnlargedAtlases

/-!
# The patches of the enlarged cubes

Tex 2943–2957, 4279, for the mixed case: a Borel index of the labels (`exists_lab_index_atl`); an
enlarged cube is a cube of an isometric frame (`rowX_bounds_E`); enlarged cubes of small side over
a compact set of regular points lie in one compact set of regular points (`exists_side_cube_E`);
the small patches of Lemma 8.5 (`exists_patch85_E`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix
  Sat10Inc GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix
  StageIncV3 DiscreteAssembly MixedAssembly Sat11Com Sat10Len CaseQFree Sat12Rel GeomPatches
  StratumExp ExperimentCore

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section Index

variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ}

lemma plaqueEv_add (P : PlaqueAtlas I.G Wf q) (a : P.𝒜) (z z' : Fin q → ℝ) :
    P.plaqueEv (a, z') = I.G.Φ (P.cmp a) (P.w₀ a + P.Lsec a z + P.Lsec a (z' - z)) := by
  show I.G.Φ _ (P.w₀ a + P.Lsec a z') = _
  rw [map_sub, add_assoc, add_sub_cancel]

/-- **a Borel index of the labels with finitely many values, for any plaque atlas** (tex
2943–2957): `Sat15Com.exists_lab_index` for the labels of a set `𝒢` whose closed cubes lie over
`Kb`.  `W`: a finite open cover of `Kb`; `CL`: the size of the cubes -/
theorem exists_lab_index_atl (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G)
    (P : PlaqueAtlas I.G Wf q) {𝒢 : Set P.𝒜}
    {Kb : Set I.G.Mt} (hKb : IsCompact Kb) (h𝒢 : ∀ a ∈ 𝒢, P.cmp a ∈ I.G.completeC ∧
      ∀ z ∈ Icc (0 : Fin q → ℝ) 1, P.plaqueEv (a, z) ∈ Kb) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLs : ∀ a ∈ 𝒢, ∀ t, ‖P.Lsec a t‖ ≤ CL * ‖t‖) {n : ℕ} {W : Fin n → Set I.G.Mt}
    (hW : ∀ i, IsOpen (W i)) (hKW : Kb ⊆ ⋃ i, W i) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ idx : P.𝒜 → ℕ, Measurable idx ∧ (Set.range idx).Finite ∧
      ∀ a ∈ 𝒢, ∀ a' ∈ 𝒢, idx a = idx a' →
        ∀ z ∈ Icc (0 : Fin q → ℝ) 1, ∀ z', dist z z' ≤ δ →
          ∃ i, P.plaqueEv (a, z) ∈ W i ∧ P.plaqueEv (a', z') ∈ W i := by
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
  set M₀ := 2 * ((|c| + 1) * (CL + 1)) with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  set δ := min 1 (δ' / M₀) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hδ' hM₀0)
  have hδL : δ * M₀ ≤ δ' := (le_div_iff₀ hM₀0).1 (min_le_right _ _)
  -- small displacements on a plaque over `Kb`
  have hsm : ∀ a ∈ 𝒢, ∀ t : Fin q → ℝ, (∀ k, |t k| ≤ 2 * δ) →
      ‖I.G.secι (P.cmp a) (P.Lsec a t)‖ ≤ δ' := fun a ha t ht => by
    have hc0 : (0 : Fin q → ℝ) ∈ Icc (0 : Fin q → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hq := (h𝒢 a ha).2 0 hc0
    have hqc : I.G.comp (P.plaqueEv (a, 0)) = P.cmp a := I.G.comp_Φ _ (h𝒢 a ha).1 _
    have h1 := hcι _ hq (by rw [hqc]; exact (h𝒢 a ha).1) (P.Lsec a t)
    rw [hqc] at h1
    have h2 : ‖t‖ ≤ 2 * δ := (pi_norm_le_iff_of_nonneg (by linarith)).2 ht
    calc _ ≤ c * ‖P.Lsec a t‖ := h1
      _ ≤ |c| * (CL * ‖t‖) :=
        mul_le_mul (le_abs_self c) (hLs a ha t) (norm_nonneg _) (abs_nonneg _)
      _ ≤ (|c| + 1) * ((CL + 1) * (2 * δ)) := by gcongr <;> linarith
      _ = δ * M₀ := by rw [hM₀]; ring
      _ ≤ δ' := hδL
  -- the finitely many corners
  set M : ℕ := ⌈1 / δ⌉₊ with hM
  let cor : (Fin q → Fin (M + 1)) → Fin q → ℝ := fun u k => (u k : ℕ) * δ
  have hcor : ∀ z ∈ Icc (0 : Fin q → ℝ) 1, ∃ u, ∀ k, |cor u k - z k| ≤ δ := by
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
  have h1 : ∀ a ∈ 𝒢, ∀ z ∈ Icc (0 : Fin q → ℝ) 1, ∀ u, (∀ k, |cor u k - z k| ≤ δ) →
      ∃ i, a ∈ (fun a => P.plaqueEv (a, cor u)) ⁻¹' interior (T i) := fun a ha z hz u hu => by
    have h2 := hm₀ (P.cmp a) (h𝒢 a ha).1 (P.w₀ a + P.Lsec a z) ((h𝒢 a ha).2 z hz)
      (P.Lsec a (cor u - z)) ((hsm a ha _ fun k => (hu k).trans (by linarith)).trans hle.1)
    rw [← plaqueEv_add] at h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exact ⟨i, hi⟩
  -- and conversely
  have h4 : ∀ a ∈ 𝒢, ∀ z u, (∀ k, |z k - cor u k| ≤ 2 * δ) → ∀ i,
      a ∈ (fun a => P.plaqueEv (a, cor u)) ⁻¹' interior (T i) →
        P.plaqueEv (a, z) ∈ W i := fun a ha z u hu i hi => by
    rw [plaqueEv_add P a (cor u) z]
    exact hmi i _ (h𝒢 a ha).1 _ (interior_subset hi) _ ((hsm a ha _ hu).trans (hle.2 i))
  -- the index: the first patches of all corners
  obtain ⟨code, hcode⟩ := exists_injective_nat ((Fin q → Fin (M + 1)) → ℕ)
  let fc : P.𝒜 → (Fin q → Fin (M + 1)) → ℕ := fun a u =>
    Sat7DiscMsg.firstCode (fun i => (fun a => P.plaqueEv (a, cor u)) ⁻¹' interior (T i))
      (fun _ _ => ((0 : ℤ), 0)) a
  have hfc : Measurable fc := measurable_pi_iff.2 fun u =>
    Sat7DiscMsg.measurable_firstCode (fun i => (P.measurable_plaqueEv.comp
      (measurable_id.prodMk measurable_const))
        isOpen_interior.measurableSet) fun _ => measurable_const
  refine ⟨δ, hδ0, fun a => code (fc a), (Measurable.of_discrete (f := code)).comp hfc, ?_,
    fun a ha a' ha' he z hz z' hzz => ?_⟩
  · have hfin : {v : (Fin q → Fin (M + 1)) → ℕ | ∀ u, v u ≤ Sat13Com.firstBd n}.Finite :=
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

end Index

/-! ## Cubes over a compact set -/

section Cubes

variable {G : Cover (g := g) (κ := κ) μ} {𝒱 : Type} [MeasurableSpace 𝒱] {q : ℕ}

/-- the whole cubes of a reading with almost all points in `Kb` -/
def cubK (R : CubeRead G 𝒱 q) (Kb : Set G.Mt) : Set 𝒱 :=
  {v | v ∈ R.full ∧ volume {z | z ∈ Ib q ∧ R.ev (v, z) ∉ Kb} = 0}

lemma measurableSet_cubK (R : CubeRead G 𝒱 q) {Kb : Set G.Mt} (hK : MeasurableSet Kb) :
    MeasurableSet (cubK R Kb) := by
  have hm : MeasurableSet {y : 𝒱 × (Fin q → ℝ) | y.2 ∈ Ib q ∧ R.ev (y.1, y.2) ∉ Kb} :=
    (measurable_snd measurableSet_Ib).inter (R.hev hK.compl)
  exact R.measurableSet_full.inter
    (measurable_measure_prodMk_left hm (measurableSet_singleton 0))

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **enlarged cubes of small side over a compact set of regular points lie in one compact set of
regular points** (tex 2943–2955, 4279) -/
theorem exists_side_cube_E (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) {C : Set I.G.Mt}
    (hC : IsCompact C) (hCf : C ⊆ interior (fdom I.G)) {D : AtlasData I.G lab Wst p}
    (E : EnlIn D) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (L : ℝ) (hL : 0 < L), L ≤ L₀ → ∀ q ∈ C, I.G.comp q ∈ I.G.completeC →
        ((cubeReadE (E.side L hL)).r q).1 ∈ cubK (cubeReadE (E.side L hL)) Kb := by
  obtain ⟨Kb, hKb, hKb1, hKb2⟩ := exists_compact_between hC isOpen_interior hCf
  obtain ⟨δ, hδ, hmar⟩ := exists_margin_sub I.G I7.continuous_Φ hC isOpen_interior hKb1
  obtain ⟨c, hcι⟩ := hι _ hC
  have hd : 0 < |c| * (p + 1 : ℕ) + 1 := by positivity
  refine ⟨Kb, hKb, hKb2, δ / (|c| * (p + 1 : ℕ) + 1), div_pos hδ hd, fun L hL hLL q hx hq => ?_⟩
  have hcL : EnlIn.cmpL (D := D) ((E.side L hL).rd q).1 = I.G.comp q :=
    cmpDec_cmpCode I.G D.hstd D.b₀ _
  have key : ∀ z ∈ Ib (p + 1), (cubeReadE (E.side L hL)).ev (((E.side L hL).rd q).1, z) ∈ Kb :=
      fun z hz => by
    have h1 : D.wq q + sh (E.frE q) L (z - zf (E.frE q) L (D.wq q)) =
        w0f (E.frE q) L (D.wq q) + sh (E.frE q) L z := by
      rw [sh_sub]
      linear_combination (exp := 1) -(w0f_add_sh (E.frE q) L (D.wq q))
    show I.G.Φ (cmpDec I.G D.hstd D.b₀ (cmpCode I.G D.hstd (I.G.comp q)))
      (w0f (E.frE q) L (D.wq q) + sh (E.frE q) L z) ∈ _
    rw [← h1, cmpDec_cmpCode]
    refine interior_subset (hmar _ hq _ (by rw [EnlIn.Φ_wq D hq]; exact hx) _ ?_)
    have h4 := hcι _ hx hq (sh (E.frE q) L (z - zf (E.frE q) L (D.wq q)))
    have h5 : ‖sh (E.frE q) L (z - zf (E.frE q) L (D.wq q))‖ ≤ L * (p + 1 : ℕ) :=
      EnlIn.norm_sh_le (EnlIn.norm_frPlus_le (D.F.orth _ _) _) hL.le
        (abs_sub_le_one' hz (zf_mem _))
    have h6 : L * (|c| * (p + 1 : ℕ) + 1) ≤ δ := (le_div_iff₀ hd).1 hLL
    calc _ ≤ c * ‖sh (E.frE q) L (z - zf (E.frE q) L (D.wq q))‖ := h4
      _ ≤ |c| * (L * (p + 1 : ℕ)) := mul_le_mul (le_abs_self c) h5 (norm_nonneg _) (abs_nonneg _)
      _ ≤ δ := by nlinarith
  have he : {z | z ∈ Ib (p + 1) ∧ (cubeReadE (E.side L hL)).ev (((E.side L hL).rd q).1, z) ∉
      fdom I.G} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (interior_subset (hKb2 (key z hz.1)))
  have he' : {z | z ∈ Ib (p + 1) ∧ (cubeReadE (E.side L hL)).ev (((E.side L hL).rd q).1, z) ∉
      Kb} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (key z hz.1)
  refine ⟨⟨by show EnlIn.cmpL (D := D) ((E.side L hL).rd q).1 ∈ _; rw [hcL]; exact hq, ?_⟩, ?_⟩
  · exact (congrArg volume he).trans measure_empty
  · exact (congrArg volume he').trans measure_empty

end Cubes

/-! ## The patches -/

section Patches

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {GD : GeomData I} {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {hp1 : p + 1 ≤ I.G.V.dV - 1}
  {Lq : ℝ} {hLq : 0 < Lq}

lemma Lsec_atlE {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq) (t : Fin (p + 1) → ℝ) :
    (atlE D Wf GD Pc hlq Bq hp1 hLq).Lsec (trL (I := I) v) t = sh v.2.2.1 Lq t := by
  rw [← ME_mulVec]
  show (extM (ME Lq) (GsE D Wf Pc hlq Bq) (true, v, 0, 0)).mulVecLin t = _
  simp [extM, hv]

/-- **the enlarged cubes are parametrized with constants** (tex 2937–2945, 4279) -/
theorem rowX_bounds_E (hιs : Sat11Mix.SecIso I.G) {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq)
    (z z' : Fin (p + 1) → ℝ) :
    Lq / (I.G.V.dV + 1) * dist z z' ≤
        ‖rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) z -
          rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) z'‖ ∧
      ‖rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) z -
          rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) z'‖ ≤
        Lq * ((p + 1 : ℕ) + 1) * dist z z' := by
  have hc : cmpL (D := D) v ∈ I.G.completeC := hv.1
  have e : rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) z -
      rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) z' =
      I.G.secι (cmpL (D := D) v) (sh v.2.2.1 Lq (z - z')) := by
    have h1 : ∀ z, rowX (atlE D Wf GD Pc hlq Bq hp1 hLq) (trL (I := I) v) z =
        I.G.secX (cmpL (D := D) v) + I.G.secι (cmpL (D := D) v) (v.2.1 + sh v.2.2.1 Lq z) :=
      fun z => by
        rw [← ME_mulVec]
        have h2 := ev_ext (D := D) (hq := hp1) (hcm := (measurable_cmpDec I.G D.hstd D.b₀).comp
          measurable_fst) (hw := measurable_snd.fst) (hM := measurable_ME Lq)
          (hGs := measurableSet_GsE D Wf GD Pc hlq Bq) (hinj := fun _ h => ME_inj hLq h) hv z
        have h3 : (atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v, z) = _ := h2
        show (I.G.dev _).1 = _
        rw [h3]
        show (I.G.dev (I.G.Φ (cmpL (D := D) v) _)).1 = _
        rw [(I.G.sec_spec hc).2.2.2]
    rw [h1, h1, sh_sub, map_sub (I.G.secι _), map_add, map_add]
    abel
  have hn : nsq (I.G.secι (cmpL (D := D) v) (sh v.2.2.1 Lq (z - z'))) = Lq ^ 2 * nsq (z - z') := by
    show _ ⬝ᵥ _ = _
    rw [hιs _ hc, sh, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq]
    congr 1
    rw [sum_dotProduct]
    show _ = ∑ k, (z - z') k * (z - z') k
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single k]
    · rw [smul_dotProduct, dotProduct_smul, GsE_orth hv k k]
      simp
    · intro l _ hl
      rw [smul_dotProduct, dotProduct_smul, GsE_orth hv k l]
      simp [hl.symm]
    · exact fun h => absurd (Finset.mem_univ k) h
  rw [e, dist_eq_norm]
  set u := I.G.secι (cmpL (D := D) v) (sh v.2.2.1 Lq (z - z')) with hu
  have hdV : (0 : ℝ) ≤ I.G.V.dV := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (p + 1 : ℕ) := Nat.cast_nonneg _
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 := nsq_le_norm_sq u
    have h2 := norm_sq_le_nsq (z - z')
    rw [hn] at h1
    calc (Lq * ‖z - z'‖) ^ 2 = Lq ^ 2 * ‖z - z'‖ ^ 2 := by ring
      _ ≤ Lq ^ 2 * nsq (z - z') := by gcongr
      _ ≤ I.G.V.dV * ‖u‖ ^ 2 := h1
      _ ≤ (I.G.V.dV + 1) ^ 2 * ‖u‖ ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h1 := norm_sq_le_nsq u
    have h2 := nsq_le_norm_sq (z - z')
    rw [hn] at h1
    calc ‖u‖ ^ 2 ≤ Lq ^ 2 * nsq (z - z') := h1
      _ ≤ Lq ^ 2 * ((p + 1 : ℕ) * ‖z - z'‖ ^ 2) := by gcongr
      _ ≤ Lq ^ 2 * (((p + 1 : ℕ) + 1) ^ 2 * ‖z - z'‖ ^ 2) := by gcongr; nlinarith
      _ = _ := by ring

/-- the closed cube of a genuine label over `Kb` lies over `Kb` -/
theorem mem_closed_cube_E (I7 : Sec7Inputs I.G) {Kb : Set I.G.Mt} (hKb : IsClosed Kb)
    {v : ELab I p} (hv : v ∈ GsE D Wf Pc hlq Bq)
    (h : v ∈ cubK (RdE D GD D.hlab Pc hlq Bq hLq) Kb) :
    ∀ z ∈ Icc (0 : Fin (p + 1) → ℝ) 1,
      (atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v, z) ∈ Kb := by
  have hc : (atlE D Wf GD Pc hlq Bq hp1 hLq).cmp (trL (I := I) v) ∈ I.G.completeC :=
    cmpl_atlE.2 hv
  have hct : Continuous fun z : Fin (p + 1) → ℝ =>
      (atlE D Wf GD Pc hlq Bq hp1 hLq).w₀ (trL (I := I) v) +
        (atlE D Wf GD Pc hlq Bq hp1 hLq).Lsec (trL (I := I) v) z :=
    continuous_const.add (LinearMap.continuous_of_finiteDimensional
      ((atlE D Wf GD Pc hlq Bq hp1 hLq).Lsec (trL (I := I) v)))
  refine mem_of_ae_cube (f := fun z => (atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv
    (trL (I := I) v, z)) ((I7.continuous_Φ _ hc).comp hct) hKb ?_
  have e : {z | z ∈ Ib (p + 1) ∧ (atlE D Wf GD Pc hlq Bq hp1 hLq).plaqueEv (trL (I := I) v, z) ∉
      Kb} = {z | z ∈ Ib (p + 1) ∧ (RdE D GD D.hlab Pc hlq Bq hLq).ev (v, z) ∉ Kb} := by
    ext z
    have h1 := ev_atlE (GD := GD) (hp1 := hp1) (hLq := hLq) (hlab := D.hlab) hv z
    exact ⟨fun h2 => ⟨h2.1, by rw [← h1]; exact h2.2⟩, fun h2 => ⟨h2.1, by rw [h1]; exact h2.2⟩⟩
  rw [e]; exact h.2

/-- **The patches of Lemma 8.5 for the enlarged cubes** (C, constructed; tex 2943–2957, 3101, 4279).
Order: the side `L_q` and `Kb`; the margin `ρ` of the sheets, the constants `c₁, C₂` and `δ₀`; the
margin `δ ≤ δ₀` of the cube coordinates; the size `r`; the patches `B` -/
theorem exists_patch85_E (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (GD : GeomData I) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (hp1 : p + 1 ≤ I.G.V.dV - 1)
    {Lq : ℝ} (hLq : 0 < Lq) {Kb : Set I.G.Mt} (hKb : IsCompact Kb) :
    ∃ ρ > 0, ∃ δ₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, ∀ δ ≤ δ₀, ∀ r > 0,
      ∃ (Kp : ℕ) (B : Fin Kp → Set (ELab I p)), (∀ i, MeasurableSet (B i)) ∧ ⋃ i, B i = univ ∧
        ∀ i, ∀ v ∈ B i ∩ cubK (RdE D GD D.hlab Pc hlq Bq hLq) Kb ∩ GsE D Wf Pc hlq Bq,
          ∀ v' ∈ B i ∩ cubK (RdE D GD D.hlab Pc hlq Bq hLq) Kb ∩ GsE D Wf Pc hlq Bq,
          PairBd (atlE D Wf GD Pc hlq Bq hp1 hLq) Kb ρ r δ c₁ C₂ (trL (I := I) v)
            (trL (I := I) v') := by
  classical
  set P := atlE D Wf GD Pc hlq Bq hp1 hLq with hP
  set 𝒢 : Set P.𝒜 := trL (I := I) ''
    (cubK (RdE D GD D.hlab Pc hlq Bq hLq) Kb ∩ GsE D Wf Pc hlq Bq) with h𝒢
  have hG : ∀ a ∈ 𝒢, P.cmp a ∈ I.G.completeC ∧
      ∀ z ∈ Icc (0 : Fin (p + 1) → ℝ) 1, P.plaqueEv (a, z) ∈ Kb := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨cmpl_atlE.2 hv.2, mem_closed_cube_E I7 hKb.isClosed hv.2 hv.1⟩
  have hLs : ∀ a ∈ 𝒢, ∀ t, ‖P.Lsec a t‖ ≤ Lq * (p + 1 : ℕ) * ‖t‖ := by
    rintro _ ⟨v, hv, rfl⟩ t
    show ‖(atlE D Wf GD Pc hlq Bq hp1 hLq).Lsec (trL (I := I) v) t‖ ≤ _
    rw [Lsec_atlE hv.2]
    have h1 : ∀ k, ‖v.2.2.1 k‖ ≤ 1 := norm_le_one_of_orth (GsE_orth hv.2)
    rw [sh, norm_smul, Real.norm_of_nonneg hLq.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hLq.le
    calc ‖∑ k, t k • v.2.2.1 k‖ ≤ ∑ k, ‖t k • v.2.2.1 k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (p + 1), ‖t‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (h1 k)).trans (norm_le_pi_norm t k)
      _ = _ := by simp
  have hCL : (0 : ℝ) ≤ Lq * (p + 1 : ℕ) := by positivity
  obtain ⟨ρ, hρ, hp⟩ := exists_patches I.G hKb
  obtain ⟨n₁, W₁, hW₁, hKW₁, hWs₁⟩ := hp 1 one_pos
  obtain ⟨δ₀, hδ₀, idx₁, hm₁, hf₁, hi₁⟩ := exists_lab_index_atl I7 hι P hKb hG hCL hLs hW₁ hKW₁
  refine ⟨ρ, hρ, δ₀, hδ₀, Lq / (I.G.V.dV + 1), div_pos hLq (by positivity),
    Lq * ((p + 1 : ℕ) + 1), mul_pos hLq (by positivity), fun δ hδ r hr => ?_⟩
  obtain ⟨n₂, W₂, hW₂, hKW₂, hWs₂⟩ := hp r hr
  obtain ⟨δ₂, hδ₂, idx₂, hm₂, hf₂, hi₂⟩ := exists_lab_index_atl I7 hι P hKb hG hCL hLs hW₂ hKW₂
  let ix : ELab I p → ℕ × ℕ := fun v => (idx₁ (trL (I := I) v), idx₂ (trL (I := I) v))
  have hix : Measurable ix := (hm₁.comp measurable_trL).prodMk (hm₂.comp measurable_trL)
  have hfin : (range ix).Finite :=
    (hf₁.prod hf₂).subset (by rintro _ ⟨a, rfl⟩; exact ⟨mem_range_self _, mem_range_self _⟩)
  set F := hfin.toFinset with hF
  refine ⟨F.card, fun i => ix ⁻¹' {((F.equivFin.symm i : F) : ℕ × ℕ)},
    fun i => hix (measurableSet_singleton _), eq_univ_of_forall fun a => ?_,
    fun i v hv v' hv' => ?_⟩
  · have h1 : ix a ∈ F := hfin.mem_toFinset.2 (mem_range_self a)
    exact mem_iUnion.2 ⟨F.equivFin ⟨_, h1⟩, by simp⟩
  · have he : ix v = ix v' := (show _ = _ from hv.1.1).trans (show _ = _ from hv'.1.1).symm
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    have ha : trL (I := I) v ∈ 𝒢 := mem_image_of_mem _ ⟨hv.1.2, hv.2⟩
    have ha' : trL (I := I) v' ∈ 𝒢 := mem_image_of_mem _ ⟨hv'.1.2, hv'.2⟩
    exact {
      cmpl := (hG _ ha).1
      cmpl' := (hG _ ha').1
      mem := (hG _ ha).2
      near := fun z hz => by
        obtain ⟨i, h1, h2⟩ := hi₂ _ ha _ ha' he₂ z hz z (by rw [dist_self]; exact hδ₂.le)
        exact hWs₂ i _ h1 _ h2
      sheet := fun z hz z' hzz => by
        obtain ⟨i, h1, h2⟩ := hi₁ _ ha _ ha' he₁ z hz z' (hzz.trans hδ)
        exact ⟨1, hWs₁ i _ h1 _ h2⟩
      lo := fun z z' => (rowX_bounds_E hιs hv.2 z z').1
      lo' := fun z z' => (rowX_bounds_E hιs hv'.2 z z').1
      up' := fun z z' => (rowX_bounds_E hιs hv'.2 z z').2 }

end Patches

end Sat16Com
end RationalBilliards
