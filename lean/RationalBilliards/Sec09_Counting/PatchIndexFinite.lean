/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedCubesInBoxes
import RationalBilliards.Sec09_Counting.ReturnMatrixContinuation
import RationalBilliards.Sec09_Counting.SourcePatchInMessage
import RationalBilliards.Sec08_Matching.RetainedRegularPoints

/-!
# The patch index in the message takes finitely many values

`Sat13Com.exists_pidx_fin`: the source patch is determined by a Borel index with finitely many
values, as the count of the next messages needs it (tex 3600–3602, 3903–3911, 3929).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat13Com

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 Sat10Inc GeomAtlas
  GeomPatches GeomCharts Sat11Com

/-- a bound of the codes of the first patch with the trivial datum -/
def firstBd (n : ℕ) : ℕ := ∑ i : Fin n, (Encodable.encode ((i : ℕ), (0 : ℤ), 0) + 1)

lemma firstCode_le {X : Type} {n : ℕ} (H : Fin n → Set X) (a : X) :
    Sat7DiscMsg.firstCode H (fun _ _ => ((0 : ℤ), 0)) a ≤ firstBd n := by
  unfold Sat7DiscMsg.firstCode firstBd
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
/-- **the source patch is determined by a Borel index with finitely many values of the plaque
label and the coarse first-row cell** (the finiteness: "finite patches") (tex 2943–2950,
3600–3602). `K` compact, `W` a finite open cover of `K`; the atlas is given, with any side of the
cubes, before `K`: only the mesh `δ` of the first-row cell depends on `K`
(`ChartRestStage.CodeIn.δ`, chosen after the retained set) -/
theorem exists_pidx_fin (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (D : AtlasData I.G lab Wst p)
    {K : Set I.G.Mt} (hK : IsCompact K) {n : ℕ} {W : Fin n → Set I.G.Mt} (hW : ∀ i, IsOpen (W i))
    (hKW : K ⊆ ⋃ i, W i) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ pidx : Code I.G → ℕ, Measurable pidx ∧
      (Set.range pidx).Finite ∧ ∀ q ∈ K, ∀ q' ∈ K,
      I.G.comp q ∈ I.G.completeC → I.G.comp q' ∈ I.G.completeC →
        pidx (D.codeOf q) = pidx (D.codeOf q') →
          ChartRestStage.cellZ δ (D.zq q) = ChartRestStage.cellZ δ (D.zq q') →
            ∃ i, q ∈ W i ∧ q' ∈ W i := by
  classical
  obtain ⟨T, hT, hTW, hKT⟩ := exists_shrink hK hW hKW
  -- the margins
  obtain ⟨δ₀, hδ₀, hm₀⟩ := exists_margin_sub I.G I7.continuous_Φ hK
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
  obtain ⟨c, hcι⟩ := hι _ hK
  have hd : 0 < |c| * p + 1 := by positivity
  set δ := min 1 (δ' / (|c| * p + 1) / D.L) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (div_pos hδ' hd) D.hL)
  have hδL : D.L * δ * (|c| * p + 1) ≤ δ' := by
    have h1 : δ ≤ δ' / (|c| * p + 1) / D.L := min_le_right _ _
    rw [le_div_iff₀ D.hL, le_div_iff₀ hd] at h1
    calc _ = δ * D.L * (|c| * p + 1) := by ring
      _ ≤ δ' := h1
  have hsm : ∀ q ∈ K, I.G.comp q ∈ I.G.completeC → ∀ t : Fin p → ℝ, (∀ k, |t k| ≤ δ) →
      ‖I.G.secι (I.G.comp q) (sh (D.frq q) D.L t)‖ ≤ δ' := fun q hq hqc t ht => by
    have e : sh (D.frq q) D.L t = sh (D.frq q) (D.L * δ) (fun k => t k / δ) := by
      simp only [sh, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      field_simp
    have h1 := hcι _ hq hqc (sh (D.frq q) D.L t)
    have h2 : ‖sh (D.frq q) D.L t‖ ≤ D.L * δ * p := by
      rw [e]
      refine EnlIn.norm_sh_le (norm_le_one_of_orth (D.F.orth (lab (I.G.pr q)) (I.G.comp q)))
        (mul_pos D.hL hδ0).le fun k => ?_
      rw [abs_div, abs_of_pos hδ0]
      exact (div_le_one hδ0).2 (ht k)
    have h0 : 0 < D.L * δ := mul_pos D.hL hδ0
    calc _ ≤ c * ‖sh (D.frq q) D.L t‖ := h1
      _ ≤ |c| * (D.L * δ * p) := mul_le_mul (le_abs_self c) h2 (norm_nonneg _) (abs_nonneg _)
      _ ≤ δ' := by nlinarith
  -- the finitely many corners
  set M : ℕ := ⌈1 / δ⌉₊ with hM
  let cor : (Fin p → Fin (M + 1)) → Fin p → ℝ := fun u k => (u k : ℕ) * δ
  have hcor : ∀ q : I.G.Mt, ∀ q' : I.G.Mt,
      ChartRestStage.cellZ δ (D.zq q) = ChartRestStage.cellZ δ (D.zq q') →
      ∃ u, (∀ k, |cor u k - D.zq q k| ≤ δ) ∧ ∀ k, |cor u k - D.zq q' k| ≤ δ := by
    intro q q' he
    have hfl : ∀ q : I.G.Mt, ∀ k, |(⌊D.zq q k / δ⌋₊ : ℝ) * δ - D.zq q k| ≤ δ := fun q k => by
      have h0 : 0 ≤ D.zq q k / δ := div_nonneg (D.zq_mem q k).1 hδ0.le
      have h1 := Nat.floor_le h0
      have h2 := Nat.lt_floor_add_one (D.zq q k / δ)
      rw [le_div_iff₀ hδ0] at h1
      rw [div_lt_iff₀ hδ0] at h2
      rw [abs_le]; constructor <;> nlinarith
    refine ⟨fun k => ⟨⌊D.zq q k / δ⌋₊, ?_⟩, fun k => hfl q k, fun k => ?_⟩
    · refine Nat.lt_succ_of_le ((Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _))
      exact div_le_div_of_nonneg_right (D.zq_mem q k).2.le hδ0.le
    · have h1 : ⌊D.zq q k / δ⌋ = ⌊D.zq q' k / δ⌋ := congrFun he k
      have h2 : ⌊D.zq q k / δ⌋₊ = ⌊D.zq q' k / δ⌋₊ := by
        rw [← Int.floor_toNat, ← Int.floor_toNat, h1]
      show |((⌊D.zq q k / δ⌋₊ : ℕ) : ℝ) * δ - D.zq q' k| ≤ δ
      rw [h2]; exact hfl q' k
  -- a corner near the point is in one of the interiors, and conversely
  have h1 : ∀ q ∈ K, I.G.comp q ∈ I.G.completeC → ∀ u, (∀ k, |cor u k - D.zq q k| ≤ δ) →
      ∃ i, D.codeOf q ∈ plqPt D (cor u) ⁻¹' interior (T i) := fun q hq hqc u hu => by
    have h2 := hm₀ _ hqc (D.wq q) (by rw [EnlIn.Φ_wq D hqc]; exact hq)
      (sh (D.frq q) D.L (cor u - D.zq q)) ((hsm q hq hqc _ hu).trans hle.1)
    rw [← plqPt_codeOf D hqc] at h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exact ⟨i, hi⟩
  have h4 : ∀ q ∈ K, I.G.comp q ∈ I.G.completeC → ∀ u, (∀ k, |cor u k - D.zq q k| ≤ δ) → ∀ i,
      D.codeOf q ∈ plqPt D (cor u) ⁻¹' interior (T i) → q ∈ W i := fun q hq hqc u hu i hi => by
    have h5 := hmi i _ hqc _ (by rw [← plqPt_codeOf D hqc]; exact interior_subset hi)
      (sh (D.frq q) D.L (D.zq q - cor u)) ((hsm q hq hqc _ fun k => by
        rw [Pi.sub_apply, abs_sub_comm]; exact hu k).trans (hle.2 i))
    have h6 : D.wq q + sh (D.frq q) D.L (cor u - D.zq q) + sh (D.frq q) D.L (D.zq q - cor u) =
        D.wq q := by
      rw [sh_sub, sh_sub]; abel
    rwa [h6, EnlIn.Φ_wq D hqc] at h5
  -- the index: the first patches of all corners
  obtain ⟨code, hcode⟩ := exists_injective_nat ((Fin p → Fin (M + 1)) → ℕ)
  let fc : Code I.G → (Fin p → Fin (M + 1)) → ℕ := fun a u =>
    Sat7DiscMsg.firstCode (fun i => plqPt D (cor u) ⁻¹' interior (T i))
      (fun _ _ => ((0 : ℤ), 0)) a
  have hfc : Measurable fc := measurable_pi_iff.2 fun u =>
    Sat7DiscMsg.measurable_firstCode (fun i => measurable_plqPt D (cor u)
      isOpen_interior.measurableSet) fun _ => measurable_const
  refine ⟨δ, hδ0, fun a => code (fc a), (Measurable.of_discrete (f := code)).comp hfc, ?_,
    fun q hq q' hq' hqc hqc' he hz => ?_⟩
  · have hfin : {v : (Fin p → Fin (M + 1)) → ℕ | ∀ u, v u ≤ firstBd n}.Finite :=
      (Set.Finite.pi' fun _ => Set.finite_Iic (firstBd n)).subset fun v hv u => hv u
    refine (hfin.image code).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨fc a, fun u => firstCode_le _ a, rfl⟩
  · obtain ⟨u, hu, hu'⟩ := hcor q q' hz
    have he' := congrFun (hcode he) u
    obtain ⟨i, hi, hi'⟩ := common_of_firstCode _ (h1 q hq hqc u hu) he' (h1 q' hq' hqc' u hu')
    exact ⟨i, h4 q hq hqc u hu i hi, h4 q' hq' hqc' u hu' i hi'⟩

/-- **All constants of the chart norms and of the continuation from an admissible set over regular
points** (tex 2943–2955, 3721–3723, 3763–3771). Order: the atlas, `Kr`, then `C, ρ, r, a, δ` and
the patch index `pidx` of the message, then `K` and everything else -/
theorem exists_gridConst_fin {I : StratumInputs 𝔐 μ} (hlb : SysLB 𝔐 μ) (I7 : Sec7Inputs I.G)
    (hι : SecIotaBdd I.G) {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : AtlasData I.G lab Wst p) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : RetReg (atl D Wf) Kr) :
    ∃ (C₀ : Set (unitAreaLocus A)) (C ρ r a δ : ℝ) (pidx : Code I.G → ℕ),
      TransBd I.G (I.G.sec '' C₀) C ∧ 0 < r ∧ 0 < a ∧ 0 < δ ∧ Measurable pidx ∧
      (Set.range pidx).Finite ∧
      ContBd I.G (I.G.sec '' C₀) ρ r a ∧
      (∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
          SL2.aSL (-(j : ℝ)) • ω ∈ C₀) ∧
      ∀ (j : ℕ) (ω ω' : unitAreaLocus A),
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω' ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr → PlaqueAtlasT.earlyPt (atl D Wf) j ω' ∈ Kr →
        pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 =
          pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1.2 →
        ChartRestStage.cellZ δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 =
          ChartRestStage.cellZ δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω').2 →
        SameSheet I.G ρ r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))
          (I.G.sec (SL2.aSL (-(j : ℝ)) • ω')) := by
  obtain ⟨C₀, hC₀, hL, hLf, hb⟩ := hKr.base
  obtain ⟨C, hC, hT⟩ := exists_transport hlb I.G I.shear hL
  have hT' : TransBd I.G (I.G.sec '' C₀) C :=
    ⟨hC, fun t ht z hz γ hγ v => hT t ht z hz γ (Or.inl hγ) v⟩
  obtain ⟨ρ, hρ, hp⟩ := exists_patches I.G hL
  obtain ⟨r, hr, a, ha, hcb⟩ := exists_contBd hL hLf hT' hρ
  obtain ⟨n, W, hW, hLW, hWs⟩ := hp r hr
  obtain ⟨δ, hδ, pidx, hpm, hpf, hpi⟩ := exists_pidx_fin I7 hι D hL hW hLW
  exact ⟨C₀, C, ρ, r, a, δ, pidx, hT', hr, ha, hδ, hpm, hpf, hcb, hb,
    fun j ω ω' h h' hk hk' he hz =>
    hmsg_of_pidx D Wf hWs hpi h h' (hb j ω h hk) (hb j ω' h' hk') he hz⟩

end Sat13Com
end RationalBilliards
