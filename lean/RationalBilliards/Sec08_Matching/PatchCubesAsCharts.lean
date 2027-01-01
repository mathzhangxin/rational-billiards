/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePatches
import RationalBilliards.Sec09_Counting.AbsoluteLiftsBounded
import RationalBilliards.Sec11_Relative.FirstCubeDirection

/-!
# The cubes of the patches as charts of the length test

Paper, tex 2937–2955, 2963–2972, 3470–3473, 3534–3551.

The chart data of `Sat10Len.PatchTests` (the affine frame of the fine cube of a label, its bounds,
the compact chart and its equicontinuity, the first direction along `y`) for the patches
`Sat14Disc.DiscPatchIn` of a discrete stage, constructed:

* `equi_paths`: over a compact set, a path whose developed image stays within `δ` of its start ends
  within `ε` of its start (uniqueness of continuation, Convention 7.1);
* `ev_toZ`: the point of the fine cube is the point of the global plaque at the global coordinate;
* `exists_cube_bds`: the closed fine cubes of the patches lie in one compact set of the marked
  cover, their frames are bounded with bounded inverse.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Disc

open Sat10Inc Sat11Com ChartRestStage Sat14Disc MixedCase
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StratumSkel PatchCharts StageCodingV3 StageTestsV4

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## Uniqueness of continuation gives equicontinuity -/

/-- **paths with a short developed image are short** over a compact set, for any pseudometric `ds`
whose balls are open (tex 3543–3546 with Convention 7.1) -/
theorem equi_paths (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K)
    {ds : G.Mt → G.Mt → ℝ} (h0 : ∀ q, ds q q = 0) (hc : ∀ q, Continuous fun p => ds p q)
    (hs : ∀ p q, ds p q = ds q p) (ht : ∀ p q r, ds p r ≤ ds p q + ds q r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c : Icc (0 : ℝ) 1 → G.Mt, Continuous c → c ⟨0, by simp⟩ ∈ K →
      (∀ s, dist (dH G (c s)) (dH G (c ⟨0, by simp⟩)) < δ) →
        ds (c ⟨0, by simp⟩) (c ⟨1, by simp⟩) < ε := by
  classical
  have h := fun q : G.Mt => exists_sheet_at G (V := {p | ds p q < ε / 2})
    (isOpen_lt (hc q) continuous_const) (q₀ := q) (by simp [h0, hε])
  choose N hN hqN δ hδ σ hσ hσ' using h
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover N fun q _ => (hN q).mem_nhds (hqN q)
  obtain ⟨ρ, hρ, hρT⟩ : ∃ ρ > 0, ∀ q ∈ T, ρ ≤ δ q := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · exact ⟨1, one_pos, fun q hq => by simp [hTe] at hq⟩
    · exact ⟨T.inf' hTne δ, (Finset.lt_inf'_iff _).2 fun q _ => hδ q,
        fun q hq => Finset.inf'_le _ hq⟩
  refine ⟨ρ, hρ, fun c hcc hc0 hcs => ?_⟩
  obtain ⟨q, hq, hcq⟩ := mem_iUnion₂.1 (hT hc0)
  obtain ⟨s1, s2, s3⟩ := hσ q _ hcq
  have hb : ∀ s, dH G (c s) ∈ ball (dH G (c ⟨0, by simp⟩)) (δ q) := fun s =>
    (hcs s).trans_le (hρT q hq)
  have hcc' : Continuous fun s => σ q (dH G (c s)) :=
    s1.comp_continuous ((dH_local G).continuous.comp hcc) hb
  have he := lift_unique G hcc hcc' (fun s => (s3 _ (hb s)).symm) (hσ' q _ hcq).symm
  have h1 : ds (c ⟨0, by simp⟩) q < ε / 2 := by
    have := s2 (hb ⟨0, by simp⟩)
    rw [← congrFun he ⟨0, by simp⟩] at this; exact this
  have h2 : ds (c ⟨1, by simp⟩) q < ε / 2 := by
    have := s2 (hb ⟨1, by simp⟩)
    rw [← congrFun he ⟨1, by simp⟩] at this; exact this
  have h3 := ht (c ⟨0, by simp⟩) q (c ⟨1, by simp⟩)
  rw [hs q] at h3
  linarith

/-! ## Fine cubes inside the global plaques -/

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (n : ℕ)

/-- the label of a hit in the fine cubes and in the global ones -/
lemma label_hit (j : ℕ) {ω : unitAreaLocus A} (h : ω ∈ goodAt I.G j) :
    (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1 =
        (j, (sub D n).codeOf (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))) ∧
      glT D Wf n (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1 =
        (j, D.codeOf (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))) := by
  set q := I.G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  have h1 : (atl (sub D n) Wf).earlyPt j ω = ((sub D n).codeOf q, (sub D n).zq q) := by
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]
    exact (sub D n).rd_of_complete h.2
  have h2 : (atl D Wf).earlyPt j ω = (D.codeOf q, D.zq q) := by
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]
    exact D.rd_of_complete h.2
  refine ⟨congrArg (fun x : Code I.G × (Fin p → ℝ) => ((j, x.1) : ℕ × Code I.G)) h1, ?_⟩
  rw [glT_earlyPt D Wf n j h]
  exact congrArg (fun x : Code I.G × (Fin p → ℝ) => ((j, x.1) : ℕ × Code I.G)) h2

/-- **the point of the fine cube is the point of the global plaque at the global coordinate** (tex
2943–2950) -/
theorem ev_toZ (j : ℕ) {ω : unitAreaLocus A} (h : ω ∈ goodAt I.G j) (z : Fin p → ℝ) :
    (atl D Wf).plaqueEv ((glT D Wf n (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1).2,
        toZ D Wf n (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1 z) =
      (atl (sub D n) Wf).plaqueEv ((PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1.2, z) := by
  obtain ⟨e1, e2⟩ := label_hit D Wf n j h
  have e3 := toZ_earlyPt D Wf n j h
  set q := I.G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  have h2 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 = D.zq q := by
    have : (atl D Wf).earlyPt j ω = (D.codeOf q, D.zq q) := by
      simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]
      exact D.rd_of_complete h.2
    exact congrArg (fun x : Code I.G × (Fin p → ℝ) => x.2) this
  have h1 : (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).2 = (sub D n).zq q := by
    have : (atl (sub D n) Wf).earlyPt j ω = ((sub D n).codeOf q, (sub D n).zq q) := by
      simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]
      exact (sub D n).rd_of_complete h.2
    exact congrArg (fun x : Code I.G × (Fin p → ℝ) => x.2) this
  rw [e1, h1, h2] at e3
  rw [e2, e1]
  show I.G.Φ (D.cmpOf (D.codeOf q)) (D.w0q q + D.Lsec (D.codeOf q)
      (toZ D Wf n (j, (sub D n).codeOf q) z)) =
    I.G.Φ ((sub D n).cmpOf ((sub D n).codeOf q)) ((sub D n).w0q q +
      (sub D n).Lsec ((sub D n).codeOf q) z)
  rw [D.cmpOf_codeOf, (sub D n).cmpOf_codeOf]
  congr 1
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have hs : (sub D n).L = D.L / ((n + 1 : ℕ) : ℝ) := rfl
  have hf : (sub D n).frm ((sub D n).codeOf q) = D.frq q := (sub D n).frm_codeOf h.2
  have hd : ∀ z' : Fin p → ℝ, D.Lsec (D.codeOf q) (toZ D Wf n (j, (sub D n).codeOf q) z) -
      D.Lsec (D.codeOf q) (toZ D Wf n (j, (sub D n).codeOf q) z') =
        (sub D n).Lsec ((sub D n).codeOf q) (z - z') := fun z' => by
    rw [← map_sub, D.Lsec_apply, (sub D n).Lsec_apply, hf, D.frm_codeOf h.2, hs, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    simp only [Pi.sub_apply, Sat14Disc.toZ]
    field_simp
    ring
  have h5 : D.w0q q + D.Lsec (D.codeOf q) (D.zq q) = D.wq q := by
    rw [D.Lsec_apply, D.frm_codeOf h.2]; exact D.w0q_add
  have h6 : (sub D n).w0q q + (sub D n).Lsec ((sub D n).codeOf q) ((sub D n).zq q) = D.wq q := by
    rw [(sub D n).Lsec_apply, hf]; exact (sub D n).w0q_add
  have h7 : D.Lsec (D.codeOf q) (toZ D Wf n (j, (sub D n).codeOf q) z) -
      D.Lsec (D.codeOf q) (D.zq q) = (sub D n).Lsec ((sub D n).codeOf q) z -
        (sub D n).Lsec ((sub D n).codeOf q) ((sub D n).zq q) := by
    rw [← e3]; exact (hd ((sub D n).zq q)).trans (map_sub _ _ _)
  have h8 : D.Lsec (D.codeOf q) (toZ D Wf n (j, (sub D n).codeOf q) z) =
      D.Lsec (D.codeOf q) (D.zq q) + ((sub D n).Lsec ((sub D n).codeOf q) z -
        (sub D n).Lsec ((sub D n).codeOf q) ((sub D n).zq q)) := by rw [← h7]; abel
  rw [h8, ← add_assoc, h5, ← h6]
  abel

/-! ## The closed cubes of the patches -/

/-- a closed fine cube of a full label whose base points lie over `Cb` lies in the closed set that
contains the marked lifts over `Cb` -/
theorem cube_mem (I7 : Sec7Inputs I.G) {D' : AtlasData I.G lab Wst p} {Cb : Set (unitAreaLocus A)}
    {L : Set I.G.Mt} (hL : IsClosed L) (hsec : ∀ x ∈ Cb, x ∈ μ.support → I.G.sec x ∈ L)
    {a : Code I.G} (ha : a ∈ (cubeReadD D').full)
    (hbox : ∀ z ∈ Icc (0 : Fin p → ℝ) 1, I.G.pr ((atl D' Wf).plaqueEv (a, z)) ∈ Cb) :
    ∀ z ∈ Icc (0 : Fin p → ℝ) 1, (atl D' Wf).plaqueEv (a, z) ∈ L := by
  have hc : D'.cmpOf a ∈ I.G.completeC := ha.1
  have hcont : Continuous fun z : Fin p → ℝ => (atl D' Wf).plaqueEv (a, z) := by
    show Continuous fun z : Fin p → ℝ => I.G.Φ (D'.cmpOf a) (a.2.1 + D'.Lsec a z)
    have hLc : Continuous fun z => D'.Lsec a z := (D'.Lsec a).continuous_of_finiteDimensional
    exact (I7.continuous_Φ _ hc).comp (continuous_const.add hLc)
  have hcl := hL.preimage hcont
  set U : Set (Fin p → ℝ) := Set.pi univ fun _ => Ioo (0 : ℝ) 1 with hU
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub : U ⊆ (fun z : Fin p → ℝ => (atl D' Wf).plaqueEv (a, z)) ⁻¹' L := by
    by_contra hcon
    obtain ⟨z, hz, hzL⟩ := not_subset.1 hcon
    have hO : IsOpen (U ∩ ((fun z : Fin p → ℝ => (atl D' Wf).plaqueEv (a, z)) ⁻¹' L)ᶜ) :=
      hUo.inter hcl.isOpen_compl
    refine (hO.measure_pos volume ⟨z, hz, hzL⟩).ne' (measure_mono_null ?_ ha.2)
    rintro z' ⟨h1, h2⟩
    refine ⟨fun k _ => ⟨(h1 k trivial).1.le, (h1 k trivial).2⟩, fun h3 => h2 ?_⟩
    have h4 : I.G.sec (I.G.pr ((atl D' Wf).plaqueEv (a, z'))) = (atl D' Wf).plaqueEv (a, z') := h3
    show (atl D' Wf).plaqueEv (a, z') ∈ L
    rw [← h4]
    exact hsec _ (hbox z' ⟨fun k => (h1 k trivial).1.le, fun k => (h1 k trivial).2.le⟩)
      (I.G.pr_mem _)
  have h1 : closure U ⊆ (fun z : Fin p → ℝ => (atl D' Wf).plaqueEv (a, z)) ⁻¹' L :=
    closure_minimal hsub hcl
  have h2 : closure U = Icc (0 : Fin p → ℝ) 1 := by
    rw [hU, closure_pi_set]
    simp only [closure_Ioo zero_ne_one]
    rw [← pi_univ_Icc]; rfl
  rwa [h2] at h1

/-- the origin of a fine cube in the cone coordinates of the global label (field `c₀`) -/
noncomputable def cO (a : Lb D Wf n) : Fin (p + 1) → ℝ := Fin.cons 1 (toZ D Wf n a 0)

/-- the directions of a fine cube (field `cw`) -/
noncomputable def cWd {d : ℕ} (hdp : d = p) (i : Fin d) : Fin (p + 1) → ℝ :=
  Fin.cons 0 ((1 / ((n + 1 : ℕ) : ℝ)) • Pi.single (Fin.cast hdp i) 1)

/-- the affine cube is the fine cube in the global coordinates -/
lemma affine_cube {d : ℕ} (hdp : d = p) (a : Lb D Wf n) (t : Fin d → ℝ) :
    cO D Wf n a + ∑ i, t i • cWd n hdp i =
      Fin.cons 1 (toZ D Wf n a fun k => t (Fin.cast hdp.symm k)) := by
  subst hdp
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [cO, cWd, Finset.sum_apply]
  · simp only [cO, cWd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul,
      Sat14Disc.toZ, Pi.zero_apply, zero_div, zero_add, Fin.cast_eq_self]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb.symm]) (by simp)]
    simp only [Pi.single_eq_same, mul_one]
    ring

lemma off_mem (a : Lb D Wf n) (k : Fin p) : off D Wf n a k ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma norm_cO (a : Lb D Wf n) : ‖cO D Wf n a‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [cO]
  · have h := off_mem D Wf n a k
    simp only [cO, Fin.cons_succ, Sat14Disc.toZ, Pi.zero_apply, zero_div, zero_add,
      Real.norm_eq_abs]
    rw [abs_of_nonneg h.1]; exact h.2.le

lemma norm_cWd {d : ℕ} (hdp : d = p) (i : Fin d) : ‖cWd n hdp i‖ ≤ 1 := by
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hn' : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hn
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [cWd]
  · simp only [cWd, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))]
    refine (mul_le_of_le_one_left (abs_nonneg _) hn').trans ?_
    by_cases h : k = Fin.cast hdp i
    · rw [h]; simp
    · rw [Pi.single_eq_of_ne h]; simp

/-! ## Bounds of the frames over a compact set -/

section Label

open Sat15Disc Sat13Disc StageIncV3 Sat14Rel

variable {D Wf}

/-- **the first direction of a cube is `y`** (tex 3551, 2937–2942), for a frame that starts with the
direction of the second row -/
theorem first_dir {a : ℕ × (atl D Wf).𝒜} (ha : (atl D Wf).cmp a.2 ∈ I.G.completeC) (k₀ : Fin p)
    (hF : D.frm a.2 k₀ = (lenY (I := I) (D.cmpOf a.2))⁻¹ • I.G.vy (D.cmpOf a.2)) (s : ℝ) :
    labFrame I.G (atl D Wf) a *ᵥ (Fin.cons 0 (s • Pi.single k₀ 1) : Fin (p + 1) → ℝ) =
      (s * (D.L / lenY (I := I) (D.cmpOf a.2))) • labRow I.G (atl D Wf) a := by
  have hc : D.cmpOf a.2 ∈ I.G.completeC := ha
  have hL0 : ∀ b : Code I.G, D.frm b k₀ = (lenY (I := I) (D.cmpOf b))⁻¹ • I.G.vy (D.cmpOf b) →
      D.Lsec b (Pi.single k₀ 1) = (D.L / lenY (I := I) (D.cmpOf b)) • I.G.vy (D.cmpOf b) := by
    intro b hF
    rw [D.Lsec_apply, Finset.sum_eq_single k₀]
    · rw [Pi.single_eq_same, one_smul, hF, smul_smul, div_eq_mul_inv]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hL := hL0 a.2 hF
  have hy : labRow I.G (atl D Wf) a = I.G.secY (D.cmpOf a.2) := by
    rw [← labRow_eq I.G (atl D Wf) ha 0]
    exact congrArg Prod.snd ((I.G.sec_spec hc).2.2.2 _)
  rw [labFrame_split ha 0]
  simp only [Fin.cons_zero, zero_smul, zero_add, Fin.tail_cons, sub_zero]
  show I.G.secι (D.cmpOf a.2) (D.Lsec a.2 (s • Pi.single k₀ 1)) = _
  rw [map_smul, map_smul, hL, map_smul, I.G.secι_vy hc, smul_smul, hy]

/-- the length of `y` in section coordinates is its length -/
lemma lenY_eq (hι : Sat11Mix.SecIso I.G) {a : ℕ × (atl D Wf).𝒜}
    (ha : (atl D Wf).cmp a.2 ∈ I.G.completeC) :
    lenY (I := I) (D.cmpOf a.2) = eucl (labRow I.G (atl D Wf) a) := by
  have hc : D.cmpOf a.2 ∈ I.G.completeC := ha
  have hy : labRow I.G (atl D Wf) a = I.G.secY (D.cmpOf a.2) := by
    rw [← labRow_eq I.G (atl D Wf) ha 0]
    exact congrArg Prod.snd ((I.G.sec_spec hc).2.2.2 _)
  rw [hy, ← I.G.secι_vy hc, eucl_secι hι hc, lenY, ← eucl_sq, Real.sqrt_sq (eucl_nonneg _)]

/-- the developed image along a plaque moves at a bounded speed -/
theorem plaque_dist {a : ℕ × (atl D Wf).𝒜} (ha : (atl D Wf).cmp a.2 ∈ I.G.completeC) {B₁ : ℝ}
    (hB : ∀ c, eucl (labFrame I.G (atl D Wf) a *ᵥ c) ≤ B₁ * eucl c) (hB0 : 0 ≤ B₁)
    (z z' : Fin p → ℝ) :
    dist (dH I.G ((atl D Wf).plaqueEv (a.2, z))) (dH I.G ((atl D Wf).plaqueEv (a.2, z'))) ≤
      B₁ * eucl (z - z') := by
  rw [Subtype.dist_eq]
  show dist (I.G.dev _) (I.G.dev _) ≤ _
  rw [Prod.dist_eq, labRow_eq I.G (atl D Wf) ha z, labRow_eq I.G (atl D Wf) ha z', dist_self,
    ← labFrame_cons I.G (atl D Wf) ha, ← labFrame_cons I.G (atl D Wf) ha, dist_eq_norm,
    ← mulVec_sub]
  refine max_le ((norm_le_eucl _).trans ((hB _).trans (mul_le_mul_of_nonneg_left ?_ hB0)))
    (mul_nonneg hB0 (eucl_nonneg _))
  have e : (Fin.cons 1 z : Fin (p + 1) → ℝ) - Fin.cons 1 z' = Fin.cons 0 (z - z') := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp
  rw [e]
  exact (eucl_cons_le _).trans (by simp)

variable (D Wf)

/-- **The cubes over a compact set** (tex 2946–2955, 3470–3473, 3534–3551): one bound of the frames
of all cubes of side `s` in the plaques through a compact set `L` of the marked cover, a common
basis constant, bounds of the length of `y`, and a common modulus of continuity of the plaques. -/
theorem exists_cube_bds (hι : Sat11Mix.SecIso I.G) {ds : I.G.Mt → I.G.Mt → ℝ}
    (h0 : ∀ q, ds q q = 0) (hc : ∀ q, Continuous fun p => ds p q)
    (hs : ∀ p q, ds p q = ds q p) (ht : ∀ p q r, ds p r ≤ ds p q + ds q r)
    (I7 : Sec7Inputs I.G) {L : Set I.G.Mt} (hL : IsCompact L) {s : ℝ} (hs0 : 0 < s) :
    ∃ Mc Cb l₁ l₂ : ℝ, 0 < Cb ∧ 0 < l₁ ∧
      (∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℕ × (atl D Wf).𝒜) (z₀ z z' : Fin p → ℝ),
        (atl D Wf).cmp a.2 ∈ I.G.completeC → z₀ ∈ Icc (0 : Fin p → ℝ) 1 →
        (atl D Wf).plaqueEv (a.2, z₀) ∈ L → (atl D Wf).plaqueEv (a.2, z) ∈ L →
        (∀ k, |z k - z' k| ≤ δ) →
          ds ((atl D Wf).plaqueEv (a.2, z)) ((atl D Wf).plaqueEv (a.2, z')) < e) ∧
      ∀ (a : ℕ × (atl D Wf).𝒜) (z₀ : Fin p → ℝ),
        (atl D Wf).cmp a.2 ∈ I.G.completeC → z₀ ∈ Icc (0 : Fin p → ℝ) 1 →
        (atl D Wf).plaqueEv (a.2, z₀) ∈ L →
        (l₁ ≤ s * (D.L / lenY (I := I) (D.cmpOf a.2)) ∧
          s * (D.L / lenY (I := I) (D.cmpOf a.2)) ≤ l₂) ∧
        eucl (labFrame I.G (atl D Wf) a *ᵥ (Fin.cons 1 z₀ : Fin (p + 1) → ℝ)) ≤ Mc ∧
        (∀ i, eucl (labFrame I.G (atl D Wf) a *ᵥ
          (Fin.cons 0 (s • Pi.single i 1) : Fin (p + 1) → ℝ)) ≤ Mc) ∧
        ∀ c, eucl (labFrame I.G (atl D Wf) a *ᵥ c) ≤ 1 → ∃ (a₀ : ℝ) (al : Fin p → ℝ),
          c = a₀ • (Fin.cons 1 z₀ : Fin (p + 1) → ℝ) +
            ∑ i, al i • (Fin.cons 0 (s • Pi.single i 1) : Fin (p + 1) → ℝ) ∧
          |a₀| + ∑ i, |al i| ≤ Cb := by
  classical
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn
    (f := fun q => max (eucl (I.G.dev q).1) (eucl (I.G.dev q).2))
    ((continuous_eucl.comp (continuous_fst.comp I.G.dev_cont)).max
      (continuous_eucl.comp (continuous_snd.comp I.G.dev_cont))).continuousOn
  obtain ⟨B, hB, hΩ⟩ := exists_pair_bd I.G.V
  set M := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  obtain ⟨B₁, B₂, h1, h2, hF⟩ := exists_frame_bds hι D Wf (Rb := M) (Zb := p * 1)
    hM0 (by positivity)
  have hDL := D.hL
  -- the bounds of the rows
  have hr : ∀ (a : ℕ × (atl D Wf).𝒜) (z₀ : Fin p → ℝ), (atl D Wf).cmp a.2 ∈ I.G.completeC →
      (atl D Wf).plaqueEv (a.2, z₀) ∈ L →
      eucl (labFrame I.G (atl D Wf) a *ᵥ (Fin.cons 1 z₀ : Fin (p + 1) → ℝ)) ≤ M ∧
      eucl (labRow I.G (atl D Wf) a) ≤ M := fun a z₀ ha hK => by
    have b := hM₀ _ hK
    rw [Real.norm_eq_abs] at b
    have b' := (le_abs_self _).trans b
    constructor
    · rw [labFrame_cons I.G (atl D Wf) ha]
      exact ((le_max_left _ _).trans b').trans (le_max_left _ _)
    · rw [← labRow_eq I.G (atl D Wf) ha z₀]
      exact ((le_max_right _ _).trans b').trans (le_max_left _ _)
  have hz1 : ∀ z₀ ∈ Icc (0 : Fin p → ℝ) 1, eucl z₀ ≤ p * 1 := fun z₀ hz =>
    eucl_le_card fun k => by rw [abs_of_nonneg (hz.1 k)]; exact hz.2 k
  refine ⟨max M (B₁ * (0 + p * s)), B₂ + p * ((B₂ + B₂) / s) + 1, s * (D.L / (M + 1)),
    s * (D.L * (B * M)), by positivity, by positivity, fun e he => ?_, fun a z₀ ha hz hK => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := equi_paths I.G hL h0 hc hs ht he
    refine ⟨δ / (B₁ * p + 1), by positivity, fun a z₀ z z' ha hz hK hzL hzz => ?_⟩
    obtain ⟨r1, r2⟩ := hr a z₀ ha hK
    have F := fun c => (hF a z₀ ha (hz1 z₀ hz) r1 r2 c).1
    have hcΦ : Continuous fun z : Fin p → ℝ => (atl D Wf).plaqueEv (a.2, z) := by
      show Continuous fun z : Fin p → ℝ => I.G.Φ (D.cmpOf a.2) (a.2.2.1 + D.Lsec a.2 z)
      have hLc : Continuous fun z => D.Lsec a.2 z := (D.Lsec a.2).continuous_of_finiteDimensional
      exact (I7.continuous_Φ _ ha).comp (continuous_const.add hLc)
    have key := h (fun t => (atl D Wf).plaqueEv (a.2, z + (t : ℝ) • (z' - z)))
      (hcΦ.comp (continuous_const.add (continuous_subtypeVal.smul continuous_const)))
      (by simpa using hzL) (fun t => by
        refine (plaque_dist ha F h1 _ _).trans_lt ?_
        have e1 : z + (t : ℝ) • (z' - z) - (z + ((⟨0, by simp⟩ : Icc (0 : ℝ) 1) : ℝ) • (z' - z)) =
            (t : ℝ) • (z' - z) := by simp
        rw [e1]
        have e2 : eucl ((t : ℝ) • (z' - z)) ≤ p * (δ / (B₁ * p + 1)) := eucl_le_card fun k => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg t.2.1, Pi.sub_apply, abs_sub_comm]
          exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hzz k)
        refine (mul_le_mul_of_nonneg_left e2 h1).trans_lt ?_
        have hd : 0 < B₁ * p + 1 := by positivity
        rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hd]
        nlinarith)
    simpa using key
  · obtain ⟨r1, r2⟩ := hr a z₀ ha hK
    have F := hF a z₀ ha (hz1 z₀ hz) r1 r2
    have hp1 := pair_labFrame ha (Fin.cons 1 z₀ : Fin (p + 1) → ℝ)
    rw [Fin.cons_zero] at hp1
    have hq := hΩ (labFrame I.G (atl D Wf) a *ᵥ (Fin.cons 1 z₀ : Fin (p + 1) → ℝ))
      (labRow I.G (atl D Wf) a)
    rw [hp1, abs_one] at hq
    have hl := lenY_eq hι ha
    have hl0 : 0 < lenY (I := I) (D.cmpOf a.2) := lenY_pos ha
    have hq' : 1 ≤ B * M * lenY (I := I) (D.cmpOf a.2) := by
      rw [hl]
      exact hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r1 hB)
        (eucl_nonneg _))
    refine ⟨⟨?_, ?_⟩, r1.trans (le_max_left _ _), fun i => ?_, fun c hc => ?_⟩
    · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hDL.le hl0 ?_) hs0.le
      rw [hl]; linarith
    · refine mul_le_mul_of_nonneg_left ?_ hs0.le
      rw [div_le_iff₀ hl0]
      nlinarith
    · refine ((F _).1.trans (mul_le_mul_of_nonneg_left ?_ h1)).trans (le_max_right _ _)
      refine (eucl_cons_le _).trans (add_le_add (by simp) (eucl_le_card fun k => ?_))
      rw [Fin.tail_cons, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs0]
      refine mul_le_of_le_one_right hs0.le ?_
      by_cases h : k = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · have hc1 : ∀ k, |c k| ≤ B₂ := fun k => (abs_apply_le_eucl c k).trans
        (((F c).2.trans (mul_le_mul_of_nonneg_left hc h2)).trans (mul_one _).le)
      refine ⟨c 0, fun i => (c i.succ - c 0 * z₀ i) / s, ?_, ?_⟩
      · funext k
        rw [Pi.add_apply, Finset.sum_apply]
        refine Fin.cases ?_ (fun k => ?_) k
        · simp
        · simp only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
          rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb.symm]) (by simp)]
          simp only [Pi.single_eq_same, mul_one]
          field_simp
          ring
      · have : ∑ i, |(c (Fin.succ i) - c 0 * z₀ i) / s| ≤ p * ((B₂ + B₂) / s) := by
          have e : ∑ _i : Fin p, (B₂ + B₂) / s = p * ((B₂ + B₂) / s) := by simp
          rw [← e]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_div, abs_of_pos hs0]
          refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hc1 _) ?_)) hs0.le
          rw [abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hc1 0)
          rw [abs_of_nonneg (hz.1 i)]; exact hz.2 i
        have := hc1 0
        linarith

end Label

end Sat16Disc
end RationalBilliards
