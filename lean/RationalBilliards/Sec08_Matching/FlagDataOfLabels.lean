/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LengthTestRow
import RationalBilliards.Sec08_Matching.RetainedRegularPoints
import RationalBilliards.Sec08_Matching.FlagPlanesFromLabels
import RationalBilliards.Sec07_Leaves.L717_NegativeStage

/-!
# The flag data of the labels of a discrete stage

The planes `G ⊂ F` of a visit are the annihilators of the absolute parts of the plaque plane and of
the next plane `W⁺`; `exists_flagLabelIn` gives them as measurable functions of the plaque label.
`log_cmp`: the flat and the Hodge length of a class of `F/G` are comparable (tex 1950–1952).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas MixedCase

/-! ## 1. Frames of kernels -/

section Ker

variable {N : ℕ}

/-- the orthogonal projection onto the kernel of `S`, when it has codimension `c` -/
noncomputable def kerPr (c : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - projOf (colFrame c S.transpose)

lemma measurable_kerPr {Z : Type*} [MeasurableSpace Z] (c : ℕ)
    {S : Z → Matrix (Fin N) (Fin N) ℝ} (hS : Measurable S) :
    Measurable fun z => kerPr c (S z) :=
  measurable_const.sub (measurable_projOf ((measurable_colFrame c).comp
    (measurable_matrix_transpose hS)))

theorem kerPr_spec {S : Matrix (Fin N) (Fin N) ℝ} {c k : ℕ} (hck : c + k = N)
    (hS : Module.finrank ℝ (LinearMap.ker S.mulVecLin) = k) :
    IsOrthProj (kerPr c S) ∧ (kerPr c S).trace = k ∧
      LinearMap.range (kerPr c S).mulVecLin = LinearMap.ker S.mulVecLin := by
  have hrk : S.transpose.rank = c := by
    rw [rank_transpose]
    have h := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    rw [hS, Module.finrank_fin_fun] at h
    have h1 := S.finrank_range_mulVecLin
    omega
  have hcols : ∃ σ : Fin c → Fin N, gramDet (S.transpose.submatrix id σ) ≠ 0 := by
    obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ S.transpose.col
    have : Finite κ := Finite.of_injective a ha
    have := Fintype.ofFinite κ
    have hcard : Fintype.card κ = c := by
      rw [← finrank_span_eq_card hli, hsp, ← Matrix.range_mulVecLin, finrank_range_mulVecLin, hrk]
    let e : Fin c ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨a ∘ e, ?_⟩
    have hinj : Function.Injective (S.transpose.submatrix id (a ∘ e)).mulVec := by
      rw [Matrix.mulVec_injective_iff]
      exact hli.comp e e.injective
    exact ((gramDet_pos_iff _).2 hinj).ne'
  obtain ⟨σ, h1, h2⟩ := colFrame_spec c S.transpose hcols
  have hpos : 0 < gramDet (colFrame c S.transpose) := by
    rw [h1]; exact lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm h2)
  have hmem := projOf_mem hpos
  have hP : IsOrthProj (kerPr c S) := IsOrthProj.compl hmem.1
  have htr : (kerPr c S).trace = k := by
    rw [kerPr, trace_sub, trace_one, Fintype.card_fin, hmem.2]
    have : (N : ℝ) = c + k := by exact_mod_cast hck.symm
    linarith
  refine ⟨hP, htr, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · intro v hv
    have hv0 : S *ᵥ v = 0 := hv
    obtain ⟨X, hX⟩ := exists_colFrame_eq_mul c S.transpose
    have h3 : (colFrame c S.transpose).transpose *ᵥ v = 0 := by
      rw [hX, transpose_mul, transpose_transpose, ← mulVec_mulVec, hv0, mulVec_zero]
    refine ⟨v, ?_⟩
    rw [mulVecLin_apply, kerPr, sub_mulVec, one_mulVec, projOf, ← mulVec_mulVec, h3, mulVec_zero,
      sub_zero]
  · rw [hS, finrank_range_of_isOrthProj hP htr]

/-- a frame of the kernel of `S`, of dimension `k` -/
noncomputable def kerFr (c k : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin k) ℝ :=
  colFrame k (kerPr c S)

lemma measurable_kerFr {Z : Type*} [MeasurableSpace Z] (c k : ℕ)
    {S : Z → Matrix (Fin N) (Fin N) ℝ} (hS : Measurable S) :
    Measurable fun z => kerFr c k (S z) :=
  (measurable_colFrame k).comp (measurable_kerPr c hS)

theorem kerFr_spec {S : Matrix (Fin N) (Fin N) ℝ} {c k : ℕ} (hck : c + k = N)
    (hS : Module.finrank ℝ (LinearMap.ker S.mulVecLin) = k) :
    0 < gramDet (kerFr c k S) ∧
      LinearMap.range (kerFr c k S).mulVecLin = LinearMap.ker S.mulVecLin := by
  obtain ⟨h1, h2, h3⟩ := kerPr_spec hck hS
  exact ⟨(gramDet_pos_iff _).2 (colFrame_injective h1 h2),
    (CD2.range_colFrame h1 h2).trans h3⟩

lemma measurable_termRep {Z : Type*} [MeasurableSpace Z] {r : ℕ}
    {P : Z → Matrix (Fin N) (Fin r) ℝ} {P' : Z → Matrix (Fin N) (Fin (r + 1)) ℝ}
    (hP : Measurable P) (hP' : Measurable P') : Measurable fun z => termRep (P z) (P' z) := by
  classical
  have hcol : ∀ i, Measurable fun z => colRes (P z) (P' z) i :=
    fun i => measurable_res hP (measurable_mulVec' hP' measurable_const)
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (hcol i) measurable_const
  have h2 : MeasurableSet {a | colRes (P a) (P' a) i ≠ 0} :=
    (measurableSet_eq_fun (hcol i) measurable_const).compl
  have h1 : MeasurableSet {a | ∀ i' < i, colRes (P a) (P' a) i' = 0} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i' => ?_
    by_cases h : i' < i
    · simp only [h, true_implies]
      exact measurableSet_eq_fun (hcol i') measurable_const
    · simp only [h, false_implies, Set.ofPred_true, MeasurableSet.univ]
  exact h1.inter h2

/-- the unit vector of `F ∩ G^⊥`, from frames of `G` and `F` -/
noncomputable def unitOf {r : ℕ} (P : Matrix (Fin N) (Fin r) ℝ)
    (P' : Matrix (Fin N) (Fin (r + 1)) ℝ) : Fin N → ℝ :=
  (eucl (termRep P P'))⁻¹ • termRep P P'

theorem unitOf_spec {r : ℕ} {P : Matrix (Fin N) (Fin r) ℝ} {P' : Matrix (Fin N) (Fin (r + 1)) ℝ}
    (hP : 0 < gramDet P) (hP' : 0 < gramDet P')
    (hle : LinearMap.range P.mulVecLin ≤ LinearMap.range P'.mulVecLin) :
    (∀ u ∈ LinearMap.range P.mulVecLin, unitOf P P' ⬝ᵥ u = 0) ∧
      unitOf P P' ⬝ᵥ unitOf P P' = 1 ∧
      LinearMap.range P.mulVecLin ⊔ Submodule.span ℝ {unitOf P P'} =
        LinearMap.range P'.mulVecLin := by
  have hc : ∃ c, P = P' * c := by
    have h : ∀ i, ∃ d, P' *ᵥ d = P *ᵥ Pi.single i 1 := fun i => hle ⟨Pi.single i 1, rfl⟩
    choose d hd using h
    refine ⟨Matrix.of fun a i => d i a, ?_⟩
    ext a i
    have h1 := congrFun (hd i) a
    simp only [mulVec_single_one, col_apply] at h1
    rw [← h1]
    rfl
  obtain ⟨c, hc⟩ := hc
  obtain ⟨E, hE, he⟩ := termRep_frame hP hP' hc
  have horth := termRep_orth hP P'
  set t := termRep P P' with ht
  have hmem : t ∈ LinearMap.range P'.mulVecLin := by
    refine ⟨E *ᵥ Pi.single (Fin.last r) 1, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, ← he]
    ext a
    simp [mulVec, dotProduct, Pi.single_apply]
  have hne : 0 < eucl t := by
    refine lt_of_le_of_ne (eucl_nonneg _) fun h => ?_
    have h0 : t = 0 := dotProduct_self_eq_zero.1 (by rw [← eucl_sq, ← h]; ring)
    have h1 : 0 < gramDet (snocCol P t) := by
      rw [he, gramDet_mul_right]
      exact mul_pos (by have := isUnit_iff_ne_zero.1 hE; positivity) hP'
    have h2 := (gramDet_pos_iff _).1 h1
    have h3 : snocCol P t *ᵥ Pi.single (Fin.last r) 1 = snocCol P t *ᵥ 0 := by
      rw [mulVec_zero]
      ext a
      simp [mulVec, dotProduct, Pi.single_apply, h0]
    have h4 := congrFun (h2 h3) (Fin.last r)
    simp at h4
  have hu1 : unitOf P P' ⬝ᵥ unitOf P P' = 1 := by
    rw [unitOf, ← ht, smul_dotProduct, dotProduct_smul, ← eucl_sq, smul_eq_mul, smul_eq_mul]
    field_simp
  have hu0 : ∀ u ∈ LinearMap.range P.mulVecLin, unitOf P P' ⬝ᵥ u = 0 := by
    rintro _ ⟨d, rfl⟩
    rw [unitOf, ← ht, smul_dotProduct, mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose,
      horth, zero_dotProduct, smul_zero]
  refine ⟨hu0, hu1, Submodule.eq_of_le_of_finrank_le (sup_le hle ?_) ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.smul_mem _ _ hmem
  · have hlt : LinearMap.range P.mulVecLin <
        LinearMap.range P.mulVecLin ⊔ Submodule.span ℝ {unitOf P P'} := by
      refine lt_of_le_of_ne le_sup_left fun h => ?_
      have h1 : unitOf P P' ∈ LinearMap.range P.mulVecLin := by
        rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have h2 := hu0 _ h1
      rw [hu1] at h2
      exact one_ne_zero h2
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    rw [LinearMap.finrank_range_of_inj ((gramDet_pos_iff P).1 hP), Module.finrank_fin_fun] at h1
    rw [LinearMap.finrank_range_of_inj ((gramDet_pos_iff P').1 hP'), Module.finrank_fin_fun]
    omega

lemma measurable_unitOf {Z : Type*} [MeasurableSpace Z] {r : ℕ}
    {P : Z → Matrix (Fin N) (Fin r) ℝ} {P' : Z → Matrix (Fin N) (Fin (r + 1)) ℝ}
    (hP : Measurable P) (hP' : Measurable P') : Measurable fun z => unitOf (P z) (P' z) :=
  ((continuous_eucl.measurable.comp (measurable_termRep hP hP')).inv).smul
    (measurable_termRep hP hP')

/-- the matrix whose kernel is the annihilator of the columns of `M` and `M'` for the form `J` -/
noncomputable def annS {a b : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (M : Matrix (Fin N) (Fin a) ℝ)
    (M' : Matrix (Fin N) (Fin b) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (M * M.transpose + M' * M'.transpose) * J

lemma mem_ker_annS {a b : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (M : Matrix (Fin N) (Fin a) ℝ)
    (M' : Matrix (Fin N) (Fin b) ℝ) (u : Fin N → ℝ) :
    u ∈ LinearMap.ker (annS J M M').mulVecLin ↔
      (∀ p ∈ LinearMap.range M.mulVecLin, p ⬝ᵥ (J *ᵥ u) = 0) ∧
        ∀ p ∈ LinearMap.range M'.mulVecLin, p ⬝ᵥ (J *ᵥ u) = 0 := by
  have hz : ∀ {q : ℕ} (X : Matrix (Fin N) (Fin q) ℝ) (w : Fin N → ℝ),
      (∀ p ∈ LinearMap.range X.mulVecLin, p ⬝ᵥ w = 0) ↔ X.transpose *ᵥ w = 0 := by
    intro q X w
    constructor
    · intro h
      ext i
      have h1 := h _ ⟨Pi.single i 1, rfl⟩
      rw [mulVecLin_apply, mulVec_single_one] at h1
      exact h1
    · rintro h _ ⟨d, rfl⟩
      rw [mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h,
        zero_dotProduct]
  rw [hz, hz, LinearMap.mem_ker, mulVecLin_apply, annS, ← mulVec_mulVec]
  set w := J *ᵥ u
  constructor
  · intro h
    have h1 := congrArg (fun v => w ⬝ᵥ v) h
    simp only [add_mulVec, dotProduct_add, dotProduct_zero, ← mulVec_mulVec] at h1
    have e : ∀ {q : ℕ} (X : Matrix (Fin N) (Fin q) ℝ), w ⬝ᵥ (X *ᵥ (X.transpose *ᵥ w)) =
        (X.transpose *ᵥ w) ⬝ᵥ (X.transpose *ᵥ w) := fun X => by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [e, e] at h1
    have p1 := dot_self_nonneg' (M.transpose *ᵥ w)
    have p2 := dot_self_nonneg' (M'.transpose *ᵥ w)
    exact ⟨dotProduct_self_eq_zero.1 (by linarith), dotProduct_self_eq_zero.1 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, h2, mulVec_zero, mulVec_zero, add_zero]

end Ker

/-! ## 2. The flat and the Hodge distance -/

section Cmp

variable {N d r : ℕ}

/-- **the flat and the Hodge length of `F/G`** (tex 1950–1952): if `M` compares the two norms with
the constant `C`, `v = M a` lies in `G ⊕ ℝ l`, `G = M P`, `l ⊥ G` a unit vector, then
`|log |l·v| - log dist(a, P)| ≤ log C` -/
theorem log_cmp {M : Matrix (Fin N) (Fin d) ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hM : ∀ b, (M *ᵥ b) ⬝ᵥ (M *ᵥ b) ≤ C * (b ⬝ᵥ b) ∧ b ⬝ᵥ b ≤ C * ((M *ᵥ b) ⬝ᵥ (M *ᵥ b)))
    {P : Matrix (Fin d) (Fin r) ℝ} (hP : 0 < gramDet P) {a : Fin d → ℝ} {l : Fin N → ℝ}
    (hl : l ⬝ᵥ l = 1) (hlG : ∀ c, l ⬝ᵥ (M *ᵥ (P *ᵥ c)) = 0)
    (hv : ∃ (c : Fin r → ℝ) (t : ℝ), M *ᵥ a = M *ᵥ (P *ᵥ c) + t • l) (hD : 0 < eucl (res P a)) :
    |Real.log |l ⬝ᵥ (M *ᵥ a)| - Real.log (eucl (res P a))| ≤ Real.log C := by
  obtain ⟨c, t, hct⟩ := hv
  have ht : l ⬝ᵥ (M *ᵥ a) = t := by
    rw [hct, dotProduct_add, hlG, dotProduct_smul, hl, smul_eq_mul, mul_one, zero_add]
  have hCC : C ≤ C ^ 2 := by nlinarith
  -- lower bound for `|t|`
  have h1 : eucl (res P a) ^ 2 ≤ C * t ^ 2 := by
    have h2 := (hM (a - P *ᵥ c)).2
    have h3 : M *ᵥ (a - P *ᵥ c) = t • l := by rw [mulVec_sub, hct]; abel
    rw [h3, smul_dotProduct, dotProduct_smul, hl, ← eucl_sq] at h2
    have h4 := eucl_res_le hP a c
    have h5 := pow_le_pow_left₀ (eucl_nonneg _) h4 2
    simp only [smul_eq_mul, mul_one] at h2
    nlinarith
  have h2 : t ^ 2 ≤ C * eucl (res P a) ^ 2 := by
    have h3 : l ⬝ᵥ (M *ᵥ res P a) = t := by
      rw [res, mulVec_sub, dotProduct_sub, hlG, sub_zero, ht]
    have h4 := RelPrefix58.abs_dot_le l (M *ᵥ res P a)
    have h5 : eucl l = 1 := by rw [eucl, hl, Real.sqrt_one]
    rw [h3, h5, one_mul] at h4
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs, eucl_sq] at h6
    rw [eucl_sq]
    exact h6.trans (hM _).1
  set D := eucl (res P a) with hDd
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < |t| := by
    refine abs_pos.2 fun h => ?_
    rw [h] at h1
    have : 0 < D ^ 2 := by positivity
    nlinarith
  have h3 : D ≤ C * |t| := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg t]
  have h4 : |t| ≤ C * D := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg D]
  rw [ht, abs_le]
  have h5 := Real.log_le_log hD h3
  have h6 := Real.log_le_log ht0 h4
  rw [Real.log_mul hC0.ne' ht0.ne'] at h5
  rw [Real.log_mul hC0.ne' hD.ne'] at h6
  constructor <;> linarith

end Cmp

/-! ## 3. The planes of the labels -/

section Labels

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)

/-- the absolute projection as a matrix -/
noncomputable def absMx (V : VModel) : Matrix (Fin V.N) (Fin V.dV) ℝ := LinearMap.toMatrix' V.absP

lemma range_absMx (V : VModel) {q : ℕ} (L : Matrix (Fin V.dV) (Fin q) ℝ) :
    LinearMap.range (absMx V * L).mulVecLin = (LinearMap.range L.mulVecLin).map V.absP := by
  have h : ∀ v, absMx V *ᵥ v = V.absP v := fun v => LinearMap.toMatrix'_mulVec _ _
  ext u
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_map, exists_exists_eq_and,
    ← mulVec_mulVec, h]

/-- the frame of `F` at a label: `F = (πD)^⊥` (tex 2465, 2497) -/
noncomputable def frF (r : ℕ) (a : ℕ × P.𝒜) : Matrix (Fin I.G.V.N) (Fin (r + 1)) ℝ :=
  kerFr (I.G.V.N - (r + 1)) (r + 1)
    (annS I.G.V.J (absMx I.G.V * labFrame I.G P a) (absMx I.G.V * labFrame I.G P a))

/-- the frame of `G` at a label: the annihilator of `πD + πW⁺`, `W⁺` the range of `Pl` -/
noncomputable def frG (Pl : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (r : ℕ)
    (a : ℕ × P.𝒜) : Matrix (Fin I.G.V.N) (Fin r) ℝ :=
  kerFr (I.G.V.N - r) r (annS I.G.V.J (absMx I.G.V * labFrame I.G P a) (absMx I.G.V * Pl a))

/-- the unit vector `ln` of `F ∩ G^⊥` at a label -/
noncomputable def lnL (Pl : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (r : ℕ)
    (a : ℕ × P.𝒜) : Fin I.G.V.N → ℝ := unitOf (frG P Pl r a) (frF P r a)

lemma measurable_annS {Z : Type*} [MeasurableSpace Z] {N a b : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    {M : Z → Matrix (Fin N) (Fin a) ℝ} {M' : Z → Matrix (Fin N) (Fin b) ℝ}
    (hM : Measurable M) (hM' : Measurable M') : Measurable fun z => annS J (M z) (M' z) :=
  measurable_matrix_mul ((measurable_matrix_mul hM (measurable_matrix_transpose hM)).add
    (measurable_matrix_mul hM' (measurable_matrix_transpose hM'))) measurable_const

lemma measurable_frF (r : ℕ) : Measurable (frF P r) :=
  measurable_kerFr _ _ (measurable_annS _
    (measurable_matrix_mul measurable_const (measurable_labFrame I.G P))
    (measurable_matrix_mul measurable_const (measurable_labFrame I.G P)))

lemma measurable_frG {Pl : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPl : Measurable Pl)
    (r : ℕ) : Measurable (frG P Pl r) :=
  measurable_kerFr _ _ (measurable_annS _
    (measurable_matrix_mul measurable_const (measurable_labFrame I.G P))
    (measurable_matrix_mul measurable_const hPl))

/-- a visit whose label reads the planes of the flag: a conclusion, never an input -/
structure VisitFlag (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
    (Pl : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) {r : ℕ} (hr : r + 1 ≤ I.G.V.N - 2)
    (j : ℕ) (ω : unitAreaLocus A) : Prop where
  good : ω ∈ I.G.good
  hit : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j
  heqg : Fl r (Nat.le_of_succ_le hr) (τB FI (SL2.aSL (-(j : ℝ)) • ω)) =
    SL2.aSL (-(j : ℝ)) • Fl r (Nat.le_of_succ_le hr) (τB FI ω)
  heqk : Fl (r + 1) hr (τB FI (SL2.aSL (-(j : ℝ)) • ω)) =
    SL2.aSL (-(j : ℝ)) • Fl (r + 1) hr (τB FI ω)
  nest : ∃ c, frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω)).1 =
    frS FI (r + 1) (Fl (r + 1) hr (τB FI ω)).1 * c
  nestj : ∃ c, frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 =
    frS FI (r + 1) (Fl (r + 1) hr (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 * c
  hF : annJ I ((LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin).map
    I.G.V.absP) = UB I FI Fl (r + 1) (SL2.aSL (-(j : ℝ)) • ω)
  hG : annJ I ((LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin).map
    I.G.V.absP ⊔ (LinearMap.range (Pl (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin).map
      I.G.V.absP) = UB I FI Fl r (SL2.aSL (-(j : ℝ)) • ω)

variable {P} {Pl : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {r : ℕ}
  {hr : r + 1 ≤ I.G.V.N - 2} {j : ℕ} {ω : unitAreaLocus A}

namespace VisitFlag

theorem frF_spec (h : VisitFlag P FI Fl Pl hr j ω) :
    0 < gramDet (frF P r (PlaqueAtlasT.earlyPt P j ω).1) ∧
      LinearMap.range (frF P r (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin =
        UB I FI Fl (r + 1) (SL2.aSL (-(j : ℝ)) • ω) := by
  have e : LinearMap.ker (annS I.G.V.J
      (absMx I.G.V * labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
      (absMx I.G.V * labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)).mulVecLin =
        UB I FI Fl (r + 1) (SL2.aSL (-(j : ℝ)) • ω) := by
    rw [← h.hF]
    ext u
    rw [mem_ker_annS, range_absMx, mem_annJ, and_self_iff]
  have hf := finrank_UB (I := I) (FI := FI) (Fl := Fl) hr (SL2.aSL (-(j : ℝ)) • ω)
  rw [← e] at hf
  have hN : I.G.V.N - (r + 1) + (r + 1) = I.G.V.N := by omega
  have h1 := kerFr_spec hN hf
  exact ⟨h1.1, h1.2.trans e⟩

theorem frG_spec (h : VisitFlag P FI Fl Pl hr j ω) :
    0 < gramDet (frG P Pl r (PlaqueAtlasT.earlyPt P j ω).1) ∧
      LinearMap.range (frG P Pl r (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin =
        UB I FI Fl r (SL2.aSL (-(j : ℝ)) • ω) := by
  have e : LinearMap.ker (annS I.G.V.J
      (absMx I.G.V * labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
      (absMx I.G.V * Pl (PlaqueAtlasT.earlyPt P j ω).1)).mulVecLin =
        UB I FI Fl r (SL2.aSL (-(j : ℝ)) • ω) := by
    rw [← h.hG, annJ_sup]
    ext u
    rw [mem_ker_annS, range_absMx, range_absMx, Submodule.mem_inf, mem_annJ, mem_annJ]
  have hf := finrank_UB (I := I) (FI := FI) (Fl := Fl) (Nat.le_of_succ_le hr)
    (SL2.aSL (-(j : ℝ)) • ω)
  rw [← e] at hf
  have hN : I.G.V.N - r + r = I.G.V.N := by omega
  have h1 := kerFr_spec hN hf
  exact ⟨h1.1, h1.2.trans e⟩

theorem unit_spec (h : VisitFlag P FI Fl Pl hr j ω) :
    (∀ u ∈ UB I FI Fl r (SL2.aSL (-(j : ℝ)) • ω),
      lnL P Pl r (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ u = 0) ∧
      lnL P Pl r (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ lnL P Pl r (PlaqueAtlasT.earlyPt P j ω).1 = 1 ∧
      LinearMap.range (frG P Pl r (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin ⊔
        Submodule.span ℝ {lnL P Pl r (PlaqueAtlasT.earlyPt P j ω).1} =
        UB I FI Fl (r + 1) (SL2.aSL (-(j : ℝ)) • ω) := by
  obtain ⟨g1, g2⟩ := h.frG_spec
  obtain ⟨f1, f2⟩ := h.frF_spec
  have h1 := unitOf_spec g1 f1 (by rw [g2, f2]; exact UB_mono h.nestj)
  exact ⟨fun u hu => h1.1 u (g2 ▸ hu), h1.2.1, h1.2.2.trans f2⟩

/-- the frame of `B` at the section point which reads the backward cocycle -/
noncomputable def frM (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (y : unitAreaLocus A) :
    Matrix (Fin I.G.V.N) (Fin (I.G.V.N - 2)) ℝ :=
  I.G.bframe (I.G.sec y) * (orthB FI y).transpose

/-- the plane `F_k(y)` in the frame `frM` -/
lemma mem_UB_frM {k : ℕ} (hk : k ≤ I.G.V.N - 2) {y : unitAreaLocus A} {u : Fin I.G.V.N → ℝ} :
    u ∈ UB I FI Fl k y ↔ ∃ c, frM I FI y *ᵥ (frS FI k (Fl k hk (τB FI y)).1 *ᵥ c) = u := by
  rw [mem_UB]
  simp only [canonFrames_eq I FI Fl hk, frM, mulVec_mulVec, Matrix.mul_assoc]

/-- the representative at the visit, in the frame `frM` -/
theorem flatRep_eq (hx : ω ∈ I.G.good) {Fg : FlatBundle FI 0 → bSub FI r}
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (j : ℕ)
    (hD : 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI ω)) :
    flatRep I FI Fg Fk j ω = frM I FI (SL2.aSL (-(j : ℝ)) • ω) *ᵥ
      (Abw FI j (τB FI ω) *ᵥ I.wCan FI Fg Fk (τB FI ω)) := by
  set y := SL2.aSL (-(j : ℝ)) • ω with hy
  have hq : Sat9Len.IsRepCoord I FI Fg (I.wCan FI Fg Fk) j (τB FI ω) (I.G.sec y) (frM I FI y)
      (Sat9Len.qRep I FI Fg (I.wCan FI Fg Fk) j (τB FI ω)) := by
    have h1 := bframe_mul_orthB FI y
    have h2 : I.G.ρabs (dkB FI (I.G.sec y)) * frM I FI y = I.G.bframe (secB FI (τB FI y)) := by
      rw [frM, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, orthB_mul_transpose, Matrix.mul_one]
    show I.G.ρabs (dkB FI (I.G.sec y)) *ᵥ (frM I FI y *ᵥ _) = _
    rw [mulVec_mulVec, h2]
    rfl
  have h1 := Sat10Len.repCoord_eq hx hq
  rw [Sat9Len.qRep, mulVec_smul] at h1
  exact (smul_right_injective _ (inv_ne_zero hD.ne') h1).symm

end VisitFlag

/-- **The flag data of the labels of a stage** (`Sat8Depth.FlagLabelIn`), from the visits at which
the label reads the flag, for a compact set of retained labels. -/
theorem exists_flagLabelIn (hm : ∀ k hk, Measurable (Fl k hk))
    (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) (hPl : Measurable Pl)
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : Sat11Com.RetReg P Kr)
    {H : ℕ → Set (unitAreaLocus A)} (hH : ∀ j, MeasurableSet (H j))
    (hv : ∀ j, ∀ x ∈ H j, VisitFlag P FI Fl Pl hr j x) :
    ∃ T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr, T.H = H := by
  obtain ⟨C₀, -, hL, -, hb⟩ := hKr.base
  obtain ⟨C, hC, hq⟩ := Sat10Mix.exists_quad_bounds_of hL (fun q => I.G.hodgeG q) I.G.hodgeG_cont
    fun q v hv => by
      rw [← Sat10Mix.hL_quad]
      refine RelFlat.dot_self_pos fun h0 => hv ?_
      have h1 := congrArg ((I.G.hL q)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (I.G.isUnit_hL q)] using h1
  have hln : Measurable (lnL P Pl r) :=
    measurable_unitOf (measurable_frG P hPl r) (measurable_frF P r)
  refine ⟨{
    H := H
    hH := hH
    hHg := fun j x hx => (hv j x hx).good
    heqg := fun j x hx => congrArg Subtype.val (hv j x hx).heqg
    heqk := fun j x hx => congrArg Subtype.val (hv j x hx).heqk
    hnest := fun j x hx => (hv j x hx).nest
    Gp := fun a => LinearMap.range (frG P Pl r a).mulVecLin
    ln := lnL P Pl r
    hln := hln
    hGp := fun j x hx => ?_
    hFp := fun j x hx => ?_
    hPF := fun j x hx u => ?_
    hlnG := fun j x hx u hu => ?_
    hln1 := fun j x hx => (hv j x hx).unit_spec.2.1
    tF := fun x => Real.log (eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)
      (τB FI x)))
    htF := Real.measurable_log.comp (continuous_eucl.measurable.comp
      ((I.measurable_wCan FI (hm _ _) (hm _ _)).comp (measurable_τB FI)))
    Ct := 0
    hCt := fun x => by rw [sub_self, abs_zero]
    Ce := Real.log C
    hCe := fun j x hx hK => ?_ }, rfl⟩
  · show FlatPlaneAt FI _ _ (LinearMap.range _)
    rw [(hv j x hx).frG_spec.2]
    exact flatPlaneAt_UB I FI Fl hπ _ _
  · show FlatPlaneAt FI _ _ (LinearMap.range _ ⊔ _)
    rw [(hv j x hx).unit_spec.2.2]
    exact flatPlaneAt_UB I FI Fl hπ _ _
  · rw [(hv j x hx).unit_spec.2.2, ← (hv j x hx).hF, mem_annJ]
    constructor
    · exact fun h c => h _ ⟨_, ⟨c, rfl⟩, rfl⟩
    · rintro h _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact h c
  · rw [(hv j x hx).frG_spec.2] at hu
    exact (hv j x hx).unit_spec.1 u hu
  · have V := hv j x hx
    obtain ⟨u1, u2, u3⟩ := V.unit_spec
    set y := SL2.aSL (-(j : ℝ)) • x with hy
    set l := lnL P Pl r (PlaqueAtlasT.earlyPt P j x).1 with hl
    have hyL : I.G.sec y ∈ I.G.sec '' C₀ := ⟨y, hb j x V.hit hK, rfl⟩
    obtain ⟨c, hc⟩ := V.nest
    obtain ⟨E, hE, hwE⟩ := termRep_frame (frS_pos FI r (Fl r (Nat.le_of_succ_le hr) (τB FI x)))
      (frS_pos FI (r + 1) (Fl (r + 1) hr (τB FI x))) hc
    have hD := (log_eucl_res_eq (A := Abw FI j (τB FI x)) hE hwE
      (gramDet_Abw_pos FI j _ (Fl r (Nat.le_of_succ_le hr) (τB FI x)))
      (gramDet_Abw_pos FI j _ (Fl (r + 1) hr (τB FI x)))).1
    -- the frames at the visit are the transported frames
    have htr : ∀ (k : ℕ) (hk : k ≤ I.G.V.N - 2), Fl k hk (τB FI y) =
        SL2.aSL (-(j : ℝ)) • Fl k hk (τB FI x) → ∃ d : Matrix (Fin k) (Fin k) ℝ, IsUnit d.det ∧
          frS FI k (Fl k hk (τB FI y)).1 =
            Abw FI j (τB FI x) * frS FI k (Fl k hk (τB FI x)).1 * d := fun k hk h => by
      obtain ⟨d, hd, h1⟩ := frS_smul_bSub FI (SL2.aSL (-(j : ℝ))) (Fl k hk (τB FI x))
      refine ⟨d, hd, ?_⟩
      rw [h, h1, hπ]
      rfl
    obtain ⟨d, hd, hdg⟩ := htr r _ V.heqg
    obtain ⟨d', hd', hdk⟩ := htr (r + 1) _ V.heqk
    have hD' : 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr) ω).1)
        (I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)) j (τB FI x) := hD
    have hrep := VisitFlag.flatRep_eq V.good j hD'
    have hback : ∀ (k : ℕ) (hk : k ≤ I.G.V.N - 2) (d : Matrix (Fin k) (Fin k) ℝ), IsUnit d.det →
        frS FI k (Fl k hk (τB FI y)).1 = Abw FI j (τB FI x) * frS FI k (Fl k hk (τB FI x)).1 * d →
        ∀ v, VisitFlag.frM I FI y *ᵥ ((Abw FI j (τB FI x) * frS FI k (Fl k hk (τB FI x)).1) *ᵥ v) ∈
          UB I FI Fl k y := fun k hk d hd h v => by
      refine (VisitFlag.mem_UB_frM hk).2 ⟨d⁻¹ *ᵥ v, ?_⟩
      rw [h, mulVec_mulVec (M := _ * d), Matrix.mul_assoc _ d, Matrix.mul_nonsing_inv _ hd,
        Matrix.mul_one]
    show |Real.log |l ⬝ᵥ flatRep I FI _ _ j x| - Real.log (eucl (res
      (Abw FI j (τB FI x) * frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI x)).1)
      (Abw FI j (τB FI x) *ᵥ I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)
        (τB FI x))))| ≤ Real.log C
    rw [hrep]
    refine log_cmp hC (fun b => ?_) (gramDet_Abw_pos FI j _ _) u2
      (fun c => u1 _ (hback r _ d hd hdg c)) ?_ hD
    · have h1 : b ⬝ᵥ b = (VisitFlag.frM I FI y *ᵥ b) ⬝ᵥ (I.G.hodgeG (I.G.sec y) *ᵥ (VisitFlag.frM I
        FI y *ᵥ b)) := by
        have h2 := orthB_mul_transpose FI y
        rw [VisitFlag.frM, ← mulVec_mulVec, dot_conj_mulVec, I.G.bframe_orth, one_mulVec,
            dotProduct_mulVec,
          ← mulVec_transpose, transpose_transpose, mulVec_mulVec, h2, one_mulVec]
      rw [h1]
      exact ⟨(hq _ hyL _).2, (hq _ hyL _).1⟩
    · have h1 : VisitFlag.frM I FI y *ᵥ (Abw FI j (τB FI x) *ᵥ I.wCan FI (Fl r (Nat.le_of_succ_le
        hr))
          (Fl (r + 1) hr) (τB FI x)) ∈ UB I FI Fl (r + 1) y := by
        have h2 : I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI x) =
            frS FI (r + 1) (Fl (r + 1) hr (τB FI x)).1 *ᵥ (E *ᵥ Pi.single (Fin.last r) 1) := by
          rw [mulVec_mulVec, ← hwE]
          ext a
          simp [mulVec, dotProduct, Pi.single_apply, StratumInputs.wCan]
        rw [h2, mulVec_mulVec (M := Abw FI j (τB FI x))]
        exact hback (r + 1) _ d' hd' hdk _
      rw [← u3, V.frG_spec.2] at h1
      obtain ⟨g₀, hg₀, s, hs, hgs⟩ := Submodule.mem_sup.1 h1
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hs
      obtain ⟨c₀, rfl⟩ := (VisitFlag.mem_UB_frM (Nat.le_of_succ_le hr)).1 hg₀
      refine ⟨d *ᵥ c₀, t, ?_⟩
      rw [← hgs, hdg, mulVec_mulVec (M := _ * frS FI r _)]

end Labels

/-! ## 4. The visits read the flag -/

section Reading

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
  (hFlm : ∀ k hk, Measurable (Fl k hk))
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

variable (ν) in
/-- the projection onto `W⁺ = K + ℝy + Ê_{ℓ+1}` read at the component of the label (tex 2520
"projected flag data", Lemma 5.7) -/
noncomputable def PlPos (P : PlaqueAtlas I.G Wf p) (ℓ : ℕ) (a : ℕ × P.𝒜) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  CanonPlanes.PplusC I7 GD FI Fl (ν.map fun y => SL2.aSL (-(a.1 : ℝ)) • y) ℓ
    (CanonStage.cn I (P.plaqueEv (a.2, 0)))

variable (ν) in
/-- the projection onto `W⁺ = (ℝy + Ê_{k-1})^⊥` read at the component of the label -/
noncomputable def PlNeg (P : PlaqueAtlas I.G Wf p) (k : ℕ) (a : ℕ × P.𝒜) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  Sat6L717.PnegC I7 GD FI Fl (ν.map fun y => SL2.aSL (-(a.1 : ℝ)) • y) k
    (CanonStage.cn I (P.plaqueEv (a.2, 0)))

lemma measurable_cnLab (P : PlaqueAtlas I.G Wf p) :
    Measurable fun α : P.𝒜 => CanonStage.cn I (P.plaqueEv (α, 0)) :=
  CanonStage.measurable_cn.comp
    (P.measurable_plaqueEv.comp (measurable_id.prodMk measurable_const))

omit [IsProbabilityMeasure ν] in
include hFlm in
lemma measurable_PlPos (P : PlaqueAtlas I.G Wf p) (ℓ : ℕ) :
    Measurable (PlPos I7 GD FI Fl ν P ℓ) :=
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  have h : ∀ j : ℕ, Measurable fun α : P.𝒜 => PlPos I7 GD FI Fl ν P ℓ (j, α) := fun j => by
    have h1 := (CanonPlanes.measurable_PplusC I7 GD FI Fl hFlm
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ℓ).comp (measurable_cnLab P)
    simp only [Function.comp_def] at h1
    exact h1
  measurable_from_prod_countable_right h

omit [IsProbabilityMeasure ν] in
include hFlm in
lemma measurable_PlNeg (P : PlaqueAtlas I.G Wf p) (k : ℕ) :
    Measurable (PlNeg I7 GD FI Fl ν P k) :=
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  have h : ∀ j : ℕ, Measurable fun α : P.𝒜 => PlNeg I7 GD FI Fl ν P k (j, α) := fun j => by
    have h1 := (Sat6L717.measurable_PnegC I7 GD FI Fl hFlm
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) k).comp (measurable_cnLab P)
    simp only [Function.comp_def] at h1
    exact h1
  measurable_from_prod_countable_right h

/-- the normalized component of the label of a visit is that of the marked earlier point -/
lemma cn_label (P : PlaqueAtlas I.G Wf p) {j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ goodAt I.G j) :
    CanonStage.cn I (P.plaqueEv ((PlaqueAtlasT.earlyPt P j ω).1.2, 0)) =
      CanonStage.cn I (secAtJ I.G j ω) := by
  have h2 := P.plaqueEv_earlyPt hω
  have hc : P.cmp (P.earlyPt j ω).1 ∈ I.G.completeC := (P.earlyPt_mem_iff j ω).2 hω
  refine CanonStage.cn_eq_of_comp ?_
  have h3 := P.comp_plaqueEv (y := ((P.earlyPt j ω).1, 0)) hc
  have h4 := P.comp_plaqueEv (y := P.earlyPt j ω) hc
  show I.G.comp (P.plaqueEv ((P.earlyPt j ω).1, 0)) = I.G.comp (I.G.sec _)
  rw [← h2, h3, h4]

omit [IsProbabilityMeasure ν] in
include I7 in
/-- a component field which reads a point field at almost every centre of almost every label reads
it at the marked points of almost every source -/
theorem ae_read_sec (hνM : ν (μ.support)ᶜ = 0)
    (hL : LabelData ν lab) {q : ℕ} {E : I.G.Cmp → Matrix (Fin q) (Fin q) ℝ}
    {Q : I.G.Mt → Matrix (Fin q) (Fin q) ℝ} (hE : Measurable E) (hQ : Measurable Q)
    (h : ∀ᵐ z ∂ν, ∀ᵐ x ∂(I.G.lift (lab z)), E (CanonStage.cn I x) = Q x) :
    ∀ᵐ y ∂ν, E (CanonStage.cn I (I.G.sec y)) = Q (I.G.sec y) := by
  have h1 := ae_sec_of_ae_lift (G := I.G) ν hνM hL (S := univ) MeasurableSet.univ
    ((CanonData.measurable_lift I7).comp hL.meas).aemeasurable
    (T₀ := {x | E (CanonStage.cn I x) = Q x})
    (measurableSet_eq_fun (hE.comp CanonStage.measurable_cn) hQ) (h.mono fun z hz _ => hz)
  exact h1.mono fun y hy => hy (mem_univ _)

/-- the facts at one visit that do not depend on the stage -/
theorem ae_visit_common [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hFl : FlagE I FI ν Kc Γm Γp Fl) (P : PlaqueAtlas I.G Wf p) {r : ℕ}
    (hr : r + 1 ≤ I.G.V.N - 2) :
    ∀ᵐ ω ∂ν, ∀ j : ℕ, ω ∈ I.G.good ∧
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
      SL2.aSL (-(j : ℝ)) • ω ∈ μ.support ∧
      (∀ k hk, Fl k hk (τB FI (SL2.aSL (-(j : ℝ)) • ω)) =
        SL2.aSL (-(j : ℝ)) • Fl k hk (τB FI ω)) ∧
      (∃ c, frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω)).1 =
        frS FI (r + 1) (Fl (r + 1) hr (τB FI ω)).1 * c) ∧
      (∃ c, frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 =
        frS FI (r + 1) (Fl (r + 1) hr (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 * c) ∧
      (∀ k hk, PerpAt I FI Fl k hk (SL2.aSL (-(j : ℝ)) • ω)) ∧
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-(j : ℝ)) • ω) := by
  have hgood : ∀ᵐ x ∂ν, x ∈ I.G.good := by
    have h0 := ae_of_ae_map (measurable_aSL 0).aemeasurable (hFl.2.2 0)
    filter_upwards [h0] with x hx using (I.G.smul_mem_good_iff _ _).1 hx.1.1
  have hsup : ∀ᵐ x ∂ν, x ∈ μ.support := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνM] with x hx using not_not.1 hx
  refine ae_all_iff.2 fun j => ?_
  have hmj : Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y := measurable_aSL j
  have hpj : IsProbabilityMeasure (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) :=
    (Measure.isProbabilityMeasure_map_iff hmj.aemeasurable).2 inferInstance
  have hUj := fun s => BackwardMoments.map_uSL_bwd ν hU j s
  have hgj := EarlierLaws.ae_good_earlier I ν hgood (-(j : ℝ))
  have hhj := heights_earlier hheight j
  have e1 : ∀ᵐ x ∂ν, ∀ k hk, Fl k hk (τB FI (SL2.aSL (-(j : ℝ)) • x)) =
      SL2.aSL (-(j : ℝ)) • Fl k hk (τB FI x) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun hk =>
      ae_flag_smul FI ν hgood Fl hFl.1 (-(j : ℝ)) (hFl.2.1 j) k hk
  have e2 := ae_nestB hg hκ x₀ ν hgood hU hheight hFl.1 r hr
  have e3 := ae_of_ae_map hmj.aemeasurable (ae_nestB hg hκ x₀ _ hgj hUj hhj (hFl.2.1 j) r hr)
  have e4 : ∀ᵐ x ∂ν, ∀ k hk, PerpAt I FI Fl k hk (SL2.aSL (-(j : ℝ)) • x) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun hk =>
      ae_of_ae_map hmj.aemeasurable (ae_perpAt hg hκ x₀ _ hgj hUj hhj (hFl.2.1 j) k hk)
  have e5 := ae_of_ae_map hmj.aemeasurable (hFl.2.2 j)
  have e6 := measure_eq_zero_iff_ae_notMem.1 (PlaqueAtlasT.earlyPt_mem_ae P ν hνM hνC j)
  filter_upwards [hgood, hsup, e1, e2, e3, e4, e5, e6] with ω a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1, not_not.1 a8, (I.G.smul_mem_support_iff _ _).2 a2, a3, a4, a5, a6, a7⟩

omit [IsProbabilityMeasure ν] in
/-- a measurable part of the visits which read the flag, conull over the stage set -/
theorem exists_flagLabel_of (P : PlaqueAtlas I.G Wf p) (hlab : Measurable lab)
    (hFl : I.IsCanonFlag FI ν Fl) {Pl : ℕ × P.𝒜 → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPl : Measurable Pl) {r : ℕ} (hr : r + 1 ≤ I.G.V.N - 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (h : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, VisitFlag P FI Fl Pl hr j ω)
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : Sat11Com.RetReg P Kr) :
    ∃ T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr,
      ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ T.H j := by
  set B : Set (unitAreaLocus A) := {ω | ¬ (lab ω ∈ S → ∀ j : ℕ, VisitFlag P FI Fl Pl hr j ω)}
  have hB : ν (toMeasurable ν B) = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  obtain ⟨T, hT⟩ := exists_flagLabelIn (I := I) (FI := FI) (Fl := Fl) (hr := hr) hFl.1 hFl.2.1 hPl
    hKr (H := fun _ => lab ⁻¹' S \ toMeasurable ν B)
    (fun _ => (hlab hSm).diff (measurableSet_toMeasurable _ _)) (fun j x hx =>
      not_not.1 (fun hn => hx.2 (subset_toMeasurable _ _ hn)) hx.1 j)
  refine ⟨T, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with ω hω hS j
  rw [hT]
  exact ⟨hS, hω⟩

end Reading

end Sat13Disc
end RationalBilliards
