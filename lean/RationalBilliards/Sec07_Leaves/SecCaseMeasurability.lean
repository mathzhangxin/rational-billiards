/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LabelNullMeasurability
import RationalBilliards.Sec07_Leaves.MultiplierUnderDeck

/-!
# Null measurability of the section sets of the stages

The stage planes are read through the orthogonal projections onto the planes `ℝy + Ê_ℓ` at the
point itself, which are Borel by the graph theorem of Lusin and Souslin
(`measurable_of_measurableSet_graph`); so the set of labels with section volume along a stage plane
is null measurable, at positive and negative stages (`nullMeasurableSet_secAt_gWneg`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace SecCaseMeas

section Graph

variable {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
  [StandardBorelSpace β]

/-- **Borel graph theorem** (Lusin–Souslin): a map between standard Borel spaces with a Borel
graph is Borel. -/
theorem measurable_of_measurableSet_graph {f : α → β}
    (hf : MeasurableSet {q : α × β | q.2 = f q.1}) : Measurable f := by
  intro B hB
  have e : f ⁻¹' B = Prod.fst '' ({q : α × β | q.2 = f q.1} ∩ (univ ×ˢ B)) := by
    ext a
    constructor
    · intro ha
      exact ⟨(a, f a), ⟨rfl, mem_univ _, ha⟩, rfl⟩
    · rintro ⟨⟨a', b⟩, ⟨h1, -, h2⟩, rfl⟩
      change b = f a' at h1
      change f a' ∈ B
      rw [← h1]; exact h2
  rw [e]
  refine (hf.inter (MeasurableSet.univ.prod hB)).image_of_measurable_injOn measurable_fst ?_
  rintro ⟨a, b⟩ ⟨h1, -⟩ ⟨a', b'⟩ ⟨h1', -⟩ h
  change a = a' at h
  change b = f a at h1
  change b' = f a' at h1'
  subst h
  rw [h1, h1']

end Graph

section Proj

variable {d k : ℕ}

/-- the orthogonal projection matrix `M (MᵀM)⁻¹ Mᵀ` onto the column space of `M` -/
noncomputable def prj (M : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M * (M.transpose * M)⁻¹ * M.transpose

lemma measurable_prj {α : Type*} [MeasurableSpace α] {M : α → Matrix (Fin d) (Fin k) ℝ}
    (hM : Measurable M) : Measurable fun x => prj (M x) :=
  measurable_matrix_mul (measurable_matrix_mul hM (measurable_matrix_inv (measurable_matrix_mul
    (measurable_matrix_transpose hM) hM))) (measurable_matrix_transpose hM)

lemma prj_mulVec_mem {M : Matrix (Fin d) (Fin k) ℝ} (v : Fin d → ℝ) :
    prj M *ᵥ v ∈ LinearMap.range M.mulVecLin :=
  ⟨(M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ v), by
    simp only [Matrix.mulVecLin_apply, prj, Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩

lemma transpose_mulVec_sub_prj {M : Matrix (Fin d) (Fin k) ℝ} (hM : 0 < gramDet M)
    (v : Fin d → ℝ) : M.transpose *ᵥ (v - prj M *ᵥ v) = 0 := by
  have hu : IsUnit (M.transpose * M).det := isUnit_iff_ne_zero.2 hM.ne'
  rw [Matrix.mulVec_sub, prj, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]

lemma prj_mulVec_of_mem {M : Matrix (Fin d) (Fin k) ℝ} (hM : 0 < gramDet M) (c : Fin k → ℝ) :
    prj M *ᵥ (M *ᵥ c) = M *ᵥ c := by
  have hu : IsUnit (M.transpose * M).det := isUnit_iff_ne_zero.2 hM.ne'
  have e : prj M * M = M := by
    rw [prj, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, e]

lemma range_prj {M : Matrix (Fin d) (Fin k) ℝ} (hM : 0 < gramDet M) :
    LinearMap.range (prj M).mulVecLin = LinearMap.range M.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact prj_mulVec_mem v
  · rintro _ ⟨c, rfl⟩
    exact ⟨M *ᵥ c, by simp only [Matrix.mulVecLin_apply, prj_mulVec_of_mem hM]⟩

/-- `Mᵀ w = 0` iff `w` is orthogonal to the column space -/
lemma transpose_mulVec_eq_zero_iff (M : Matrix (Fin d) (Fin k) ℝ) (w : Fin d → ℝ) :
    M.transpose *ᵥ w = 0 ↔ ∀ r ∈ LinearMap.range M.mulVecLin, r ⬝ᵥ w = 0 := by
  constructor
  · rintro h _ ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply, dotProduct_comm, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, h, zero_dotProduct]
  · intro h
    funext j
    have := h (M *ᵥ Pi.single j 1) ⟨_, rfl⟩
    rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
    simpa [dotProduct_single] using this

/-- **The projection depends only on the column space** (for frames of full rank). -/
theorem prj_eq_of_range_eq {k' : ℕ} {M : Matrix (Fin d) (Fin k) ℝ}
    {M' : Matrix (Fin d) (Fin k') ℝ} (hM : 0 < gramDet M) (hM' : 0 < gramDet M')
    (h : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin) : prj M = prj M' := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  set u := prj M *ᵥ v
  set u' := prj M' *ᵥ v
  have hu : u ∈ LinearMap.range M'.mulVecLin := h ▸ prj_mulVec_mem v
  have hu' : u' ∈ LinearMap.range M'.mulVecLin := prj_mulVec_mem v
  have h1 : ∀ r ∈ LinearMap.range M'.mulVecLin, r ⬝ᵥ (v - u) = 0 := by
    rw [← h]; exact (transpose_mulVec_eq_zero_iff M _).1 (transpose_mulVec_sub_prj hM v)
  have h2 : ∀ r ∈ LinearMap.range M'.mulVecLin, r ⬝ᵥ (v - u') = 0 :=
    (transpose_mulVec_eq_zero_iff M' _).1 (transpose_mulVec_sub_prj hM' v)
  have hd : u - u' ∈ LinearMap.range M'.mulVecLin := Submodule.sub_mem _ hu hu'
  have h3 : (u - u') ⬝ᵥ (u - u') = 0 := by
    have e : u - u' = (v - u') - (v - u) := by abel
    have := h2 _ hd
    have := h1 _ hd
    rw [e] at *
    rw [dotProduct_sub]
    simp_all
  have h4 : u - u' = 0 := dotProduct_self_eq_zero.1 h3
  exact sub_eq_zero.1 h4

end Proj

section Leaf

open Dynamics Moduli

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} (I : StratumInputs 𝔐 μ)

/-- the domain of the leafwise translations: a vector `u` of `y^⊥` and a point `p` of a complete
component (second row `y`) -/
def TDom : Set ((Fin I.G.V.dV → ℝ) × I.G.Mt) :=
  {q | I.G.comp q.2 ∈ I.G.completeC ∧ I.G.V.Ωf q.1 (I.G.dev q.2).2 = 0}

open Classical in
/-- **The leafwise translation** `T(u, p)`: the point of the component of `p` whose developed rows
are `(x + u, y)` (`Cover.Rw`, which exists and is unique for `u ∈ y^⊥` on a complete component,
Lemma 7.2), and `p` itself off `TDom`.  No choice is involved on `TDom` (uniqueness). -/
noncomputable def Tc (q : (Fin I.G.V.dV → ℝ) × I.G.Mt) : I.G.Mt :=
  if q ∈ TDom I then I.G.Rw q.1 q.2 else q.2

lemma exists_leafTrans {q : (Fin I.G.V.dV → ℝ) × I.G.Mt} (hq : q ∈ TDom I) :
    ∃ p', I.G.comp p' = I.G.comp q.2 ∧ I.G.dev p' = ((I.G.dev q.2).1 + q.1, (I.G.dev q.2).2) := by
  obtain ⟨u, p⟩ := q
  obtain ⟨hb, hΩ⟩ := hq
  dsimp only at hb hΩ ⊢
  obtain ⟨-, -, -, hd⟩ := I.G.sec_spec hb
  obtain ⟨w, hw⟩ := I.G.surj_Φ (I.G.comp p) hb p rfl
  have hdp : I.G.dev p = (I.G.secX (I.G.comp p) + I.G.secι (I.G.comp p) w,
      I.G.secY (I.G.comp p)) := by
    have := hd w
    rwa [hw] at this
  have hu : I.G.secι (I.G.comp p) (I.G.secCoord (I.G.comp p) u) = u :=
    I.G.secι_secCoord hb (by rw [hdp] at hΩ; exact hΩ)
  refine ⟨I.G.Φ (I.G.comp p) (w + I.G.secCoord (I.G.comp p) u), by rw [I.G.comp_Φ _ hb], ?_⟩
  rw [hdp, hd, map_add, hu, add_assoc]

lemma Tc_spec {q : (Fin I.G.V.dV → ℝ) × I.G.Mt} (hq : q ∈ TDom I) :
    I.G.comp (Tc I q) = I.G.comp q.2 ∧
      I.G.dev (Tc I q) = ((I.G.dev q.2).1 + q.1, (I.G.dev q.2).2) := by
  have h := exists_leafTrans I hq
  simp only [Tc, hq, ↓reduceIte, Cover.Rw, h, ↓reduceDIte]
  exact h.choose_spec

lemma Tc_of_not_mem {q : (Fin I.G.V.dV → ℝ) × I.G.Mt} (hq : q ∉ TDom I) : Tc I q = q.2 := by
  simp only [Tc, hq, ↓reduceIte]

lemma comp_Tc (q : (Fin I.G.V.dV → ℝ) × I.G.Mt) : I.G.comp (Tc I q) = I.G.comp q.2 := by
  by_cases hq : q ∈ TDom I
  · exact (Tc_spec I hq).1
  · rw [Tc_of_not_mem I hq]

/-- **The leafwise translation in section coordinates**: `T(ι_b v, Φ_b w) = Φ_b(w + v)`. -/
lemma Tc_Φ {b : I.G.Cmp} (hb : b ∈ I.G.completeC) (v w : Fin (I.G.V.dV - 1) → ℝ) :
    Tc I (I.G.secι b v, I.G.Φ b w) = I.G.Φ b (w + v) := by
  obtain ⟨-, -, hιy, hd⟩ := I.G.sec_spec hb
  have hq : (I.G.secι b v, I.G.Φ b w) ∈ TDom I := by
    refine ⟨by rw [I.G.comp_Φ b hb]; exact hb, ?_⟩
    change I.G.V.Ωf (I.G.secι b v) (I.G.dev (I.G.Φ b w)).2 = 0
    rw [hd]; exact hιy v
  obtain ⟨h1, h2⟩ := Tc_spec I hq
  have hp : I.G.comp (I.G.Φ b (w + v)) ∈ I.G.completeC := by rw [I.G.comp_Φ b hb]; exact hb
  refine I.G.eq_of_dev_fst_eq hp ?_ ?_
  · rw [h1, I.G.comp_Φ b hb, I.G.comp_Φ b hb]
  · rw [h2, hd, hd, map_add, add_assoc]

lemma measurable_Ωf : Measurable fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) =>
    I.G.V.Ωf q.1 q.2 := by
  have e : (fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) => I.G.V.Ωf q.1 q.2) =
      fun q => q.1 ⬝ᵥ (I.omM *ᵥ q.2) := funext fun q => I.Ωf_eq_dot q.1 q.2
  rw [e]
  have h2 : Continuous fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) => I.omM *ᵥ q.2 :=
    (Matrix.mulVecLin I.omM).continuous_of_finiteDimensional.comp continuous_snd
  exact (continuous_fst.dotProduct h2).measurable

lemma measurableSet_TDom : MeasurableSet (TDom I) :=
  (I.G.measurable_comp.comp measurable_snd I.G.measurableSet_completeC).inter
    (measurableSet_eq_fun ((measurable_Ωf I).comp (measurable_fst.prodMk
      (measurable_snd.comp (I.G.dev_cont.measurable.comp measurable_snd)))) measurable_const)

/-- **Joint measurability of the leafwise translations** (Borel graph theorem): the graph of
`T` is Borel (the component index is Borel with a measurable diagonal, `dev` is continuous, and
on `TDom` the translated point is the unique point of the component with the translated first
row). -/
theorem measurable_Tc (I7 : Sec7Inputs I.G) : Measurable (Tc I) := by
  have := I7.standardBorel
  have := I7.measurableEq
  apply measurable_of_measurableSet_graph
  have e : {r : ((Fin I.G.V.dV → ℝ) × I.G.Mt) × I.G.Mt | r.2 = Tc I r.1} =
      ((TDom I ×ˢ univ) ∩ ({r | I.G.comp r.2 = I.G.comp r.1.2} ∩
        {r | I.G.dev r.2 = ((I.G.dev r.1.2).1 + r.1.1, (I.G.dev r.1.2).2)})) ∪
      ((TDom I)ᶜ ×ˢ univ ∩ {r | r.2 = r.1.2}) := by
    ext ⟨q, p'⟩
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true,
      mem_compl_iff]
    by_cases hq : q ∈ TDom I
    · obtain ⟨h1, h2⟩ := Tc_spec I hq
      simp only [hq, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro rfl; exact ⟨h1, h2⟩
      · rintro ⟨h3, h4⟩
        refine I.G.eq_of_dev_fst_eq (p := Tc I q) (by rw [h1]; exact hq.1) (by rw [h3, h1])
          (by rw [h4, h2])
    · simp only [hq, false_and, not_false_eq_true, true_and, false_or, Tc_of_not_mem I hq]
  rw [e]
  refine ((measurableSet_TDom I).prod MeasurableSet.univ).inter ((measurableSet_eq_fun
    (I.G.measurable_comp.comp measurable_snd)
    (I.G.measurable_comp.comp (measurable_snd.comp measurable_fst))).inter
    (measurableSet_eq_fun (I.G.dev_cont.measurable.comp measurable_snd) ?_)) |>.union
    (((measurableSet_TDom I).compl.prod MeasurableSet.univ).inter
      (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)))
  have hd : Measurable fun r : ((Fin I.G.V.dV → ℝ) × I.G.Mt) × I.G.Mt => I.G.dev r.1.2 :=
    I.G.dev_cont.measurable.comp (measurable_snd.comp measurable_fst)
  exact (measurable_fst.comp hd |>.add (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp hd)

/-- the leafwise translations along a field of matrices `P`, by the rational vector `q`:
`p ↦ T(P(p) q, p)` -/
noncomputable def τP (P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (q : Fin I.G.V.dV → ℚ) (p : I.G.Mt) : I.G.Mt :=
  Tc I (P p *ᵥ (fun i => (q i : ℝ)), p)

lemma measurable_τP (I7 : Sec7Inputs I.G) {P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hP : Measurable P) (q : Fin I.G.V.dV → ℚ) : Measurable (τP I P q) := by
  have h1 : Measurable fun p => P p *ᵥ (fun i => (q i : ℝ)) :=
    (continuous_id.matrix_mulVec continuous_const).measurable.comp hP
  exact (measurable_Tc I I7).comp (h1.prodMk measurable_id)

lemma comp_τP (P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (q : Fin I.G.V.dV → ℚ)
    (p : I.G.Mt) : I.G.comp (τP I P q p) = I.G.comp p :=
  comp_Tc I _

/-- the coordinate map is a left inverse of `ι_b` -/
lemma secCoord_secι {b : I.G.Cmp} (hb : b ∈ I.G.completeC) (w : Fin (I.G.V.dV - 1) → ℝ) :
    I.G.secCoord b (I.G.secι b w) = w := by
  obtain ⟨hι, -, hιy, -⟩ := I.G.sec_spec hb
  exact hι (I.G.secι_secCoord hb (hιy w))

lemma dev_snd_of_comp {b : I.G.Cmp} (hb : b ∈ I.G.completeC) {p : I.G.Mt}
    (hp : I.G.comp p = b) : (I.G.dev p).2 = I.G.secY b := by
  obtain ⟨-, -, -, hd⟩ := I.G.sec_spec hb
  obtain ⟨w, rfl⟩ := I.G.surj_Φ b hb p hp
  rw [hd]

/-- On a complete component, the translation along `u ∈ y^⊥` is the translation by `coord_b u`
in section coordinates. -/
lemma Tc_Φ' {b : I.G.Cmp} (hb : b ∈ I.G.completeC) {u : Fin I.G.V.dV → ℝ}
    (hu : I.G.V.Ωf u (I.G.secY b) = 0) (w : Fin (I.G.V.dV - 1) → ℝ) :
    Tc I (u, I.G.Φ b w) = I.G.Φ b (w + I.G.secCoord b u) := by
  have e := Tc_Φ I hb (I.G.secCoord b u) w
  rwa [I.G.secι_secCoord hb hu] at e

/-- **The projection data of a stage** (all pointwise, no choice): on a set `Gs` of centers of
full counting-lift measure, the matrices `P p` are constant on components, their columns lie in
`y^⊥`, and the stage subspace is `coord_b(S(η) + range P(p))`. -/
structure ProjData (η : Measure (unitAreaLocus A))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (Gs : Set I.G.Mt) : Prop where
  ae_mem : ∀ᵐ p ∂(I.G.lift η), p ∈ Gs
  const : ∀ p ∈ Gs, ∀ p' ∈ Gs, I.G.comp p = I.G.comp p' → P p = P p'
  perp : ∀ p ∈ Gs, I.G.comp p ∈ I.G.completeC → ∀ x, I.G.V.Ωf (P p *ᵥ x) (I.G.dev p).2 = 0
  le : ∀ p ∈ Gs, I.G.comp p ∈ I.G.completeC → ∀ w ∈ Wf (I.G.comp p),
    ∃ s ∈ I.relStab η, ∃ x, I.G.secι (I.G.comp p) w = s + P p *ᵥ x
  ge : ∀ p ∈ Gs, I.G.comp p ∈ I.G.completeC → ∀ x,
    I.G.secCoord (I.G.comp p) (P p *ᵥ x) ∈ Wf (I.G.comp p)

variable {I}

/-- the leaf of a disintegration over the components is carried by its component -/
lemma ae_comp_eq (I7 : Sec7Inputs I.G) {m : Measure I.G.Mt} {β : Measure I.G.Cmp}
    {κ' : I.G.Cmp → Measure I.G.Mt} (hdis : IsFiberDisintegration m I.G.comp β κ')
    (b : I.G.Cmp) : ∀ᵐ p ∂κ' b, I.G.comp p = b := by
  have := I7.measurableEq
  have h := hdis.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  rw [ae_iff]
  exact h

/-- on a leaf meeting `Gs`, the translations along `P` are the translations along one matrix -/
lemma exists_base {η : Measure (unitAreaLocus A)}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {Gs : Set I.G.Mt}
    (H : ProjData I η Wf P Gs) {k : Measure I.G.Mt} (hk : k ≠ 0) {b : I.G.Cmp}
    (hG : ∀ᵐ p ∂k, p ∈ Gs) (hc : ∀ᵐ p ∂k, I.G.comp p = b) :
    ∃ p₀ ∈ Gs, I.G.comp p₀ = b ∧ ∀ q, ∀ᵐ p ∂k,
      τP I P q p = Tc I (P p₀ *ᵥ (fun i => (q i : ℝ)), p) := by
  have : (ae k).NeBot := ae_neBot.2 hk
  obtain ⟨p₀, hp₀G, hp₀b⟩ := (hG.and hc).exists
  refine ⟨p₀, hp₀G, hp₀b, fun q => ?_⟩
  filter_upwards [hG, hc] with p hp hpb
  rw [τP, H.const p hp p₀ hp₀G (by rw [hpb, hp₀b])]

/-- the translation along `P(p₀) q` acts on the component of `p₀` as a section translation -/
lemma τ_Φ {η : Measure (unitAreaLocus A)}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {Gs : Set I.G.Mt}
    (H : ProjData I η Wf P Gs) {p₀ : I.G.Mt} (hp₀ : p₀ ∈ Gs) {b : I.G.Cmp}
    (hb : b ∈ I.G.completeC) (hp₀b : I.G.comp p₀ = b) (x : Fin I.G.V.dV → ℝ)
    (w : Fin (I.G.V.dV - 1) → ℝ) :
    Tc I (P p₀ *ᵥ x, I.G.Φ b w) = I.G.Φ b (w + I.G.secCoord b (P p₀ *ᵥ x)) := by
  refine Tc_Φ' I hb ?_ w
  rw [← dev_snd_of_comp I hb hp₀b]
  exact H.perp p₀ hp₀ (by rw [hp₀b]; exact hb) x

/-- **The section hypothesis of a stage is the invariance of the counting lift under countably
many choice-free leafwise translations** (Section 7.4 with the definition of `S(η)`, tex
2427–2445, 2462–2482): given projection data, `SecAt Wf η` holds iff the counting lift of `η` is
invariant under `p ↦ T(P(p) q, p)` for every rational vector `q`.

`→`: a flat leaf is invariant under the translation by `coord_b(P(p₀) q) ∈ W_b`, and the
counting lift is the integral of the leaves.  `←`: the countably many maps preserve the lift and
the components, hence almost every leaf (`ae_leaf_map_eq`); together with the relative
translations by a dense set of `S(η)` they give invariance of the section leaf under a dense
subset of `coord_b(S(η) + range P(p₀)) ⊇ W_b`; closures (`map_add_eq_of_subset_closure`) and
`flatAlong_of_map_add_eq`. -/
theorem secAt_iff_map_τP (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hP : Measurable P) {Gs : Set I.G.Mt}
    (H : ProjData I η Wf P Gs) :
    I.SecAt Wf η ↔ ∀ q : Fin I.G.V.dV → ℚ, (I.G.lift η).map (τP I P q) = I.G.lift η := by
  constructor
  · intro hsec q
    obtain ⟨hβ, hdis⟩ := I.secDis_spec I7 η
    set β := (I.secDis η).1
    set κ' := (I.secDis η).2
    have hτm := measurable_τP I I7 hP q
    have hleaf : ∀ᵐ b ∂β, (κ' b).map (τP I P q) = κ' b := by
      filter_upwards [hsec β κ' inferInstance hdis, CD2.ae_leaf_of_ae hdis H.ae_mem]
        with b hb hG
      by_cases h0 : κ' b = 0
      · rw [h0, Measure.map_zero]
      by_cases hbc : b ∈ I.G.completeC
      · obtain ⟨p₀, hp₀, hp₀b, hτ⟩ := exists_base H h0 hG (ae_comp_eq I7 hdis b)
        have hflat := hb hbc
        set x : Fin I.G.V.dV → ℝ := fun i => (q i : ℝ)
        have hv : I.G.secCoord b (P p₀ *ᵥ x) ∈ Wf b := by
          have := H.ge p₀ hp₀ (by rw [hp₀b]; exact hbc) x
          rwa [hp₀b] at this
        have hm' : Measurable fun p => Tc I (P p₀ *ᵥ x, p) :=
          (measurable_Tc I I7).comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_congr (hτ q)]
        have hmap := I.G.map_secLeaf I7 hdis hbc
        rw [← hmap, Measure.map_map hm' (I.G.measurable_Φ b)]
        have hc : (fun p => Tc I (P p₀ *ᵥ x, p)) ∘ I.G.Φ b =
            I.G.Φ b ∘ (· + I.G.secCoord b (P p₀ *ᵥ x)) :=
          funext fun w => τ_Φ H hp₀ hbc hp₀b x w
        rw [hc, ← Measure.map_map (I.G.measurable_Φ b) (measurable_add_const _),
          hflat.map_add_eq hv]
      · have hid : ∀ᵐ p ∂κ' b, τP I P q p = id p := by
          filter_upwards [ae_comp_eq I7 hdis b] with p hp
          refine Tc_of_not_mem I fun hT => hbc ?_
          rw [← hp]; exact hT.1
        rw [Measure.map_congr hid, Measure.map_id]
    ext E hE
    rw [Measure.map_apply hτm hE, hdis.measure_eq _ (hτm hE), hdis.measure_eq _ hE]
    refine lintegral_congr_ae (hleaf.mono fun b hb => ?_)
    change κ' b (τP I P q ⁻¹' E) = κ' b E
    rw [← Measure.map_apply hτm hE, hb]
  · intro hinv β κ' hβ hdis
    set S := I.relStab η with hSdef
    obtain ⟨s0, hs0c, hs0d⟩ := TopologicalSpace.exists_countable_dense S
    set D : Set (Fin I.G.V.dV → ℝ) := Subtype.val '' s0 with hD
    have hDc : D.Countable := hs0c.image _
    have hDS : ∀ d ∈ D, d ∈ S := by rintro _ ⟨d, -, rfl⟩; exact d.2
    have hSD : (S : Set (Fin I.G.V.dV → ℝ)) ⊆ closure D := fun v hv => by
      have h1 : (⟨v, hv⟩ : S) ∈ closure s0 := by rw [hs0d.closure_eq]; exact mem_univ _
      exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, h1, rfl⟩
    have : Countable D := hDc.to_subtype
    let τ : (Fin I.G.V.dV → ℚ) ⊕ D → I.G.Mt → I.G.Mt :=
      Sum.elim (fun q => τP I P q) (fun d => I.G.Rwc (d : Fin I.G.V.dV → ℝ))
    have hdK : ∀ d : D, (d : Fin I.G.V.dV → ℝ) ∈ I.G.V.K := fun d =>
      I.relStab_le_K η (hDS _ d.2)
    have hτm : ∀ i, Measurable (τ i) := by
      rintro (q | d)
      · exact measurable_τP I I7 hP q
      · exact I.measurable_Rwc (hdK d)
    have hπτ : ∀ i p, I.G.comp (τ i p) = I.G.comp p := by
      rintro (q | d) p
      · exact comp_τP I P q p
      · exact I.G.comp_Rwc _ p
    have hmτ : ∀ i, (I.G.lift η).map (τ i) = I.G.lift η := by
      rintro (q | d)
      · exact hinv q
      · exact I.map_Rwc_of_mem_relStab (hDS _ d.2)
    have hloc := Cover.ae_isLocallyFiniteMeasure_leaf I7 η hdis
    have key := ae_leaf_map_eq hdis hloc τ hτm hπτ hmτ
    filter_upwards [key, hloc, CD2.ae_leaf_of_ae hdis H.ae_mem] with b hb hbloc hG hbc
    have hθloc := Cover.secLeaf_isLocallyFiniteMeasure I7 (κ' := κ') hbc
    set θ := I.G.secLeaf κ' b with hθ
    by_cases h0 : κ' b = 0
    · have e : θ = 0 := by simp [hθ, Cover.secLeaf, h0]
      rw [e]
      exact flatAlong_of_map_add_eq _ _ fun v _ => Measure.map_zero _
    obtain ⟨p₀, hp₀, hp₀b, hτ⟩ := exists_base H h0 hG (ae_comp_eq I7 hdis b)
    -- invariance under the translations `coord_b (P p₀ q)`
    have h1 : ∀ v ∈ range (fun q : Fin I.G.V.dV → ℚ =>
        I.G.secCoord b (P p₀ *ᵥ (fun i => (q i : ℝ)))), θ.map (· + v) = θ := by
      rintro _ ⟨q, rfl⟩
      have hm' : Measurable fun p => Tc I (P p₀ *ᵥ (fun i => (q i : ℝ)), p) :=
        (measurable_Tc I I7).comp (measurable_const.prodMk measurable_id)
      have hinvq : (κ' b).map (fun p => Tc I (P p₀ *ᵥ (fun i => (q i : ℝ)), p)) = κ' b := by
        rw [← Measure.map_congr (hτ q)]
        exact hb (Sum.inl q)
      exact Cover.secLeaf_map_add_eq I7 hdis hbc hm' _ (fun w => τ_Φ H hp₀ hbc hp₀b _ w) hinvq
    have h2 : ∀ v ∈ I.G.secCoord b '' D, θ.map (· + v) = θ := by
      rintro _ ⟨d, hd, rfl⟩
      exact Cover.secLeaf_map_add_eq I7 hdis hbc (hτm (Sum.inr ⟨d, hd⟩)) _
        (fun w => I.G.Rwc_Φ hbc (hdK ⟨d, hd⟩) w) (hb (Sum.inr ⟨d, hd⟩))
    -- closures
    have hT1 : range (fun x : Fin I.G.V.dV → ℝ => I.G.secCoord b (P p₀ *ᵥ x)) ⊆
        closure (range fun q : Fin I.G.V.dV → ℚ =>
          I.G.secCoord b (P p₀ *ᵥ (fun i => (q i : ℝ)))) := by
      have hc : Continuous fun x : Fin I.G.V.dV → ℝ => I.G.secCoord b (P p₀ *ᵥ x) :=
        (I.G.secCoord b).continuous_of_finiteDimensional.comp
          (continuous_const.matrix_mulVec continuous_id)
      have hdr : DenseRange fun q : Fin I.G.V.dV → ℚ => fun i => (q i : ℝ) :=
        DenseRange.piMap (fun _ => Rat.denseRange_cast)
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ closure (range fun q : Fin I.G.V.dV → ℚ => fun i => (q i : ℝ)) := by
        rw [hdr.closure_range]; exact mem_univ x
      have h := image_closure_subset_closure_image hc ⟨x, hx, rfl⟩
      rwa [← range_comp] at h
    have hT2 : I.G.secCoord b '' (S : Set (Fin I.G.V.dV → ℝ)) ⊆
        closure (I.G.secCoord b '' D) :=
      (image_mono hSD).trans (image_closure_subset_closure_image
        (LinearMap.continuous_of_finiteDimensional _))
    have h1' := map_add_eq_of_subset_closure θ hT1 h1
    have h2' := map_add_eq_of_subset_closure θ hT2 h2
    refine flatAlong_of_map_add_eq _ θ fun v hv => ?_
    obtain ⟨s, hs, x, hx⟩ := H.le p₀ hp₀ (by rw [hp₀b]; exact hbc) v (by rw [hp₀b]; exact hv)
    rw [hp₀b] at hx
    have hv' : v = I.G.secCoord b s + I.G.secCoord b (P p₀ *ᵥ x) := by
      rw [← map_add, ← hx, secCoord_secι I hbc]
    have hc : (fun y => y + v) = (fun y => y + I.G.secCoord b (P p₀ *ᵥ x)) ∘
        (fun y => y + I.G.secCoord b s) := by
      funext y; simp [hv', add_assoc]
    rw [hc, ← Measure.map_map (measurable_add_const _) (measurable_add_const _),
      h2' _ ⟨s, hs, rfl⟩, h1' _ ⟨x, rfl⟩]

end Leaf

/-! ### Giry measurability of the invariance tests -/

section Giry

open Dynamics Moduli LabelNullMeas LabelNullMeasS

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} (I : StratumInputs 𝔐 μ)

/-- **The counting lift is a measurable function of the measure downstairs** (Giry σ-algebra):
`η ↦ m_η(E) = ∫ #(pr⁻¹{x} ∩ E) dη(x)` with a Borel counting function
(`measurable_encard_fiber`, Lusin–Souslin on the injective patches). -/
theorem measurable_lift_apply (I7 : Sec7Inputs I.G) {E : Set I.G.Mt} (hE : MeasurableSet E) :
    Measurable fun η : Measure (unitAreaLocus A) => I.G.lift η E := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨V, hVm, hVc, hVi⟩ := exists_injCover I I7
  have hc := measurable_encard_fiber (Λ := Fin I.G.V.dV → ℝ) I.G.pr_cont.measurable V hVm hVc
    hVi (MeasurableSet.univ.prod hE)
  have hc' : Measurable fun x : unitAreaLocus A =>
      (({p | I.G.pr p = x ∧ p ∈ E}).encard : ℝ≥0∞) := by
    have h := hc.comp (measurable_const.prodMk measurable_id
      (f := fun _ : unitAreaLocus A => (0 : Fin I.G.V.dV → ℝ)))
    simp only [Function.comp_def, mem_prod, mem_univ, true_and] at h
    exact h
  have e : (fun η : Measure (unitAreaLocus A) => I.G.lift η E) =
      fun η => ∫⁻ x, (({p | I.G.pr p = x ∧ p ∈ E}).encard : ℝ≥0∞) ∂η :=
    funext fun η => lift_eq_lintegral I η hE
  rw [e]
  exact Measure.measurable_lintegral hc'

/-- **Invariance of the counting lift under a measurable map is tested on a countable family of
open sets** (`map_Rwc_eq_iff` for any measurable `τ`): the lift of a finite measure is locally
finite. -/
theorem map_eq_iff_piBasis (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] {τ : I.G.Mt → I.G.Mt} (hτ : Measurable τ) :
    (I.G.lift η).map τ = I.G.lift η ↔
      ∀ U ∈ piBasis I.G.Mt, I.G.lift η (τ ⁻¹' U) = I.G.lift η U := by
  have hloc := I.isLocallyFiniteMeasure_lift I7 η
  constructor
  · intro h U hU
    rw [← Measure.map_apply hτ (isOpen_of_mem_piBasis _ hU).measurableSet, h]
  · intro h
    symm
    refine Measure.ext_of_generateFrom_of_cover_subset
      (measurableSpace_eq_generateFrom_piBasis I.G.Mt) (isPiSystem_piBasis I.G.Mt)
      (T := {U ∈ piBasis I.G.Mt | I.G.lift η U ≠ ∞}) (fun U hU => hU.1)
      ((countable_piBasis _).mono fun U hU => hU.1) ?_ (fun U hU => hU.2) ?_
    · ext p
      simp only [mem_sUnion, mem_univ, iff_true]
      obtain ⟨N, hN, hNfin⟩ := (I.G.lift η).finiteAt_nhds p
      obtain ⟨b, hb, hpb, hbN⟩ := (TopologicalSpace.isBasis_countableBasis _).mem_nhds_iff.1 hN
      exact ⟨b, ⟨mem_piBasis_of_mem _ hb, ((measure_mono hbN).trans_lt hNfin).ne⟩, hpb⟩
    · intro U hU
      rw [Measure.map_apply hτ (isOpen_of_mem_piBasis _ hU).measurableSet, h U hU]

/-- the Giry-measurable set of measures whose counting lift passes the countably many tests of
invariance under the maps `τ i` -/
def InvSet {ι : Type*} (τ : ι → I.G.Mt → I.G.Mt) : Set (Measure (unitAreaLocus A)) :=
  {η | ∀ i, ∀ U ∈ piBasis I.G.Mt, I.G.lift η (τ i ⁻¹' U) = I.G.lift η U}

theorem measurableSet_invSet (I7 : Sec7Inputs I.G) {ι : Type*} [Countable ι]
    {τ : ι → I.G.Mt → I.G.Mt} (hτ : ∀ i, Measurable (τ i)) : MeasurableSet (InvSet I τ) := by
  have e : InvSet I τ = ⋂ i, ⋂ U : piBasis I.G.Mt,
      {η | I.G.lift η (τ i ⁻¹' (U : Set I.G.Mt)) = I.G.lift η U} := by
    ext η
    simp only [InvSet, mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun U => measurableSet_eq_fun ?_ ?_
  · exact measurable_lift_apply I I7 ((hτ i) (isOpen_of_mem_piBasis _ U.2).measurableSet)
  · exact measurable_lift_apply I I7 (isOpen_of_mem_piBasis _ U.2).measurableSet

theorem mem_invSet_iff (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {ι : Type*} {τ : ι → I.G.Mt → I.G.Mt} (hτ : ∀ i, Measurable (τ i)) :
    η ∈ InvSet I τ ↔ ∀ i, (I.G.lift η).map (τ i) = I.G.lift η :=
  forall_congr' fun i => (map_eq_iff_piBasis I I7 η (hτ i)).symm

/-- **Null measurability for the law of the labels from a pointwise characterization on a
measurable set of full mass.**  If a set `T` of measures agrees with a Giry-measurable set `M` on
a Giry-measurable set `Gd` whose preimage under the labelling is conull, then `T` is null
measurable for `ν.map lab`. -/
theorem nullMeasurableSet_of_agree {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    {T M Gd : Set (Measure (unitAreaLocus A))} (hM : MeasurableSet M) (hGd : MeasurableSet Gd)
    (hGd0 : ∀ᵐ z ∂ν, lab z ∈ Gd) (hTM : ∀ η ∈ Gd, (η ∈ T ↔ η ∈ M)) :
    NullMeasurableSet T (ν.map lab) := by
  have hae : ∀ᵐ η ∂(ν.map lab), η ∈ Gd := by
    rw [ae_iff]
    change (ν.map lab) Gdᶜ = 0
    rw [Measure.map_apply hlab hGd.compl]
    exact ae_iff.1 hGd0
  refine hM.nullMeasurableSet.congr ?_
  filter_upwards [hae] with η hη
  exact (hTM η hη).symm

end Giry

/-! ### The positive stages -/

section Pos

open Dynamics Moduli LabelNullMeas LabelNullMeasS

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} (I : StratumInputs 𝔐 μ)
  (FI : FlatInputs I.G) (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The field of projections onto the relative planes** `ℝy + Ê_ℓ` at the centers
(`relPl`, the point-level frames of Lemma 5.7): no component reading, no choice. -/
noncomputable def Ppos (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
    Cover.FlatBundle.bSub FI k) (ℓ : ℕ) (p : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  prj (I.relPl FI Fl ℓ p)

/-- the good centers: lifts of base points satisfying the reading predicate of Lemma 5.7 -/
def GsPos (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) :
    Set I.G.Mt :=
  {p | I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr p)}

lemma measurable_Ppos {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
    Cover.FlatBundle.bSub FI k} (hFl : ∀ k hk, Measurable (Fl k hk)) (ℓ : ℕ) :
    Measurable (Ppos I FI Fl ℓ) :=
  measurable_prj (I.measurable_relPl FI Fl hFl ℓ)

/-- **Projection data of the positive generic stages** (`gWpos`, read at the reading center of
Lemma 5.7): at a good center `p` of a complete component `b`,
`ι_b(W_ℓ) = S(η) + (ℝy + Ê_ℓ)(p)` (`map_gWpos_eq` at the reading center, which is a good center
of the same component, and Lemma 5.7 for two centers, `range_relPl_eq_of_good`); the relative
plane lies in `y^⊥` (`dev_snd_mem_omegaPerp`).

Hypotheses: `hR` (G: the return charts of Lemma 5.7), `hgap` (Theorem 3.1, `gap_Γ`), `hη` (the
reading predicate holds `η`-almost surely; for the labels, from `ae_baseGood`, `ae_gd57` and
`ae_ae_of_bind`). -/
theorem projData_pos
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (η : Measure (unitAreaLocus A))
    (hη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) :
    ProjData I η (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) (Ppos I FI Fl ℓ)
      (GsPos I FI Kc Γm Γp Fl) := by
  set R := I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) with hRdef
  have hG57 : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, I.Good57 FI Fl Kc Γm Γp p := fun p hp => hp.2 p rfl
  have hgd : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, I.G.pr p ∈ I.G.good := fun p hp => hp.1.1
  have hNB : ℓ ≤ I.G.V.N - 2 := hℓ.trans (Nat.div_le_self _ _)
  have hfull : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, 0 < gramDet (I.relPl FI Fl ℓ p) := fun p hp =>
    I.gramDet_snoc_ptLift_pos FI Fl ℓ hNB (hgd p hp)
  have hrange : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, LinearMap.range (Ppos I FI Fl ℓ p).mulVecLin =
      LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin := fun p hp => range_prj (hfull p hp)
  -- the stage plane at a good center
  have key : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, I.G.comp p ∈ I.G.completeC →
      (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p)).map (I.G.secι (I.G.comp p)) =
        I.relStab η ⊔ LinearMap.range (Ppos I FI Fl ℓ p).mulVecLin := by
    intro p hp hb
    obtain ⟨w, hw⟩ := I.G.surj_Φ (I.G.comp p) hb p rfl
    have hex : ∃ w, R (I.G.pr (I.G.Φ (I.G.comp p) w)) := ⟨w, by rw [hw]; exact hp⟩
    have hRb := I.G.rdPt_spec hex
    have hg : I.BaseGood FI Fl ((I.genI R).basePt (I.G.comp p)) := by
      rw [I.genI_basePt]; exact hRb.1
    rw [I.map_gWpos_eq FI Fl _ hb hg η hℓ]
    have hrd : I.Good57 FI Fl Kc Γm Γp (I.rdC R (I.G.comp p)) := hRb.2 _ rfl
    have hcomp : I.G.comp (I.rdC R (I.G.comp p)) = I.G.comp p := I.G.comp_Φ _ hb _
    rw [I.range_relPl_eq_of_good hR hgap hℓ hrd (hG57 p hp) hcomp, hrange p hp]
  refine ⟨?_, fun p hp p' hp' hc => ?_, fun p hp _ x => ?_, fun p hp hb w hw => ?_,
    fun p hp hb x => ?_⟩
  · refine I.ae_lift_of_ae η (hη.mono fun x hx p hp => ?_)
    change R (I.G.pr p)
    rw [hp]; exact hx
  · exact prj_eq_of_range_eq (hfull p hp) (hfull p' hp')
      (I.range_relPl_eq_of_good hR hgap hℓ (hG57 p hp) (hG57 p' hp') hc)
  · have hm : Ppos I FI Fl ℓ p *ᵥ x ∈ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin :=
      prj_mulVec_mem x
    have h0 := I.dev_snd_mem_omegaPerp FI Fl ℓ (hgd p hp) _ hm
    rw [I.Ωf_anti, h0, neg_zero]
  · have hmem := Submodule.mem_map_of_mem (f := I.G.secι (I.G.comp p)) hw
    rw [key p hp hb] at hmem
    obtain ⟨s, hs, r, ⟨x, rfl⟩, hsr⟩ := Submodule.mem_sup.1 hmem
    exact ⟨s, hs, x, hsr.symm⟩
  · have hmem : Ppos I FI Fl ℓ p *ᵥ x ∈
        (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p)).map
          (I.G.secι (I.G.comp p)) := by
      rw [key p hp hb]
      exact Submodule.mem_sup_right ⟨x, rfl⟩
    obtain ⟨w, hw, hιw⟩ := Submodule.mem_map.1 hmem
    rw [← hιw, secCoord_secι I hb]
    exact hw

/-- **Null measurability of a section set from projection data** for the law of the labels.
On the Giry-measurable set of finite measures carried by a predicate `Rp` (conull for the
labels), `{η | SecAt (Wf η) η}` equals the Giry-measurable set of measures whose counting lift is
invariant under the countably many leafwise translations along `P` (`secAt_iff_map_τP`,
`measurableSet_invSet`).

Hypotheses: `I7` (G), `hP` (measurability of the projection field), `hPD` (projection data for
every finite measure carried by `Rp`), `hbind`, `hprob` (D: the labels disintegrate `ν` into
finite measures, Definition 2.4, `LabelData`), `hRν` (`Rp` holds `ν`-almost surely). -/
theorem nullMeasurableSet_secAt_of_projData (I7 : Sec7Inputs I.G)
    (Wf : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {P : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hP : Measurable P) (Gs : Set I.G.Mt)
    (Rp : unitAreaLocus A → Prop)
    (hPD : ∀ η : Measure (unitAreaLocus A), IsFiniteMeasure η → (∀ᵐ x ∂η, Rp x) →
      ProjData I η (Wf η) P Gs)
    (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : Measurable lab) (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, Rp x) :
    NullMeasurableSet {η | I.SecAt (Wf η) η} (ν.map lab) := by
  set Bad := toMeasurable ν {x | ¬ Rp x} with hBad
  have hBadm : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have hBad0 : ν Bad = 0 := by rw [hBad, measure_toMeasurable]; exact ae_iff.1 hRν
  set Gd : Set (Measure (unitAreaLocus A)) := {η | η univ ≠ ∞ ∧ η Bad = 0} with hGddef
  have hGd : MeasurableSet Gd :=
    ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton ∞).compl).inter
      ((Measure.measurable_coe hBadm) (measurableSet_singleton 0))
  have hGd0 : ∀ᵐ z ∂ν, lab z ∈ Gd := by
    have h1 : ∫⁻ z, lab z Bad ∂ν = 0 := by
      rw [← Measure.bind_apply hBadm hlab.aemeasurable, ← hbind]; exact hBad0
    have h2 := (lintegral_eq_zero_iff ((Measure.measurable_coe hBadm).comp hlab)).1 h1
    filter_upwards [h2, hprob] with z hz hfin
    exact ⟨measure_ne_top _ _, hz⟩
  refine nullMeasurableSet_of_agree hlab
    (measurableSet_invSet I I7 (measurable_τP I I7 hP)) hGd hGd0 fun η hη => ?_
  have hfin : IsFiniteMeasure η := ⟨lt_top_iff_ne_top.2 hη.1⟩
  have hη' : ∀ᵐ x ∂η, Rp x := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => subset_toMeasurable ν {x | ¬ Rp x} hx) hη.2
  rw [mem_invSet_iff I I7 η (measurable_τP I I7 hP)]
  exact secAt_iff_map_τP I7 η hP (hPD η hfin hη')

/-- **Null measurability of the section set of a positive stage** `{η | SecAt (W_ℓ(η)) η}`
(`W_ℓ = gWpos ℓ`, `ℓ ≤ n`) for the law of the labels (`nullMeasurableSet_secAt_of_projData` with
`projData_pos`).  Hypotheses: `I7` (G), `hFl` (D: the canonical flag is measurable), `hR` (G:
return charts of Lemma 5.7), `hgap` (Theorem 3.1), `hbind`, `hprob` (D), `hRν` (the reading
predicate holds `ν`-almost surely). -/
theorem nullMeasurableSet_secAt_gWpos (I7 : Sec7Inputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : Measurable lab) (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {ℓ : ℕ}
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η}
      (ν.map lab) :=
  nullMeasurableSet_secAt_of_projData I I7 (fun η => I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η)
    (measurable_Ppos I FI hFl ℓ) (GsPos I FI Kc Γm Γp Fl) _
    (fun η _ hη => projData_pos I FI Kc Γm Γp Fl hR hgap hℓ η hη) ν lab hlab hbind hprob hRν

/-! ### The negative stages -/

/-- **The field of projections onto `(ℝy + Ê_k)^{⊥_Ω}`** at the centers: `1 - prj (Ω [Ê_k | y])`
(the Euclidean complement of `Ω(ℝy + Ê_k)`, which is the `Ω`-orthogonal, `mem_omegaPerp_range_iff`;
tex 2492–2499). -/
noncomputable def Pneg (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
    Cover.FlatBundle.bSub FI k) (k : ℕ) (p : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  1 - prj (I.omM * I.relPl FI Fl k p)

lemma measurable_Pneg {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
    Cover.FlatBundle.bSub FI k} (hFl : ∀ k hk, Measurable (Fl k hk)) (k : ℕ) :
    Measurable (Pneg I FI Fl k) :=
  measurable_const.sub (measurable_prj (measurable_matrix_mul measurable_const
    (I.measurable_relPl FI Fl hFl k)))

lemma Pneg_mulVec_mem {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
    Cover.FlatBundle.bSub FI k} {k : ℕ} {p : I.G.Mt}
    (hp : 0 < gramDet (I.omM * I.relPl FI Fl k p)) (x : Fin I.G.V.dV → ℝ) :
    Pneg I FI Fl k p *ᵥ x ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin) := by
  rw [I.mem_omegaPerp_range_iff, Pneg, Matrix.sub_mulVec, Matrix.one_mulVec]
  exact transpose_mulVec_sub_prj hp x

lemma Pneg_mulVec_of_mem {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
    Cover.FlatBundle.bSub FI k} {k : ℕ} {p : I.G.Mt} {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin)) :
    Pneg I FI Fl k p *ᵥ v = v := by
  rw [I.mem_omegaPerp_range_iff] at hv
  rw [Pneg, Matrix.sub_mulVec, Matrix.one_mulVec, prj, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero, sub_zero]

/-- the converse of `secι_mem_omegaPerp_of_gWneg`: a section vector whose image is
`Ω`-orthogonal to the relative plane at the reading center lies in the negative generic stage
(`π⁻¹F_k^⊥ ∩ y^⊥ = (ℝy + Ê_k)^{⊥_Ω}`, `K` being the radical of `Ω`) -/
lemma mem_gWneg_of_omegaPerp
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) {b : I.G.Cmp}
    (hb : b ∈ I.G.completeC) (hg : I.BaseGood FI Fl ((I.genI (I.RdGood FI Fl Gd)).basePt b))
    (η : Measure (unitAreaLocus A)) {j : ℕ} (hj : j ≤ (I.G.V.N - 2) / 2)
    {w : Fin (I.G.V.dV - 1) → ℝ}
    (hw : I.G.secι b w ∈
      I.omegaPerp (LinearMap.range (I.relPl FI Fl j (I.rdC (I.RdGood FI Fl Gd) b)).mulVecLin)) :
    w ∈ I.gWneg FI Fl Gd j η b := by
  set R := I.RdGood FI Fl Gd
  set q := I.rdC R b
  rw [(I.gStages_eq_spans FI Fl Gd hb hg η).2 j hj]
  have hK : ∀ k ∈ I.G.V.K, I.G.V.Ωf (I.G.secι b w) k = 0 := fun k hk => by
    rw [I.Ωf_anti, (I.G.V.mem_K_iff k).1 hk, neg_zero]
  rintro _ ⟨u, rfl⟩
  change I.G.V.Ωf (I.G.secι b w) ((I.genI R).absMap (I.canonFrames FI Fl) j b u) = 0
  have hdiff : I.ptLift FI Fl j q *ᵥ u - (I.genI R).absMap (I.canonFrames FI Fl) j b u ∈
      I.G.V.K := by
    show I.G.V.absP _ = 0
    rw [map_sub, ← I.genI_liftMap_eq FI Fl R hg.1]
    simp only [StratumInputs.liftMap, StratumInputs.absMap, StratumInputs.harmLin,
      LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mulVecLin_apply]
    rw [I.G.absP_ρ, I.G.absP_ρ, StratumInputs.harmVec, VModel.absP_vec, VModel.absP_incl,
      sub_self]
  have h1 := hK _ hdiff
  have h2 : I.G.V.Ωf (I.G.secι b w) (I.ptLift FI Fl j q *ᵥ u) = 0 := by
    have := hw (I.relPl FI Fl j q *ᵥ Fin.snoc u 0) ⟨_, rfl⟩
    rw [StratumInputs.relPl, CD2.snocCol_mulVec, Fin.snoc_last, zero_smul, add_zero] at this
    simp only [Fin.snoc_castSucc] at this
    exact this
  rw [map_sub, h2, zero_sub, neg_eq_zero] at h1
  exact h1

/-- **Projection data of the negative generic stages** (`gWneg`, read at the reading center):
at a good center `p` of a complete component `b`, `ι_b(W_k^-) = (ℝy + Ê_k)(p)^{⊥_Ω}`
(`gStages_eq_spans`, `secι_mem_omegaPerp_of_gWneg` and its converse, Lemma 5.7 for two centers).
Hypotheses as in `projData_pos`. -/
theorem projData_neg
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {k : ℕ} (hk : k ≤ (I.G.V.N - 2) / 2) (η : Measure (unitAreaLocus A))
    (hη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) :
    ProjData I η (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) (Pneg I FI Fl k)
      (GsPos I FI Kc Γm Γp Fl) := by
  set R := I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) with hRdef
  have hG57 : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, I.Good57 FI Fl Kc Γm Γp p := fun p hp => hp.2 p rfl
  have hgd : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, I.G.pr p ∈ I.G.good := fun p hp => hp.1.1
  have hNB : k ≤ I.G.V.N - 2 := hk.trans (Nat.div_le_self _ _)
  have hfull : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, 0 < gramDet (I.omM * I.relPl FI Fl k p) :=
    fun p hp => I.gramDet_omM_relPl_pos FI Fl k hNB (hgd p hp)
  -- the reading center of the component of a good center
  have hread : ∀ p ∈ GsPos I FI Kc Γm Γp Fl, I.G.comp p ∈ I.G.completeC →
      I.BaseGood FI Fl ((I.genI R).basePt (I.G.comp p)) ∧
      LinearMap.range (I.relPl FI Fl k (I.rdC R (I.G.comp p))).mulVecLin =
        LinearMap.range (I.relPl FI Fl k p).mulVecLin := by
    intro p hp hb
    obtain ⟨w, hw⟩ := I.G.surj_Φ (I.G.comp p) hb p rfl
    have hex : ∃ w, R (I.G.pr (I.G.Φ (I.G.comp p) w)) := ⟨w, by rw [hw]; exact hp⟩
    have hRb := I.G.rdPt_spec hex
    refine ⟨by rw [I.genI_basePt]; exact hRb.1, ?_⟩
    have hrd : I.Good57 FI Fl Kc Γm Γp (I.rdC R (I.G.comp p)) := hRb.2 _ rfl
    have hcomp : I.G.comp (I.rdC R (I.G.comp p)) = I.G.comp p := I.G.comp_Φ _ hb _
    exact I.range_relPl_eq_of_good hR hgap hk hrd (hG57 p hp) hcomp
  refine ⟨?_, fun p hp p' hp' hc => ?_, fun p hp _ x => ?_, fun p hp hb w hw => ?_,
    fun p hp hb x => ?_⟩
  · refine I.ae_lift_of_ae η (hη.mono fun x hx p hp => ?_)
    change R (I.G.pr p)
    rw [hp]; exact hx
  · have hr := I.range_relPl_eq_of_good hR hgap hk (hG57 p hp) (hG57 p' hp') hc
    have e : ∀ q : I.G.Mt, LinearMap.range (I.omM * I.relPl FI Fl k q).mulVecLin =
        (LinearMap.range (I.relPl FI Fl k q).mulVecLin).map I.omM.mulVecLin := fun q => by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [Pneg, Pneg, prj_eq_of_range_eq (hfull p hp) (hfull p' hp') (by rw [e, e, hr])]
  · have hm := Pneg_mulVec_mem I FI (hfull p hp) x
    have hy : (I.G.dev p).2 ∈ LinearMap.range (I.relPl FI Fl k p).mulVecLin := by
      rw [StratumInputs.relPl, CD2.range_snocCol]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    exact hm _ hy
  · obtain ⟨hg, hr⟩ := hread p hp hb
    have hmem := I.secι_mem_omegaPerp_of_gWneg FI Fl _ hb hg η hk hw
    rw [hr] at hmem
    exact ⟨0, (I.relStab η).zero_mem, I.G.secι (I.G.comp p) w, by
      rw [zero_add, Pneg_mulVec_of_mem I FI hmem]⟩
  · obtain ⟨hg, hr⟩ := hread p hp hb
    refine mem_gWneg_of_omegaPerp I FI Fl _ hb hg η hk ?_
    have hm := Pneg_mulVec_mem I FI (hfull p hp) x
    have hy : I.G.V.Ωf (Pneg I FI Fl k p *ᵥ x) (I.G.secY (I.G.comp p)) = 0 := by
      have hy' : (I.G.dev p).2 ∈ LinearMap.range (I.relPl FI Fl k p).mulVecLin := by
        rw [StratumInputs.relPl, CD2.range_snocCol]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      rw [← dev_snd_of_comp I hb rfl]
      exact hm _ hy'
    rw [I.G.secι_secCoord hb hy, hr]
    exact hm

/-- **Null measurability of the section set of a negative stage** `{η | SecAt (W_k^-) η}`
(`W_k^- = gWneg k`, `k ≤ n`) for the law of the labels (`nullMeasurableSet_secAt_of_projData`
with `projData_neg`).  Hypotheses as in `nullMeasurableSet_secAt_gWpos`. -/
theorem nullMeasurableSet_secAt_gWneg (I7 : Sec7Inputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : Measurable lab) (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η}
      (ν.map lab) :=
  nullMeasurableSet_secAt_of_projData I I7 (fun η => I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η)
    (measurable_Pneg I FI hFl k) (GsPos I FI Kc Γm Γp Fl) _
    (fun η _ hη => projData_neg I FI Kc Γm Γp Fl hR hgap hk η hη) ν lab hlab hbind hprob hRν

end Pos

end SecCaseMeas
end Thm18
end RationalBilliards
