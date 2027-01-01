/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.SeveralBranches
import RationalBilliards.Sec05_Flags.LiftsAndStageObjects
import RationalBilliards.Sec07_Leaves.GenericSets

/-!
# The stage subspaces, Lemma 7.13 and Lemma 7.16 on the stratum

The stages are the paper's spaces (tex 2457–2499): one step of the flag adds one line
(`StageAlg.range_succ_eq`). Lemma 7.13 for an ergodic label (`hasJQData_of_ergodicLabel`); (5.4)
makes the pulled-back lengths small at compact hits (`eventually_len_lt_of_yperp`, tex 2646–2649).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace StageAlg

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D k : ℕ}

/-- **One step of a nested flag.**  If `T`, `T'` lift full-rank frames `P`, `P'` of dimensions
`k`, `k + 1` (`π ∘ T = P`, `π ∘ T' = P'`), the smaller lift factors through the larger one
(`T = T' ∘ c`), and `d` is a new direction of `P'` over `P` whenever one exists (the choice
`newDir`), then `range T' = range T + ℝ T' d`.  Proof: `T' d ∉ range T` (apply `π`), and
dimensions `k < k + 1`. -/
theorem range_succ_eq (P : Matrix (Fin D) (Fin k) ℝ) (P' : Matrix (Fin D) (Fin (k + 1)) ℝ)
    (T : (Fin k → ℝ) →ₗ[ℝ] E) (T' : (Fin (k + 1) → ℝ) →ₗ[ℝ] E) (π : E →ₗ[ℝ] (Fin D → ℝ))
    (c : Matrix (Fin (k + 1)) (Fin k) ℝ) (d : Fin (k + 1) → ℝ)
    (hP' : Function.Injective P'.mulVec) (hP : Function.Injective P.mulVec)
    (hπ : ∀ u, π (T u) = P *ᵥ u) (hπ' : ∀ u, π (T' u) = P' *ᵥ u)
    (hTc : ∀ u, T u = T' (c *ᵥ u))
    (hd : (∃ u, P' *ᵥ u ∉ LinearMap.range P.mulVecLin) →
      P' *ᵥ d ∉ LinearMap.range P.mulVecLin) :
    LinearMap.range T' = LinearMap.range T ⊔ Submodule.span ℝ {T' d} := by
  have hTinj : Function.Injective T := fun u v h => hP (by rw [← hπ, ← hπ, h])
  have hT'inj : Function.Injective T' := fun u v h => hP' (by rw [← hπ', ← hπ', h])
  have hle : LinearMap.range T ⊔ Submodule.span ℝ {T' d} ≤ LinearMap.range T' := by
    refine sup_le ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨c *ᵥ u, (hTc u).symm⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨d, rfl⟩
  -- a new direction exists (dimensions `k < k + 1`)
  have hrk : finrank ℝ (LinearMap.range P.mulVecLin) = k := by
    rw [LinearMap.finrank_range_of_inj hP, Module.finrank_fin_fun]
  have hrk' : finrank ℝ (LinearMap.range P'.mulVecLin) = k + 1 := by
    rw [LinearMap.finrank_range_of_inj hP', Module.finrank_fin_fun]
  have hex : ∃ u, P' *ᵥ u ∉ LinearMap.range P.mulVecLin := by
    by_contra hcon
    push Not at hcon
    have hle' : LinearMap.range P'.mulVecLin ≤ LinearMap.range P.mulVecLin := by
      rintro _ ⟨u, rfl⟩
      exact hcon u
    have := Submodule.finrank_mono hle'
    omega
  have hnot : T' d ∉ LinearMap.range T := by
    rintro ⟨u, hu⟩
    apply hd hex
    refine ⟨u, ?_⟩
    change P *ᵥ u = P' *ᵥ d
    rw [← hπ, ← hπ', hu]
  have hlt : LinearMap.range T < LinearMap.range T ⊔ Submodule.span ℝ {T' d} := by
    refine lt_of_le_of_ne le_sup_left fun h => hnot ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [LinearMap.finrank_range_of_inj hTinj, Module.finrank_fin_fun] at h1
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [LinearMap.finrank_range_of_inj hT'inj, Module.finrank_fin_fun]
  omega

end StageAlg

namespace Thm18

open Dynamics Moduli FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

section StagesA

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

namespace StratumInputs

open LabelMeas

/-- the base point `x_b = pr Φ_b(0)` of a component -/
noncomputable abbrev basePt (b : I.G.Cmp) : unitAreaLocus A := I.G.pr (I.G.Φ b 0)

/-- `u ↦ (Ψ_B P u, z = κ u)` in harmonic coordinates at `s(x)`, as a linear map -/
noncomputable def harmLin (x : unitAreaLocus A) {k : ℕ}
    (P : Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) (κ' : Matrix (Fin I.G.V.r) (Fin k) ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) where
  toFun u := I.harmVec x (P *ᵥ u) (κ' *ᵥ u)
  map_add' u v := by
    simp only [harmVec, VModel.vec, Matrix.mulVec_add]
    rw [← map_add, Prod.mk_add_mk]
    congr 2
    abel
  map_smul' c u := by
    simp only [harmVec, VModel.vec, Matrix.mulVec_smul, RingHom.id_apply]
    rw [← map_smul, Prod.smul_mk, smul_add]

/-- **The lifted plane `Ê_k` at the base point of a component**: `u ↦ ρ(γ_b)(Ψ_B P_k u, κ_k u)`
with `κ_k = Cover.relCocycle.lift` the decaying lift of Proposition 5.3 (iii). -/
noncomputable def liftMap (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (b : I.G.Cmp) : (Fin k → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
  (I.G.ρ (I.cmpDeck b)).toLinearMap ∘ₗ
    I.harmLin (I.basePt b) (Pf k (I.basePt b))
      (I.G.relCocycle.lift (I.basePt b) (Pf k (I.basePt b)))

/-- **The absolute plane `F_k` at the base point of a component** (kernel coordinate `0`). -/
noncomputable def absMap (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (b : I.G.Cmp) : (Fin k → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
  (I.G.ρ (I.cmpDeck b)).toLinearMap ∘ₗ I.G.V.incl ∘ₗ
    (I.G.bframe (I.G.sec (I.basePt b))).mulVecLin ∘ₗ (Pf k (I.basePt b)).mulVecLin

/-- the coefficients in the Hodge frame of `B` of the absolute part, after undoing the deck
transport -/
noncomputable def coefMap (b : I.G.Cmp) : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin (I.G.V.N - 2) → ℝ) :=
  ((I.G.bframe (I.G.sec (I.basePt b))).transpose *
      I.G.hodgeG (I.G.sec (I.basePt b))).mulVecLin ∘ₗ I.G.V.absP ∘ₗ
    (I.G.ρ (I.cmpDeck b)).symm.toLinearMap

private lemma bframe_left (p : I.G.Mt) (α : Fin (I.G.V.N - 2) → ℝ) :
    ((I.G.bframe p).transpose * I.G.hodgeG p) *ᵥ (I.G.bframe p *ᵥ α) = α := by
  rw [Matrix.mulVec_mulVec, I.G.bframe_orth, Matrix.one_mulVec]

/-- the coefficients of a lifted plane vector are those of its absolute part -/
lemma coefMap_liftMap (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (b : I.G.Cmp) (u : Fin k → ℝ) :
    I.coefMap b (I.liftMap Pf k b u) = Pf k (I.basePt b) *ᵥ u := by
  simp only [coefMap, liftMap, harmLin, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply,
    Matrix.mulVecLin_apply, harmVec, VModel.absP_vec]
  exact I.bframe_left _ _

/-- the coefficients of an absolute plane vector -/
lemma coefMap_absMap (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (b : I.G.Cmp) (u : Fin k → ℝ) :
    I.coefMap b (I.absMap Pf k b u) = Pf k (I.basePt b) *ᵥ u := by
  simp only [coefMap, absMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.symm_apply_apply, Matrix.mulVecLin_apply, VModel.absP_incl]
  exact I.bframe_left _ _

lemma stageEpos_eq (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (ℓ : ℕ) (η : Measure (unitAreaLocus A)) (b : I.G.Cmp) :
    I.stageEpos Pf ℓ η b =
      I.G.secCoord b (I.liftMap Pf (ℓ + 1) b (I.newDir Pf (ℓ + 1) (I.basePt b))) := rfl

/-- the chosen new direction is new whenever a new direction exists -/
lemma newDir_spec (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (x : unitAreaLocus A)
    (h : ∃ u, Pf (k + 1) x *ᵥ u ∉ LinearMap.range (Pf k x).mulVecLin) :
    Pf (k + 1) x *ᵥ I.newDir Pf (k + 1) x ∉ LinearMap.range (Pf k x).mulVecLin := by
  have h' : ∃ u, Pf (k + 1) x *ᵥ u ∉ LinearMap.range (Pf (k + 1 - 1) x).mulVecLin := h
  unfold newDir
  simp only [h', ↓reduceDIte]
  exact h'.choose_spec

/-- the nesting and full rank of a family of frames at one point, up to dimension `n`: the
conclusion of `ae_relFlag_stratum` (nested frames and lifts) and of `canonFrames_injective` -/
def NestedAt (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) (n : ℕ)
    (x : unitAreaLocus A) : Prop :=
  (∀ k ≤ n, Function.Injective (Pf k x).mulVec) ∧
  ∀ k < n, ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ, Pf k x = Pf (k + 1) x * c ∧
    I.G.relCocycle.lift x (Pf k x) = I.G.relCocycle.lift x (Pf (k + 1) x) * c

private lemma range_zero_eq_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : (Fin 0 → ℝ) →ₗ[ℝ] E) : LinearMap.range T = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨u, rfl⟩
  have hu : u = 0 := Subsingleton.elim _ _
  rw [hu, map_zero]
  exact Submodule.zero_mem _

/-- one step of the lifted flag: `Ê_{k+1} = Ê_k + ℝ e` with `e` the lift of the new direction -/
theorem range_liftMap_succ (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    {n : ℕ} (b : I.G.Cmp) (h : I.NestedAt Pf n (I.basePt b)) {k : ℕ} (hk : k < n) :
    LinearMap.range (I.liftMap Pf (k + 1) b) = LinearMap.range (I.liftMap Pf k b) ⊔
      Submodule.span ℝ {I.liftMap Pf (k + 1) b (I.newDir Pf (k + 1) (I.basePt b))} := by
  obtain ⟨c, hc, hκ⟩ := h.2 k hk
  refine StageAlg.range_succ_eq (Pf k (I.basePt b)) (Pf (k + 1) (I.basePt b)) _ _ (I.coefMap b) c
    _ (h.1 (k + 1) hk) (h.1 k hk.le) (I.coefMap_liftMap Pf k b) (I.coefMap_liftMap Pf (k + 1) b)
    (fun u => ?_) (I.newDir_spec Pf k _)
  simp only [liftMap, harmLin, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hκ, hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- one step of the absolute flag: `F_{k+1} = F_k + ℝ f_{k+1}` -/
theorem range_absMap_succ (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    {n : ℕ} (b : I.G.Cmp) (h : I.NestedAt Pf n (I.basePt b)) {k : ℕ} (hk : k < n) :
    LinearMap.range (I.absMap Pf (k + 1) b) = LinearMap.range (I.absMap Pf k b) ⊔
      Submodule.span ℝ {I.flagVec Pf (k + 1) b} := by
  obtain ⟨c, hc, -⟩ := h.2 k hk
  refine StageAlg.range_succ_eq (Pf k (I.basePt b)) (Pf (k + 1) (I.basePt b)) _ _ (I.coefMap b) c
    _ (h.1 (k + 1) hk) (h.1 k hk.le) (I.coefMap_absMap Pf k b) (I.coefMap_absMap Pf (k + 1) b)
    (fun u => ?_) (I.newDir_spec Pf k _)
  simp only [absMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Matrix.mulVecLin_apply]
  rw [hc]
  simp only [Matrix.mulVec_mulVec]

/-- **The positive stages are the paper's spans** (tex 2466–2469, (7.4)): at a component whose
base point carries nested full-rank frames up to dimension `n`, for `ℓ ≤ n`
`W_ℓ = coord_b(span(y) + S(η) + Ê_ℓ)` in section coordinates, `Ê_ℓ` the lifted plane
(`liftMap`) at the base point. -/
theorem stageWpos_eq (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    {n : ℕ} (b : I.G.Cmp) (h : I.NestedAt Pf n (I.basePt b)) (η : Measure (unitAreaLocus A)) :
    ∀ ℓ ≤ n, I.stageWpos (I.stageEpos Pf) ℓ η b = (Submodule.span ℝ {I.G.secY b} ⊔
      I.relStab η ⊔ LinearMap.range (I.liftMap Pf ℓ b)).map (I.G.secCoord b) := by
  intro ℓ hℓ
  induction ℓ with
  | zero =>
    rw [range_zero_eq_bot, sup_bot_eq, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton]
    rfl
  | succ ℓ ih =>
    rw [show I.stageWpos (I.stageEpos Pf) (ℓ + 1) η b = I.stageWpos (I.stageEpos Pf) ℓ η b ⊔
      Submodule.span ℝ {I.stageEpos Pf ℓ η b} from rfl, ih (by omega),
      I.range_liftMap_succ Pf b h (by omega), I.stageEpos_eq]
    simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton, sup_assoc]

/-- the `Ω`-orthogonal of a subspace of `V` -/
def omegaPerp (F : Submodule ℝ (Fin I.G.V.dV → ℝ)) : Submodule ℝ (Fin I.G.V.dV → ℝ) where
  carrier := {v | ∀ f ∈ F, I.G.V.Ωf v f = 0}
  add_mem' hv hw f hf := by rw [map_add, LinearMap.add_apply, hv f hf, hw f hf, add_zero]
  zero_mem' f _ := by rw [map_zero, LinearMap.zero_apply]
  smul_mem' c v hv f hf := by rw [map_smul, LinearMap.smul_apply, hv f hf, smul_zero]

/-- **The negative stages are the paper's spaces** (tex 2492–2499): at a component whose base
point carries nested full-rank frames up to dimension `n`, for `k ≤ n`,
`W_k = ι_b⁻¹(π⁻¹F_k^⊥)` (`= π⁻¹F_k^⊥ ∩ y^⊥` read in section coordinates, since `ι_b` is an
isomorphism onto `y^⊥`), with `F_k` the absolute plane (`absMap`) at the base point. -/
theorem stageWneg_eq (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    {n : ℕ} (b : I.G.Cmp) (h : I.NestedAt Pf n (I.basePt b)) (η : Measure (unitAreaLocus A)) :
    ∀ k ≤ n, I.stageWneg Pf k η b =
      (I.omegaPerp (LinearMap.range (I.absMap Pf k b))).comap (I.G.secι b) := by
  intro k hk
  induction k with
  | zero =>
    rw [range_zero_eq_bot]
    refine (eq_top_iff.2 fun w _ f hf => ?_).symm
    rw [(Submodule.mem_bot ℝ).1 hf, map_zero]
  | succ k ih =>
    rw [show I.stageWneg Pf (k + 1) η b = I.stageWneg Pf k η b ⊓
      LinearMap.ker (I.flagForm Pf (k + 1) b) from rfl, ih (by omega),
      I.range_absMap_succ Pf b h (by omega)]
    ext w
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker, omegaPerp,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      flagForm, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply]
    constructor
    · rintro ⟨h1, h2⟩ f hf
      obtain ⟨f1, hf1, f2, hf2, rfl⟩ := Submodule.mem_sup.1 hf
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hf2
      rw [map_add, map_smul, h1 f1 hf1, h2, smul_zero, add_zero]
    · intro h'
      exact ⟨fun f hf => h' f (Submodule.mem_sup_left hf),
        h' _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩

/-- the lifted planes at the base point lie in `y^⊥` of the component (their absolute part lies in
`B`) -/
theorem liftMap_perp (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0) (u : Fin k → ℝ) :
    I.G.V.Ωf (I.liftMap Pf k b u) (I.G.secY b) = 0 := by
  set x := I.basePt b
  set γ := I.cmpDeck b
  obtain ⟨-, -, -, hd⟩ := I.G.sec_spec hb
  have hy : I.G.secY b = I.G.ρ γ (I.G.dev (I.G.sec x)).2 := by
    have h0 := congrArg Prod.snd (hd 0)
    rw [← hγ, I.G.dev_deck] at h0
    exact h0.symm
  have hanti : ∀ v w : Fin I.G.V.N → ℝ, v ⬝ᵥ (I.G.V.J *ᵥ w) = -(w ⬝ᵥ (I.G.V.J *ᵥ v)) := by
    intro v w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, I.G.V.J_anti, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  simp only [liftMap, harmLin, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hy, I.G.ρ_symp, VModel.Ωf_apply, harmVec, VModel.absP_vec, hanti,
    (I.G.bframe_perp (I.G.sec x) _).2, neg_zero]

/-- `ι_b ∘ coord_b` is the identity on subspaces of `y^⊥` -/
theorem map_secι_map_secCoord {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    {U : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hU : ∀ v ∈ U, I.G.V.Ωf v (I.G.secY b) = 0) :
    (U.map (I.G.secCoord b)).map (I.G.secι b) = U := by
  ext v
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [I.G.secι_secCoord hb (hU u hu)]
    exact hu
  · intro hv
    exact ⟨_, ⟨v, hv, rfl⟩, I.G.secι_secCoord hb (hU v hv)⟩

/-- **The positive stages in `V`** (tex 2466–2469): `ι_b(W_ℓ) = span(y, Ê_ℓ, S(η))` at a complete
component whose base point is the deck translate of its fundamental-domain point and carries
nested full-rank frames up to dimension `n ≥ ℓ`. -/
theorem stageWpos_map_secι (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    {n : ℕ} {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0) (h : I.NestedAt Pf n (I.basePt b))
    (η : Measure (unitAreaLocus A)) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    (I.stageWpos (I.stageEpos Pf) ℓ η b).map (I.G.secι b) =
      Submodule.span ℝ {I.G.secY b} ⊔ I.relStab η ⊔ LinearMap.range (I.liftMap Pf ℓ b) := by
  rw [I.stageWpos_eq Pf b h η ℓ hℓ]
  refine I.map_secι_map_secCoord hb fun v hv => ?_
  obtain ⟨v1, hv1, v2, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨y1, hy1, s, hs, rfl⟩ := Submodule.mem_sup.1 hv1
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy1
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, VModel.Ωf_self, smul_zero,
    (I.G.V.mem_K_iff s).1 (I.relStab_le_K η hs), I.liftMap_perp Pf ℓ hb hγ u, add_zero,
    add_zero]

/-- the canonical frames have full rank (Gram determinant of a frame of a `k`-plane) -/
theorem canonFrames_injective (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    {k : ℕ} (hk : k ≤ I.G.V.N - 2) (x : unitAreaLocus A) :
    Function.Injective (I.canonFrames FI Fl k x).mulVec := by
  have e : I.canonFrames FI Fl k x = Cover.FlatBundle.relFrame FI k (Fl k hk) x := by
    simp only [canonFrames, hk, ↓reduceDIte]
  rw [e]
  refine (gramDet_pos_iff _).1 ?_
  have hO : (Cover.FlatBundle.orthB FI x).transpose.transpose *
      (Cover.FlatBundle.orthB FI x).transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact Cover.FlatBundle.orthB_mul_transpose FI x
  rw [Cover.FlatBundle.relFrame, gramDet_orthogonal_mul hO]
  exact Cover.FlatBundle.frS_pos FI k _

/-- **Nested full-rank canonical frames almost surely**, from the nestedness conclusion of
`ae_relFlag_stratum` (Proposition 5.3 (i)+(iii): `P_k = P_{k+1} c`, `κ_k = κ_{k+1} c` for
`k + 1 ≤ n`, `2n = dim B`). -/
theorem ae_nestedAt_canon (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (ρ : Measure (unitAreaLocus A))
    (hnest : ∀ᵐ x ∂ρ, ∀ k (h2k : 2 * (k + 1) ≤ I.G.V.N - 2), ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ,
      Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x =
        Cover.FlatBundle.relFrame FI (k + 1) (Fl (k + 1) (by omega)) x * c ∧
      I.G.relCocycle.lift x (Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x) =
        I.G.relCocycle.lift x
          (Cover.FlatBundle.relFrame FI (k + 1) (Fl (k + 1) (by omega)) x) * c) :
    ∀ᵐ x ∂ρ, I.NestedAt (I.canonFrames FI Fl) ((I.G.V.N - 2) / 2) x := by
  filter_upwards [hnest] with x hx
  refine ⟨fun k hk => I.canonFrames_injective FI Fl (by omega) x, fun k hk => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := hx k (by omega)
  have e1 : I.canonFrames FI Fl k x = Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x := by
    simp only [canonFrames, show k ≤ I.G.V.N - 2 by omega, ↓reduceDIte]
  have e2 : I.canonFrames FI Fl (k + 1) x =
      Cover.FlatBundle.relFrame FI (k + 1) (Fl (k + 1) (by omega)) x := by
    simp only [canonFrames, show k + 1 ≤ I.G.V.N - 2 by omega, ↓reduceDIte]
  exact ⟨c, by rw [e1, e2, hc1], by rw [e1, e2, hc2]⟩

/-- **The data of Lemma 7.13 that remain after Lemma 7.5 and the generic set are proved**
(`HasJQData` without `Gen` and its two properties): the embedding `ι_Q` of `Q = K ⊖ S`
(D: Def. 7.4),
a disintegration of the counting lift over the larger cosets (D: tex 2470, 2407–2413), and the
reading of `J_x ∩ Q` on the larger-coset leaves (D: Def. 7.12 + (7.3), tex 2471–2473). -/
def JQData (η : Measure (unitAreaLocus A))
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (ζ : I.G.Mt → Measure (ℝ × Q)) : Prop :=
  ∃ (ιQ : Q →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) (B : Type) (_ : MeasurableSpace B) (qc : I.G.Mt → B)
    (νc : Measure B) (lc : B → Measure I.G.Mt),
    Function.Injective ιQ ∧ (∀ q, ιQ q ∈ I.G.V.K) ∧ LinearMap.range ιQ ⊓ I.relStab η = ⊥ ∧
    IsFiberDisintegration (I.G.lift η) qc νc lc ∧
    (∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∀ q : Q,
      ((0 : ℝ), q) ∈ rayStab (ℝ × Q) (ζ p) →
        ∃ c : ℝ≥0∞, (lc (qc p)).map (I.G.Rwc (ιQ q)) = c • lc (qc p))

/-- **`HasJQData` for an ergodic label** (Lemma 7.13 on the stratum): the generic set is
`StratumSym.exists_genericSet` intersected with the single-branch locus, and the Lemma 7.5 field
`h75` is `mem_relStabGroup_of_genericPair`. Hypotheses: `hdeck`, `hR` (G); `η` (D: an ergodic
label); `hgood` (Section 7b); `hC` (Lemma 7.2 a.s.); `JQData` (D). -/
theorem hasJQData_of_ergodicLabel (hdeck : I.G.DeckPermutesComponents)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (ζ : I.G.Mt → Measure (ℝ × Q))
    (h : I.JQData η ζ) : I.HasJQData η ζ := by
  have : TopologicalSpace.PseudoMetrizableSpace (unitAreaLocus A) := by
    have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
    infer_instance
  obtain ⟨ιQ, B, _, qc, νc, lc, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Gen₀, hGen₀m, hGen₀, hGen₀ae⟩ := StratumSym.exists_genericSet η
  refine ⟨ιQ, Gen₀ ∩ I.G.Ωs, B, inferInstance, qc, νc, lc, h1, h2, h3,
    hGen₀m.inter I.G.measurableSet_Ωs, hGen₀ae.and hgood |>.mono fun x h => ⟨h.1, h.2.1⟩,
    ?_, h4, h5⟩
  intro p z hz hp hpG hqG
  exact I.mem_relStabGroup_of_genericPair hdeck hR η hgood hC hz hp hpG.2 (hGen₀ _ hpG.1) hqG.2
    (hGen₀ _ hqG.1)

end StratumInputs

end StagesA

/-! ### Lemma 7.16, second half -/

section LengthAssembly

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

omit [TopologicalSpace Y] in
/-- lengths tending to zero almost surely tend to zero in probability -/
theorem tendsto_measure_le_len {m : Measure Y} [IsFiniteMeasure m] {f : ℕ → Y → ℝ}
    (hf : ∀ j, Measurable (f j)) (hlim : ∀ᵐ y ∂m, Tendsto (fun j => f j y) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) : Tendsto (fun j => m {y | r ≤ f j y}) atTop (𝓝 0) := by
  have hT := tendstoInMeasure_of_tendsto_ae (fun j => (hf j).aestronglyMeasurable) hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hT (ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr)) (fun j => zero_le) fun j => ?_
  refine measure_mono fun y (hy : r ≤ f j y) => ?_
  show ENNReal.ofReal r ≤ edist (f j y) 0
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_ofReal (hy.trans (le_abs_self _))

end LengthAssembly

namespace Cover

section YperpLength

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **(5.4) makes the pulled-back lengths small at compact hits** (tex 2646–2649, "its length
tends to zero … by (eq:yperp)"): at a center `p` satisfying (5.4) eventually
(`Cover.YperpEventually`), any lengths bounded at the selected times by `Kc e^{-2j} ‖w‖²_{a_{-j}p}`
(`w ∈ y^⊥` the unit representative; the comparison of flat and harmonic norms on a compact set,
(G)) are eventually `< r`. -/
theorem eventually_len_lt_of_yperp {p : G.Mt} (hp : G.YperpEventually p)
    {w : Fin G.V.dV → ℝ} (hw : G.V.Ωf w (G.dev p).2 = 0) {Kc : ℝ} (hKc : 0 ≤ Kc)
    (len' : ℕ → ℝ) (Kj : ℕ → Prop)
    (hcmp : ∀ j : ℕ, Kj j → len' j ^ 2 ≤
      Kc * (Real.exp (-(2 * (j : ℝ))) * G.harmQ (SL2.aSL (-(j : ℝ)) • p) w))
    {r : ℝ} (hr : 0 < r) : ∀ᶠ j in atTop, Kj j → len' j < r := by
  obtain ⟨C, δ, hδ, hev⟩ := hp
  have hexp : Tendsto (fun j : ℕ => Real.exp (-(δ * (j : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => -δ * (j : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    have h2 := Real.tendsto_exp_atBot.comp h1
    simp only [Function.comp_def, neg_mul] at h2
    exact h2
  have hcont : Continuous fun t : ℝ => Kc * ((C * t) ^ 2 * G.harmQ p w) := by fun_prop
  have hlim : Tendsto (fun j : ℕ => Kc * ((C * Real.exp (-(δ * (j : ℝ)))) ^ 2 * G.harmQ p w))
      atTop (𝓝 0) := by
    have h := (hcont.tendsto 0).comp hexp
    simp only [mul_zero, zero_pow two_ne_zero, zero_mul, Function.comp_def] at h
    exact h
  filter_upwards [hev, hlim.eventually (gt_mem_nhds (pow_pos hr 2))] with j hj hj2 hK
  have h1 := hcmp j hK
  have h2 := mul_le_mul_of_nonneg_left (hj w hw) hKc
  by_contra hcon
  push Not at hcon
  have h3 : r ^ 2 ≤ len' j ^ 2 := pow_le_pow_left₀ hr.le hcon 2
  linarith

/-- The counting lift of a null set of the base is null. -/
theorem lift_preimage_null (η : Measure (unitAreaLocus A)) {Z : Set (unitAreaLocus A)}
    (hZ : MeasurableSet Z) (h0 : η Z = 0) : G.lift η (G.pr ⁻¹' Z) = 0 := by
  rw [G.lift_apply η _ (G.pr_cont.measurable hZ)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  have he : G.pr ⁻¹' {x} ∩ G.pr ⁻¹' Z = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl
    exact hx
  rw [he, encard_empty]
  rfl

end YperpLength

end Cover

end Thm18
end RationalBilliards
