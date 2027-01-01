/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.StageDataFromProjections
import RationalBilliards.Sec04_Walks.OseledetsAE
import RationalBilliards.Sec11_Relative.ContractingFrame
import RationalBilliards.Lyapunov.BalancedSpectrum

/-!
# The growth flags on `B` and their measurable orthonormal frames (Section 3.2, tex 1146–1191)

For the cocycle `A_B` on the balanced space `B` in Hodge frames (`Cover.balCocycle`):

* `slowSub c x`: the forward growth set of exponent `≤ c` (`Cover.slowB`) as a subspace, at every
  point; `bslowSub c x`: the backward growth set, read at the rotated point `r_{π/2} x`
  (`a_t r_{π/2} = r_{π/2} a_{-t}`, and rotations are Hodge isometries, tex 1045–1047);
* `form_eq_zero_of_slow`: growth sets of exponents `c`, `c'` with `c + c' < 0` are orthogonal for
  the symplectic form, at every point (the cocycle preserves the form);
* `exists_flagFrame`: a Borel map `Φ'` of orthonormal frames, isotropic at every point, which on the
  Borel set `flagSet` where the growth sets have dimensions `m` and `m + k` is adapted to the flag
  `slowSub cH ⊂ slowSub cL`.
-/

open MeasureTheory Set Filter Matrix Topology Module
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat7

open Dynamics Moduli Ruelle79 Thm18

/-- the Euclidean norm of `Ruelle79` (there is a second `eucl` in the project) -/
local notation "eucl" => Ruelle79.eucl

section LinAlg

variable {n : ℕ}

lemma eucl_smul (a : ℝ) (v : Fin n → ℝ) : eucl (a • v) = |a| * eucl v := by
  unfold Ruelle79.eucl
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs]

/-- an isometry for the dot product is orthogonal -/
lemma orth_of_isometry {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℝ}
    (h : ∀ c, (M *ᵥ c) ⬝ᵥ (M *ᵥ c) = c ⬝ᵥ c) : Mᵀ * M = 1 := by
  have hb : ∀ c d, (M *ᵥ c) ⬝ᵥ (M *ᵥ d) = c ⬝ᵥ d := fun c d => by
    have h1 := h (c + d)
    rw [Matrix.mulVec_add] at h1
    simp only [add_dotProduct, dotProduct_add] at h1
    rw [h c, h d, dotProduct_comm (M *ᵥ d) (M *ᵥ c), dotProduct_comm d c] at h1
    linarith
  ext i j
  have h1 := hb (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, single_one_dotProduct] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (show ∑ x, Mᵀ i x * M x j = M.col i ⬝ᵥ M.col j from rfl).trans (h1.trans ?_)
  rw [Pi.single_apply]

/-- the vectors orthogonal to a finite family -/
def perpTo {p : ℕ} (Q : Fin p → Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ j, Q j ⬝ᵥ v = 0}
  zero_mem' := fun j => dotProduct_zero _
  add_mem' := fun {v w} hv hw j => by rw [dotProduct_add, hv j, hw j, add_zero]
  smul_mem' := fun a v hv j => by rw [dotProduct_smul, hv j, smul_zero]

lemma mem_perpTo {p : ℕ} {Q : Fin p → Fin n → ℝ} {v : Fin n → ℝ} :
    v ∈ perpTo Q ↔ ∀ j, Q j ⬝ᵥ v = 0 := Iff.rfl

/-- the orthogonal projection onto the span of an orthonormal family: `v - ∑ (Q_j · v) Q_j` is
orthogonal to the family -/
lemma sub_proj_mem_perpTo {p : ℕ} {Q : Fin p → Fin n → ℝ}
    (hQ : ∀ i j, Q i ⬝ᵥ Q j = if i = j then 1 else 0) (v : Fin n → ℝ) :
    v - ∑ j, (Q j ⬝ᵥ v) • Q j ∈ perpTo Q := by
  intro i
  rw [dotProduct_sub, dotProduct_sum]
  simp [hQ]

/-- **dimension of the orthogonal complement in a flag** -/
lemma finrank_inf_perpTo {p : ℕ} {Q : Fin p → Fin n → ℝ}
    (hQ : ∀ i j, Q i ⬝ᵥ Q j = if i = j then 1 else 0) {L : Submodule ℝ (Fin n → ℝ)}
    (hL : ∀ j, Q j ∈ L) : finrank ℝ (L ⊓ perpTo Q : Submodule ℝ (Fin n → ℝ)) + p =
      finrank ℝ L := by
  let H : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (range Q)
  have hHL : H ≤ L := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hL j)
  have hli : LinearIndependent ℝ Q := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h1 := congrArg (fun v => Q i ⬝ᵥ v) hc
    simpa [dotProduct_sum, hQ] using h1
  have hH : finrank ℝ H = p := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsup : H ⊔ (L ⊓ perpTo Q) = L := by
    refine le_antisymm (sup_le hHL inf_le_left) fun v hv => ?_
    have h1 : ∑ j, (Q j ⬝ᵥ v) • Q j ∈ H :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine Submodule.mem_sup.2 ⟨_, h1, v - ∑ j, (Q j ⬝ᵥ v) • Q j,
      ⟨L.sub_mem hv (hHL h1), sub_proj_mem_perpTo hQ v⟩, by abel⟩
  have hinf : H ⊓ (L ⊓ perpTo Q) = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv.1
    have h1 : ∀ i, c i = 0 := fun i => by
      have h2 := hv.2.2 i
      rw [← hc, dotProduct_sum] at h2
      simpa [hQ] using h2
    rw [← hc]
    simp [h1]
  have := Submodule.finrank_sup_add_finrank_inf_eq H (L ⊓ perpTo Q)
  rw [hsup, hinf, finrank_bot, hH] at this
  omega

end LinAlg

section Frame

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

/-- **A Borel field of subspaces has a Borel orthonormal frame** where its dimension is `n`. -/
theorem exists_onFrame (F : Ω → Submodule ℝ (Fin d → ℝ))
    (hF : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ F p.1}) {n : ℕ} (hn : n ≤ d) :
    ∃ Q : Ω → Fin n → Fin d → ℝ, Measurable Q ∧
      (∀ x i j, Q x i ⬝ᵥ Q x j = if i = j then 1 else 0) ∧
      ∀ x, finrank ℝ (F x) = n → Submodule.span ℝ (range (Q x)) = F x := by
  obtain ⟨N, hN, hspan, -⟩ := Sat6.exists_measurable_frame hF n
  let M : Ω → Matrix (Fin d) (Fin n) ℝ := fun x => Matrix.of fun a j => N x j a
  have hM : Measurable M := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun j => ?_
    exact (measurable_pi_apply a).comp ((measurable_pi_apply j).comp hN)
  refine ⟨fun x => CanonFr.onFr (M x), CanonFr.measurable_onFr.comp hM,
    fun x i j => CanonFr.onFr_orth hn (M x) i j, fun x hx => ?_⟩
  have h1 := hspan x hx
  have hli : LinearIndependent ℝ (N x) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h1, hx, Fintype.card_fin]
  have hinj : Function.Injective (M x).mulVec := by
    rw [Matrix.mulVec_injective_iff]
    exact hli
  rw [CanonFr.span_onFr ((gramDet_pos_iff _).2 hinj), Matrix.range_mulVecLin]
  exact h1

end Frame

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-! ### The growth sets as subspaces -/

/-- the forward growth set of exponent `≤ c` on `B` is a subspace, at every point -/
noncomputable def slowSub (c : ℝ) (x : unitAreaLocus A) : Submodule ℝ (Fin (G.V.N - 2) → ℝ) where
  carrier := G.slowB c x
  zero_mem' := G.zero_mem_slowB c x
  add_mem' := by
    intro v w hv hw ε hε
    obtain ⟨C, hC⟩ := hv ε hε
    obtain ⟨C', hC'⟩ := hw ε hε
    refine ⟨C + C', ?_⟩
    filter_upwards [hC, hC'] with t h1 h2
    rw [Matrix.mulVec_add, add_mul]
    exact (SpecBridge.eucl_add_le' _ _).trans (add_le_add h1 h2)
  smul_mem' := by
    intro a v hv ε hε
    obtain ⟨C, hC⟩ := hv ε hε
    refine ⟨|a| * C, ?_⟩
    filter_upwards [hC] with t h1
    rw [Matrix.mulVec_smul]
    refine (eucl_smul _ _).trans_le ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg a)

variable {G}

lemma slowSub_mono {c c' : ℝ} (h : c ≤ c') (x : unitAreaLocus A) :
    slowSub G c x ≤ slowSub G c' x := by
  intro v hv ε hε
  obtain ⟨C, hC⟩ := hv ε hε
  refine ⟨|C|, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with t h1 h2
  refine h1.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (abs_nonneg C))
  exact mul_le_mul_of_nonneg_right (by linarith) h2

lemma eucl_Jb (w : Fin (G.V.N - 2) → ℝ) : eucl (G.V.Jb *ᵥ w) = eucl w := by
  unfold Ruelle79.eucl
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, G.V.Jb_orth,
    Matrix.one_mulVec]

lemma form_balCocycle (h : SL(2, ℝ)) (x : unitAreaLocus A) (v w : Fin (G.V.N - 2) → ℝ) :
    (G.balCocycle h x *ᵥ v) ⬝ᵥ (G.V.Jb *ᵥ (G.balCocycle h x *ᵥ w)) = v ⬝ᵥ (G.V.Jb *ᵥ w) := by
  have h1 := G.balCocycle_symp h x
  calc _ = v ⬝ᵥ (((G.balCocycle h x)ᵀ * G.V.Jb * G.balCocycle h x) *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
          Matrix.vecMul_transpose]
    _ = _ := by rw [h1]

/-- **Growth sets with exponents of negative sum are orthogonal for the symplectic form** (tex
1152–1156: "only opposite exponents pair nontrivially"), at every point. -/
theorem form_eq_zero_of_slow {c c' : ℝ} (hc : c + c' < 0) {x : unitAreaLocus A}
    {v w : Fin (G.V.N - 2) → ℝ} (hv : v ∈ slowSub G c x) (hw : w ∈ slowSub G c' x) :
    v ⬝ᵥ (G.V.Jb *ᵥ w) = 0 := by
  set ε := -(c + c') / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C, hC⟩ := hv ε hε0
  obtain ⟨C', hC'⟩ := hw ε hε0
  have hlim : Tendsto (fun t : ℝ => C * C' * Real.exp (-(2 * ε * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(2 * ε * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * ε))
    simpa using h1.const_mul (C * C')
  have hle : ∀ᶠ t : ℝ in atTop, |v ⬝ᵥ (G.V.Jb *ᵥ w)| ≤ C * C' * Real.exp (-(2 * ε * t)) := by
    filter_upwards [hC, hC'] with t h1 h2
    rw [← form_balCocycle (SL2.aSL t) x v w]
    refine (SpecBridge.abs_dot_le_eucl _ _).trans ?_
    rw [eucl_Jb]
    refine (mul_le_mul h1 h2 (eucl_nonneg _) ((eucl_nonneg _).trans h1)).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    rw [hε]; ring
  have h0 := ge_of_tendsto hlim hle
  exact abs_nonpos_iff.1 h0

lemma mulVec_mem_slowSub {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) {c : ℝ} {x : unitAreaLocus A}
    {v : Fin (G.V.N - 2) → ℝ} (hv : v ∈ slowSub G c x) :
    G.balCocycle h x *ᵥ v ∈ slowSub G c (h • x) := G.mem_slowB_lower hh hv

/-- dimensions of the growth sets are invariant under the lower triangular group -/
lemma finrank_slowSub_smul {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) (c : ℝ) (x : unitAreaLocus A) :
    finrank ℝ (slowSub G c (h • x)) = finrank ℝ (slowSub G c x) := by
  have key : ∀ (h : SL(2, ℝ)), h.1 0 1 = 0 → ∀ x : unitAreaLocus A,
      finrank ℝ (slowSub G c x) ≤ finrank ℝ (slowSub G c (h • x)) := fun h hh x => by
    let f : slowSub G c x →ₗ[ℝ] slowSub G c (h • x) :=
      ((Matrix.toLin' (G.balCocycle h x)).domRestrict (slowSub G c x)).codRestrict _ fun v => by
        rw [LinearMap.domRestrict_apply, Matrix.toLin'_apply]
        exact mulVec_mem_slowSub hh v.2
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw => Subtype.ext ?_
    have h1 := congrArg Subtype.val hvw
    simp only [f, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply,
      Matrix.toLin'_apply] at h1
    exact G.injective_balCocycle h x h1
  refine le_antisymm ?_ (key h hh x)
  have hh' : (h⁻¹).1 0 1 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hh]
  have := key h⁻¹ hh' (h • x)
  rwa [inv_smul_smul] at this

/-! ### Rotations and backward growth -/

/-- the rotation by `π / 2` -/
noncomputable def rq : SL(2, ℝ) := SL2.rSL (Real.pi / 2)

lemma rq_aSL (t : ℝ) : SL2.aSL t * rq = rq * SL2.aSL (-t) := by
  apply Subtype.ext
  change SL2.a t * SL2.r (Real.pi / 2) = SL2.r (Real.pi / 2) * SL2.a (-t)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SL2.a, SL2.r, Matrix.mul_apply, Fin.sum_univ_two]

lemma rq_uSL (s : ℝ) : rq * SL2.uSL s = SL2.ubarSL (-s) * rq := by
  apply Subtype.ext
  change SL2.r (Real.pi / 2) * SL2.u s = SL2.ubar (-s) * SL2.r (Real.pi / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2.u, SL2.ubar, SL2.r, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Rotations act by isometries of the Hodge norm** (tex 1045–1047): the cocycle on `B` over a
rotation is orthogonal in Hodge frames, at every point. -/
theorem balCocycle_rot_orth (θ : ℝ) (x : unitAreaLocus A) :
    (G.balCocycle (SL2.rSL θ) x)ᵀ * G.balCocycle (SL2.rSL θ) x = 1 := by
  have hle : ∀ (θ : ℝ) (x : unitAreaLocus A) (c : Fin (G.V.N - 2) → ℝ),
      (G.balCocycle (SL2.rSL θ) x *ᵥ c) ⬝ᵥ (G.balCocycle (SL2.rSL θ) x *ᵥ c) ≤ c ⬝ᵥ c :=
    fun θ x c => by
      have h := G.dot_balCocycle_le (h := SL2.rSL θ) le_rfl (fun p a => by
        rw [Cover.FlatBundle.hodge_rSL_eq, one_mul]) x c
      rwa [one_mul] at h
  refine orth_of_isometry fun c => le_antisymm (hle θ x c) ?_
  have h1 : SL2.rSL (-θ) * SL2.rSL θ = 1 := by
    rw [SL2.rSL_mul, neg_add_cancel]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SL2.rSL, SL2.r]
  have h2 := hle (-θ) (SL2.rSL θ • x) (G.balCocycle (SL2.rSL θ) x *ᵥ c)
  rwa [Matrix.mulVec_mulVec, ← G.balCocycle_mul, h1, G.balCocycle_one, Matrix.one_mulVec] at h2

lemma eucl_rot (θ : ℝ) (x : unitAreaLocus A) (v : Fin (G.V.N - 2) → ℝ) :
    eucl (G.balCocycle (SL2.rSL θ) x *ᵥ v) = eucl v := by
  unfold Ruelle79.eucl
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    balCocycle_rot_orth, Matrix.one_mulVec]

variable (G) in
/-- the backward growth set of exponent `≤ c`, read at the rotated point -/
noncomputable def bslowSub (c : ℝ) (x : unitAreaLocus A) : Submodule ℝ (Fin (G.V.N - 2) → ℝ) :=
  (slowSub G c (rq • x)).comap (Matrix.toLin' (G.balCocycle rq x))

lemma mem_bslowSub {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ} :
    v ∈ bslowSub G c x ↔ G.balCocycle rq x *ᵥ v ∈ slowSub G c (rq • x) := by
  rw [bslowSub, Submodule.mem_comap, Matrix.toLin'_apply]

lemma eucl_bwd (t : ℝ) (x : unitAreaLocus A) (v : Fin (G.V.N - 2) → ℝ) :
    eucl (G.balCocycle (SL2.aSL t) (rq • x) *ᵥ (G.balCocycle rq x *ᵥ v)) =
      eucl (G.balCocycle (SL2.aSL (-t)) x *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← G.balCocycle_mul, rq_aSL, G.balCocycle_mul, ← Matrix.mulVec_mulVec]
  exact eucl_rot _ _ _

lemma bslow_growth {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (hv : v ∈ bslowSub G c x) : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      eucl (G.balCocycle (SL2.aSL (-t)) x *ᵥ v) ≤ C * Real.exp ((c + ε) * t) := by
  intro ε hε
  obtain ⟨C, hC⟩ := mem_bslowSub.1 hv ε hε
  refine ⟨C, hC.mono fun t ht => ?_⟩
  rw [← eucl_bwd]
  exact ht

theorem form_eq_zero_of_bslow {c c' : ℝ} (hc : c + c' < 0) {x : unitAreaLocus A}
    {v w : Fin (G.V.N - 2) → ℝ} (hv : v ∈ bslowSub G c x) (hw : w ∈ bslowSub G c' x) :
    v ⬝ᵥ (G.V.Jb *ᵥ w) = 0 := by
  rw [← form_balCocycle rq x v w]
  exact form_eq_zero_of_slow hc (mem_bslowSub.1 hv) (mem_bslowSub.1 hw)

/-! ### Measurability -/

/-- the graph of the forward growth sets is Borel -/
theorem measurableSet_slowSub_graph (c : ℝ) :
    MeasurableSet {p : unitAreaLocus A × (Fin (G.V.N - 2) → ℝ) | p.2 ∈ slowSub G c p.1} := by
  have e : {p : unitAreaLocus A × (Fin (G.V.N - 2) → ℝ) | p.2 ∈ slowSub G c p.1} =
      ⋂ i : ℕ, ⋃ K : ℕ, ⋂ n : ℕ, {p | eucl (G.balCocycle (SL2.aSL (n : ℝ)) p.1 *ᵥ p.2) ≤
        (K : ℝ) * Real.exp ((c + 1 / ((i : ℝ) + 1)) * n)} := by
    ext ⟨x, v⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h i
      obtain ⟨C, hC⟩ := G.nat_of_mem_slowB h (1 / ((i : ℝ) + 1)) (by positivity)
      obtain ⟨C', hC'⟩ := exists_const_of_eventually
        (f := fun n : ℕ => eucl (G.balCocycle (SL2.aSL (n : ℝ)) x *ᵥ v))
        (g := fun n : ℕ => (|C| + 1) * Real.exp ((c + 1 / ((i : ℝ) + 1)) * n))
        (fun n => by positivity) (hC.mono fun n hn => hn.trans
          (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.exp_pos _).le))
      obtain ⟨K, hK⟩ := exists_nat_ge (C' * (|C| + 1))
      refine ⟨K, fun n => (hC' n).trans ?_⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    · intro h
      refine G.mem_slowB_of_nat fun ε hε => ?_
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
      obtain ⟨K, hK⟩ := h i
      refine ⟨K, Eventually.of_forall fun n => (hK n).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg K)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun K =>
    MeasurableSet.iInter fun n => ?_
  have h1 : Measurable fun x : unitAreaLocus A => G.balCocycle (SL2.aSL (n : ℝ)) x :=
    G.measurable_balCocycle _
  have h2 := Sat6.measurable_mulVec_joint (h1.comp measurable_fst)
    (measurable_snd (α := unitAreaLocus A) (β := Fin (G.V.N - 2) → ℝ))
  have h3 : Measurable fun v : Fin (G.V.N - 2) → ℝ => eucl v := by
    unfold Ruelle79.eucl
    exact Real.continuous_sqrt.measurable.comp
      (continuous_id.dotProduct continuous_id).measurable
  exact measurableSet_le (h3.comp h2) measurable_const

variable (G) in
/-- the Borel set where the growth sets of exponents `cH`, `cL` have dimensions `p` and `p + k` -/
def flagSet (cH cL : ℝ) (p k : ℕ) : Set (unitAreaLocus A) :=
  {x | finrank ℝ (slowSub G cH x) = p ∧ finrank ℝ (slowSub G cL x) = p + k}

lemma measurableSet_finrank_eq (c : ℝ) (n : ℕ) :
    MeasurableSet {x : unitAreaLocus A | finrank ℝ (slowSub G c x) = n} := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have h := fun j => Sat6.measurableSet_lt_finrank (measurableSet_slowSub_graph (G := G) c) j
  rcases n with _ | n
  · have e : {x : unitAreaLocus A | finrank ℝ (slowSub G c x) = 0} =
        {x | 0 < finrank ℝ (slowSub G c x)}ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_compl_iff]; omega
    rw [e]; exact (h 0).compl
  · have e : {x : unitAreaLocus A | finrank ℝ (slowSub G c x) = n + 1} =
        {x | n < finrank ℝ (slowSub G c x)} ∩ {x | n + 1 < finrank ℝ (slowSub G c x)}ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]; omega
    rw [e]; exact (h n).inter (h (n + 1)).compl

lemma measurableSet_flagSet (cH cL : ℝ) (p k : ℕ) : MeasurableSet (flagSet G cH cL p k) :=
  (measurableSet_finrank_eq cH p).inter (measurableSet_finrank_eq cL (p + k))

lemma smul_mem_flagSet {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) {cH cL : ℝ} {p k : ℕ}
    {x : unitAreaLocus A} (hx : x ∈ flagSet G cH cL p k) : h • x ∈ flagSet G cH cL p k :=
  ⟨(finrank_slowSub_smul hh cH x).trans hx.1, (finrank_slowSub_smul hh cL x).trans hx.2⟩

/-- a frame `Φ = [h | l]` adapted to a flag `H ⊂ L`, orthonormal -/
structure IsFlagFrame {d p k : ℕ} (Φ : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ)
    (H L : Submodule ℝ (Fin d → ℝ)) : Prop where
  orth : Φᵀ * Φ = 1
  spanH : LinearMap.range (Φ.submatrix id Sum.inl).mulVecLin = H
  spanL : LinearMap.range Φ.mulVecLin = L

/-- **Measurable orthonormal frames of the growth flag** (tex 1146–1156, 1183–1191), isotropic at
every point. -/
theorem exists_flagFrame {cH cL : ℝ} (hHL : cH ≤ cL) (hcL : cL < 0) (p k : ℕ)
    (hne : (flagSet G cH cL p k).Nonempty) :
    ∃ Φ : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ, Measurable Φ ∧
      (∀ x, (Φ x)ᵀ * Φ x = 1) ∧ (∀ x, Isotropic G.V.Jb (Φ x)) ∧
      ∀ x ∈ flagSet G cH cL p k, IsFlagFrame (Φ x) (slowSub G cH x) (slowSub G cL x) := by
  classical
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨x₀, hx₀⟩ := hne
  have hpk : p + k ≤ G.V.N - 2 := by
    have := Submodule.finrank_le (slowSub G cL x₀)
    rwa [hx₀.2, finrank_fin_fun] at this
  obtain ⟨Q₁, hQ₁m, hQ₁o, hQ₁s⟩ := exists_onFrame (slowSub G cH)
    (measurableSet_slowSub_graph cH) (n := p) (by omega)
  have hF₂ : MeasurableSet {q : unitAreaLocus A × (Fin (G.V.N - 2) → ℝ) |
      q.2 ∈ slowSub G cL q.1 ⊓ perpTo (Q₁ q.1)} := by
    have e : {q : unitAreaLocus A × (Fin (G.V.N - 2) → ℝ) |
        q.2 ∈ slowSub G cL q.1 ⊓ perpTo (Q₁ q.1)} = {q | q.2 ∈ slowSub G cL q.1} ∩
          ⋂ j, {q | Q₁ q.1 j ⬝ᵥ q.2 = 0} := by
      ext q; simp [mem_perpTo]
    rw [e]
    refine (measurableSet_slowSub_graph cL).inter (MeasurableSet.iInter fun j => ?_)
    refine measurableSet_eq_fun ?_ measurable_const
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun a _ => ((measurable_pi_apply a).comp
      ((measurable_pi_apply j).comp (hQ₁m.comp measurable_fst))).mul
      ((measurable_pi_apply a).comp measurable_snd)
  obtain ⟨Q₂, hQ₂m, hQ₂o, hQ₂s⟩ := exists_onFrame (fun x => slowSub G cL x ⊓ perpTo (Q₁ x)) hF₂
    (n := k) (by omega)
  let Φ₀ : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ :=
    fun x => Matrix.of fun a s => Sum.elim (fun j => Q₁ x j a) (fun j => Q₂ x j a) s
  have hΦ₀m : Measurable Φ₀ := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun s => ?_
    rcases s with j | j
    · exact (measurable_pi_apply a).comp ((measurable_pi_apply j).comp hQ₁m)
    · exact (measurable_pi_apply a).comp ((measurable_pi_apply j).comp hQ₂m)
  have hD : ∀ x ∈ flagSet G cH cL p k, IsFlagFrame (Φ₀ x) (slowSub G cH x) (slowSub G cL x) := by
    intro x hx
    have h1 := hQ₁s x hx.1
    have hHLx := slowSub_mono (G := G) hHL x
    have hQ₁L : ∀ j, Q₁ x j ∈ slowSub G cL x := fun j =>
      hHLx (h1 ▸ Submodule.subset_span ⟨j, rfl⟩)
    have h2 : finrank ℝ (slowSub G cL x ⊓ perpTo (Q₁ x) : Submodule ℝ _) = k := by
      have := finrank_inf_perpTo (hQ₁o x) hQ₁L
      rw [hx.2] at this
      omega
    have h3 := hQ₂s x h2
    have h12 : ∀ i j, Q₁ x i ⬝ᵥ Q₂ x j = 0 := fun i j => by
      have : Q₂ x j ∈ slowSub G cL x ⊓ perpTo (Q₁ x) := h3 ▸ Submodule.subset_span ⟨j, rfl⟩
      exact this.2 i
    refine ⟨?_, ?_, ?_⟩
    · ext s t
      rw [Matrix.mul_apply, Matrix.one_apply]
      rcases s with i | i <;> rcases t with j | j
      · refine (hQ₁o x i j).trans ?_
        simp only [Sum.inl.injEq]
      · refine (h12 i j).trans ?_
        simp
      · refine ((dotProduct_comm _ _).trans (h12 j i)).trans ?_
        simp
      · refine (hQ₂o x i j).trans ?_
        simp only [Sum.inr.injEq]
    · rw [Matrix.range_mulVecLin, ← h1]
      rfl
    · rw [Matrix.range_mulVecLin]
      have e : range (Φ₀ x).col = range (Q₁ x) ∪ range (Q₂ x) := by
        ext v
        constructor
        · rintro ⟨s, rfl⟩
          rcases s with j | j
          · exact Or.inl ⟨j, rfl⟩
          · exact Or.inr ⟨j, rfl⟩
        · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨Sum.inl j, rfl⟩
          · exact ⟨Sum.inr j, rfl⟩
      rw [e, Submodule.span_union, h1, h3]
      refine le_antisymm (sup_le hHLx inf_le_left) fun v hv => ?_
      have h4 : ∑ j, (Q₁ x j ⬝ᵥ v) • Q₁ x j ∈ slowSub G cH x := by
        rw [← h1]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      exact Submodule.mem_sup.2 ⟨_, h4, v - ∑ j, (Q₁ x j ⬝ᵥ v) • Q₁ x j,
        ⟨Submodule.sub_mem _ hv (hHLx h4), sub_proj_mem_perpTo (hQ₁o x) v⟩, by abel⟩
  have hiso : ∀ x ∈ flagSet G cH cL p k, Isotropic G.V.Jb (Φ₀ x) := by
    intro x hx
    have hmem : ∀ s, (Φ₀ x).col s ∈ slowSub G cL x := fun s => by
      rw [← (hD x hx).spanL, Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨s, rfl⟩
    show (Φ₀ x)ᵀ * G.V.Jb * Φ₀ x = 0
    ext s t
    have h := form_eq_zero_of_slow (by linarith : cL + cL < 0) (hmem s) (hmem t)
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.zero_apply]
    exact h
  have hDm := measurableSet_flagSet (G := G) cH cL p k
  refine ⟨fun x => if x ∈ flagSet G cH cL p k then Φ₀ x else Φ₀ x₀,
    Measurable.ite hDm hΦ₀m measurable_const, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ flagSet G cH cL p k
    · simp only [hx, ite_true]; exact (hD x hx).orth
    · simp only [hx, ite_false]; exact (hD x₀ hx₀).orth
  · by_cases hx : x ∈ flagSet G cH cL p k
    · simp only [hx, ite_true]; exact hiso x hx
    · simp only [hx, ite_false]; exact hiso x₀ hx₀
  · simp only [hx, ite_true]; exact hD x hx

end Sat7
end RationalBilliards
