/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.OseledetsAE
import RationalBilliards.Basic.MeasurableSubspaceFrames

/-!
# The Oseledets data of Section 4 from the multiplicative ergodic theorem

`exists_oseledetsInput`: the bottom spaces are forward slow sets, Borel fields of subspaces defined
at every point; the set of regular points is invariant under the lower triangular group
(`reg_smul_lower`), and the frames have the rates that Section 4 uses. Paper: tex 787–795,
1186–1190, 1508.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

open Dynamics Moduli Thm18 Ruelle79 LabelGenFlags FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma eucl_smul_eq {d : ℕ} (a : ℝ) (v : Fin d → ℝ) : Ruelle79.eucl (a • v) =
    |a| * Ruelle79.eucl v := by
  unfold Ruelle79.eucl
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs]

/-- the forward slow set as a subspace -/
noncomputable def slowSub (G : Cover (g := g) (κ := κ) μ) (c : ℝ) (x : unitAreaLocus A) :
    Submodule ℝ (Fin (G.V.N - 2) → ℝ) where
  carrier := G.slowB c x
  zero_mem' := G.zero_mem_slowB c x
  add_mem' := by
    intro u v hu hv ε hε
    obtain ⟨C, hC⟩ := hu ε hε
    obtain ⟨C', hC'⟩ := hv ε hε
    refine ⟨C + C', ?_⟩
    filter_upwards [hC, hC'] with t h1 h2
    rw [Matrix.mulVec_add, add_mul]
    exact (eucl_add_le _ _).trans (add_le_add h1 h2)
  smul_mem' := by
    intro a v hv ε hε
    obtain ⟨C, hC⟩ := hv ε hε
    refine ⟨|a| * C, ?_⟩
    filter_upwards [hC] with t h1
    rw [Matrix.mulVec_smul, eucl_smul_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg a)

lemma mem_slowSub {G : Cover (g := g) (κ := κ) μ} {c : ℝ} {x : unitAreaLocus A}
    {v : Fin (G.V.N - 2) → ℝ} : v ∈ slowSub G c x ↔ v ∈ G.slowB c x := Iff.rfl

/-- the graph of the slow set is measurable -/
theorem measurableSet_slowSub_graph (G : Cover (g := g) (κ := κ) μ) (c : ℝ) :
    MeasurableSet {p : unitAreaLocus A × (Fin (G.V.N - 2) → ℝ) | p.2 ∈ slowSub G c p.1} := by
  have e : {p : unitAreaLocus A × (Fin (G.V.N - 2) → ℝ) | p.2 ∈ slowSub G c p.1} =
      ⋂ j : ℕ, ⋃ N : ℕ, ⋃ n₀ : ℕ, ⋂ n : ℕ, ⋂ _ : n₀ ≤ n,
        {p | Ruelle79.eucl (G.balCocycle (SL2.aSL (n : ℝ)) p.1 *ᵥ p.2) ≤
          (N : ℝ) * Real.exp ((c + 1 / ((j : ℝ) + 1)) * n)} := by
    ext ⟨x, v⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_slowSub]
    constructor
    · intro h j
      obtain ⟨C, hC⟩ := G.nat_of_mem_slowB h (1 / ((j : ℝ) + 1)) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_ge C
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hC
      exact ⟨N, n₀, fun n hn => (hn₀ n hn).trans
        (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le)⟩
    · refine fun h => G.mem_slowB_of_nat fun ε hε => ?_
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, n₀, hn⟩ := h j
      refine ⟨N, eventually_atTop.2 ⟨n₀, fun n hnn => (hn n hnn).trans ?_⟩⟩
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg N)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  rw [e]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun n₀ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  have hM : Measurable fun p : unitAreaLocus A × (Fin (G.V.N - 2) → ℝ) =>
      G.balCocycle (SL2.aSL (n : ℝ)) p.1 *ᵥ p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_iff.1 (measurable_pi_iff.1 (G.measurable_balCocycle _) i) k).comp
        measurable_fst).mul (measurable_pi_iff.1 measurable_snd k)
  have he : Continuous fun v : Fin (G.V.N - 2) → ℝ => Ruelle79.eucl v := by
    unfold Ruelle79.eucl
    exact Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)
  exact measurableSet_le (he.measurable.comp hM) measurable_const

/-- **The regular points of the bottom space**: single branch, `dim = l`, isotropic, and every
frame has the volume growth rate `r` -/
structure Reg (G : Cover (g := g) (κ := κ) μ) (c : ℝ) (l : ℕ) (r : ℝ) (x : unitAreaLocus A) :
    Prop where
  good : x ∈ G.good
  dim : Module.finrank ℝ (slowSub G c x) = l
  iso : ∀ u ∈ slowSub G c x, ∀ v ∈ slowSub G c x, u ⬝ᵥ (G.V.Jb *ᵥ v) = 0
  rate : ∀ P : Matrix (Fin (G.V.N - 2)) (Fin l) ℝ, 0 < gramDet P →
    (∀ i, (fun k => P k i) ∈ slowSub G c x) →
    Tendsto (fun n : ℕ => Real.log (gramDet (G.balCocycle (SL2.aSL (n : ℝ)) x * P)) / (2 * n))
      atTop (𝓝 r)

/-- transport of `Reg` along `h`, when `a_n h a_{-n}` acts with bounded exterior norms -/
theorem reg_smul (G : Cover (g := g) (κ := κ) μ) {c : ℝ} {l : ℕ} {r : ℝ} {x : unitAreaLocus A}
    (h : SL(2, ℝ)) (hh : h.1 0 1 = 0) (hh' : (h⁻¹).1 0 1 = 0) (b : ℕ → SL(2, ℝ)) {K : ℝ}
    (hb : ∀ n : ℕ, SL2.aSL (n : ℝ) * h = b n * SL2.aSL (n : ℝ))
    (hK : ∀ᶠ n : ℕ in atTop, ∀ y, extNormSq l (G.balCocycle (b n) y) ≤ K ∧
      extNormSq l (G.balCocycle (b n)⁻¹ y) ≤ K)
    (hx : Reg G c l r x) : Reg G c l r (h • x) := by
  have hinv : G.balCocycle h x * G.balCocycle h⁻¹ (h • x) = 1 := by
    have h1 := G.balCocycle_mul h h⁻¹ (h • x)
    rw [mul_inv_cancel, inv_smul_smul, G.balCocycle_one] at h1
    exact h1.symm
  have hback : ∀ v ∈ slowSub G c (h • x), G.balCocycle h⁻¹ (h • x) *ᵥ v ∈ slowSub G c x := by
    intro v hv
    have h1 := G.mem_slowB_lower hh' (x := h • x) hv
    rwa [inv_smul_smul] at h1
  have hmap : slowSub G c (h • x) =
      (slowSub G c x).map (Matrix.mulVecLin (G.balCocycle h x)) := by
    ext v
    simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      exact ⟨_, hback v hv, by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]⟩
    · rintro ⟨u, hu, rfl⟩
      exact G.mem_slowB_lower hh hu
  refine ⟨(G.smul_mem_good_iff h x).2 hx.good, ?_, ?_, ?_⟩
  · rw [hmap, ← (Submodule.equivMapOfInjective (Matrix.mulVecLin (G.balCocycle h x))
      (G.injective_balCocycle h x) (slowSub G c x)).finrank_eq]
    exact hx.dim
  · intro u hu v hv
    rw [hmap] at hu hv
    obtain ⟨u, hu, rfl⟩ := hu
    obtain ⟨v, hv, rfl⟩ := hv
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    have hs := G.balCocycle_symp h x
    have e : (G.balCocycle h x *ᵥ u) ⬝ᵥ (G.V.Jb *ᵥ (G.balCocycle h x *ᵥ v)) =
        u ⬝ᵥ (((G.balCocycle h x)ᵀ * G.V.Jb * G.balCocycle h x) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u,
        Matrix.vecMul_transpose]
    rw [e, hs]
    exact hx.iso u hu v hv
  · intro P hP hPs
    set P' := G.balCocycle h⁻¹ (h • x) * P with hP'
    have hP'P : G.balCocycle h x * P' = P := by
      rw [hP', ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    have h0 : 0 < gramDet P' :=
      gramDet_mul_left_pos (G.isUnit_det_balCocycle _ _) ((gramDet_pos_iff _).1 hP)
    have hcol : ∀ i, (fun k => P' k i) = G.balCocycle h⁻¹ (h • x) *ᵥ fun k => P k i := fun i => by
      ext k; rfl
    have hr := hx.rate P' h0 fun i => by rw [hcol]; exact hback _ (hPs i)
    -- the two growths differ by a bounded factor
    have hfac : ∀ n : ℕ, G.balCocycle (SL2.aSL (n : ℝ)) (h • x) * P =
        G.balCocycle (b n) (SL2.aSL (n : ℝ) • x) * (G.balCocycle (SL2.aSL (n : ℝ)) x * P') := by
      intro n
      rw [← Matrix.mul_assoc, ← G.balCocycle_mul, ← hb n, G.balCocycle_mul, Matrix.mul_assoc,
        hP'P]
    have hpos : ∀ n : ℕ, 0 < gramDet (G.balCocycle (SL2.aSL (n : ℝ)) x * P') := fun n =>
      gramDet_mul_left_pos (G.isUnit_det_balCocycle _ _) ((gramDet_pos_iff _).1 h0)
    have hpos' : ∀ n : ℕ, 0 < gramDet (G.balCocycle (SL2.aSL (n : ℝ)) (h • x) * P) := fun n =>
      gramDet_mul_left_pos (G.isUnit_det_balCocycle _ _) ((gramDet_pos_iff _).1 hP)
    have hbdd : ∀ᶠ n : ℕ in atTop,
        |Real.log (gramDet (G.balCocycle (SL2.aSL (n : ℝ)) (h • x) * P)) -
          Real.log (gramDet (G.balCocycle (SL2.aSL (n : ℝ)) x * P'))| ≤ Real.log (max K 1) := by
      filter_upwards [hK] with n hn
      have hm : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      set y := SL2.aSL (n : ℝ) • x
      set R := G.balCocycle (SL2.aSL (n : ℝ)) x * P'
      have h1 : gramDet (G.balCocycle (SL2.aSL (n : ℝ)) (h • x) * P) ≤ max K 1 * gramDet R := by
        rw [hfac n]
        exact (gramDet_mul_le_extNormSq _ _).trans (mul_le_mul_of_nonneg_right
          ((hn y).1.trans (le_max_left _ _)) (hpos n).le)
      have hinv' : G.balCocycle (b n)⁻¹ (b n • y) * G.balCocycle (b n) y = 1 := by
        rw [← G.balCocycle_mul, inv_mul_cancel, G.balCocycle_one]
      have h2 : gramDet R ≤
          max K 1 * gramDet (G.balCocycle (SL2.aSL (n : ℝ)) (h • x) * P) := by
        have h3 : R = G.balCocycle (b n)⁻¹ (b n • y) *
            (G.balCocycle (SL2.aSL (n : ℝ)) (h • x) * P) := by
          rw [hfac n, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
        calc gramDet R = _ := congrArg gramDet h3
          _ ≤ _ := (gramDet_mul_le_extNormSq _ _).trans (mul_le_mul_of_nonneg_right
            ((hn _).2.trans (le_max_left _ _)) (hpos' n).le)
      have l1 := Real.log_le_log (hpos' n) h1
      have l2 := Real.log_le_log (hpos n) h2
      rw [Real.log_mul hm.ne' (hpos n).ne'] at l1
      rw [Real.log_mul hm.ne' (hpos' n).ne'] at l2
      rw [abs_le]
      constructor <;> linarith
    have hz : Tendsto (fun n : ℕ =>
        (Real.log (gramDet (G.balCocycle (SL2.aSL (n : ℝ)) (h • x) * P)) -
          Real.log (gramDet (G.balCocycle (SL2.aSL (n : ℝ)) x * P'))) / (2 * n)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ => Real.log (max K 1) / (2 * (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [hbdd] with n hn
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 * n by positivity)]
      exact div_le_div_of_nonneg_right hn (by positivity)
    have h5 := hr.add hz
    rw [add_zero] at h5
    refine h5.congr fun n => ?_
    ring

/-- a uniform bound for the exterior norms from a bound of the operator -/
lemma extNormSq_le_of_eucl {G : Cover (g := g) (κ := κ) μ} {h : SL(2, ℝ)} {y : unitAreaLocus A}
    {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ v, Ruelle79.eucl (G.balCocycle h y *ᵥ v) ≤ C * Ruelle79.eucl v) (l : ℕ) :
    extNormSq l (G.balCocycle h y) ≤
      ((2 : ℝ) ^ (G.V.N - 2) * (((G.V.N - 2).factorial : ℝ) * C ^ (G.V.N - 2))) ^ 2 := by
  refine extNormSq_le_uniform _ hC fun i j => ?_
  have h1 := hb (Pi.single j 1)
  have h2 : Ruelle79.eucl (Pi.single j 1 : Fin (G.V.N - 2) → ℝ) = 1 := by simp [Ruelle79.eucl]
  rw [h2, mul_one] at h1
  refine le_trans ?_ h1
  have h3 : (G.balCocycle h y *ᵥ Pi.single j 1) i = G.balCocycle h y i j := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [← h3]
  unfold Ruelle79.eucl
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => (G.balCocycle h y *ᵥ Pi.single j 1) i *
    (G.balCocycle h y *ᵥ Pi.single j 1) i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- **`Reg` is invariant under the lower triangular group, at every point.** -/
theorem reg_smul_lower (G : Cover (g := g) (κ := κ) μ) {c : ℝ} {l : ℕ} {r : ℝ}
    {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) {x : unitAreaLocus A} (hx : Reg G c l r x) :
    Reg G c l r (h • x) := by
  -- the diagonal part
  have ha : ∀ (τ : ℝ) (y : unitAreaLocus A), Reg G c l r y → Reg G c l r (SL2.aSL τ • y) := by
    intro τ y hy
    have hi : (SL2.aSL τ)⁻¹ = SL2.aSL (-τ) :=
      inv_eq_of_mul_eq_one_right (by rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero])
    refine reg_smul G (SL2.aSL τ) ?_ ?_ (fun _ => SL2.aSL τ) (fun n => ?_)
      (Eventually.of_forall fun n z => ⟨extNormSq_le_of_eucl (Real.one_le_exp (abs_nonneg τ))
        (G.eucl_balCocycle_le τ z) l, ?_⟩) hy
    · simp [SL2.aSL, SL2.a]
    · rw [hi]; simp [SL2.aSL, SL2.a]
    · rw [SL2.aSL_mul, SL2.aSL_mul, add_comm]
    · rw [hi]
      have h1 := G.eucl_balCocycle_le (-τ) z
      rw [abs_neg] at h1
      exact extNormSq_le_of_eucl (Real.one_le_exp (abs_nonneg τ)) h1 l
  -- the unipotent part
  have hu : ∀ (s : ℝ) (y : unitAreaLocus A), Reg G c l r y → Reg G c l r (SL2.ubarSL s • y) := by
    intro s y hy
    have hi : ∀ s, (SL2.ubarSL s)⁻¹ = SL2.ubarSL (-s) := fun s =>
      inv_eq_of_mul_eq_one_right (by rw [SL2.ubarSL_mul, add_neg_cancel, SL2.ubarSL_zero])
    have hsm : ∀ᶠ n : ℕ in atTop, |Real.exp (2 * -(n : ℝ)) * s| ≤ 4 := by
      have h1 : Tendsto (fun n : ℕ => |Real.exp (2 * -(n : ℝ)) * s|) atTop (𝓝 |0 * s|) := by
        refine (Tendsto.mul_const s ?_).abs
        refine Real.tendsto_exp_atBot.comp ?_
        exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).const_mul_atBot
          (by norm_num)
      rw [zero_mul, abs_zero] at h1
      exact h1.eventually (ge_mem_nhds (by norm_num))
    refine reg_smul G (SL2.ubarSL s) ?_ ?_ (fun n => SL2.ubarSL (Real.exp (2 * -(n : ℝ)) * s))
      (fun n => ?_) (hsm.mono fun n hn z => ⟨extNormSq_le_of_eucl (by norm_num)
        (G.eucl_balCocycle_ubarSL_le hn z) l, ?_⟩) hy
    · simp [SL2.ubarSL, SL2.ubar]
    · rw [hi]; simp [SL2.ubarSL, SL2.ubar]
    · have h := SL2.aSL_neg_mul_ubarSL_comm (-(n : ℝ)) s
      simp only [neg_neg] at h
      exact h
    · rw [hi]
      exact extNormSq_le_of_eucl (by norm_num)
        (G.eucl_balCocycle_ubarSL_le (by rwa [abs_neg]) z) l
  have hn : ∀ y : unitAreaLocus A, Reg G c l r y → Reg G c l r ((-1 : SL(2, ℝ)) • y) := by
    intro y hy
    refine reg_smul G (-1) (by simp) (by simp) (fun _ => -1) (fun n => ?_)
      (Eventually.of_forall fun n z => ⟨extNormSq_le_of_eucl le_rfl
        (G.eucl_balCocycle_neg_one_le z) l, ?_⟩) hy
    · rw [mul_neg_one, neg_one_mul]
    · rw [inv_neg, inv_one]
      exact extNormSq_le_of_eucl le_rfl (G.eucl_balCocycle_neg_one_le z) l
  rcases SL2.lower_eq h hh with e | e
  · rw [e, mul_smul]; exact ha _ _ (hu _ _ hx)
  · rw [e, ← neg_one_mul, mul_smul, mul_smul]; exact hn _ (ha _ _ (hu _ _ hx))

/-- the matrix with the columns `N i` in the index type of `OseledetsInput` -/
def colMat {d l : ℕ} (N : Fin l → Fin d → ℝ) : Matrix (Fin d) (Fin 0 ⊕ Fin l) ℝ :=
  Matrix.of fun k j => Sum.elim (fun a : Fin 0 => a.elim0) (fun i => N i k) j

lemma colMat_mulVec {d l : ℕ} (N : Fin l → Fin d → ℝ) (u : Fin 0 ⊕ Fin l → ℝ) :
    colMat N *ᵥ u = ∑ i, u (Sum.inr i) • N i := by
  ext k
  simp [colMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]

lemma measurable_colMat {d l : ℕ} : Measurable (colMat : (Fin l → Fin d → ℝ) → _) := by
  refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun j => ?_
  rcases j with a | i
  · exact a.elim0
  · exact (measurable_pi_apply k).comp (measurable_pi_apply i)

/-- at a point where `D` is regular with simple spectrum and top sums `Λ`, `Reg` holds -/
theorem reg_of_metData {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) {l : ℕ}
    (hl : 2 * l ≤ SI.G.V.N - 2)
    (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
      (SI.G.balCocycle (SL2.aSL 1))) {x : unitAreaLocus A} (hxΔ : x ∈ D.Δ)
    (hs : D.s x = SI.G.V.N - 2)
    (htop : ∀ l' (hl' : l' ≤ SI.G.V.N - 2),
      ∑ i : Fin l', D.lam x (Fin.rev (Fin.castLE hl' i)) = SI.Λ l') (hgood : x ∈ SI.G.good) :
    Reg SI.G (thresh SI.Λ (SI.G.V.N - 2) l) l (-SI.Λ l) x := by
  have hl' : l ≤ SI.G.V.N - 2 := by omega
  have hdet : ∀ x, IsUnit (SI.G.balCocycle (SL2.aSL 1) x).det := fun x =>
    SI.G.isUnit_det_balCocycle _ x
  have hJ : ∀ y, (SI.G.balCocycle (SL2.aSL 1) y)ᵀ * SI.G.V.Jb * SI.G.balCocycle (SL2.aSL 1) y =
      SI.G.V.Jb := fun y => SI.G.balCocycle_symp _ y
  have hlam : ∀ r < SI.G.V.N - 2,
      D.lam x r = SI.Λ (SI.G.V.N - 2 - r) - SI.Λ (SI.G.V.N - 2 - 1 - r) :=
    fun r hr => lam_eq_of_topSum (D.lam x) SI.Λ htop hr
  have hmono : ∀ r r', r < r' → r' < SI.G.V.N - 2 → D.lam x r < D.lam x r' :=
    fun r r' h h' => D.lam_strictMono x hxΔ r r' h (by rw [hs]; exact h')
  obtain ⟨hlow, hhigh⟩ := thresh_spec hl (D.lam x) SI.Λ hmono hlam
  have hslow : slowSub SI.G (thresh SI.Λ (SI.G.V.N - 2) l) x =
      ⨆ (r : ℕ) (_ : r < l), D.W x r := by
    ext v
    rw [mem_slowSub, Cover.slowB_iff_fwd D hxΔ hlow
      (fun r h1 h2 => hhigh r h1 (by rw [← hs]; exact h2)),
      Cover.fwd_eq_iSup_W D hxΔ (by rw [hs]; exact hl')]
  have hrank : Module.finrank ℝ (slowSub SI.G (thresh SI.Λ (SI.G.V.N - 2) l) x) = l := by
    rw [hslow, finrank_iSup_lt (D.W x) l fun r hr => (D.indep x hxΔ r).symm.mono_left
      (iSup₂_le fun r' hr' =>
        le_iSup₂_of_le (f := fun j (_ : j ≠ r) => D.W x j) r' hr'.ne le_rfl)]
    rw [Finset.sum_congr rfl fun r hr => Cover.finrank_W_eq_one D hxΔ hs r
      (by have := Finset.mem_range.1 hr; omega)]
    simp
  have hmain : ∀ P : Matrix (Fin (SI.G.V.N - 2)) (Fin l) ℝ, 0 < gramDet P →
      (∀ i, (fun k => P k i) ∈ slowSub SI.G (thresh SI.Λ (SI.G.V.N - 2) l) x) →
      Tendsto (fun n : ℕ => Real.log (gramDet (SI.G.balCocycle (SL2.aSL (n : ℝ)) x * P)) /
        (2 * n)) atTop (𝓝 (-SI.Λ l)) ∧
      ∀ i j, form SI.G.V.Jb (fun k => P k i) (fun k => P k j) = 0 := by
    intro P hP hPs
    obtain ⟨hrate, hiso⟩ := D.bottom_rate_iso hdet SI.G.V.Jb SI.G.V.Jb_orth hJ hxΔ hs hl' P
      ((gramDet_pos_iff _).1 hP) (fun i => by rw [← hslow]; exact hPs i)
    rw [htop l hl'] at hrate
    refine ⟨hrate.congr fun n => ?_, hiso hl⟩
    have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
        (SI.G.balCocycle (SL2.aSL 1)) n x = SI.G.balCocycle (SL2.aSL (n : ℝ)) x :=
      SI.G.iter_balCocycle x n
    rw [e]
  refine ⟨hgood, hrank, ?_, fun P hP hPs => (hmain P hP hPs).1⟩
  -- isotropy on the whole space from a basis
  intro u hu v hv
  let B := Module.finBasisOfFinrankEq ℝ (slowSub SI.G (thresh SI.Λ (SI.G.V.N - 2) l) x) hrank
  set P : Matrix (Fin (SI.G.V.N - 2)) (Fin l) ℝ := Matrix.of fun k i => (B i : _ → ℝ) k with hP
  have hPB : ∀ c : Fin l → ℝ, P *ᵥ c = ∑ i, c i • (B i : Fin (SI.G.V.N - 2) → ℝ) := by
    intro c
    ext k
    simp [hP, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hspan : ∀ w ∈ slowSub SI.G (thresh SI.Λ (SI.G.V.N - 2) l) x, ∃ c, P *ᵥ c = w := by
    intro w hw
    refine ⟨B.repr ⟨w, hw⟩, ?_⟩
    rw [hPB]
    have h1 := congrArg Subtype.val (B.sum_repr ⟨w, hw⟩)
    rw [Submodule.coe_sum] at h1
    exact h1
  have hPinj : Function.Injective P.mulVec := by
    intro c c' hcc
    have h1 : ∑ i, c i • B i = ∑ i, c' i • B i := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [← hPB, ← hPB]
      exact hcc
    have h2 := congrArg B.equivFun h1
    simp only [← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply] at h2
    exact h2
  have hiso := (hmain P ((gramDet_pos_iff _).2 hPinj) fun i => (B i).2).2
  obtain ⟨a, rfl⟩ := hspan u hu
  obtain ⟨b, rfl⟩ := hspan v hv
  have h0 : Pᵀ * SI.G.V.Jb * P = 0 := by
    ext i j
    rw [transpose_mul_mul_apply]
    exact hiso i j
  calc _ = a ⬝ᵥ ((Pᵀ * SI.G.V.Jb * P) *ᵥ b) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a,
          Matrix.vecMul_transpose]
    _ = 0 := by rw [h0, Matrix.zero_mulVec, dotProduct_zero]

/-- **`OseledetsInput` from the multiplicative ergodic theorem** and the spectrum on `B`. -/
theorem exists_oseledetsInput (hMET : METStatement) {𝔐 : SurfaceModel g κ A}
    (SI : StratumInputs 𝔐 μ) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hB : BSpectrum SI.G SI.Λ) {l : ℕ} (hl : 2 * l ≤ SI.G.V.N - 2) :
    Nonempty (OseledetsInput SI l) := by
  classical
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨D⟩ := SI.G.nonempty_metData hMET hμ
  set c₀ := thresh SI.Λ (SI.G.V.N - 2) l with hc₀
  set E : Set (unitAreaLocus A) := {x | Reg SI.G c₀ l (-SI.Λ l) x} with hE
  have hEae : ∀ᵐ x ∂μ, x ∈ E := by
    have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
    filter_upwards [hΔ, hB.simple D, hB.topSum D, SI.G.ae_Ωs,
      Measure.support_mem_ae (μ := μ)] with x h1 h2 h3 h4 h5
    exact reg_of_metData SI hl D h1 h2 h3 ⟨h4, h5⟩
  obtain ⟨N, hNm, hNs, -⟩ := exists_measurable_frame (measurableSet_slowSub_graph SI.G c₀) l
  -- the frame at a regular point
  have hrange : ∀ x ∈ E, ∀ v, v ∈ slowSub SI.G c₀ x ↔ ∃ u, colMat (N x) *ᵥ u = v := by
    intro x hx v
    rw [← hNs x hx.dim, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨Sum.elim (fun a => a.elim0) c, by rw [colMat_mulVec]; exact hc⟩
    · rintro ⟨u, hu⟩
      exact ⟨fun i => u (Sum.inr i), by rw [← hu, colMat_mulVec]⟩
  have hli : ∀ x ∈ E, LinearIndependent ℝ (N x) := by
    intro x hx
    refine linearIndependent_iff_card_eq_finrank_span.2 ?_
    rw [Set.finrank, hNs x hx.dim, hx.dim, Fintype.card_fin]
  have hinj : ∀ x ∈ E, Function.Injective (colMat (N x)).mulVec := by
    intro x hx u u' h
    rw [colMat_mulVec, colMat_mulVec] at h
    have h1 := Fintype.linearIndependent_iff.1 (hli x hx)
      (fun i => u (Sum.inr i) - u' (Sum.inr i)) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [h, sub_self])
    funext j
    rcases j with a | i
    · exact a.elim0
    · exact sub_eq_zero.1 (h1 i)
  have hiso : ∀ x ∈ E, Isotropic SI.G.V.Jb (colMat (N x)) := by
    intro x hx
    show (colMat (N x))ᵀ * SI.G.V.Jb * colMat (N x) = 0
    ext a b
    have h1 := hx.iso _ ((hrange x hx _).2 ⟨Pi.single a 1, rfl⟩) _
      ((hrange x hx _).2 ⟨Pi.single b 1, rfl⟩)
    rw [Matrix.zero_apply, transpose_mul_mul_apply]
    have hcol : ∀ a, (colMat (N x)) *ᵥ Pi.single a 1 = fun k => colMat (N x) k a := by
      intro a
      rw [Matrix.mulVec_single_one]
      rfl
    rw [hcol, hcol] at h1
    exact h1
  obtain ⟨x₁, hx₁⟩ := hEae.exists
  -- a constant isotropic frame outside the good set of frames
  let S : Set (unitAreaLocus A) := {x | 0 < gramDet (fromSum (colMat (N x))) ∧
    (colMat (N x))ᵀ * SI.G.V.Jb * colMat (N x) = 0}
  have hcm : Measurable fun x => colMat (N x) := measurable_colMat.comp hNm
  have hfs : Continuous fun M : Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin l) ℝ =>
      gramDet (fromSum M) := by
    have h1 : Continuous fun M : Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin l) ℝ => fromSum M :=
      continuous_pi fun k => continuous_pi fun i =>
        (continuous_apply (Sum.inr i)).comp (continuous_apply k)
    exact ((h1.matrix_transpose).matrix_mul h1).matrix_det
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {x | 0 < gramDet (fromSum (colMat (N x)))} :=
      measurableSet_lt measurable_const (hfs.measurable.comp hcm)
    have h2 : Continuous fun M : Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin l) ℝ =>
        Mᵀ * SI.G.V.Jb * M :=
      (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
    have h3 : MeasurableSet {x | (colMat (N x))ᵀ * SI.G.V.Jb * colMat (N x) = 0} :=
      (h2.measurable.comp hcm) (measurableSet_singleton 0)
    exact h1.inter h3
  have hES : ∀ x ∈ E, x ∈ S := fun x hx =>
    ⟨(gramDet_pos_iff _).2 (fromSum_injective (hinj x hx)), hiso x hx⟩
  let Q : unitAreaLocus A → Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin l) ℝ := fun x =>
    if x ∈ S then colMat (N x) else colMat (N x₁)
  have hQE : ∀ x ∈ E, Q x = colMat (N x) := fun x hx => ite_eq_left (hES x hx)
  have hinjS : ∀ M : Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin l) ℝ, 0 < gramDet (fromSum M) →
      Function.Injective M.mulVec := by
    intro M hM u u' h
    have h1 : ∀ u : Fin 0 ⊕ Fin l → ℝ, fromSum M *ᵥ (fun i => u (Sum.inr i)) = M *ᵥ u := by
      intro u
      ext k
      simp [fromSum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h2 := (gramDet_pos_iff _).1 hM (show fromSum M *ᵥ (fun i => u (Sum.inr i)) =
      fromSum M *ᵥ (fun i => u' (Sum.inr i)) by rw [h1, h1]; exact h)
    funext j
    rcases j with a | i
    · exact a.elim0
    · exact congrFun h2 i
  refine ⟨{
    Q := Q
    measurable_Q := Measurable.ite hSm hcm measurable_const
    iso := fun x => ?_
    inj := fun x => ?_
    E := E
    ae_E := hEae
    smul_E := fun h hh x hx => reg_smul_lower SI.G hh hx
    equiv := fun h hh x hx => ?_
    rate := fun x hx => ?_ }⟩
  · by_cases hx : x ∈ S
    · rw [show Q x = colMat (N x) from ite_eq_left hx]; exact hx.2
    · rw [show Q x = colMat (N x₁) from ite_eq_right hx]; exact hiso x₁ hx₁
  · by_cases hx : x ∈ S
    · rw [show Q x = colMat (N x) from ite_eq_left hx]; exact hinjS _ hx.1
    · rw [show Q x = colMat (N x₁) from ite_eq_right hx]; exact hinj x₁ hx₁
  · have hhx : h • x ∈ E := reg_smul_lower SI.G hh hx
    rw [hQE x hx, hQE _ hhx]
    refine exists_frameChange_of_maps (SI.G.injective_balCocycle h x) (hinj x hx)
      (hinj _ hhx) (fun u => ?_) (fun u => ⟨u, ?_⟩)
    · exact (hrange _ hhx _).1 (SI.G.mem_slowB_lower hh ((hrange x hx _).2 ⟨u, rfl⟩))
    · have e0 : ∀ (P : Matrix (Fin (SI.G.V.N - 2)) (Fin 0) ℝ) (w : Fin 0 → ℝ), P *ᵥ w = 0 :=
        fun P w => by ext i; simp [Matrix.mulVec, dotProduct]
      rw [e0, e0, Matrix.mulVec_zero]
  · rw [hQE x hx]
    have h1 := hx.rate (fromSum (colMat (N x))) (hES x hx).1 fun i => by
      rw [hrange x hx]
      refine ⟨Pi.single (Sum.inr i) 1, ?_⟩
      ext k
      simp [fromSum]
    refine h1.congr fun n => ?_
    rw [gramDet_congr_gram (SI.G.gram_trB_sec _ hx.good)]

/-- the Oseledets inputs in every degree (a choice in `exists_oseledetsInput`) -/
noncomputable def oseledetsInput_of_met (hMET : METStatement) {𝔐 : SurfaceModel g κ A}
    (SI : StratumInputs 𝔐 μ) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hB : BSpectrum SI.G SI.Λ) (b : ℕ) (hb : 2 * b ≤ SI.G.V.N - 2) : OseledetsInput SI b :=
  (exists_oseledetsInput hMET SI hμ hB hb).some

end Sat6
end RationalBilliards
