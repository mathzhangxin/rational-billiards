/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.LabelGenFlags
import RationalBilliards.Sec04_Walks.GrowthFromErgodicTheorem
import RationalBilliards.Sec11_Relative.FlatBundle

/-!
# The Oseledets input on `B` from the multiplicative ergodic theorem, almost everywhere

The growth of volumes of planes of `B` and of the relative space along `a_t`, for almost every
surface, from the multiplicative ergodic theorem of [Ru79], stated as `Ruelle79.METStatement` and
proved in `Lyapunov/MultiplicativeErgodic.lean`. The equivariance under the lower triangular group
is needed only
between pairs of generic points, because the set of regular points is not invariant.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups Matrix

namespace RationalBilliards

/-! ### The stratum versions -/

namespace Thm18

open Dynamics Moduli FlatGr LabelGenFlags Ruelle79

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- `ū_s = r_{π/2} u_{-s} r_{-π/2}` -/
lemma ubarSL_eq_rot (s : ℝ) :
    SL2.ubarSL s = SL2.rSL (Real.pi / 2) * SL2.uSL (-s) * SL2.rSL (-(Real.pi / 2)) := by
  apply Subtype.ext
  change SL2.ubar s = SL2.r (Real.pi / 2) * SL2.u (-s) * SL2.r (-(Real.pi / 2))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2.ubar, SL2.r, SL2.u, Matrix.mul_apply, Fin.sum_univ_two]

private lemma aSL_mul_ubarSL_comm' (τ s : ℝ) :
    SL2.aSL τ * SL2.ubarSL s = SL2.ubarSL (Real.exp (2 * -τ) * s) * SL2.aSL τ := by
  have h := SL2.aSL_neg_mul_ubarSL_comm (-τ) s
  simp only [neg_neg] at h
  exact h

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **Euclidean bound for the cocycle on `B` from a Hodge bound** (`bframe` is
Hodge-orthonormal, `gram_balCocycle`). -/
lemma dot_balCocycle_le {h : SL(2, ℝ)} {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ (p : G.Mt) (a : Fin G.V.N → ℝ),
      a ⬝ᵥ (G.hodgeG (h • p) *ᵥ a) ≤ C * (a ⬝ᵥ (G.hodgeG p *ᵥ a)))
    (x : unitAreaLocus A) (c : Fin (G.V.N - 2) → ℝ) :
    (G.balCocycle h x *ᵥ c) ⬝ᵥ (G.balCocycle h x *ᵥ c) ≤ C * (c ⬝ᵥ c) := by
  by_cases hx : x ∈ G.good
  · rw [← dot_gram_mulVec, G.gram_balCocycle h hx, ← dot_conj_mulVec]
    have h2 : c ⬝ᵥ c = (G.bframe (G.sec x) *ᵥ c) ⬝ᵥ
        (G.hodgeG (G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ c)) := by
      rw [dot_conj_mulVec, G.bframe_orth, Matrix.one_mulVec]
    rw [h2]
    exact hH _ _
  · simp only [balCocycle, hx, ite_false, Matrix.one_mulVec]
    have : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    nlinarith

lemma eucl_balCocycle_le_of_hodge {h : SL(2, ℝ)} {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ (p : G.Mt) (a : Fin G.V.N → ℝ),
      a ⬝ᵥ (G.hodgeG (h • p) *ᵥ a) ≤ C * (a ⬝ᵥ (G.hodgeG p *ᵥ a)))
    (x : unitAreaLocus A) (c : Fin (G.V.N - 2) → ℝ) :
    Ruelle79.eucl (G.balCocycle h x *ᵥ c) ≤ Real.sqrt C * Ruelle79.eucl c := by
  unfold Ruelle79.eucl
  rw [← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (G.dot_balCocycle_le hC hH x c)

/-- Hodge distortion along `ū_s`, `|s| ≤ 4` ([Fo02] and the isometric rotations, as
`hodge_uSL_le`). -/
lemma hodge_ubarSL_le {s : ℝ} (hs : |s| ≤ 4) (p : G.Mt) (a : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG (SL2.ubarSL s • p) *ᵥ a) ≤ 81 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  rw [ubarSL_eq_rot, mul_smul, mul_smul, FlatBundle.hodge_rSL_eq]
  calc a ⬝ᵥ (G.hodgeG (SL2.uSL (-s) • SL2.rSL (-(Real.pi / 2)) • p) *ᵥ a)
      ≤ 81 * (a ⬝ᵥ (G.hodgeG (SL2.rSL (-(Real.pi / 2)) • p) *ᵥ a)) :=
        FlatBundle.hodge_uSL_le (by rwa [abs_neg]) _ _
    _ = 81 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by rw [FlatBundle.hodge_rSL_eq]

lemma eucl_balCocycle_ubarSL_le {s : ℝ} (hs : |s| ≤ 4) (x : unitAreaLocus A)
    (c : Fin (G.V.N - 2) → ℝ) :
    Ruelle79.eucl (G.balCocycle (SL2.ubarSL s) x *ᵥ c) ≤ 9 * Ruelle79.eucl c := by
  have h := G.eucl_balCocycle_le_of_hodge (by norm_num) (G.hodge_ubarSL_le hs) x c
  rwa [show Real.sqrt 81 = 9 by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

lemma eucl_balCocycle_neg_one_le (x : unitAreaLocus A) (c : Fin (G.V.N - 2) → ℝ) :
    Ruelle79.eucl (G.balCocycle (-1) x *ᵥ c) ≤ 1 * Ruelle79.eucl c := by
  have h := G.eucl_balCocycle_le_of_hodge (h := -1) (C := 1) le_rfl (fun p a => by
    rw [negOne_eq_rSL_pi, FlatBundle.hodge_rSL_eq, one_mul]) x c
  rwa [Real.sqrt_one] at h

/-- **The forward slow set of `B` below the rate `c`** at `x`: the vectors `v` with
`‖A(a_t, x) v‖ ≤ C e^{(c+ε) t}` for every `ε > 0` and large `t` (`LabelGenFlags.GrowSet` for the
cocycle on `B` in Hodge frames, so that the Euclidean norm is the Hodge norm).  At an
Oseledets-regular point it is the sum of the Oseledets spaces of exponents `≤ c`
(`slowB_iff_fwd`); it is defined at **every** point and is equivariant under the lower
triangular group at every point (`mem_slowB_lower`). -/
noncomputable def slowB (c : ℝ) (x : unitAreaLocus A) : Set (Fin (G.V.N - 2) → ℝ) :=
  GrowSet G.balCocycle (fun _ w => Ruelle79.eucl w) SL2.aSL x c

lemma mem_slowB_aSL (σ : ℝ) {c : ℝ} {y : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (hv : v ∈ G.slowB c y) : G.balCocycle (SL2.aSL σ) y *ᵥ v ∈ G.slowB c (SL2.aSL σ • y) := by
  refine mulVec_mem_growSet G.balCocycle_mul zero_le_one (fun _ => (1 : SL(2, ℝ))) (s := -σ)
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t w => ?_) hv
  · simp only [one_mul, SL2.aSL_mul]; congr 1; ring
  · simp only [G.balCocycle_one, Matrix.one_mulVec, one_mul, le_refl]

lemma mem_slowB_ubarSL (s : ℝ) {c : ℝ} {y : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (hv : v ∈ G.slowB c y) :
    G.balCocycle (SL2.ubarSL s) y *ᵥ v ∈ G.slowB c (SL2.ubarSL s • y) := by
  refine mulVec_mem_growSet G.balCocycle_mul (by norm_num : (0 : ℝ) ≤ 9)
    (fun t => SL2.ubarSL (Real.exp (2 * -t) * s)) (s := 0)
    (Eventually.of_forall fun t => ?_) ?_ hv
  · simp only [sub_zero]; exact aSL_mul_ubarSL_comm' t s
  · filter_upwards [eventually_ge_atTop |s|] with t ht w
    have h1 := mem_Icc_of_ge_abs ht
    exact G.eucl_balCocycle_ubarSL_le (by rw [abs_le]; constructor <;> linarith [h1.1, h1.2]) _ w

lemma mem_slowB_neg_one {c : ℝ} {y : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (hv : v ∈ G.slowB c y) :
    G.balCocycle (-1) y *ᵥ v ∈ G.slowB c ((-1 : SL(2, ℝ)) • y) := by
  refine mulVec_mem_growSet G.balCocycle_mul zero_le_one (fun _ => (-1 : SL(2, ℝ))) (s := 0)
    (Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t w => G.eucl_balCocycle_neg_one_le _ w) hv
  simp only [sub_zero]; exact (SL2.neg_one_mul_comm _).symm

lemma mem_slowB_mul {a b : SL(2, ℝ)} {c : ℝ}
    (ha : ∀ (y : unitAreaLocus A) v, v ∈ G.slowB c y → G.balCocycle a y *ᵥ v ∈ G.slowB c (a • y))
    (hb : ∀ (y : unitAreaLocus A) v, v ∈ G.slowB c y → G.balCocycle b y *ᵥ v ∈ G.slowB c (b • y))
    {y : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ} (hv : v ∈ G.slowB c y) :
    G.balCocycle (a * b) y *ᵥ v ∈ G.slowB c ((a * b) • y) := by
  rw [G.balCocycle_mul, ← Matrix.mulVec_mulVec, mul_smul]
  exact ha _ _ (hb _ _ hv)

/-- **Equivariance of the slow sets under the lower triangular group, at every point** (tex
1340–1342: "`L_l` is equivariant under `P^-` by its forward characterization, since
`a_j p a_{-j}` stays bounded for fixed `p ∈ P^-`, with bounded Hodge distortion"; here
`h = ± a_τ ū_s`, `a_t ū_s = ū_{e^{-2t} s} a_t`, Hodge bounds [Fo02] on `ū_r`, `|r| ≤ 1`). -/
theorem mem_slowB_lower {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) {c : ℝ} {x : unitAreaLocus A}
    {v : Fin (G.V.N - 2) → ℝ} (hv : v ∈ G.slowB c x) :
    G.balCocycle h x *ᵥ v ∈ G.slowB c (h • x) := by
  have hau : ∀ (y : unitAreaLocus A) v, v ∈ G.slowB c y →
      G.balCocycle (SL2.aSL (Real.log |h.1 0 0|) * SL2.ubarSL (h.1 0 0 * h.1 1 0)) y *ᵥ v ∈
        G.slowB c ((SL2.aSL (Real.log |h.1 0 0|) * SL2.ubarSL (h.1 0 0 * h.1 1 0)) • y) :=
    fun y v hv => G.mem_slowB_mul (fun y v hv => G.mem_slowB_aSL _ hv)
      (fun y v hv => G.mem_slowB_ubarSL _ hv) hv
  rcases SL2.lower_eq h hh with e | e
  · rw [e]; exact hau x v hv
  · rw [e, ← neg_one_mul]
    exact G.mem_slowB_mul (fun y v hv => G.mem_slowB_neg_one hv) hau hv

lemma zero_mem_slowB (c : ℝ) (x : unitAreaLocus A) : (0 : Fin (G.V.N - 2) → ℝ) ∈ G.slowB c x := by
  intro ε _
  refine ⟨1, Eventually.of_forall fun t => ?_⟩
  simp only [Matrix.mulVec_zero]
  rw [show Ruelle79.eucl (0 : Fin (G.V.N - 2) → ℝ) = 0 by simp [Ruelle79.eucl]]
  positivity

/-- integer times suffice in the definition of the slow set -/
lemma mem_slowB_of_nat {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (h : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v) ≤ C * Real.exp ((c + ε) * n)) :
    v ∈ G.slowB c x := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨Real.exp 1 * max C 0 * Real.exp |c + ε|, ?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hC, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  have hn0 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hn1 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have e1 : SL2.aSL t = SL2.aSL (t - ⌊t⌋₊) * SL2.aSL (⌊t⌋₊ : ℝ) := by
    rw [SL2.aSL_mul]; ring_nf
  show Ruelle79.eucl (G.balCocycle (SL2.aSL t) x *ᵥ v) ≤ _
  rw [e1, G.balCocycle_mul, ← Matrix.mulVec_mulVec]
  have hb := G.eucl_balCocycle_le (t - ⌊t⌋₊) (SL2.aSL (⌊t⌋₊ : ℝ) • x)
    (G.balCocycle (SL2.aSL (⌊t⌋₊ : ℝ)) x *ᵥ v)
  have habs : |t - ⌊t⌋₊| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have he1 : Real.exp |t - ⌊t⌋₊| ≤ Real.exp 1 := Real.exp_le_exp.2 habs
  have hexp : Real.exp ((c + ε) * ⌊t⌋₊) ≤ Real.exp |c + ε| * Real.exp ((c + ε) * t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (c + ε) * (⌊t⌋₊ - t) ≤ |c + ε| := by
      calc (c + ε) * (⌊t⌋₊ - t) ≤ |(c + ε) * (⌊t⌋₊ - t)| := le_abs_self _
        _ = |c + ε| * |⌊t⌋₊ - t| := abs_mul _ _
        _ ≤ |c + ε| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_sub_comm]; exact habs
        _ = |c + ε| := mul_one _
    linarith
  have hnn : 0 ≤ Ruelle79.eucl (G.balCocycle (SL2.aSL (⌊t⌋₊ : ℝ)) x *ᵥ v) := Ruelle79.eucl_nonneg _
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  calc Ruelle79.eucl (G.balCocycle (SL2.aSL (t - ⌊t⌋₊)) (SL2.aSL (⌊t⌋₊ : ℝ) • x) *ᵥ
        (G.balCocycle (SL2.aSL (⌊t⌋₊ : ℝ)) x *ᵥ v))
      ≤ Real.exp |t - ⌊t⌋₊| * Ruelle79.eucl (G.balCocycle (SL2.aSL (⌊t⌋₊ : ℝ)) x *ᵥ v) := hb
    _ ≤ Real.exp 1 * (max C 0 * Real.exp ((c + ε) * ⌊t⌋₊)) := by
        refine mul_le_mul he1 (ht.trans ?_) hnn (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hCm (Real.exp_pos _).le
    _ ≤ Real.exp 1 * (max C 0 * (Real.exp |c + ε| * Real.exp ((c + ε) * t))) := by
        gcongr
    _ = Real.exp 1 * max C 0 * Real.exp |c + ε| * Real.exp ((c + ε) * t) := by ring

lemma nat_of_mem_slowB {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (hv : v ∈ G.slowB c x) : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v) ≤ C * Real.exp ((c + ε) * n) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hv ε hε
  exact ⟨C, tendsto_natCast_atTop_atTop.eventually hC⟩

/-- a vector with forward rate `a ≤ c` lies in the slow set -/
lemma mem_slowB_of_rate {c a : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (hv : Tendsto (fun n : ℕ =>
      Real.log (Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v)) / n) atTop (𝓝 a))
    (hac : a ≤ c) : v ∈ G.slowB c x := by
  refine G.mem_slowB_of_nat fun ε hε => ⟨1, ?_⟩
  filter_upwards [hv.eventually (gt_mem_nhds (show a < a + ε by linarith)),
    eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [one_mul]
  rcases (Ruelle79.eucl_nonneg (G.balCocycle (SL2.aSL n) x *ᵥ v)).lt_or_eq with hpos | hzero
  · rw [div_lt_iff₀ hn'] at hn
    rw [← Real.log_le_iff_le_exp hpos]
    nlinarith
  · rw [← hzero]; exact (Real.exp_pos _).le

/-- a vector with a forward rate `a > c` (and nonzero transports) is not in the slow set -/
lemma not_mem_slowB_of_rate {c a : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ}
    (hpos : ∀ n : ℕ, 0 < Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v))
    (hv : Tendsto (fun n : ℕ =>
      Real.log (Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v)) / n) atTop (𝓝 a))
    (hca : c < a) : v ∉ G.slowB c x := by
  intro hmem
  set ε := (a - c) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C, hC⟩ := G.nat_of_mem_slowB hmem ε hε0
  set δ := (a - c) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hgrow : Tendsto (fun n : ℕ => Real.exp (δ * n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ0)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hC.and ((hv.eventually (lt_mem_nhds
    (show a - ε / 2 < a by linarith))).and ((eventually_gt_atTop 0).and
      (hgrow.eventually (eventually_gt_atTop C))))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn3
  rw [lt_div_iff₀ hn'] at hn2
  have hlow : Real.exp ((a - ε / 2) * n) < Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v) := by
    rw [← Real.lt_log_iff_exp_lt (hpos n)]; exact hn2
  have hsplit : Real.exp ((a - ε / 2) * n) = Real.exp (δ * n) * Real.exp ((c + ε) * n) := by
    rw [← Real.exp_add]; congr 1; rw [hδ, hε]; ring
  rw [hsplit] at hlow
  have := lt_of_lt_of_le hlow hn1
  have := (mul_lt_mul_iff_of_pos_right (Real.exp_pos ((c + ε) * n))).1 this
  linarith

end Cover

end Thm18

namespace Thm18

open Dynamics Moduli FlatGr LabelGenFlags Ruelle79

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- the exponents from their top partial sums: `λ^{(r)} = Λ_{d-r} - Λ_{d-1-r}` (Ruelle's
increasing indices) -/
lemma lam_eq_of_topSum {d : ℕ} (lam Λ : ℕ → ℝ)
    (htop : ∀ l' (hl' : l' ≤ d), ∑ i : Fin l', lam (Fin.rev (Fin.castLE hl' i)) = Λ l')
    {r : ℕ} (hr : r < d) : lam r = Λ (d - r) - Λ (d - 1 - r) := by
  obtain ⟨j, hj⟩ : ∃ j, d - r = j + 1 := ⟨d - 1 - r, by omega⟩
  have h1 := htop (j + 1) (by omega)
  have h0 := htop j (by omega)
  rw [Fin.sum_univ_castSucc] at h1
  have e1 : ∑ i : Fin j, lam (Fin.rev (Fin.castLE (show j + 1 ≤ d by omega) (Fin.castSucc i))) =
      ∑ i : Fin j, lam (Fin.rev (Fin.castLE (show j ≤ d by omega) i)) :=
    Finset.sum_congr rfl fun i _ => by congr 2
  have e2 : ((Fin.rev (Fin.castLE (show j + 1 ≤ d by omega) (Fin.last j)) : Fin d) : ℕ) = r := by
    simp only [Fin.val_rev, Fin.val_castLE, Fin.val_last]
    omega
  rw [e1, h0, e2] at h1
  rw [hj, show d - 1 - r = j by omega]
  linarith

/-- the threshold between the `l`-th and `(l+1)`-st smallest exponents, from the partial
sums `Λ` (D: `Λ_i = λ_1 + ⋯ + λ_i`) -/
noncomputable def thresh (Λ : ℕ → ℝ) (d l : ℕ) : ℝ :=
  if l = 0 then (Λ d - Λ (d - 1)) - 1
  else ((Λ (d + 1 - l) - Λ (d - l)) + (Λ (d - l) - Λ (d - 1 - l))) / 2

lemma thresh_spec {d l : ℕ} (hl : 2 * l ≤ d) (lam Λ : ℕ → ℝ)
    (hmono : ∀ r r', r < r' → r' < d → lam r < lam r')
    (hlam : ∀ r < d, lam r = Λ (d - r) - Λ (d - 1 - r)) :
    (∀ r < l, lam r < thresh Λ d l) ∧ (∀ r, l ≤ r → r < d → thresh Λ d l < lam r) := by
  have hle : ∀ r r', r ≤ r' → r' < d → lam r ≤ lam r' := fun r r' h h' => by
    rcases h.lt_or_eq with h | h
    · exact (hmono r r' h h').le
    · rw [h]
  by_cases hl0 : l = 0
  · subst hl0
    refine ⟨fun r hr => absurd hr (Nat.not_lt_zero _), fun r _ hr => ?_⟩
    have h0 := hlam 0 (by omega)
    rw [Nat.sub_zero, Nat.sub_zero] at h0
    have := hle 0 r (Nat.zero_le _) hr
    simp only [thresh, ite_true]
    linarith
  · have hld : l < d := by omega
    have hA := hlam (l - 1) (by omega)
    rw [show d - (l - 1) = d + 1 - l by omega, show d - 1 - (l - 1) = d - l by omega] at hA
    have hB := hlam l hld
    rw [show d - 1 - l = d - 1 - l from rfl] at hB
    have hAB := hmono (l - 1) l (by omega) hld
    have hc : thresh Λ d l = (lam (l - 1) + lam l) / 2 := by
      simp only [thresh, hl0, ite_false]
      rw [hA, hB]
    rw [hc]
    refine ⟨fun r hr => ?_, fun r hr hrd => ?_⟩
    · have := hle r (l - 1) (by omega) (by omega)
      linarith
    · have := hle l r hr hrd
      linarith

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

lemma isUnit_det_balCocycle (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    IsUnit (G.balCocycle h x).det :=
  isUnit_det_of_symp' G.V.Jb_orth (G.balCocycle_symp h x)

lemma injective_balCocycle (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    Function.Injective (G.balCocycle h x).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (G.isUnit_det_balCocycle h x))

variable {G}

/-- **At an Oseledets-regular point the slow set is the forward filtration step** ([Ru79]
Thm 1.6 b): every nonzero vector has a forward rate, one of the exponents). -/
theorem slowB_iff_fwd (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1)))
    {x : unitAreaLocus A} (hx : x ∈ D.Δ) {c : ℝ} {l : ℕ}
    (hlow : ∀ r < l, D.lam x r < c) (hhigh : ∀ r, l ≤ r → r < D.s x → c < D.lam x r)
    (v : Fin (G.V.N - 2) → ℝ) : v ∈ G.slowB c x ↔ v ∈ D.fwd x l := by
  by_cases hv0 : v = 0
  · subst hv0
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => G.zero_mem_slowB c x⟩
  obtain ⟨r0, hr0, hmem, hnot, hrate⟩ := D.exists_rate hx hv0
  have hrate' : Tendsto (fun n : ℕ =>
      Real.log (Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v)) / n) atTop (𝓝 (D.lam x r0)) := by
    refine hrate.congr fun n => ?_
    have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
        (G.balCocycle (SL2.aSL 1)) n x = G.balCocycle (SL2.aSL (n : ℝ)) x :=
      G.iter_balCocycle x n
    rw [e]
  have hpos : ∀ n : ℕ, 0 < Ruelle79.eucl (G.balCocycle (SL2.aSL n) x *ᵥ v) := by
    intro n
    refine Ruelle79.eucl_pos fun h0 => hv0 ?_
    refine G.injective_balCocycle (SL2.aSL n) x ?_
    rw [h0, Matrix.mulVec_zero]
  by_cases hlt : r0 < l
  · exact ⟨fun _ => D.fwd_mono x (by omega) hmem,
      fun _ => G.mem_slowB_of_rate hrate' (hlow r0 hlt).le⟩
  · constructor
    · intro h
      exact absurd h (G.not_mem_slowB_of_rate hpos hrate' (hhigh r0 (by omega) hr0))
    · intro h
      exact absurd (D.fwd_mono x (not_lt.1 hlt) h) hnot

/-- the forward filtration step is the sum of the summands of the smallest exponents -/
theorem fwd_eq_iSup_W (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1)))
    {x : unitAreaLocus A} (hx : x ∈ D.Δ) {l : ℕ} (hl : l ≤ D.s x) :
    D.fwd x l = ⨆ (r : ℕ) (_ : r < l), D.W x r := by
  have hle : (⨆ (r : ℕ) (_ : r < l), D.W x r) ≤ D.fwd x l := by
    refine iSup₂_le fun r hr => ?_
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact Submodule.zero_mem _
    have hrs : r < D.s x := by
      by_contra h
      rw [D.W_eq_bot x hx r (not_lt.1 h)] at hw
      exact hw0 ((Submodule.mem_bot ℝ).1 hw)
    have h1 : w ∈ D.fwd x (r + 1) :=
      (D.mem_fwd_succ_iff hx hrs w).2 (Or.inr ⟨D.lam x r, le_rfl, D.rate_nat hx hw hw0⟩)
    exact D.fwd_mono x (by omega) h1
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [D.finrank_fwd hx hl, finrank_iSup_lt (D.W x) l fun r hr => ?_]
  exact (D.indep x hx r).symm.mono_left (iSup₂_le fun r' hr' =>
    le_iSup₂_of_le (f := fun j (_ : j ≠ r) => D.W x j) r' hr'.ne le_rfl)

/-- simple spectrum: every summand is a line -/
theorem finrank_W_eq_one (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1)))
    {x : unitAreaLocus A} (hx : x ∈ D.Δ) (hs : D.s x = G.V.N - 2) :
    ∀ r < G.V.N - 2, Module.finrank ℝ (D.W x r) = 1 := by
  have hsum := D.sum_finrank_W hx
  rw [hs] at hsum
  have hpos : ∀ r < G.V.N - 2, 1 ≤ Module.finrank ℝ (D.W x r) := fun r hr =>
    Nat.one_le_iff_ne_zero.2 fun h0 =>
      D.W_ne_bot hx (by rw [hs]; exact hr) (Submodule.finrank_eq_zero.1 h0)
  intro r hr
  by_contra hne
  have hlt : ∑ _r ∈ Finset.range (G.V.N - 2), 1 <
      ∑ r ∈ Finset.range (G.V.N - 2), Module.finrank ℝ (D.W x r) :=
    Finset.sum_lt_sum (fun i hi => hpos i (Finset.mem_range.1 hi))
      ⟨r, Finset.mem_range.2 hr, by have := hpos r hr; omega⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hlt
  omega

end Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

end Thm18

namespace OseledetsAE

open Ruelle79

variable {m k : ℕ}

/-- **Cauchy–Schwarz for Gram determinants** (Cauchy–Binet): `det(Zᵀ Y)² ≤ vol(Z)² vol(Y)²`. -/
theorem det_pair_sq_le_gram (Z Y : Matrix (Fin m) (Fin k) ℝ) :
    (Z.transpose * Y).det ^ 2 ≤ gramDet Z * gramDet Y := by
  rw [det_mul_eq_sum_minors, gramDet, gramDet, det_transpose_mul_self_eq_sum_sq,
    det_transpose_mul_self_eq_sum_sq]
  have e : ∀ S : {S : Finset (Fin m) // S.card = k},
      (Z.transpose.submatrix id (subsetEmb S)).det = minor Z S := fun S => by
    rw [minor, ← Matrix.det_transpose]; rfl
  simp only [e]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- the Euclidean norm of the `c`-th column -/
noncomputable def colNorm (P : Matrix (Fin m) (Fin m) ℝ) (c : Fin m) : ℝ :=
  Ruelle79.eucl (fun r => P r c)

lemma colNorm_nonneg (P : Matrix (Fin m) (Fin m) ℝ) (c : Fin m) : 0 ≤ colNorm P c :=
  Ruelle79.eucl_nonneg _

/-- **Entries of the adjugate** (Leibniz expansion): `|adj(P)_{ij}| ≤ m! ∏_{c ≠ i} ‖P e_c‖`. -/
theorem abs_adjugate_le (P : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    |P.adjugate i j| ≤ (Nat.factorial m) * ∏ c ∈ Finset.univ.erase i, colNorm P c := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  set B := ∏ c ∈ Finset.univ.erase i, colNorm P c with hB
  have hB0 : 0 ≤ B := Finset.prod_nonneg fun c _ => colNorm_nonneg P c
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      |Equiv.Perm.sign σ • ∏ c, (P.updateRow j (Pi.single i 1)) (σ c) c| ≤ B := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, Finset.abs_prod]
    by_cases hσ : σ i = j
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : |(P.updateRow j (Pi.single i 1)) (σ i) i| = 1 := by
        rw [hσ, Matrix.updateRow_self]; simp
      rw [hi, one_mul]
      refine Finset.prod_le_prod₀ (fun c _ => abs_nonneg _) fun c hc => ?_
      have hci : c ≠ i := Finset.ne_of_mem_erase hc
      have hσc : σ c ≠ j := fun h => hci (σ.injective (h.trans hσ.symm))
      rw [Matrix.updateRow_ne hσc]
      exact Ruelle79.abs_le_eucl (fun r => P r c) (σ c)
    · have hc0 : σ.symm j ≠ i := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
      have hzero : |(P.updateRow j (Pi.single i 1)) (σ (σ.symm j)) (σ.symm j)| = 0 := by
        rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hc0, abs_zero]
      rw [Finset.prod_eq_zero (i := σ.symm j) (Finset.mem_univ _) hzero]
      exact hB0
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
        ∏ c, (P.updateRow j (Pi.single i 1)) (σ c) c|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ •
        ∏ c, (P.updateRow j (Pi.single i 1)) (σ c) c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), B := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial m) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Rows of the inverse** (Cramer): `‖e_iᵀ P⁻¹‖² ≤ m (m!)² ∏_{c≠i} ‖P e_c‖² / det(P)²`. -/
theorem row_inv_sq_le (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.det ≠ 0) (i : Fin m) :
    (fun j => P⁻¹ i j) ⬝ᵥ (fun j => P⁻¹ i j) ≤
      m * ((Nat.factorial m) * ∏ c ∈ Finset.univ.erase i, colNorm P c) ^ 2 / P.det ^ 2 := by
  have hinv : ∀ j, P⁻¹ i j = P.adjugate i j / P.det := fun j => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  have hd2 : 0 < P.det ^ 2 := by positivity
  have h1 : ∀ j, P⁻¹ i j * P⁻¹ i j ≤
      ((Nat.factorial m) * ∏ c ∈ Finset.univ.erase i, colNorm P c) ^ 2 / P.det ^ 2 := by
    intro j
    rw [hinv, ← sq, div_pow]
    refine div_le_div_of_nonneg_right ?_ hd2.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_adjugate_le P i j) 2
  calc (fun j => P⁻¹ i j) ⬝ᵥ (fun j => P⁻¹ i j) = ∑ j, P⁻¹ i j * P⁻¹ i j := rfl
    _ ≤ ∑ _j : Fin m, ((Nat.factorial m) * ∏ c ∈ Finset.univ.erase i, colNorm P c) ^ 2 /
          P.det ^ 2 := Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_assoc]

/-- **Exchange**: a set `T` of indices whose values dominate the values off `T` has the largest
sum among the sets of its cardinality. -/
lemma sum_le_sum_of_top {a : Fin m → ℝ} {θ : ℝ} {S T : Finset (Fin m)} (hST : S.card = T.card)
    (htop : ∀ i ∈ T, θ ≤ a i) (hbot : ∀ i ∉ T, a i ≤ θ) : ∑ i ∈ S, a i ≤ ∑ i ∈ T, a i := by
  classical
  have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ T) a
  have h2 := Finset.sum_filter_add_sum_filter_not T (fun i => i ∈ S) a
  have hc1 := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ∈ T)
  have hc2 := Finset.card_filter_add_card_filter_not (s := T) (fun i => i ∈ S)
  have e : S.filter (fun i => i ∈ T) = T.filter (fun i => i ∈ S) := by
    ext i; simp [and_comm]
  rw [e] at h1 hc1
  have hcard : (S.filter fun i => i ∉ T).card = (T.filter fun i => i ∉ S).card := by omega
  have hle1 : ∑ i ∈ S.filter (fun i => i ∉ T), a i ≤ (S.filter fun i => i ∉ T).card • θ :=
    Finset.sum_le_card_nsmul _ _ _ fun i hi => hbot i (Finset.mem_filter.1 hi).2
  have hle2 : (T.filter fun i => i ∉ S).card • θ ≤ ∑ i ∈ T.filter (fun i => i ∉ S), a i :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => htop i (Finset.mem_filter.1 hi).1
  rw [hcard] at hle1
  linarith

/-- **Squeeze for exponential bounds**: if for every `δ > 0`, eventually
`K₁ e^{2n(L - cδ)} ≤ f n ≤ K₂ e^{2n(L + cδ)}`, then `(1/2n) log f n → L`. -/
lemma tendsto_log_div_of_bounds {f : ℕ → ℝ} {L c : ℝ} (hc : 0 ≤ c)
    (h : ∀ δ > 0, ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ᶠ n : ℕ in atTop,
      K₁ * Real.exp (2 * n * (L - c * δ)) ≤ f n ∧ f n ≤ K₂ * Real.exp (2 * n * (L + c * δ))) :
    Tendsto (fun n : ℕ => Real.log (f n) / (2 * n)) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (4 * (c + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hcδ : c * δ ≤ ε / 4 := by
    calc c * δ ≤ (c + 1) * δ := by nlinarith
      _ = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨K₁, K₂, hK₁, hK₂, hb⟩ := h δ hδ0
  have hz : ∀ K : ℝ, Tendsto (fun n : ℕ => Real.log K / (2 * n)) atTop (𝓝 0) := fun K => by
    have h' := tendsto_const_div_atTop_nhds_zero_nat (Real.log K / 2)
    refine h'.congr fun n => ?_
    rw [div_div]
  have hev : ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, |Real.log K / (2 * n)| < ε / 4 := fun K => by
    have := (hz K).eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε / 4))
    filter_upwards [this] with n hn
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn
  filter_upwards [hb, hev K₁, hev K₂, eventually_gt_atTop 0] with n ⟨h1, h2⟩ hk1 hk2 hn0
  have hn : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn0; linarith
  have hf : 0 < f n := lt_of_lt_of_le (mul_pos hK₁ (Real.exp_pos _)) h1
  have hlo : Real.log K₁ + 2 * n * (L - c * δ) ≤ Real.log (f n) := by
    rw [← Real.log_exp (2 * n * (L - c * δ)), ← Real.log_mul hK₁.ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (by positivity) h1
  have hhi : Real.log (f n) ≤ Real.log K₂ + 2 * n * (L + c * δ) := by
    rw [← Real.log_exp (2 * n * (L + c * δ)), ← Real.log_mul hK₂.ne' (Real.exp_pos _).ne']
    exact Real.log_le_log hf h2
  have e1 : (Real.log K₁ + 2 * n * (L - c * δ)) / (2 * n) =
      Real.log K₁ / (2 * n) + (L - c * δ) := by field_simp
  have e2 : (Real.log K₂ + 2 * n * (L + c * δ)) / (2 * n) =
      Real.log K₂ / (2 * n) + (L + c * δ) := by field_simp
  have hlo' := div_le_div_of_nonneg_right hlo hn.le
  have hhi' := div_le_div_of_nonneg_right hhi hn.le
  rw [e1] at hlo'
  rw [e2] at hhi'
  rw [Real.dist_eq, abs_sub_lt_iff]
  rw [abs_lt] at hk1 hk2
  constructor <;> linarith

/-- the columns of `A E` are the images of the columns of `E` -/
lemma col_mul_eq (A E : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    (fun r => (A * E) r i) = A *ᵥ fun r => E r i := by
  ext r
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Volume growth of a generic `k`-plane** (deterministic core of `OseledetsRelX.hvol`).  Let
`A_n` be matrices with `|det A_n| = 1`, and `E` a basis whose vectors `e_i` have forward rates
`a_i` (`(1/n) log ‖A_n e_i‖ → a_i`) with `∑ a_i ≤ 0`.  Let `σ : Fin k ↪ Fin m` select basis
vectors whose rates dominate those of the other basis vectors (`θ ≤ a_{σ j}`, `a_i ≤ θ`
off the range of `σ`).  If the plane `F` is transverse to the span of the other basis vectors —
i.e. the `σ`-rows of `E⁻¹ F` form an invertible matrix — then
`(1/2n) log vol(A_n F)² → ∑_j a_{σ j}`.

Upper bound: Cauchy–Binet (`det_gram_mul_le`), Hadamard on the coordinate planes of the basis and
the exchange inequality `sum_le_sum_of_top`.  Lower bound: the dual frame of rows `σ` of
`(A_n E)⁻¹` pairs with `A_n F` to the constant matrix `(E⁻¹ F)_σ` (`det_pair_sq_le_gram`), and
its volume is bounded by Cramer's rule (`row_inv_sq_le`), Hadamard and `|det A_n| = 1`. -/
theorem tendsto_log_gramDet_generic (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hdet : ∀ n, |(A n).det| = 1) (E : Matrix (Fin m) (Fin m) ℝ) (hE : E.det ≠ 0)
    (a : Fin m → ℝ)
    (hrate : ∀ i, Tendsto (fun n : ℕ => Real.log (Ruelle79.eucl (A n *ᵥ fun r => E r i)) / n) atTop
      (𝓝 (a i)))
    (hsum : ∑ i, a i ≤ 0) (σ : Fin k → Fin m) (hσ : Function.Injective σ) (θ : ℝ)
    (htop : ∀ j, θ ≤ a (σ j)) (hbot : ∀ i, i ∉ Set.range σ → a i ≤ θ)
    (F : Matrix (Fin m) (Fin k) ℝ) (hF : ((E⁻¹ * F).submatrix σ id).det ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (gramDet (A n * F)) / (2 * n)) atTop
      (𝓝 (∑ j, a (σ j))) := by
  classical
  set L := ∑ j, a (σ j) with hL
  set C := E⁻¹ * F with hC
  set P : ℕ → Matrix (Fin m) (Fin m) ℝ := fun n => A n * E with hP
  have hEu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  have hAF : ∀ n, A n * F = P n * C := fun n => by
    simp only [hP, hC, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hEu]
  have hcol : ∀ n i, colNorm (P n) i = Ruelle79.eucl (A n *ᵥ fun r => E r i) := fun n i => by
    rw [colNorm, hP, col_mul_eq]
  have hdetP : ∀ n, (P n).det ^ 2 = E.det ^ 2 := fun n => by
    rw [hP, Matrix.det_mul, mul_pow, ← sq_abs (A n).det, hdet n, one_pow, one_mul]
  have hPne : ∀ n, (P n).det ≠ 0 := fun n h => by
    have := hdetP n
    rw [h, zero_pow two_ne_zero] at this
    exact (pow_ne_zero 2 hE) this.symm
  -- eventual upper bounds on the columns
  have hcolb : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i, colNorm (P n) i ^ 2 ≤
      Real.exp (2 * n * (a i + δ)) := by
    intro δ hδ
    refine Filter.eventually_all.2 fun i => ?_
    filter_upwards [(hrate i).eventually (gt_mem_nhds (show a i < a i + δ by linarith)),
      eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    rw [hcol]
    have hle : Ruelle79.eucl (A n *ᵥ fun r => E r i) ≤ Real.exp (n * (a i + δ)) := by
      rcases (Ruelle79.eucl_nonneg (A n *ᵥ fun r => E r i)).lt_or_eq with hpos | hz
      · rw [div_lt_iff₀ hn'] at hn
        rw [← Real.log_le_iff_le_exp hpos]
        nlinarith
      · rw [← hz]; exact (Real.exp_pos _).le
    calc Ruelle79.eucl (A n *ᵥ fun r => E r i) ^ 2 ≤ Real.exp (n * (a i + δ)) ^ 2 :=
          pow_le_pow_left₀ (Ruelle79.eucl_nonneg _) hle 2
      _ = Real.exp (2 * n * (a i + δ)) := by rw [sq, ← Real.exp_add]; ring_nf
  -- the exchange inequality on `l`-subsets
  have himgσ : (Finset.univ.image σ).card = k := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin]
  have hLimg : L = ∑ i ∈ Finset.univ.image σ, a i := by
    rw [Finset.sum_image (fun x _ y _ h => hσ h)]
  have hexch : ∀ S : {S : Finset (Fin m) // S.card = k}, ∑ j, a (subsetEmb S j) ≤ L := by
    intro S
    have e : ∑ j, a (subsetEmb S j) = ∑ i ∈ S.1, a i := by
      rw [← image_subsetEmb S, Finset.sum_image (fun x _ y _ h => subsetEmb_injective S h)]
    rw [e, hLimg]
    refine sum_le_sum_of_top (θ := θ) (by rw [S.2, himgσ]) (fun i hi => ?_) (fun i hi => ?_)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi; exact htop j
    · refine hbot i fun ⟨j, hj⟩ => hi ?_
      rw [← hj]; exact Finset.mem_image_of_mem σ (Finset.mem_univ j)
  -- the constant `C_σ`
  set CT := C.submatrix σ id with hCT
  have hCT0 : 0 < CT.det ^ 2 := by positivity
  have hgC : 0 ≤ gramDet C := gramDet_nonneg C
  refine tendsto_log_div_of_bounds (c := k * (m + 1)) (by positivity) fun δ hδ => ?_
  set K₀ : ℝ := (m + 1) * (Nat.factorial m) ^ 2 / E.det ^ 2 with hK₀
  have hE2 : 0 < E.det ^ 2 := by positivity
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  refine ⟨CT.det ^ 2 / K₀ ^ k, (m.choose k : ℝ) * gramDet C + 1, by positivity, by positivity, ?_⟩
  filter_upwards [hcolb δ hδ] with n hn
  rw [hAF n]
  constructor
  · -- lower bound
    set Z : Matrix (Fin m) (Fin k) ℝ := ((P n)⁻¹).transpose.submatrix id σ with hZ
    have hPu : IsUnit (P n).det := isUnit_iff_ne_zero.2 (hPne n)
    have hZY : Z.transpose * (P n * C) = CT := by
      have e : Z.transpose * (P n * C) = ((P n)⁻¹ * (P n * C)).submatrix σ id := by
        ext i j; simp [hZ, Matrix.mul_apply]
      rw [e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPu, Matrix.one_mul]
    have hpair := det_pair_sq_le_gram Z (P n * C)
    rw [hZY] at hpair
    have hgY : 0 ≤ gramDet (P n * C) := gramDet_nonneg _
    have hgZ : gramDet Z ≤ K₀ ^ k * Real.exp (2 * n * (-L + k * (m + 1) * δ)) := by
      have h1 := gramDet_le_prod_col Z
      have hrow : ∀ j, (fun r => Z r j) ⬝ᵥ (fun r => Z r j) ≤
          K₀ * Real.exp (2 * n * (∑ i, a i - a (σ j) + m * δ)) := by
        intro j
        have e : (fun r => Z r j) = fun r => (P n)⁻¹ (σ j) r := rfl
        rw [e]
        have hPiB : (∏ c ∈ Finset.univ.erase (σ j), colNorm (P n) c) ^ 2 ≤
            Real.exp (2 * n * (∑ i, a i - a (σ j) + m * δ)) := by
          rw [← Finset.prod_pow]
          calc ∏ c ∈ Finset.univ.erase (σ j), colNorm (P n) c ^ 2
              ≤ ∏ c ∈ Finset.univ.erase (σ j), Real.exp (2 * n * (a c + δ)) :=
                Finset.prod_le_prod₀ (fun c _ => sq_nonneg _) fun c _ => hn c
            _ = Real.exp (2 * n * (∑ c ∈ Finset.univ.erase (σ j), (a c + δ))) := by
                rw [← Real.exp_sum, Finset.mul_sum]
            _ ≤ Real.exp (2 * n * (∑ i, a i - a (σ j) + m * δ)) := by
                refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
                  (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← Finset.sum_erase_add _ _ (Finset.mem_univ (σ j))]
                have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
                nlinarith
        have hm1 : (m : ℝ) * (Nat.factorial m : ℝ) ^ 2 / E.det ^ 2 ≤ K₀ := by
          rw [hK₀]
          refine div_le_div_of_nonneg_right ?_ hE2.le
          have : (0 : ℝ) ≤ (Nat.factorial m : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        calc (fun r => (P n)⁻¹ (σ j) r) ⬝ᵥ (fun r => (P n)⁻¹ (σ j) r)
            ≤ m * ((Nat.factorial m) * ∏ c ∈ Finset.univ.erase (σ j), colNorm (P n) c) ^ 2 /
              (P n).det ^ 2 := row_inv_sq_le (P n) (hPne n) (σ j)
          _ = (m * (Nat.factorial m : ℝ) ^ 2 / E.det ^ 2) *
              (∏ c ∈ Finset.univ.erase (σ j), colNorm (P n) c) ^ 2 := by
              rw [hdetP n]; ring
          _ ≤ K₀ * Real.exp (2 * n * (∑ i, a i - a (σ j) + m * δ)) :=
              mul_le_mul hm1 hPiB (sq_nonneg _) hK₀0.le
      refine h1.trans ((Finset.prod_le_prod₀
        (fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        fun j _ => hrow j).trans ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← hL]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : (k : ℝ) * ∑ i, a i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0 hsum
      nlinarith
    have hZpos : 0 < gramDet Z := by
      rcases (gramDet_nonneg Z).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hpair; linarith
    have hYge : CT.det ^ 2 / gramDet Z ≤ gramDet (P n * C) := by
      rw [div_le_iff₀ hZpos]; linarith
    refine le_trans ?_ hYge
    rw [le_div_iff₀ hZpos]
    calc CT.det ^ 2 / K₀ ^ k * Real.exp (2 * n * (L - k * (m + 1) * δ)) * gramDet Z
        ≤ CT.det ^ 2 / K₀ ^ k * Real.exp (2 * n * (L - k * (m + 1) * δ)) *
          (K₀ ^ k * Real.exp (2 * n * (-L + k * (m + 1) * δ))) :=
          mul_le_mul_of_nonneg_left hgZ (by positivity)
      _ = CT.det ^ 2 := by
          rw [show CT.det ^ 2 / K₀ ^ k * Real.exp (2 * n * (L - k * (m + 1) * δ)) *
            (K₀ ^ k * Real.exp (2 * n * (-L + k * (m + 1) * δ))) = CT.det ^ 2 *
            (Real.exp (2 * n * (L - k * (m + 1) * δ)) * Real.exp (2 * n * (-L + k * (m + 1) * δ)))
              * (K₀ ^ k / K₀ ^ k) by ring]
          rw [← Real.exp_add, div_self (by positivity)]
          rw [show 2 * (n : ℝ) * (L - k * (m + 1) * δ) + 2 * n * (-L + k * (m + 1) * δ) = 0 by
            ring, Real.exp_zero, mul_one, mul_one]
  · -- upper bound
    have hM : ∀ S : {S : Finset (Fin m) // S.card = k},
        (((P n).submatrix id (subsetEmb S)).transpose * (P n).submatrix id (subsetEmb S)).det ≤
          Real.exp (2 * n * (L + k * δ)) := by
      intro S
      have h1 := gramDet_le_prod_col ((P n).submatrix id (subsetEmb S))
      refine h1.trans ?_
      calc ∏ j, (fun r => (P n).submatrix id (subsetEmb S) r j) ⬝ᵥ
            (fun r => (P n).submatrix id (subsetEmb S) r j)
          = ∏ j, colNorm (P n) (subsetEmb S j) ^ 2 := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [colNorm, Ruelle79.eucl_sq]; rfl
        _ ≤ ∏ j, Real.exp (2 * n * (a (subsetEmb S j) + δ)) :=
            Finset.prod_le_prod₀ (fun j _ => sq_nonneg _) fun j _ => hn _
        _ = Real.exp (2 * n * (∑ j, a (subsetEmb S j) + k * δ)) := by
            rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ Real.exp (2 * n * (L + k * δ)) := by
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
            linarith [hexch S]
    have h := det_gram_mul_le (P n) C hM
    change gramDet (P n * C) ≤ _ * Real.exp _ * gramDet C at h
    refine h.trans ?_
    have hexp : Real.exp (2 * n * (L + k * δ)) ≤ Real.exp (2 * n * (L + k * (m + 1) * δ)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : (k : ℝ) * δ ≤ k * (m + 1) * δ := by
        have : (0 : ℝ) ≤ k * δ := by positivity
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      linarith
    calc (m.choose k : ℝ) * Real.exp (2 * n * (L + k * δ)) * gramDet C
        = (m.choose k : ℝ) * gramDet C * Real.exp (2 * n * (L + k * δ)) := by ring
      _ ≤ ((m.choose k : ℝ) * gramDet C + 1) * Real.exp (2 * n * (L + k * (m + 1) * δ)) := by
          refine mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)

/-- **The rates of a basis under matrices of determinant `±1` have nonnegative sum** (Hadamard:
`det(E)² = vol(B_n E)² ≤ ∏ ‖B_n e_i‖²`). -/
lemma sum_rates_nonneg (B : ℕ → Matrix (Fin m) (Fin m) ℝ) (hdet : ∀ n, |(B n).det| = 1)
    (E : Matrix (Fin m) (Fin m) ℝ) (hE : E.det ≠ 0) (b : Fin m → ℝ)
    (hrate : ∀ i, Tendsto (fun n : ℕ => Real.log (Ruelle79.eucl (B n *ᵥ fun r => E r i)) / n)
      atTop (𝓝 (b i))) : 0 ≤ ∑ i, b i := by
  have hsum : Tendsto (fun n : ℕ => ∑ i, Real.log (Ruelle79.eucl (B n *ᵥ fun r => E r i)) / n)
      atTop (𝓝 (∑ i, b i)) := tendsto_finsetSum _ fun i _ => hrate i
  have hz : Tendsto (fun n : ℕ => Real.log (E.det ^ 2) / 2 / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine le_of_tendsto_of_tendsto hz hsum ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hBu : IsUnit (B n).det := isUnit_iff_ne_zero.2 fun h0 => by
    have := hdet n; rw [h0, abs_zero] at this; exact zero_ne_one this
  have hBinj : Function.Injective (B n).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hBu)
  have hEinj : Function.Injective E.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hE))
  have hpos : ∀ i, 0 < Ruelle79.eucl (B n *ᵥ fun r => E r i) := by
    intro i
    refine Ruelle79.eucl_pos fun h0 => ?_
    have h1 : (fun r => E r i) = 0 := hBinj (by rw [h0, Matrix.mulVec_zero])
    have h2 : E *ᵥ Pi.single i 1 = E *ᵥ 0 := by
      rw [Matrix.mulVec_single_one, Matrix.mulVec_zero]; exact h1
    have h3 := congrFun (hEinj h2) i
    simp at h3
  have hgram : E.det ^ 2 ≤ ∏ i, Ruelle79.eucl (B n *ᵥ fun r => E r i) ^ 2 := by
    have h1 : gramDet (B n * E) = E.det ^ 2 := by
      have hB2 : (B n).det ^ 2 = 1 := by rw [← sq_abs, hdet n, one_pow]
      rw [gramDet, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul]
      linear_combination E.det ^ 2 * hB2
    rw [← h1]
    refine (gramDet_le_prod_col _).trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
    rw [Ruelle79.eucl_sq, col_mul_eq]
  have hlog := Real.log_le_log (by positivity) hgram
  rw [Real.log_prod (fun i _ => (pow_pos (hpos i) 2).ne')] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [← Finset.mul_sum] at hlog
  rw [← Finset.sum_div, div_div, Real.log_pow, div_le_div_iff₀ (by positivity) hn']
  push_cast
  nlinarith [hlog]

end OseledetsAE

namespace OseledetsAE

open Ruelle79

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω} {m : ℕ}
  {T : Ω → Matrix (Fin m) (Fin m) ℝ}

/-- **A basis adapted to the Oseledets splitting** at a regular point ([Ru79] Thm 3.1: the
splitting `W^{(0)} ⊕ ⋯ ⊕ W^{(s-1)}` of `ℝ^m`): the columns of `E` form a basis, the `i`-th one
lies in the summand `W^{(ρ i)}`, and sums over the basis regroup by summands with their
dimensions as multiplicities. -/
theorem exists_adapted_basis (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) :
    ∃ (E : Matrix (Fin m) (Fin m) ℝ) (ρr : Fin m → ℕ), E.det ≠ 0 ∧ (∀ i, ρr i < D.s x) ∧
      (∀ i, (fun r => E r i) ∈ D.W x (ρr i)) ∧
      (∀ (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ),
        ∑ i ∈ Finset.univ.filter (fun i => p (ρr i)), f (ρr i) =
          ∑ r ∈ (Finset.range (D.s x)).filter p, (Module.finrank ℝ (D.W x r) : ℝ) * f r) ∧
      (∀ r < D.s x, ∀ w ∈ D.W x r,
        w ∈ Submodule.span ℝ ((fun i => fun k => E k i) '' {i | ρr i = r})) := by
  classical
  set s := D.s x with hs
  let W' : Fin s → Submodule ℝ (Fin m → ℝ) := fun r => D.W x r
  have hind : iSupIndep W' := (D.indep x hx).comp Fin.val_injective
  have htop : iSup W' = ⊤ := by
    rw [eq_top_iff, ← D.iSup_eq_top x hx]
    refine iSup_le fun r => ?_
    by_cases hr : r < s
    · exact le_iSup W' ⟨r, hr⟩
    · rw [D.W_eq_bot x hx r (not_lt.1 hr)]; exact bot_le
  have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let v : ∀ r : Fin s, Module.Basis (Fin (Module.finrank ℝ (W' r))) ℝ (W' r) :=
    fun r => Module.finBasis ℝ _
  let b := hI.collectedBasis v
  have hcard : Fintype.card (Σ r : Fin s, Fin (Module.finrank ℝ (W' r))) = m := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : (Σ r : Fin s, Fin (Module.finrank ℝ (W' r))) ≃ Fin m :=
    Fintype.equivFinOfCardEq hcard
  let E : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k i => b (e.symm i) k
  have hcol : ∀ i, (fun k => E k i) = b (e.symm i) := fun i => rfl
  refine ⟨E, fun i => (e.symm i).1.val, ?_, fun i => (e.symm i).1.isLt, fun i => ?_, ?_, ?_⟩
  · have hli : LinearIndependent ℝ E.col := by
      have : E.col = b ∘ e.symm := rfl
      rw [this]
      exact b.linearIndependent.comp _ e.symm.injective
    have hu : IsUnit E := Matrix.mulVec_injective_iff_isUnit.1 (Matrix.mulVec_injective_iff.2 hli)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  · rw [hcol]
    exact hI.collectedBasis_mem v (e.symm i)
  · intro p _ f
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Equiv.sum_comp e (fun i => if p (e.symm i).1.val then f (e.symm i).1.val else 0)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun r => (Module.finrank ℝ (D.W x r) : ℝ) *
      (if p r then f r else 0)) s]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hp : p r <;> simp [hp]
  · intro r hr w hw
    have hw' : (⟨w, hw⟩ : W' ⟨r, hr⟩) = ∑ j, (v ⟨r, hr⟩).repr ⟨w, hw⟩ j • v ⟨r, hr⟩ j :=
      ((v ⟨r, hr⟩).sum_repr _).symm
    have hw'' : w = ∑ j, (v ⟨r, hr⟩).repr ⟨w, hw⟩ j • ((v ⟨r, hr⟩ j : W' ⟨r, hr⟩) :
        Fin m → ℝ) := by
      have := congrArg Subtype.val hw'
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
    rw [hw'']
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨e ⟨⟨r, hr⟩, j⟩, by simp, ?_⟩
    show b (e.symm (e ⟨⟨r, hr⟩, j⟩)) = _
    rw [Equiv.symm_apply_apply, hI.collectedBasis_coe]

end OseledetsAE

namespace OseledetsAE

open Ruelle79

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω} {m : ℕ}
  {T : Ω → Matrix (Fin m) (Fin m) ℝ}

/-- the forward filtration step is the sum of the summands of the smallest exponents (any
cocycle) -/
theorem fwd_eq_iSup_W' (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {l : ℕ} (hl : l ≤ D.s x) :
    D.fwd x l = ⨆ (r : ℕ) (_ : r < l), D.W x r := by
  have hle : (⨆ (r : ℕ) (_ : r < l), D.W x r) ≤ D.fwd x l := by
    refine iSup₂_le fun r hr => ?_
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact Submodule.zero_mem _
    have hrs : r < D.s x := by
      by_contra h
      rw [D.W_eq_bot x hx r (not_lt.1 h)] at hw
      exact hw0 ((Submodule.mem_bot ℝ).1 hw)
    have h1 : w ∈ D.fwd x (r + 1) :=
      (D.mem_fwd_succ_iff hx hrs w).2 (Or.inr ⟨D.lam x r, le_rfl, D.rate_nat hx hw hw0⟩)
    exact D.fwd_mono x (by omega) h1
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [D.finrank_fwd hx hl, finrank_iSup_lt (D.W x) l fun r hr => ?_]
  exact (D.indep x hx r).symm.mono_left (iSup₂_le fun r' hr' =>
    le_iSup₂_of_le (f := fun j (_ : j ≠ r) => D.W x j) r' hr'.ne le_rfl)

end OseledetsAE

/-- `‖v‖ ≤ |v|` (sup norm and Euclidean norm) -/
lemma norm_le_eucl' {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ≤ Ruelle79.eucl v :=
  (pi_norm_le_iff_of_nonneg (Ruelle79.eucl_nonneg v)).2 fun i => by
    rw [Real.norm_eq_abs]; exact Ruelle79.abs_le_eucl v i

/-- `|v| ≤ √n ‖v‖` -/
lemma eucl_le_norm' {n : ℕ} (v : Fin n → ℝ) : Ruelle79.eucl v ≤ Real.sqrt n * ‖v‖ := by
  unfold Ruelle79.eucl
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm v i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (v i), abs_mul_abs_self (v i)]
    _ = n * ‖v‖ ^ 2 := by simp

/-- an eventual bound by a positive sequence becomes a bound at all times up to a constant -/
lemma exists_const_of_eventually {f g : ℕ → ℝ} (hg : ∀ n, 0 < g n)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : ∃ C : ℝ, ∀ n, f n ≤ C * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨1 + ∑ n ∈ Finset.range N, |f n| / g n, fun n => ?_⟩
  have hS : 0 ≤ ∑ n ∈ Finset.range N, |f n| / g n :=
    Finset.sum_nonneg fun n _ => div_nonneg (abs_nonneg _) (hg n).le
  by_cases hn : N ≤ n
  · have := hN n hn
    nlinarith [hg n]
  · have h1 : |f n| / g n ≤ ∑ n ∈ Finset.range N, |f n| / g n :=
      Finset.single_le_sum (f := fun n => |f n| / g n)
        (fun n _ => div_nonneg (abs_nonneg _) (hg n).le) (Finset.mem_range.2 (by omega))
    have h2 : f n ≤ |f n| / g n * g n := by
      rw [div_mul_cancel₀ _ (hg n).ne']; exact le_abs_self _
    nlinarith [hg n]

namespace Thm18

open Dynamics Moduli FlatGr Ruelle79 StageRelV6 StageRelV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

namespace Cover

variable (G : Cover (g := g) (κ := κ) μ)

/-- the relative cocycle `M(h, ·)` is measurable (as `CocyclePinS.measurable_relM`) -/
lemma measurable_relM' (h : SL(2, ℝ)) : Measurable (G.relCocycle.M h) := by
  refine measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun q => ?_
  have hA := G.relCocycle.A_meas h
  have hC := G.relCocycle.C_meas h
  unfold RelCocycle.M
  induction p using Fin.addCases with
  | left p =>
    induction q using Fin.addCases with
    | left q =>
      simp only [extMat_castAdd_castAdd]
      exact measurable_pi_iff.1 (measurable_pi_iff.1 hA p) q
    | right q => simp only [extMat_castAdd_natAdd]; exact measurable_const
  | right p =>
    induction q using Fin.addCases with
    | left q =>
      simp only [extMat_natAdd_castAdd]
      exact measurable_pi_iff.1 (measurable_pi_iff.1 hC p) q
    | right q => simp only [extMat_natAdd_natAdd]; exact measurable_const

/-- `|det M(h, x)| = 1` (`det M = det A_B`, `A_B` symplectic) -/
lemma abs_det_relM (h : SL(2, ℝ)) (x : unitAreaLocus A) : |(G.relCocycle.M h x).det| = 1 := by
  rw [RelCocycle.M, RelPlanes.det_extMat]
  change |(G.balCocycle h x).det| = 1
  have hs := congrArg Matrix.det (G.balCocycle_symp h x)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hs
  have hJ : G.V.Jb.det ≠ 0 := by
    have := congrArg Matrix.det G.V.Jb_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    intro h0; rw [h0, zero_mul] at this; exact zero_ne_one this
  have h1 : G.V.Jb.det * ((G.balCocycle h x).det ^ 2 - 1) = 0 := by linear_combination hs
  have h2 : (G.balCocycle h x).det ^ 2 = 1 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hJ
    · linarith
  have h3 : |(G.balCocycle h x).det| ^ 2 = 1 := by rw [sq_abs]; exact h2
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h3

lemma injective_relM (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    Function.Injective (G.relCocycle.M h x).mulVec := by
  have hd : (G.relCocycle.M h x).det ≠ 0 := fun h0 => by
    have := G.abs_det_relM h x; rw [h0, abs_zero] at this; exact zero_ne_one this
  exact Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))

lemma iter_relM (x : unitAreaLocus A) : ∀ n : ℕ,
    iter (fun y : unitAreaLocus A => SL2.aSL 1 • y) (G.relCocycle.M (SL2.aSL 1)) n x =
      G.relCocycle.M (SL2.aSL (n : ℝ)) x
  | 0 => by simp [iter, SL2.aSL_zero, RelCocycle.M_one]
  | n + 1 => by
    have hit : ∀ k : ℕ, (fun y : unitAreaLocus A => SL2.aSL 1 • y)^[k] x =
        SL2.aSL (k : ℝ) • x := by
      intro k
      induction k with
      | zero => simp [SL2.aSL_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, smul_smul, SL2.aSL_mul]
        push_cast; ring_nf
    rw [iter, iter_relM x n, hit, ← RelCocycle.M_mul, SL2.aSL_mul]
    push_cast; ring_nf

lemma relM_aSL_neg_one (y : unitAreaLocus A) :
    G.relCocycle.M (SL2.aSL (-1)) y = (G.relCocycle.M (SL2.aSL 1) (SL2.aSL (-1) • y))⁻¹ := by
  have e := RelCocycle.M_mul G.relCocycle (SL2.aSL 1) (SL2.aSL (-1)) y
  rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, RelCocycle.M_one] at e
  exact (Matrix.inv_eq_right_inv e.symm).symm

/-- the backward iterates of the relative cocycle over `a_1` are the cocycle along `a_{-n}` -/
lemma iterInv_relM (x : unitAreaLocus A) : ∀ n : ℕ,
    iterInv (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A).toEquiv
      (G.relCocycle.M (SL2.aSL 1)) n x = G.relCocycle.M (SL2.aSL (-(n : ℝ))) x
  | 0 => by simp [iterInv, SL2.aSL_zero, RelCocycle.M_one]
  | n + 1 => by
    have hsymm : ∀ k : ℕ, ((MeasurableEquiv.smul (SL2.aSL 1) :
        unitAreaLocus A ≃ᵐ unitAreaLocus A).toEquiv.symm)^[k] x = SL2.aSL (-(k : ℝ)) • x := by
      intro k
      induction k with
      | zero => simp [SL2.aSL_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hinv : (SL2.aSL 1)⁻¹ = SL2.aSL (-1) :=
          inv_eq_of_mul_eq_one_right (by rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero])
        change (SL2.aSL 1)⁻¹ • SL2.aSL (-(k : ℝ)) • x = _
        rw [hinv, smul_smul, SL2.aSL_mul]
        push_cast; ring_nf
    rw [iterInv, iterInv_relM x n, hsymm]
    have e := RelCocycle.M_mul G.relCocycle (SL2.aSL (-1)) (SL2.aSL (-(n : ℝ))) x
    rw [SL2.aSL_mul, G.relM_aSL_neg_one, smul_smul, SL2.aSL_mul] at e
    have h1 : (-1 + -(n : ℝ)) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1] at e
    rw [e]

lemma iterZ_neg_relM (x : unitAreaLocus A) (n : ℕ) :
    iterZ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A).toEquiv
      (G.relCocycle.M (SL2.aSL 1)) (-(n : ℤ)) x = G.relCocycle.M (SL2.aSL (-(n : ℝ))) x := by
  cases n with
  | zero => simp [iterZ, iter, SL2.aSL_zero, RelCocycle.M_one]
  | succ k => exact G.iterInv_relM x (k + 1)

/-- **Oseledets data of the relative cocycle from `METStatement`**, given the integrability of
`log⁺‖M(a_{±1}, ·)^{±1}‖` (hypotheses `hint`, `hint'`). -/
theorem nonempty_metData_rel (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hint : Integrable (fun x => logPlusNorm (G.relCocycle.M (SL2.aSL 1) x)) μ)
    (hint' : Integrable (fun x => logPlusNorm (G.relCocycle.M (SL2.aSL 1) x)⁻¹) μ) :
    Nonempty (METData μ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
      (G.relCocycle.M (SL2.aSL 1))) := by
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hτ : MeasurePreserving (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) μ μ :=
    ⟨(MeasurableEquiv.smul (SL2.aSL 1)).measurable,
      Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  have hdet : ∀ x, IsUnit (G.relCocycle.M (SL2.aSL 1) x).det := fun x =>
    isUnit_iff_ne_zero.2 fun h0 => by
      have := G.abs_det_relM (SL2.aSL 1) x; rw [h0, abs_zero] at this; exact zero_ne_one this
  exact hMET (unitAreaLocus A) μ _ hτ _ _ (G.measurable_relM' _) hdet hint hint'

variable {G}

/-- a vector with a negative forward rate lies in the forward contracting subspace -/
lemma mem_fwdSub_of_rate {x : unitAreaLocus A} {v : Vrel G} {a : ℝ} (ha : a < 0)
    (hv : Tendsto (fun n : ℕ => Real.log (Ruelle79.eucl (G.relCocycle.M (SL2.aSL n) x *ᵥ v)) / n)
      atTop (𝓝 a)) : v ∈ fwdSub G x := by
  set δ := -a / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hev : ∀ᶠ k : ℕ in atTop, ‖relArel G (SL2.aSL (k : ℝ)) x v‖ ≤ Real.exp (-(δ * k)) := by
    filter_upwards [hv.eventually (gt_mem_nhds (show a < a / 2 by linarith)),
      eventually_gt_atTop 0] with k hk hk0
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
    rw [relArel_apply]
    refine (norm_le_eucl' _).trans ?_
    rcases (Ruelle79.eucl_nonneg (G.relCocycle.M (SL2.aSL k) x *ᵥ v)).lt_or_eq with hpos | hz
    · rw [div_lt_iff₀ hk'] at hk
      rw [← Real.log_le_iff_le_exp hpos, hδ]
      nlinarith
    · rw [← hz]; exact (Real.exp_pos _).le
  obtain ⟨C, hC⟩ := exists_const_of_eventually (fun k => Real.exp_pos (-(δ * k))) hev
  exact mem_fwdSub.2 ⟨δ, hδ0, C, hC⟩

/-- a vector of the forward contracting subspace with a forward rate has a negative rate -/
lemma rate_neg_of_mem_fwdSub {x : unitAreaLocus A} {v : Vrel G} (hv : v ∈ fwdSub G x) {a : ℝ}
    (hrate : Tendsto (fun n : ℕ =>
      Real.log (Ruelle79.eucl (G.relCocycle.M (SL2.aSL n) x *ᵥ v)) / n) atTop (𝓝 a))
    (hpos : ∀ n : ℕ, 0 < Ruelle79.eucl (G.relCocycle.M (SL2.aSL n) x *ᵥ v)) : a < 0 := by
  obtain ⟨δ, hδ, C, hC⟩ := mem_fwdSub.1 hv
  set K := Real.sqrt (G.V.N - 2 + G.V.r : ℕ) * C with hK
  have hbound : ∀ k : ℕ, Ruelle79.eucl (G.relCocycle.M (SL2.aSL k) x *ᵥ v) ≤
      K * Real.exp (-(δ * k)) := by
    intro k
    refine (eucl_le_norm' _).trans ?_
    rw [hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have := hC k
    rwa [relArel_apply] at this
  have hKpos : 0 < K := by
    have h0 := (hpos 0).trans_le (hbound 0)
    have he : 0 < Real.exp (-(δ * ((0 : ℕ) : ℝ))) := Real.exp_pos _
    exact pos_of_mul_pos_left h0 he.le
  have hz : Tendsto (fun n : ℕ => Real.log K / n - δ) atTop (𝓝 (0 - δ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).sub_const _
  have hle : a ≤ 0 - δ := by
    refine le_of_tendsto_of_tendsto hrate hz ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    rw [div_sub' hn'.ne', div_le_div_iff_of_pos_right hn']
    have h1 := Real.log_le_log (hpos n) (hbound n)
    rw [Real.log_mul hKpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  linarith

end Cover

/-- **The spectral bridge for the relative cocycle on `𝓑 = π⁻¹B`** (Theorem 1.11 through the
structure of `𝓑`).  Paper: "On affine regular points let `N = Ê^-` be the lifted forward
contracting balanced Lagrangian" (tex 4543, so `dim N = n`); "At an affine regular point the unique
fastest `d₀`-wedge in `𝓑` has exponent `Λ_n`" (tex 4574–4575); "The top plane is `Ê^+ + K`" (tex
4581; exponents `λ_1, …, λ_n` on `Ê^+` by Theorem 1.11, `0` on `K` where the cocycle is the
identity).  Encoded, for every Oseledets data `D` of `M(a_1, ·)` over `a_1`, almost everywhere:
`negDim` — the summands of negative exponent have total dimension `n`; `topSum` — the exponents
`≥ 0`, counted with multiplicity, sum to `Λ`.  Not stronger than the paper: exponents and
dimensions of summands are intrinsic (independent of `D`).  That all exponents sum to `0` is not
assumed (`|det M| = 1`, `OseledetsAE.sum_rates_nonneg`). -/
structure RelSpectrum (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (Λ : ℝ) : Prop where
  negDim : ∀ D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.relCocycle.M (SL2.aSL 1)),
    ∀ᵐ x ∂μ, ∑ r ∈ (Finset.range (D.s x)).filter (fun r => D.lam x r < 0),
      Module.finrank ℝ (D.W x r) = n
  topSum : ∀ D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.relCocycle.M (SL2.aSL 1)),
    ∀ᵐ x ∂μ, ∑ r ∈ (Finset.range (D.s x)).filter (fun r => 0 ≤ D.lam x r),
      (Module.finrank ℝ (D.W x r) : ℝ) * D.lam x r = Λ

/-- **`OseledetsRelX` without `hvol` and `hdim`** (successor): both are derived from
`Ruelle79.METStatement` applied to the relative cocycle (`OseledetsRelA.toX`).  Fields:
* `int_pos`, `int_neg` (Lemma 5.2, tex 1653–1662, "Consequently, … the one-step logarithmic norms
  and inverse logarithmic norms have uniform exponential tails"; with (2.2), tex 900):
  `log⁺‖M(a_1, ·)^{±1}‖ ∈ L¹(μ)`, the hypothesis of the multiplicative ergodic theorem for the
  relative cocycle;
* `spec` (the spectrum of `𝓑`, `RelSpectrum`, tex 4543, 4574–4575, 4581);
* `hdim₀` (D: "`𝓑 = π⁻¹B`, `d₀ = n + r`", tex 4541, with `dim B = 2n`). -/
structure OseledetsRelA (G : Cover (g := g) (κ := κ) μ) (n d₀ : ℕ) (Λ : ℝ) : Prop where
  int_pos : Integrable (fun x => logPlusNorm (G.relCocycle.M (SL2.aSL 1) x)) μ
  int_neg : Integrable (fun x => logPlusNorm (G.relCocycle.M (SL2.aSL 1) x)⁻¹) μ
  spec : RelSpectrum G n Λ
  hdim₀ : n + d₀ = G.V.N - 2 + G.V.r

/-- **`OseledetsRelX` from the multiplicative ergodic theorem** ([Ru79] Thm 1.6, 3.1 for the
relative cocycle `M(a_1, ·)` over `a_1`).  At a regular point, in a basis adapted to the
Oseledets splitting (`OseledetsAE.exists_adapted_basis`): the forward contracting subspace
`fwdSub` is the span of the basis vectors of negative exponent (forward rates,
`mem_fwdSub_of_rate`, `rate_neg_of_mem_fwdSub`, `fwd_eq_iSup_W'`), of dimension `n`
(`RelSpectrum.negDim`), which is `hdim`; a `d₀`-plane complementary to it has an invertible
coordinate block on the basis vectors of exponent `≥ 0`, and its volume grows at the rate of
those exponents (`OseledetsAE.tendsto_log_gramDet_generic`, with `|det M| = 1`; the sum of all
exponents is `≤ 0` by the backward rates, `OseledetsAE.sum_rates_nonneg`), which is `Λ`
(`RelSpectrum.topSum`): this is `hvol`. -/
theorem OseledetsRelA.toX (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) {G : Cover (g := g) (κ := κ) μ}
    {n d₀ : ℕ} {Λ : ℝ} (O : OseledetsRelA G n d₀ Λ) : OseledetsRelX G μ n d₀ Λ := by
  classical
  obtain ⟨D⟩ := G.nonempty_metData_rel hMET hμ O.int_pos O.int_neg
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  have key : ∀ x, x ∈ D.Δ →
      ∑ r ∈ (Finset.range (D.s x)).filter (fun r => D.lam x r < 0),
        Module.finrank ℝ (D.W x r) = n →
      ∑ r ∈ (Finset.range (D.s x)).filter (fun r => 0 ≤ D.lam x r),
        (Module.finrank ℝ (D.W x r) : ℝ) * D.lam x r = Λ →
      x ∈ relGood G n ∧ ∀ F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin d₀) ℝ, 0 < gramDet F →
        IsCompl (colSpan F) (fwdSub G x) →
        Tendsto (fun k : ℕ => Real.log (gramDet (G.relCocycle.M (SL2.aSL (k : ℝ)) x * F)) /
          (2 * k)) atTop (𝓝 Λ) := by
    intro x hx hneg htopS
    obtain ⟨E, ρr, hE, hρs, hEW, hgroup, hspan⟩ := OseledetsAE.exists_adapted_basis D hx
    set a : Fin (G.V.N - 2 + G.V.r) → ℝ := fun i => D.lam x (ρr i) with ha
    have hEu : IsUnit E := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hE)
    have hEinj : Function.Injective E.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hEu
    have hcol0 : ∀ i, (fun k => E k i) ≠ 0 := fun i h0 => by
      have h1 : E *ᵥ Pi.single i 1 = E *ᵥ 0 := by
        rw [Matrix.mulVec_single_one, Matrix.mulVec_zero]
        exact h0
      have h2 := congrFun (hEinj h1) i
      simp at h2
    have hiter : ∀ (k : ℕ) (v : Vrel G), iter (MeasurableEquiv.smul (SL2.aSL 1) :
        unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.relCocycle.M (SL2.aSL 1)) k x *ᵥ v =
        G.relCocycle.M (SL2.aSL (k : ℝ)) x *ᵥ v := fun k v => by
      have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
          (G.relCocycle.M (SL2.aSL 1)) k x = G.relCocycle.M (SL2.aSL (k : ℝ)) x :=
        G.iter_relM x k
      rw [e]
    have hrateM : ∀ i, Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
        (G.relCocycle.M (SL2.aSL (k : ℝ)) x *ᵥ fun r => E r i)) / k) atTop (𝓝 (a i)) := by
      intro i
      refine (D.rate_nat hx (hEW i) (hcol0 i)).congr fun k => ?_
      rw [hiter]
    have hposM : ∀ (k : ℕ) (v : Vrel G), v ≠ 0 →
        0 < Ruelle79.eucl (G.relCocycle.M (SL2.aSL (k : ℝ)) x *ᵥ v) := fun k v hv =>
      Ruelle79.eucl_pos fun h0 => hv (G.injective_relM _ x (by rw [h0, Matrix.mulVec_zero]))
    -- the span of the basis vectors of negative exponent
    set N' := Submodule.span ℝ ((fun i => fun k => E k i) '' {i | a i < 0}) with hN'
    have hN'le : N' ≤ fwdSub G x := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      exact Cover.mem_fwdSub_of_rate hi (hrateM i)
    have hle' : fwdSub G x ≤ N' := by
      intro v hv
      by_cases hv0 : v = 0
      · rw [hv0]; exact Submodule.zero_mem _
      obtain ⟨r0, hr0, hmem, -, hrate⟩ := D.exists_rate hx hv0
      have hrate' : Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
          (G.relCocycle.M (SL2.aSL (k : ℝ)) x *ᵥ v)) / k) atTop (𝓝 (D.lam x r0)) := by
        refine hrate.congr fun k => ?_
        rw [hiter]
      have hneg0 := Cover.rate_neg_of_mem_fwdSub hv hrate' fun k => hposM k v hv0
      rw [OseledetsAE.fwd_eq_iSup_W' D hx (by omega)] at hmem
      refine (iSup₂_le fun r hr => ?_ : (⨆ (r : ℕ) (_ : r < r0 + 1), D.W x r) ≤ N') hmem
      intro w hw
      have hrs : r < D.s x := by omega
      refine Submodule.span_mono ?_ (hspan r hrs w hw)
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      show D.lam x (ρr i) < 0
      have hi' : ρr i = r := hi
      rw [hi']
      rcases (Nat.lt_succ_iff.1 hr).lt_or_eq with h | h
      · exact (D.lam_strictMono x hx r r0 h hr0).trans hneg0
      · rw [h]; exact hneg0
    have hfwd : fwdSub G x = N' := le_antisymm hle' hN'le
    -- counting
    have hcardneg : (Finset.univ.filter fun i => a i < 0).card = n := by
      have h := hgroup (fun r => D.lam x r < 0) (fun _ => 1)
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
      have h' : ((Finset.univ.filter fun i => a i < 0).card : ℝ) = (n : ℝ) := by
        rw [← hneg, Nat.cast_sum]
        simpa [ha] using h
      exact_mod_cast h'
    have hli : LinearIndependent ℝ E.col :=
      Matrix.mulVec_injective_iff.1 hEinj
    have hfinN' : Module.finrank ℝ N' = n := by
      have e : (fun i => fun k => E k i) '' {i | a i < 0} =
          Set.range (E.col ∘ (Subtype.val : {i // a i < 0} → _)) := by
        ext v; constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
        · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      rw [hN', e, finrank_span_eq_card (hli.comp _ Subtype.val_injective), ← hcardneg,
        Fintype.card_subtype]
    refine ⟨?_, fun F hF0 hc => ?_⟩
    · show Module.finrank ℝ (fwdSub G x) = n
      rw [hfwd, hfinN']
    -- the plane `F`
    set Tset := Finset.univ.filter fun i => 0 ≤ a i with hTset
    have hTcard : Tset.card = d₀ := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin (G.V.N - 2 + G.V.r) => a i < 0)
      have e : (Finset.univ.filter fun i => ¬ a i < 0) = Tset := by
        rw [hTset]; ext i; simp [not_lt]
      rw [e, hcardneg, Finset.card_univ, Fintype.card_fin] at h1
      have := O.hdim₀
      omega
    set σ := Tset.orderEmbOfFin hTcard with hσ
    have hσmem : ∀ j, σ j ∈ Tset := fun j => Tset.orderEmbOfFin_mem hTcard j
    have hrange : Set.range σ = (Tset : Set _) := Tset.range_orderEmbOfFin hTcard
    have htop : ∀ j, (0 : ℝ) ≤ a (σ j) := fun j => (Finset.mem_filter.1 (hσmem j)).2
    have hbot : ∀ i, i ∉ Set.range σ → a i ≤ 0 := by
      intro i hi
      rw [hrange] at hi
      have : ¬ 0 ≤ a i := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      linarith [not_le.1 this]
    have hbwd : ∀ i, Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
        (G.relCocycle.M (SL2.aSL (-(k : ℝ))) x *ᵥ fun r => E r i)) / k) atTop (𝓝 (-a i)) := by
      intro i
      have h := (D.rate_atBot x hx (ρr i) _ (hEW i) (hcol0 i)).comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℤ)))
      refine h.neg.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [G.iterZ_neg_relM x k]
      push_cast
      rw [div_neg, neg_neg]
    have hsum : ∑ i, a i ≤ 0 := by
      have h := OseledetsAE.sum_rates_nonneg (fun k => G.relCocycle.M (SL2.aSL (-(k : ℝ))) x)
        (fun k => G.abs_det_relM _ x) E hE (fun i => -a i) hbwd
      simp only [Finset.sum_neg_distrib] at h
      linarith
    have hL : ∑ j, a (σ j) = Λ := by
      have e : ∑ j, a (σ j) = ∑ i ∈ Tset, a i := by
        rw [← Finset.image_orderEmbOfFin_univ Tset hTcard,
          Finset.sum_image (fun x _ y _ h => σ.injective h)]
      rw [e, hTset, ← htopS]
      exact hgroup (fun r => 0 ≤ D.lam x r) (fun r => D.lam x r)
    -- transversality: the `σ`-block of `E⁻¹ F` is invertible
    have hFσ : ((E⁻¹ * F).submatrix σ id).det ≠ 0 := by
      intro hdet
      obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      set w := (E⁻¹ * F) *ᵥ u with hw
      have hwT : ∀ i ∈ Tset, w i = 0 := by
        intro i hi
        obtain ⟨j, rfl⟩ : i ∈ Set.range σ := by rw [hrange]; exact hi
        exact congrFun hu j
      have hFu : F *ᵥ u = E *ᵥ w := by
        rw [hw, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).1 hEu), Matrix.one_mul]
      have hEw : E *ᵥ w = ∑ i, w i • fun k => E k i := by
        ext k; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      have hmemN : F *ᵥ u ∈ fwdSub G x := by
        rw [hFu, hEw]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hi : i ∈ Tset
        · rw [hwT i hi, zero_smul]; exact Submodule.zero_mem _
        · refine Submodule.smul_mem _ _ (hN'le (Submodule.subset_span ⟨i, ?_, rfl⟩))
          have : ¬ 0 ≤ a i := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          exact not_le.1 this
      have hmemF : F *ᵥ u ∈ colSpan F := by
        have e : F *ᵥ u = ∑ j, u j • fun i => F i j := by
          ext k; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have h0 : F *ᵥ u = 0 := (Submodule.disjoint_def.1 hc.disjoint) _ hmemF hmemN
      have hFinj := (gramDet_pos_iff F).1 hF0
      exact hu0 (hFinj (by rw [h0, Matrix.mulVec_zero]))
    have h := OseledetsAE.tendsto_log_gramDet_generic
      (fun k => G.relCocycle.M (SL2.aSL (k : ℝ)) x) (fun k => G.abs_det_relM _ x) E hE a
      hrateM hsum σ σ.injective 0 htop hbot F hFσ
    rwa [hL] at h
  refine ⟨?_, ?_⟩
  · filter_upwards [hΔ, O.spec.negDim D, O.spec.topSum D] with x h1 h2 h3
    exact (key x h1 h2 h3).1
  · filter_upwards [hΔ, O.spec.negDim D, O.spec.topSum D] with x h1 h2 h3
    exact (key x h1 h2 h3).2

end Thm18

end RationalBilliards
