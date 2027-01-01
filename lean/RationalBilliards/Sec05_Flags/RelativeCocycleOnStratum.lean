/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.RelativeExteriorNorms
import RationalBilliards.Sec04_Walks.PlanesOnStratum

/-!
# Section 5 on the stratum: the relative cocycle and its tails

The relative cocycle in Hodge frames along the Borel fundamental domain (`Cover.relCocycle`), with
the bound of [Fo02] for the unit step (`abs_balCocycle_aSL_le`); Lemma 5.6 almost surely
("Summation gives the simultaneous assertion", `ae_yperpEventually`); arbitrarily late returns to
compact sets (`ae_lateCompactReturns`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Manifold Matrix

namespace RationalBilliards

/-- An entrywise bound gives a bound on the exterior norms (via the compound matrices). -/
theorem extNormSq_le_of_abs_le {d b : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {m : ℝ}
    (hM : ∀ i j, |M i j| ≤ m) :
    extNormSq b M ≤ ((d.choose b : ℝ) * ((b.factorial : ℝ) * m ^ b)) ^ 2 := by
  have hc : ∀ S' S : {S : Finset (Fin d) // S.card = b},
      compound b M S' S ^ 2 ≤ ((b.factorial : ℝ) * m ^ b) ^ 2 := by
    intro S' S
    have h := abs_det_le_factorial_mul_pow (M.submatrix (subsetEmb S') (subsetEmb S))
      (m := m) fun p q => hM _ _
    rw [compound_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc extNormSq b M ≤ ∑ S', ∑ S, compound b M S' S ^ 2 := extNormSq_le_sum_compound_sq M
    _ ≤ ∑ _S' : {S : Finset (Fin d) // S.card = b},
          ∑ _S : {S : Finset (Fin d) // S.card = b}, ((b.factorial : ℝ) * m ^ b) ^ 2 :=
        Finset.sum_le_sum fun S' _ => Finset.sum_le_sum fun S _ => hc S' S
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, card_subsets, nsmul_eq_mul]
        ring

/-- An entrywise bound `1 ≤ m` gives a bound on the exterior norms uniform in the degree. -/
theorem extNormSq_le_uniform {d b : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {m : ℝ} (hm : 1 ≤ m)
    (hM : ∀ i j, |M i j| ≤ m) :
    extNormSq b M ≤ ((2 : ℝ) ^ d * ((d.factorial : ℝ) * m ^ d)) ^ 2 := by
  refine (extNormSq_le_of_abs_le M hM).trans ?_
  rcases le_or_gt b d with hbd | hbd
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine mul_le_mul ?_ (mul_le_mul ?_ (pow_le_pow_right₀ hm hbd) (by positivity)
      (by positivity)) (by positivity) (by positivity)
    · exact_mod_cast Nat.choose_le_two_pow d b
    · exact_mod_cast Nat.factorial_le hbd
  · rw [Nat.choose_eq_zero_of_lt hbd]
    simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity

namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

private lemma exp_two_le_nine'' : Real.exp 2 ≤ 9 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

private lemma gram_dot {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → ℝ) : c ⬝ᵥ ((Yᵀ * H * Y) *ᵥ c) = (Y *ᵥ c) ⬝ᵥ (H *ᵥ (Y *ᵥ c)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- The deck element of a fixed `h` is measurable in the base point. -/
lemma measurable_deckElt (h : SL(2, ℝ)) :
    Measurable[_, ⊤] fun x : unitAreaLocus A => G.deckElt h x := by
  let _ : MeasurableSpace G.Γ := ⊤
  refine measurable_to_countable' fun γ => ?_
  have hh : Measurable fun x : unitAreaLocus A => h • x := (continuous_const_smul h).measurable
  have hf : Measurable fun x : unitAreaLocus A => γ • G.sec (h • x) :=
    (G.deck_cont γ).measurable.comp (G.sec_meas.comp hh)
  have hg : Measurable fun x : unitAreaLocus A => h • G.sec x :=
    (G.continuous_smul_const h).measurable.comp G.sec_meas
  have e : (fun x : unitAreaLocus A => G.deckElt h x) ⁻¹' {γ} =
      (G.good ∩ {x | γ • G.sec (h • x) = h • G.sec x}) ∪ (G.goodᶜ ∩ {_x | γ = 1}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff]
    by_cases hx : x ∈ G.good
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h' => h' ▸ G.deckElt_spec _ hx, fun h' => G.deckElt_unique hx h'⟩
    · simp only [hx, false_and, not_false_eq_true, true_and, false_or, deckElt, ↓reduceDIte]
      exact eq_comm
  rw [e]
  exact (G.measurableSet_good.inter (measurableSet_eq_fun hf hg)).union
    (G.measurableSet_good.compl.inter (MeasurableSet.const _))

/-- The cocycle on `B` is measurable in the base point (field `A_meas` of `RelCocycle`). -/
theorem measurable_balCocycle (h : SL(2, ℝ)) : Measurable (G.balCocycle h) := by
  classical
  have hh : Measurable fun x : unitAreaLocus A => h • x := (continuous_const_smul h).measurable
  have hρ : Measurable fun x : unitAreaLocus A => G.ρabs (G.deckElt h x)⁻¹ :=
    (measurable_from_top (f := fun γ : G.Γ => G.ρabs γ⁻¹)).comp (G.measurable_deckElt h)
  have hq : Measurable fun x : unitAreaLocus A => G.sec (h • x) := G.sec_meas.comp hh
  have hM : Measurable fun x : unitAreaLocus A =>
      (G.bframe (G.sec (h • x))).transpose * G.hodgeG (G.sec (h • x)) *
        G.ρabs (G.deckElt h x)⁻¹ * G.bframe (G.sec x) :=
    measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_transpose (G.bframe_meas.comp hq))
      (G.hodgeG_cont.measurable.comp hq)) hρ) (G.bframe_meas.comp G.sec_meas)
  have e : G.balCocycle h = Set.piecewise G.good (fun x : unitAreaLocus A =>
      (G.bframe (G.sec (h • x))).transpose * G.hodgeG (G.sec (h • x)) *
        G.ρabs (G.deckElt h x)⁻¹ * G.bframe (G.sec x)) (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ G.good
    · simp [balCocycle, hx, Set.piecewise]
    · simp [balCocycle, hx, Set.piecewise]
  rw [e]
  exact hM.piecewise G.measurableSet_good measurable_const

/-- The squared norm of a column of the cocycle on `B` is the Hodge norm at `h • s(x)` of the
corresponding frame vector at `s(x)` (flat transport, Hodge-orthonormal frames). -/
lemma colSq_balCocycle (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good)
    (j : Fin (G.V.N - 2)) :
    (G.balCocycle h x *ᵥ Pi.single j 1) ⬝ᵥ (G.balCocycle h x *ᵥ Pi.single j 1) =
      (G.bframe (G.sec x) *ᵥ Pi.single j 1) ⬝ᵥ
        (G.hodgeG (h • G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ Pi.single j 1)) := by
  set c := G.balCocycle h x *ᵥ Pi.single j 1
  set v := G.bframe (G.sec x) *ᵥ Pi.single j 1
  set γ := G.deckElt h x
  have hsp : γ⁻¹ • (h • G.sec x) = G.sec (h • x) :=
    inv_smul_eq_iff.2 (G.deckElt_spec h hx).symm
  have h1 : c ⬝ᵥ c = (G.bframe (G.sec (h • x)) *ᵥ c) ⬝ᵥ
      (G.hodgeG (G.sec (h • x)) *ᵥ (G.bframe (G.sec (h • x)) *ᵥ c)) := by
    rw [← gram_dot, G.bframe_orth, Matrix.one_mulVec]
  have h2 : G.bframe (G.sec (h • x)) *ᵥ c = G.ρabs γ⁻¹ *ᵥ v := by
    simp only [c, v, γ, Matrix.mulVec_mulVec, G.bframe_mul_balCocycle h hx]
  have h3 := G.hodgeG_deck γ⁻¹ (h • G.sec x)
  rw [hsp] at h3
  rw [h1, h2, h3, gram_dot]

/-- **Hodge bound for the unit diagonal step** ([Fo02], field `forni`): the entries of the cocycle
on `B` along `a_{-1}` are at most `3` in absolute value. -/
lemma abs_balCocycle_aSL_le (x : unitAreaLocus A) (i j : Fin (G.V.N - 2)) :
    |G.balCocycle (SL2.aSL (-1)) x i j| ≤ 3 := by
  by_cases hx : x ∈ G.good
  · have hc := G.colSq_balCocycle (SL2.aSL (-1)) hx j
    set v := G.bframe (G.sec x) *ᵥ Pi.single j 1
    have hf := G.forni (-1) (G.sec x) (G.V.incl v)
    rw [G.quad_incl, G.quad_incl, abs_neg, abs_one, mul_one] at hf
    have hv : v ⬝ᵥ (G.hodgeG (G.sec x) *ᵥ v) = 1 := by
      simp only [v]
      rw [← gram_dot, G.bframe_orth, Matrix.one_mulVec]
      simp
    rw [hv, ← hc] at hf
    have hentry : (G.balCocycle (SL2.aSL (-1)) x i j) ^ 2 ≤
        (G.balCocycle (SL2.aSL (-1)) x *ᵥ Pi.single j 1) ⬝ᵥ
          (G.balCocycle (SL2.aSL (-1)) x *ᵥ Pi.single j 1) := by
      rw [Matrix.mulVec_single_one, dotProduct, sq]
      exact Finset.single_le_sum (f := fun i' => (G.balCocycle (SL2.aSL (-1)) x)ᵀ j i' *
        (G.balCocycle (SL2.aSL (-1)) x)ᵀ j i') (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have h9 : (G.balCocycle (SL2.aSL (-1)) x i j) ^ 2 ≤ 3 ^ 2 := by
      have := exp_two_le_nine''
      nlinarith
    exact abs_le_of_sq_le_sq' h9 (by norm_num) |> fun h => abs_le.2 h
  · simp only [balCocycle, hx, ite_false]
    rw [Matrix.one_apply]
    split_ifs <;> norm_num

/-! ### The shear of the harmonic splitting -/

lemma adapt_vec (a : Fin G.V.N → ℝ) (z : Fin G.V.r → ℝ) : G.V.adapt (G.V.vec a z) = (a, z) := by
  simp [VModel.vec]

lemma vec_add_vec (a a' : Fin G.V.N → ℝ) (z z' : Fin G.V.r → ℝ) :
    G.V.vec a z + G.V.vec a' z' = G.V.vec (a + a') (z + z') := by
  simp only [VModel.vec, ← map_add, Prod.mk_add_mk]

/-- Kernel vectors are fixed by the deck matrices, so a kernel translation commutes with them. -/
lemma ρ_vec_add (γ : G.Γ) (a : Fin G.V.N → ℝ) (z w : Fin G.V.r → ℝ) :
    G.ρ γ (G.V.vec a (z + w)) = G.ρ γ (G.V.vec a z) + G.V.vec 0 w := by
  have hK : G.V.vec 0 w ∈ G.V.K := by
    show G.V.absP (G.V.vec 0 w) = 0
    rw [G.V.absP_vec]
  rw [← G.ρ_K γ _ hK, ← map_add, vec_add_vec, add_zero]

/-- The kernel coordinate of the deck image of a harmonic lift (field `hs_deck`): the harmonic
lift of `a` at `p` goes to the harmonic lift of `ρ_abs(γ) a` at `γ p`. -/
lemma hs_deck_apply (γ : G.Γ) (p : G.Mt) (a : Fin G.V.N → ℝ) :
    G.ρ γ (G.V.vec a (G.hs p *ᵥ a)) =
      G.V.vec (G.ρabs γ *ᵥ a) (G.hs (γ • p) *ᵥ (G.ρabs γ *ᵥ a)) := by
  obtain ⟨a', ha'⟩ := G.hs_deck γ p a
  have h1 := congrArg G.V.absP ha'
  rw [G.absP_ρ, G.V.absP_vec, G.V.absP_vec] at h1
  rw [ha', h1]

/-- **The shear is deck-invariant**: `(H(γ p) − H(γ q)) ρ_abs(γ) = H(p) − H(q)` for the harmonic
splittings `H = hs`. -/
lemma hs_deck_sub (γ : G.Γ) (p q : G.Mt) :
    (G.hs (γ • p) - G.hs (γ • q)) * G.ρabs γ = G.hs p - G.hs q := by
  have key : ∀ (p : G.Mt) (a : Fin G.V.N → ℝ), G.hs (γ • p) *ᵥ (G.ρabs γ *ᵥ a) =
      (G.V.adapt (G.ρ γ (G.V.vec a 0))).2 + G.hs p *ᵥ a := by
    intro p a
    have h := congrArg (fun v => (G.V.adapt v).2) (G.hs_deck_apply γ p a)
    rw [show G.hs p *ᵥ a = 0 + G.hs p *ᵥ a from (zero_add _).symm, G.ρ_vec_add, map_add,
      Prod.snd_add, adapt_vec, adapt_vec] at h
    exact h.symm
  have hv : ∀ a, ((G.hs (γ • p) - G.hs (γ • q)) * G.ρabs γ) *ᵥ a = (G.hs p - G.hs q) *ᵥ a := by
    intro a
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, key p a, key q a]
    abel
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  simpa using this

open Classical in
/-- **The shear of the relative cocycle on `π⁻¹ B`** (Section 5.1, tex 1645–1652: "In this
splitting the transport is triangular: `(v, z) ↦ (A v, z + C v)`"), read along the Borel
fundamental domain with the frames `bframe` on `B`: `C(h, x) = (H(s x) − H(h s x)) Ψ_B(s x)`,
`H = hs` the harmonic splitting (zero off the good locus). -/
noncomputable def shearB (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    Matrix (Fin G.V.r) (Fin (G.V.N - 2)) ℝ :=
  if x ∈ G.good then (G.hs (G.sec x) - G.hs (h • G.sec x)) * G.bframe (G.sec x) else 0

lemma sec_smul_eq (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    G.sec (h • x) = (G.deckElt h x)⁻¹ • (h • G.sec x) :=
  (inv_smul_eq_iff.2 (G.deckElt_spec h hx).symm).symm

/-- The cocycle identity of the shear (field `C_mul` of `RelCocycle`). -/
theorem shearB_mul (g' h : SL(2, ℝ)) (x : unitAreaLocus A) :
    G.shearB (g' * h) x = G.shearB g' (h • x) * G.balCocycle h x + G.shearB h x := by
  by_cases hx : x ∈ G.good
  · have hx2 : h • x ∈ G.good := (G.smul_mem_good_iff h x).2 hx
    simp only [shearB, hx, hx2, ite_true]
    rw [Matrix.mul_assoc, G.bframe_mul_balCocycle h hx, G.sec_smul_eq h hx,
      ← G.deck_comm (G.deckElt h x)⁻¹ g' (h • G.sec x), ← Matrix.mul_assoc,
      G.hs_deck_sub, mul_smul, ← Matrix.add_mul]
    congr 1
    abel
  · have hx2 : h • x ∉ G.good := fun h' => hx ((G.smul_mem_good_iff h x).1 h')
    simp only [shearB, hx, hx2, ite_false, Matrix.zero_mul, add_zero]

/-- The shear is measurable in the base point (field `C_meas` of `RelCocycle`). -/
theorem measurable_shearB (h : SL(2, ℝ)) : Measurable (G.shearB h) := by
  classical
  have hc : Continuous fun p : G.Mt => G.hs p - G.hs (h • p) :=
    G.hs_cont.sub (G.hs_cont.comp (G.continuous_smul_const h))
  have hM : Measurable fun x : unitAreaLocus A =>
      (G.hs (G.sec x) - G.hs (h • G.sec x)) * G.bframe (G.sec x) :=
    measurable_matrix_mul (hc.measurable.comp G.sec_meas) (G.bframe_meas.comp G.sec_meas)
  have e : G.shearB h = Set.piecewise G.good (fun x : unitAreaLocus A =>
      (G.hs (G.sec x) - G.hs (h • G.sec x)) * G.bframe (G.sec x)) (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ G.good
    · simp [shearB, hx, Set.piecewise]
    · simp [shearB, hx, Set.piecewise]
  rw [e]
  exact hM.piecewise G.measurableSet_good measurable_const

/-- **The relative cocycle is the transport in harmonic coordinates** (consistency check of the
definitions, tex 1645–1652 and 1782–1790): on the good locus, the vector of `V` with harmonic
coordinates `(Ψ_B(s x) α, z)` at `s(x)` is carried by flat transport along `h` (in the marked
cover the identity of `V`, followed by the deck matrix of `γ(h, x)⁻¹`) to the vector with harmonic
coordinates `(Ψ_B(s(h x)) A_B(h, x) α, z + C(h, x) α)` at `s(h x)`. -/
theorem transport_harmonic (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good)
    (α : Fin (G.V.N - 2) → ℝ) (z : Fin G.V.r → ℝ) :
    G.ρ (G.deckElt h x)⁻¹ (G.V.vec (G.bframe (G.sec x) *ᵥ α)
        (G.hs (G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ α) + z)) =
      G.V.vec (G.bframe (G.sec (h • x)) *ᵥ (G.balCocycle h x *ᵥ α))
        (G.hs (G.sec (h • x)) *ᵥ (G.bframe (G.sec (h • x)) *ᵥ (G.balCocycle h x *ᵥ α)) +
          (z + G.shearB h x *ᵥ α)) := by
  set a := G.bframe (G.sec x) *ᵥ α
  set γ := G.deckElt h x
  have e1 : G.hs (G.sec x) *ᵥ a + z = G.hs (h • G.sec x) *ᵥ a + (z + G.shearB h x *ᵥ α) := by
    simp only [shearB, hx, ite_true, a, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]
    abel
  have e2 : G.bframe (G.sec (h • x)) *ᵥ (G.balCocycle h x *ᵥ α) = G.ρabs γ⁻¹ *ᵥ a := by
    simp only [a, γ, Matrix.mulVec_mulVec, G.bframe_mul_balCocycle h hx]
  rw [e1, G.ρ_vec_add, G.hs_deck_apply, e2, ← G.sec_smul_eq h hx, vec_add_vec, add_zero]

/-- **The relative cocycle on `π⁻¹ B` on the stratum** (Section 5.3, tex 1782–1790: the induced
cocycle `[[A_a(g, Z), 0], [pr_K C(g, Z), I_K]]` in the `J` coordinates): absolute part the
Kontsevich–Zorich cocycle on `B` in the Hodge frames `bframe` (`balCocycle`), relative part the
shear `shearB` of the harmonic splitting `hs` (whose harmonic lifts lie in `V`, i.e. `hs` is
already the `J`-projected splitting).  The Hodge bound on the unit diagonal step is [Fo02]
(`abs_balCocycle_aSL_le`). -/
noncomputable def relCocycle : RelCocycle (unitAreaLocus A) (G.V.N - 2) G.V.r where
  A := G.balCocycle
  A_mul := G.balCocycle_mul
  A_one := G.balCocycle_one
  A_meas := G.measurable_balCocycle
  J := G.V.Jb
  J_orth := G.V.Jb_orth
  A_symp := G.balCocycle_symp
  Cu := ((2 : ℝ) ^ (G.V.N - 2) * (((G.V.N - 2).factorial : ℝ) * 3 ^ (G.V.N - 2))) ^ 2
  A_bdd_a _ x := extNormSq_le_uniform _ (by norm_num) (G.abs_balCocycle_aSL_le x)
  C := G.shearB
  C_mul := G.shearB_mul
  C_meas := G.measurable_shearB

@[simp] lemma relCocycle_A : G.relCocycle.A = G.balCocycle := rfl
@[simp] lemma relCocycle_C : G.relCocycle.C = G.shearB := rfl

end Cover

/-! ### Lemma 5.2: exponential tails of the one-step shear -/

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma rsys_le (𝔐 : SurfaceModel g κ A) (y : unitAreaLocus A) : rsys 𝔐 y ≤ 1 / 100 := by
  unfold rsys
  have := min_le_left 1 (𝔐.sys (y : X))
  linarith

/-- **Lemma 5.2, deterministic part** (from the shear bound (5.2), field `shear`): if the two
systole radii `r_x`, `r_{a_{-1} x}` are at least `e^{-u}`, the one-step logarithmic norm of the
shear is at most `c₀ + 3u` ("for bounded `g` it gives `O(r_Z^{-2})`", tex 1691–1692; here the two
radii are kept separate, so no comparison of systoles is needed). -/
theorem StratumInputs.log_shear_le {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ (x : unitAreaLocus A) (u : ℝ), Real.exp (-u) ≤ rsys 𝔐 x →
      Real.exp (-u) ≤ rsys 𝔐 (SL2.aSL (-1) • x) →
      Real.log (1 + entrySum (SI.G.shearB (SL2.aSL (-1)) x)) ≤ c₀ + 3 * u := by
  obtain ⟨Cs, hCs⟩ := SI.shear
  set E := entrySum (SL2.aSL (-1)).val
  set K0 := |Cs| * E
  have hE : 0 ≤ E := entrySum_nonneg _
  have hK0 : 0 ≤ K0 := mul_nonneg (abs_nonneg _) hE
  set K1 : ℝ := 1 + (SI.G.V.r : ℝ) * (SI.G.V.N - 2 : ℕ) * K0
  have hK1 : 1 ≤ K1 := by
    have : 0 ≤ (SI.G.V.r : ℝ) * (SI.G.V.N - 2 : ℕ) * K0 := by positivity
    simp only [K1]
    linarith
  refine ⟨Real.log K1, Real.log_nonneg hK1, fun x u hux huy => ?_⟩
  have hu : 0 < u := by
    have h1 := hux.trans (rsys_le 𝔐 x)
    by_contra hu
    have : 1 ≤ Real.exp (-u) := Real.one_le_exp_iff.2 (by linarith)
    linarith
  by_cases hx : x ∈ SI.G.good
  swap
  · simp only [Cover.shearB, hx, ite_false]
    have h0 : entrySum (0 : Matrix (Fin SI.G.V.r) (Fin (SI.G.V.N - 2)) ℝ) = 0 := by
      simp [entrySum]
    rw [h0, add_zero, Real.log_one]
    linarith [Real.log_nonneg hK1]
  set p := SI.G.sec x
  have hpx : SI.G.pr p = x := SI.G.pr_sec x hx.2
  have hpy : SI.G.pr (SL2.aSL (-1) • p) = SL2.aSL (-1) • x := by rw [SI.G.pr_smul, hpx]
  set rx := rsys 𝔐 x
  set ry := rsys 𝔐 (SL2.aSL (-1) • x)
  have hrx : 0 < rx := (Real.exp_pos _).trans_le hux
  have hry : 0 < ry := (Real.exp_pos _).trans_le huy
  have hrx1 : rx ≤ 1 / 100 := rsys_le 𝔐 x
  have hry1 : ry ≤ 1 / 100 := rsys_le 𝔐 _
  set t := rx * ry ^ 2
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have : ry ^ 2 ≤ 1 := by nlinarith
    calc t ≤ 1 * 1 := mul_le_mul (by linarith) this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  set Cm := SI.G.shearB (SL2.aSL (-1)) x
  have hCm : Cm = (SI.G.hs p - SI.G.hs (SL2.aSL (-1) • p)) * SI.G.bframe p := by
    simp only [Cm, Cover.shearB, hx, ite_true, p]
  have hentry : ∀ i j, |Cm i j| * t ≤ K0 := by
    intro i j
    have h := hCs (SL2.aSL (-1)) p (SI.G.bframe p *ᵥ Pi.single j 1)
    rw [hpx, hpy] at h
    have h1 : (SI.G.bframe p *ᵥ Pi.single j 1) ⬝ᵥ
        (SI.G.hodgeG p *ᵥ (SI.G.bframe p *ᵥ Pi.single j 1)) = 1 := by
      rw [← Cover.gram_dot, SI.G.bframe_orth, Matrix.one_mulVec]
      simp
    rw [h1, mul_one, Matrix.mulVec_mulVec, ← hCm] at h
    have hcol : (Cm i j) ^ 2 ≤ (Cm *ᵥ Pi.single j 1) ⬝ᵥ (Cm *ᵥ Pi.single j 1) := by
      rw [Matrix.mulVec_single_one, dotProduct, sq]
      exact Finset.single_le_sum (f := fun i' => Cmᵀ j i' * Cmᵀ j i')
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hsum : (Cs * E * (rx + ry)) ^ 2 ≤ K0 ^ 2 := by
      rw [mul_pow, mul_pow, ← sq_abs Cs]
      have : (rx + ry) ^ 2 ≤ 1 := by nlinarith
      calc |Cs| ^ 2 * E ^ 2 * (rx + ry) ^ 2 ≤ |Cs| ^ 2 * E ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = K0 ^ 2 := by simp only [K0]; ring
    have h2 : (|Cm i j| * t) ^ 2 ≤ K0 ^ 2 := by
      rw [mul_pow, sq_abs]
      calc Cm i j ^ 2 * t ^ 2 ≤ (Cm *ᵥ Pi.single j 1) ⬝ᵥ (Cm *ᵥ Pi.single j 1) * t ^ 2 :=
            mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
        _ ≤ _ := h.trans hsum
    exact (pow_le_pow_iff_left₀ (by positivity) hK0 two_ne_zero).1 h2
  have hES : entrySum Cm * t ≤ (SI.G.V.r : ℝ) * (SI.G.V.N - 2 : ℕ) * K0 := by
    unfold entrySum
    rw [Finset.sum_mul]
    calc ∑ i, (∑ j, |Cm i j|) * t ≤ ∑ _i : Fin SI.G.V.r, ∑ _j : Fin (SI.G.V.N - 2), K0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hlt : (1 + entrySum Cm) * t ≤ K1 := by
    have := entrySum_nonneg Cm
    nlinarith
  have hpos : 0 < 1 + entrySum Cm := by linarith [entrySum_nonneg Cm]
  have hlog : Real.log (1 + entrySum Cm) + Real.log t ≤ Real.log K1 := by
    rw [← Real.log_mul hpos.ne' ht.ne']
    exact Real.log_le_log (mul_pos hpos ht) hlt
  have hlt' : -(3 * u) ≤ Real.log t := by
    have hx' : -u ≤ Real.log rx := by
      rw [← Real.log_exp (-u)]; exact Real.log_le_log (Real.exp_pos _) hux
    have hy' : -u ≤ Real.log ry := by
      rw [← Real.log_exp (-u)]; exact Real.log_le_log (Real.exp_pos _) huy
    have : Real.log t = Real.log rx + 2 * Real.log ry := by
      simp only [t]
      rw [Real.log_mul hrx.ne' (by positivity), Real.log_pow]
      push_cast
      ring
    rw [this]
    linarith
  linarith

private lemma rpow_100 : (100 : ℝ) ^ ((3 : ℝ) / 2) = 1000 := by
  rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Exponential tails of the systole radius** from the moment bound (2.2) (Markov's inequality):
`ρ{r_Y < e^{-u}} ≤ 1000 (M + 1) e^{-3u/2}` when `∫ sys^{-3/2} dρ ≤ M`. -/
theorem measureReal_rsys_lt_le (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ] {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hmom : ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂ρ ≤ M) (u : ℝ) :
    ρ.real {y | rsys 𝔐 y < Real.exp (-u)} ≤ 1000 * (M.toReal + 1) * Real.exp (-(3 / 2) * u) := by
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  by_cases hu : 100 * Real.exp (-u) ≤ 1
  · set θ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (3 / 2 * u) / 1000)
    have hθ0 : θ ≠ 0 := by
      simp only [θ, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hθt : θ ≠ ∞ := ENNReal.ofReal_ne_top
    have hsub : {y | rsys 𝔐 y < Real.exp (-u)} ⊆ {y | θ ≤ 𝔐.sysInv (3 / 2) y} := by
      intro y hy
      have hy' : min 1 (𝔐.sys (y : X)) < 100 * Real.exp (-u) := by
        have : rsys 𝔐 y < Real.exp (-u) := hy
        unfold rsys at this
        linarith
      have hs : 𝔐.sys (y : X) < 100 * Real.exp (-u) := by
        rcases min_lt_iff.1 hy' with h | h
        · linarith
        · exact h
      show θ ≤ (ENNReal.ofReal (𝔐.sys (y : X)))⁻¹ ^ ((3 : ℝ) / 2)
      by_cases hs0 : 𝔐.sys (y : X) ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hs0, ENNReal.inv_zero, ENNReal.top_rpow_of_pos (by norm_num)]
        exact le_top
      push Not at hs0
      rw [← ENNReal.ofReal_inv_of_pos hs0, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : Real.exp u / 100 ≤ (𝔐.sys (y : X))⁻¹ := by
        rw [div_le_iff₀ (by norm_num), ← div_eq_inv_mul, le_div_iff₀ hs0]
        have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos u]
      calc Real.exp (3 / 2 * u) / 1000 = (Real.exp u / 100) ^ ((3 : ℝ) / 2) := by
            rw [Real.div_rpow (Real.exp_pos u).le (by norm_num), rpow_100, ← Real.exp_mul]
            ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hinv (by norm_num)
    have hf : AEMeasurable (𝔐.sysInv (3 / 2)) ρ :=
      (𝔐.lowerSemicontinuous_sysInv hg hκ (by norm_num)).measurable.aemeasurable
    have hmk := meas_ge_le_lintegral_div hf hθ0 hθt
    have h1 : ρ {y | θ ≤ 𝔐.sysInv (3 / 2) y} ≤ M / θ :=
      hmk.trans (ENNReal.div_le_div_right hmom θ)
    calc ρ.real {y | rsys 𝔐 y < Real.exp (-u)} ≤ ρ.real {y | θ ≤ 𝔐.sysInv (3 / 2) y} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (M / θ).toReal := ENNReal.toReal_mono (ENNReal.div_ne_top hM hθ0) h1
      _ = M.toReal * 1000 * Real.exp (-(3 / 2) * u) := by
          rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), div_div_eq_mul_div,
            div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
      _ ≤ _ := by
          have := Real.exp_pos (-(3 / 2) * u)
          nlinarith
  · push Not at hu
    have h2 : Real.exp (-u) = Real.exp (-u / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have h3 : 1 / 10 < Real.exp (-u / 2) := by
      by_contra h
      push Not at h
      have := Real.exp_pos (-u / 2)
      nlinarith
    have h4 : Real.exp (-(3 / 2) * u) = Real.exp (-u) * Real.exp (-u / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h5 : 1 ≤ 1000 * Real.exp (-(3 / 2) * u) := by
      rw [h4]
      nlinarith
    calc ρ.real {y | rsys 𝔐 y < Real.exp (-u)} ≤ 1 := measureReal_le_one
      _ ≤ 1000 * Real.exp (-(3 / 2) * u) := h5
      _ ≤ _ := by
          have := Real.exp_pos (-(3 / 2) * u)
          nlinarith

/-- **Lemma 5.2, last assertion** ("the one-step logarithmic norms … have uniform exponential
tails under the measures `ρ_s`", tex 1661–1663 and 1691–1693): `RelCocycle.StepTails` for the
relative cocycle on the stratum, for every class `Good` of probability measures that is stable
under `a_{-1}` and has uniformly bounded `sys^{-3/2}` moments (estimate (2.2), `sysmoment`).
Inputs: the shear bound (5.2) (field `shear`, (G)); the rest is proved. -/
theorem StratumInputs.stepTails (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {𝔐 : SurfaceModel g κ A}
    (SI : StratumInputs 𝔐 μ) (Good : Measure (unitAreaLocus A) → Prop)
    (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → Good (ρ.map fun x => SL2.aSL (-1) • x))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hmom : ∀ ρ, Good ρ → ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂ρ ≤ M) :
    SI.G.relCocycle.StepTails Good := by
  obtain ⟨c₀, -, hc₀⟩ := SI.log_shear_le
  refine ⟨2 * (1000 * (M.toReal + 1)) * Real.exp (c₀ / 2), 1 / 2, by norm_num,
    fun ρ hρ t _ => ?_⟩
  have := hGood_prob ρ hρ
  set u := (t - c₀) / 3
  have hf : Measurable fun x : unitAreaLocus A => SL2.aSL (-1) • x :=
    (continuous_const_smul _).measurable
  have hsub : {x | t < Real.log (1 + entrySum (SI.G.relCocycle.C (SL2.aSL (-1)) x))} ⊆
      {x | rsys 𝔐 x < Real.exp (-u)} ∪
        (fun x => SL2.aSL (-1) • x) ⁻¹' {y | rsys 𝔐 y < Real.exp (-u)} := by
    intro x hx
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, mem_preimage, not_or, not_lt] at hn
    have h := hc₀ x u hn.1 hn.2
    have hx' : t < Real.log (1 + entrySum (SI.G.shearB (SL2.aSL (-1)) x)) := hx
    simp only [u] at h
    linarith
  have hmap := hGood_prob _ (hGood_map ρ hρ)
  have hT1 := measureReal_rsys_lt_le hg hκ 𝔐 ρ hM (hmom ρ hρ) u
  have hT2 := measureReal_rsys_lt_le hg hκ 𝔐 _ hM (hmom _ (hGood_map ρ hρ)) u
  have hpre : ρ.real ((fun x => SL2.aSL (-1) • x) ⁻¹' {y | rsys 𝔐 y < Real.exp (-u)}) ≤
      (ρ.map fun x => SL2.aSL (-1) • x).real {y | rsys 𝔐 y < Real.exp (-u)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hf.aemeasurable _)
  calc _ ≤ ρ.real ({x | rsys 𝔐 x < Real.exp (-u)} ∪
        (fun x => SL2.aSL (-1) • x) ⁻¹' {y | rsys 𝔐 y < Real.exp (-u)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * (1000 * (M.toReal + 1)) * Real.exp (-(3 / 2) * u) := by linarith
    _ = _ := by
        have e : Real.exp (-(3 / 2) * u) = Real.exp (c₀ / 2) * Real.exp (-(1 / 2) * t) := by
          rw [← Real.exp_add]
          congr 1
          simp only [u]
          ring
        rw [e]
        ring

/-- The class `{ρ_s = (a_{-s})_* ρ : s ≥ 0}` of the backward push-forwards of `ρ` (Section 4,
tex 1306–1308: "Set `ρ_i = (a_{-i})_* ρ`"; Lemma 2.3: "`ρ_s = (a_{-s})_* ρ` for real `s ≥ 0`"). -/
def backwardClass {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (ρ : Measure Ω) :
    Measure Ω → Prop :=
  fun ρ' => ∃ s : ℝ, 0 ≤ s ∧ ρ' = ρ.map fun x => SL2.aSL (-s) • x

lemma backwardClass_map {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
    (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x) {ρ ρ' : Measure Ω}
    (h : backwardClass ρ ρ') {τ : ℝ} (hτ : 0 ≤ τ) :
    backwardClass ρ (ρ'.map fun x => SL2.aSL (-τ) • x) := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s + τ, by linarith, ?_⟩
  rw [Measure.map_map (hΩ _) (hΩ _)]
  congr 1
  funext x
  simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]
  congr 2
  ring

lemma backwardClass_prob {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
    (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {ρ' : Measure Ω} (h : backwardClass ρ ρ') : IsProbabilityMeasure ρ' := by
  obtain ⟨s, -, rfl⟩ := h
  exact (Measure.isProbabilityMeasure_map_iff (hΩ _).aemeasurable).2 inferInstance

lemma measurable_smul_unitArea (h : SL(2, ℝ)) : Measurable fun x : unitAreaLocus A => h • x :=
  (continuous_const_smul h).measurable

/-- **Lemma 5.2's exponential tails for the measures `ρ_s`**: `StepTails` over the class of
backward push-forwards of `ρ`, from the moment bound (2.2) in the form proved by
`BackwardMoments.sysmoment` (`sup_{s ≥ 0} ∫ sys^{-3/2} dρ_s < ∞`). -/
theorem StratumInputs.stepTails_backwardClass (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (ρ : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ρ]
    (hmom : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C) :
    SI.G.relCocycle.StepTails (backwardClass ρ) := by
  obtain ⟨C, hC, hCs⟩ := hmom
  refine SI.stepTails hg hκ _ (fun ρ' h => backwardClass_prob measurable_smul_unitArea ρ h)
    (fun ρ' h => backwardClass_map measurable_smul_unitArea h zero_le_one) hC ?_
  rintro ρ' ⟨s, hs, rfl⟩
  exact hCs s hs

/-- **Lemma 5.6 on the stratum, probabilistic form, and its almost sure consequence** ("Summation
gives the simultaneous assertion for all sufficiently large `l` almost surely", tex 1862–1863).
For the relative cocycle on `π⁻¹ B`: there are `δ, C, c > 0` such that
`e^{-l} ‖M(a_{-l}, x)‖ ≤ e^{-δ l}` outside `ρ`-mass `C e^{-c l}`, uniformly over the class `Good`
(in the paper the measures `ρ_j`), and hence for every `ρ` in the class, `ρ`-almost surely for all
large `l`.  Hypotheses: `hnorm` (Lemma 4.2, the exterior norm rates of the absolute cocycle on `B`,
proved abstractly in `PlaneBundle.backward_norm_bound`); `hΛ0`, `hΛ1` ("`M_1 < 1`", consequence (1)
after Lemma 5.5, from `λ_1 < 1`, Theorem 3.1/[Fo02]); `hΛ` (D: the `Λ_b` are partial sums of the
nonnegative half of a symmetric spectrum); the shear tails are *proved* (`StratumInputs.stepTails`)
from the shear bound (5.2) and the moments (2.2). -/
theorem StratumInputs.ae_eventually_contraction (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (Good : Measure (unitAreaLocus A) → Prop)
    (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hmom : ∀ ρ, Good ρ → ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂ρ ≤ M)
    (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) (hnorm : SI.G.relCocycle.NormRates Good Λ)
    (hΛ0 : Λ 0 < 1) (hΛ1 : Λ 1 < 1) (hdr : 1 ≤ SI.G.V.N - 2 + SI.G.V.r) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < c ∧
      (∀ (l : ℕ) (ρ : Measure (unitAreaLocus A)), Good ρ →
        ρ.real {x | Real.exp ((1 - δ) * l) <
          Real.sqrt (extNormSq 1 (SI.G.relCocycle.M (SL2.aSL (-(l : ℝ))) x))} ≤
          C * Real.exp (-c * l)) ∧
      ∀ ρ, Good ρ → ∀ᵐ x ∂ρ, ∀ᶠ l : ℕ in atTop,
        Real.sqrt (extNormSq 1 (SI.G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)) ≤
          Real.exp ((1 - δ) * l) := by
  have hmap1 : ∀ ρ, Good ρ → Good (ρ.map fun x => SL2.aSL (-1) • x) := by
    intro ρ hρ
    have := hGood_map ρ hρ 1
    simpa only [Nat.cast_one] using this
  have hstep := SI.stepTails hg hκ Good hGood_prob hmap1 hM hmom
  obtain ⟨δ, C, c, hδ, hc, hbd⟩ := SI.G.relCocycle.ext_norm_one_contraction
    measurable_smul_unitArea Good hGood_prob hGood_map Λ hΛ hnorm hstep hΛ0 hΛ1 hdr
  refine ⟨δ, C, c, hδ, hc, hbd, fun ρ hρ => ?_⟩
  have := hGood_prob ρ hρ
  set S : ℕ → Set (unitAreaLocus A) := fun l => {x | Real.exp ((1 - δ) * l) <
    Real.sqrt (extNormSq 1 (SI.G.relCocycle.M (SL2.aSL (-(l : ℝ))) x))}
  have hsum : ∑' l, ρ (S l) ≠ ∞ := by
    have hle : ∀ l, ρ (S l) ≤ ENNReal.ofReal (C * Real.exp (-c * l)) := by
      intro l
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hbd l ρ hρ)
    have hgeo : Summable fun l : ℕ => C * Real.exp (-c * l) := by
      have h1 : Summable fun l : ℕ => Real.exp (-c) ^ l :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
      refine (h1.mul_left C).congr fun l => ?_
      rw [← Real.exp_natCast_mul]
      ring_nf
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => ?_) hgeo]
    · exact ENNReal.ofReal_ne_top
    · have := (hbd l ρ hρ)
      exact measureReal_nonneg.trans this
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with l hl
  simp only [S, mem_ofPred_eq, not_lt] at hl
  exact hl

/-! ### Lemma 5.6 in the harmonic norms of the cover: (yperp) at the centers `s(x)` -/

private lemma dot_self_nonneg'' {n : ℕ} (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

private lemma dot_add_le {n : ℕ} (a b : Fin n → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have h := dot_self_nonneg'' (a - b)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm b a] at h ⊢
  linarith

private lemma sq_dot_le {n : ℕ} (a b : Fin n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa only [dotProduct, sq] using h

/-- `|M v|² ≤ ‖M‖² |v|²` with `‖M‖² = extNormSq 1 M`. -/
theorem dot_mulVec_le_extNormSq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ extNormSq 1 M * (v ⬝ᵥ v) := by
  let P : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => v i
  have h := gramDet_mul_le_extNormSq M P
  have e1 : gramDet P = v ⬝ᵥ v := by
    simp [gramDet, P, Matrix.mul_apply, dotProduct]
  have e2 : gramDet (M * P) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    simp [gramDet, P, Matrix.mul_apply, dotProduct, Matrix.mulVec, Function.swap, mul_comm]
  rwa [e1, e2] at h

/-- The norm of the extended matrix on the vector with blocks `(α, z)`. -/
theorem extMat_dot_le {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin r) (Fin d) ℝ)
    (α : Fin d → ℝ) (z : Fin r → ℝ) :
    (A *ᵥ α) ⬝ᵥ (A *ᵥ α) + (z + C *ᵥ α) ⬝ᵥ (z + C *ᵥ α) ≤
      extNormSq 1 (extMat A C) * (α ⬝ᵥ α + z ⬝ᵥ z) := by
  set v : Fin (d + r) → ℝ := Sum.elim α z ∘ finSumFinEquiv.symm
  have h := dot_mulVec_le_extNormSq_one (extMat A C) v
  have hsq : ∀ u : Fin d ⊕ Fin r → ℝ, (u ∘ finSumFinEquiv.symm) ⬝ᵥ (u ∘ finSumFinEquiv.symm) =
      (u ∘ Sum.inl) ⬝ᵥ (u ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) := by
    intro u
    simp only [dotProduct, Function.comp_apply]
    rw [Equiv.sum_comp finSumFinEquiv.symm (fun i => u i * u i), Fintype.sum_sum_type]
  have hMv : extMat A C *ᵥ v =
      (Sum.elim (A *ᵥ α) (z + C *ᵥ α)) ∘ finSumFinEquiv.symm := by
    simp only [extMat, Matrix.reindex_apply, v]
    rw [Matrix.submatrix_mulVec_equiv]
    have e : (Sum.elim α z ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv.symm.symm = Sum.elim α z := by
      funext i; simp
    rw [e, Matrix.fromBlocks_mulVec]
    congr 1
    simp [Matrix.zero_mulVec, Matrix.one_mulVec, add_comm]
  rw [hMv, hsq, hsq] at h
  simpa using h

namespace Cover

variable (G : Cover (g := g) (κ := κ) μ)

lemma harmQ_eq (q : G.Mt) (w : Fin G.V.dV → ℝ) :
    G.harmQ q w = (G.hL q *ᵥ G.V.absP w) ⬝ᵥ (G.hL q *ᵥ G.V.absP w) +
      ((G.V.adapt w).2 - G.hs q *ᵥ G.V.absP w) ⬝ᵥ ((G.V.adapt w).2 - G.hs q *ᵥ G.V.absP w) := by
  rw [harmQ, VModel.quad, G.hodgeG_eq, FlatGr.dot_mulVec_gram]

lemma harmQ_nonneg (q : G.Mt) (w : Fin G.V.dV → ℝ) : 0 ≤ G.harmQ q w := by
  rw [harmQ_eq]
  exact add_nonneg (dot_self_nonneg'' _) (dot_self_nonneg'' _)

lemma harmQ_add_le (q : G.Mt) (u v : Fin G.V.dV → ℝ) :
    G.harmQ q (u + v) ≤ 2 * G.harmQ q u + 2 * G.harmQ q v := by
  rw [harmQ_eq, harmQ_eq, harmQ_eq]
  have e1 : G.hL q *ᵥ G.V.absP (u + v) = G.hL q *ᵥ G.V.absP u + G.hL q *ᵥ G.V.absP v := by
    rw [map_add, Matrix.mulVec_add]
  have e2 : (G.V.adapt (u + v)).2 - G.hs q *ᵥ G.V.absP (u + v) =
      ((G.V.adapt u).2 - G.hs q *ᵥ G.V.absP u) + ((G.V.adapt v).2 - G.hs q *ᵥ G.V.absP v) := by
    rw [map_add, map_add, Prod.snd_add, Matrix.mulVec_add]
    abel
  rw [e1, e2]
  have := dot_add_le (G.hL q *ᵥ G.V.absP u) (G.hL q *ᵥ G.V.absP v)
  have := dot_add_le ((G.V.adapt u).2 - G.hs q *ᵥ G.V.absP u)
    ((G.V.adapt v).2 - G.hs q *ᵥ G.V.absP v)
  linarith

lemma harmQ_smul (q : G.Mt) (c : ℝ) (w : Fin G.V.dV → ℝ) :
    G.harmQ q (c • w) = c ^ 2 * G.harmQ q w := by
  rw [harmQ_eq, harmQ_eq]
  have e2 : (G.V.adapt (c • w)).2 - G.hs q *ᵥ G.V.absP (c • w) =
      c • ((G.V.adapt w).2 - G.hs q *ᵥ G.V.absP w) := by
    rw [map_smul, map_smul, Prod.smul_snd, Matrix.mulVec_smul, smul_sub]
  rw [e2, map_smul, Matrix.mulVec_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The ambient harmonic norm is a function of the surface (deck invariance; from `hodge_deck`
and the naturality `hs_deck` of the harmonic splitting). -/
lemma harmQ_deck (γ : G.Γ) (q : G.Mt) (w : Fin G.V.dV → ℝ) :
    G.harmQ (γ • q) (G.ρ γ w) = G.harmQ q w := by
  set a := G.V.absP w
  set e := (G.V.adapt w).2 - G.hs q *ᵥ a
  have hw : w = G.V.vec a (G.hs q *ᵥ a + e) := by
    simp only [e, a, add_sub_cancel, VModel.vec]
    rw [show G.V.absP w = (G.V.adapt w).1 from rfl, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  have hρw : G.ρ γ w = G.V.vec (G.ρabs γ *ᵥ a) (G.hs (γ • q) *ᵥ (G.ρabs γ *ᵥ a) + e) := by
    conv_lhs => rw [hw]
    rw [G.ρ_vec_add, G.hs_deck_apply, vec_add_vec, add_zero]
  unfold harmQ
  rw [G.hodge_deck γ q w, hρw, adapt_vec, G.V.absP_vec, add_sub_cancel_left]

/-- The ambient harmonic norm at `q` of the vector with harmonic coordinates `(Ψ_B(q) β, z)`. -/
lemma harmQ_harmonic (q : G.Mt) (β : Fin (G.V.N - 2) → ℝ) (z : Fin G.V.r → ℝ) :
    G.harmQ q (G.V.vec (G.bframe q *ᵥ β) (G.hs q *ᵥ (G.bframe q *ᵥ β) + z)) =
      β ⬝ᵥ β + z ⬝ᵥ z := by
  unfold harmQ VModel.quad
  rw [G.V.absP_vec, adapt_vec, add_sub_cancel_left, ← gram_dot, G.bframe_orth,
    Matrix.one_mulVec]

/-- **Transport of the harmonic norm on `π⁻¹ B` is controlled by the relative cocycle**: for `x`
in the good locus and `w ∈ π⁻¹ B` at `s(x)`, the harmonic norm of `w` at `h • s(x)` is at most
`‖M(h, x)‖²` times its harmonic norm at `s(x)` (Section 5.3: the `J` norm is the ambient harmonic
norm in the harmonic splitting). -/
theorem harmQ_smul_le (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good)
    {w : Fin G.V.dV → ℝ} (hw : G.inB (G.sec x) (G.V.absP w)) :
    G.harmQ (h • G.sec x) w ≤ extNormSq 1 (G.relCocycle.M h x) * G.harmQ (G.sec x) w := by
  set p := G.sec x
  set α := ((G.bframe p).transpose * G.hodgeG p) *ᵥ G.V.absP w
  set z := (G.V.adapt w).2 - G.hs p *ᵥ G.V.absP w
  have ha : G.bframe p *ᵥ α = G.V.absP w := G.bframe_proj hw
  have hw' : w = G.V.vec (G.bframe p *ᵥ α) (G.hs p *ᵥ (G.bframe p *ᵥ α) + z) := by
    rw [ha]
    simp only [z, add_sub_cancel, VModel.vec]
    rw [show G.V.absP w = (G.V.adapt w).1 from rfl, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  have hp : h • p = G.deckElt h x • G.sec (h • x) := (G.deckElt_spec h hx).symm
  have e : G.ρ (G.deckElt h x) (G.ρ (G.deckElt h x)⁻¹ w) = w := by simp
  have h1 : G.harmQ (h • p) w = G.harmQ (G.sec (h • x)) (G.ρ (G.deckElt h x)⁻¹ w) := by
    rw [hp]
    conv_lhs => rw [← e]
    exact G.harmQ_deck _ _ _
  rw [h1]
  conv_lhs => rw [hw']
  rw [G.transport_harmonic h hx, harmQ_harmonic]
  conv_rhs => rw [hw', harmQ_harmonic]
  exact extMat_dot_le _ _ α z

/-- **(yperp) at the center `s(x)` from the contraction of the relative cocycle** (proof of
Lemma 5.6, tex 1866–1870): "At `Z_j` the space `y^⊥ ⊂ V` lies in the sum of the preimage of `B`
… and `ℝ y`.  The actual row `y` has harmonic norm one and transports backwards to `e^{-l}` times
the new second row."  Hypothesis `hrow` (G): the actual second row has ambient harmonic norm at
most one at every point (tex 1868–1869).  The decomposition `w = t y + w'` (`t = Ω(x, w)`,
`w' ∈ π⁻¹ B`) and the comparison constants at the fixed center are proved. -/
theorem yperpEventually_of_contraction
    (hrow : ∀ q : G.Mt, G.harmQ q (G.dev q).2 ≤ 1) {x : unitAreaLocus A} (hx : x ∈ G.good)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hev : ∀ᶠ l : ℕ in atTop, Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)) ≤
      Real.exp ((1 - δ) * l)) :
    G.YperpEventually (G.sec x) := by
  set p := G.sec x
  set x' := (G.dev p).1
  set y := (G.dev p).2
  set F := G.hframe p
  set a : Fin G.V.N → ℝ := G.V.absP x' ᵥ* (G.V.J * F)
  set c := a ⬝ᵥ a
  have hc : 0 ≤ c := dot_self_nonneg'' a
  refine ⟨Real.sqrt (6 * c + 4), δ, hδ, ?_⟩
  filter_upwards [hev] with l hl w hw
  set t := G.V.Ωf x' w
  set w' := w - t • y
  -- the decomposition
  have hΩanti : ∀ u v, G.V.Ωf u v = -G.V.Ωf v u := by
    intro u v
    have h := G.V.Ωf_self (u + v)
    simp only [map_add, LinearMap.add_apply, G.V.Ωf_self, zero_add, add_zero] at h
    linarith
  have hxy : G.V.Ωf x' y = 1 := G.dev_area p
  have hB : G.inB p (G.V.absP w') := by
    refine ⟨?_, ?_⟩
    · have : G.V.Ωf x' w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, hxy, t]
        ring
      exact this
    · have : G.V.Ωf y w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, G.V.Ωf_self, mul_zero, sub_zero]
        rw [hΩanti]
        have : G.V.Ωf w y = 0 := hw
        simp [this]
      exact this
  have hwdec : w = t • y + w' := by simp only [w']; abel
  -- `t² ≤ c Q_p(w)` (Cauchy–Schwarz)
  have hF : F * G.hL p = 1 := Matrix.mul_nonsing_inv _ (G.isUnit_det_hframe p)
  have ht : t ^ 2 ≤ c * G.harmQ p w := by
    have e : t = a ⬝ᵥ (G.hL p *ᵥ G.V.absP w) := by
      simp only [t, a, VModel.Ωf_apply, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hF, Matrix.mul_one]
    rw [e]
    refine (sq_dot_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [harmQ_eq]
    linarith [dot_self_nonneg'' ((G.V.adapt w).2 - G.hs p *ᵥ G.V.absP w)]
  have hQ0 := G.harmQ_nonneg p w
  have hyp : G.harmQ p y ≤ 1 := hrow p
  -- the transported second row
  have hdev : (G.dev (SL2.aSL (-(l : ℝ)) • p)).2 = Real.exp l • y := by
    rw [G.dev_aSL]; simp [y]
  have hyl : G.harmQ (SL2.aSL (-(l : ℝ)) • p) y ≤ Real.exp (-(2 * (l : ℝ))) := by
    have h1 : y = Real.exp (-(l : ℝ)) • (G.dev (SL2.aSL (-(l : ℝ)) • p)).2 := by
      rw [hdev, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [h1, harmQ_smul]
    have h2 := hrow (SL2.aSL (-(l : ℝ)) • p)
    have h3 : Real.exp (-(l : ℝ)) ^ 2 = Real.exp (-(2 * (l : ℝ))) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h3]
    have := Real.exp_pos (-(2 * (l : ℝ)))
    nlinarith
  -- the transported `π⁻¹ B` part
  set E := extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)
  have hE0 : 0 ≤ E := extNormSq_nonneg _
  have hE : E ≤ Real.exp (2 * ((1 - δ) * l)) := by
    have h1 := Real.sqrt_le_sqrt (le_refl E)
    have h2 : E = Real.sqrt E ^ 2 := (Real.sq_sqrt hE0).symm
    rw [h2, show 2 * ((1 - δ) * (l : ℝ)) = (1 - δ) * l + (1 - δ) * l by ring, Real.exp_add, sq]
    exact mul_le_mul hl hl (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hw'l : G.harmQ (SL2.aSL (-(l : ℝ)) • p) w' ≤ E * G.harmQ p w' :=
    G.harmQ_smul_le _ hx hB
  have hw'p : G.harmQ p w' ≤ 2 * G.harmQ p w + 2 * t ^ 2 := by
    have h := G.harmQ_add_le p w (-t • y)
    rw [harmQ_smul, neg_sq] at h
    have e : w + -t • y = w' := by simp only [w', neg_smul, sub_eq_add_neg]
    rw [e] at h
    nlinarith
  -- assembly
  have hsplit := G.harmQ_add_le (SL2.aSL (-(l : ℝ)) • p) (t • y) w'
  rw [← hwdec, harmQ_smul] at hsplit
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hexp1 : Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ))) ≤
      Real.exp (-(2 * δ * l)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hexp2 : Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l)) =
      Real.exp (-(2 * δ * l)) := by
    rw [← Real.exp_add]; ring_nf
  have hC : (Real.sqrt (6 * c + 4) * Real.exp (-(δ * l))) ^ 2 =
      (6 * c + 4) * Real.exp (-(2 * δ * l)) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), sq, ← Real.exp_add]; ring_nf
  rw [hC]
  have hW'0 := G.harmQ_nonneg p w'
  have hEpos := Real.exp_pos (-(2 * (l : ℝ)))
  have hdpos := Real.exp_pos (-(2 * δ * l))
  have ht0 := sq_nonneg t
  -- bound each piece
  have hA : Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y)) ≤
      2 * c * Real.exp (-(2 * δ * l)) * G.harmQ p w := by
    have h1 : t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y ≤
        c * G.harmQ p w * Real.exp (-(2 * (l : ℝ))) :=
      mul_le_mul ht hyl (G.harmQ_nonneg _ _) (by positivity)
    calc Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y))
        ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (c * G.harmQ p w * Real.exp (-(2 * (l : ℝ))))) := by
          gcongr
      _ = 2 * c * G.harmQ p w * (Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ)))) := by
          ring
      _ ≤ 2 * c * G.harmQ p w * Real.exp (-(2 * δ * l)) := by gcongr
      _ = _ := by ring
  have hB' : Real.exp (-(2 * (l : ℝ))) * (2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w') ≤
      (4 * c + 4) * Real.exp (-(2 * δ * l)) * G.harmQ p w := by
    have h1 : G.harmQ (SL2.aSL (-(l : ℝ)) • p) w' ≤
        Real.exp (2 * ((1 - δ) * l)) * (2 * G.harmQ p w + 2 * t ^ 2) :=
      hw'l.trans (mul_le_mul hE hw'p hW'0 (Real.exp_pos _).le)
    calc Real.exp (-(2 * (l : ℝ))) * (2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w')
        ≤ Real.exp (-(2 * (l : ℝ))) *
            (2 * (Real.exp (2 * ((1 - δ) * l)) * (2 * G.harmQ p w + 2 * t ^ 2))) := by
          gcongr
      _ = 2 * (Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l))) *
            (2 * G.harmQ p w + 2 * t ^ 2) := by ring
      _ = 2 * Real.exp (-(2 * δ * l)) * (2 * G.harmQ p w + 2 * t ^ 2) := by rw [hexp2]
      _ ≤ 2 * Real.exp (-(2 * δ * l)) * (2 * G.harmQ p w + 2 * (c * G.harmQ p w)) := by
          gcongr
      _ = _ := by ring
  calc Real.exp (-(2 * (l : ℝ))) * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w
      ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y) +
          2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w') := mul_le_mul_of_nonneg_left hsplit hEpos.le
    _ ≤ _ := by nlinarith

end Cover

namespace Cover

variable (G : Cover (g := g) (κ := κ) μ)

/-- (yperp) is a property of the surface: it is invariant under the deck group. -/
theorem yperpEventually_deck (γ : G.Γ) {p : G.Mt} (h : G.YperpEventually p) :
    G.YperpEventually (γ • p) := by
  obtain ⟨C, δ, hδ, hev⟩ := h
  refine ⟨C, δ, hδ, ?_⟩
  filter_upwards [hev] with l hl w hw
  have e : G.ρ γ (G.ρ γ⁻¹ w) = w := by simp
  have hw0 : G.V.Ωf (G.ρ γ⁻¹ w) (G.dev p).2 = 0 := by
    rw [← G.ρ_symp γ, e, ← hw, G.dev_deck]
  have h1 := hl _ hw0
  rw [← G.harmQ_deck γ, ← G.harmQ_deck γ p, e, G.deck_comm] at h1
  exact h1

end Cover

/-- **Lemma 5.6, almost sure form, on the cover** ("Summation gives the simultaneous assertion for
all sufficiently large `l` almost surely", tex 1862–1863): for every measure `ρ` of the class
`Good` (in the paper `ρ_j`) giving full mass to the single-branch locus, `ρ`-almost every `x` has
the property (5.4) eventually at every point `p` of the cover over `x` (`Cover.YperpEventually`,
the condition of the geometric half of Lemma 7.2). Hypotheses as in `ae_eventually_contraction`;
`hrow` (G): "The actual row `y` has harmonic norm one" (tex 1868); `hgood`: "Its multiple-branch
set can be discarded on every limit considered here" (tex 1008–1012). -/
theorem StratumInputs.ae_yperpEventually (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (Good : Measure (unitAreaLocus A) → Prop)
    (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hmom : ∀ ρ, Good ρ → ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂ρ ≤ M)
    (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) (hnorm : SI.G.relCocycle.NormRates Good Λ)
    (hΛ0 : Λ 0 < 1) (hΛ1 : Λ 1 < 1) (hdr : 1 ≤ SI.G.V.N - 2 + SI.G.V.r)
    (hrow : ∀ q : SI.G.Mt, SI.G.harmQ q (SI.G.dev q).2 ≤ 1)
    (ρ : Measure (unitAreaLocus A)) (hρ : Good ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ SI.G.good) :
    ∀ᵐ x ∂ρ, ∀ p : SI.G.Mt, SI.G.pr p = x → SI.G.YperpEventually p := by
  obtain ⟨δ, -, -, hδ, -, -, hae⟩ := SI.ae_eventually_contraction hg hκ Good hGood_prob hGood_map
    hM hmom Λ hΛ hnorm hΛ0 hΛ1 hdr
  filter_upwards [hae ρ hρ, hgood] with x hx hxg p hp
  have hsec : SI.G.YperpEventually (SI.G.sec x) := by
    refine SI.G.yperpEventually_of_contraction hrow hxg (δ := min δ 1) (lt_min hδ one_pos)
      (min_le_right _ _) ?_
    filter_upwards [hx] with l hl
    refine hl.trans (Real.exp_le_exp.2 ?_)
    have := min_le_left δ 1
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  obtain ⟨γ, hγ⟩ := SI.G.fiber (SI.G.sec x) p (by rw [SI.G.pr_sec x hxg.2, hp])
    (by rw [SI.G.pr_sec x hxg.2]; exact hxg.1)
  rw [← hγ]
  exact SI.G.yperpEventually_deck γ hsec

/-- **Arbitrarily late compact returns, almost surely** (proof of Lemma 7.2, tex 2221–2223: "having
arbitrarily late compact returns downstairs.  These conditions hold almost surely"), from the
uniform tightness of the backward push-forwards (Lemma 2.3, "Tightness follows from the height for
the empty locus and properness of the immersion", tex 913–914). -/
theorem ae_lateCompactReturns (ρ : Measure (unitAreaLocus A))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ l : ℕ, ρ {x | SL2.aSL (-(l : ℝ)) • x ∉ K} ≤ ε) :
    ∀ᵐ x ∂ρ, ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∃ᶠ l : ℕ in atTop, SL2.aSL (-(l : ℝ)) • x ∈ K := by
  choose K hK hKε using fun n : ℕ => htight ((n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.2 (by simp))
  rw [ae_iff]
  set S := {x | ¬∃ K : Set (unitAreaLocus A), IsCompact K ∧
    ∃ᶠ l : ℕ in atTop, SL2.aSL (-(l : ℝ)) • x ∈ K}
  have hS : ∀ n : ℕ, ρ S ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    set E : ℕ → Set (unitAreaLocus A) := fun N => ⋂ l ∈ Set.Ici N,
      {x | SL2.aSL (-(l : ℝ)) • x ∉ K n}
    have hsub : S ⊆ ⋃ N, E N := by
      intro x hx
      have hx' : ¬∃ᶠ l : ℕ in atTop, SL2.aSL (-(l : ℝ)) • x ∈ K n := fun h => hx ⟨K n, hK n, h⟩
      rw [Filter.not_frequently, Filter.eventually_atTop] at hx'
      obtain ⟨N, hN⟩ := hx'
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun l hl => hN l hl⟩
    have hmono : Monotone E := by
      intro N N' hNN' x hx
      exact mem_iInter₂.2 fun l hl => mem_iInter₂.1 hx l (le_trans hNN' hl)
    calc ρ S ≤ ρ (⋃ N, E N) := measure_mono hsub
      _ = ⨆ N, ρ (E N) := hmono.measure_iUnion
      _ ≤ (n : ℝ≥0∞)⁻¹ := iSup_le fun N =>
          (measure_mono (iInter₂_subset N (Set.mem_Ici.2 le_rfl))).trans (hKε n N)
  by_contra h0
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
  exact absurd (hS n) (not_le.2 hn)

/-- **Lemma 7.2, almost sure half** (tex 2221–2223): for every `ρ` of the class `Good` that gives
full mass to the single-branch locus and whose push-backs are uniformly tight, almost every point
of the cover over `ρ`-almost every `x` lies on a complete component.  The geometric half (a center
with (5.4) eventually and late compact returns lies on a complete component) is the input
`complete_of` (G); both properties are proved to hold almost surely
(`ae_yperpEventually`, `ae_lateCompactReturns`). -/
theorem StratumInputs.ae_complete (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (Good : Measure (unitAreaLocus A) → Prop)
    (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → ∀ s : ℕ, Good (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hmom : ∀ ρ, Good ρ → ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂ρ ≤ M)
    (Λ : ℕ → ℝ) (hΛ : ∀ b, 0 ≤ Λ b) (hnorm : SI.G.relCocycle.NormRates Good Λ)
    (hΛ0 : Λ 0 < 1) (hΛ1 : Λ 1 < 1) (hdr : 1 ≤ SI.G.V.N - 2 + SI.G.V.r)
    (hrow : ∀ q : SI.G.Mt, SI.G.harmQ q (SI.G.dev q).2 ≤ 1)
    (ρ : Measure (unitAreaLocus A)) (hρ : Good ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ SI.G.good)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ l : ℕ, ρ {x | SL2.aSL (-(l : ℝ)) • x ∉ K} ≤ ε) :
    ∀ᵐ x ∂ρ, ∀ p : SI.G.Mt, SI.G.pr p = x → SI.G.comp p ∈ SI.G.completeC := by
  filter_upwards [SI.ae_yperpEventually hg hκ Good hGood_prob hGood_map hM hmom Λ hΛ hnorm hΛ0
    hΛ1 hdr hrow ρ hρ hgood, ae_lateCompactReturns ρ htight] with x hy hl p hp
  refine SI.complete_of p (hy p hp) ?_
  obtain ⟨K, hK, hfr⟩ := hl
  exact ⟨K, hK, by rw [hp]; exact hfr⟩

end Thm18

end RationalBilliards
