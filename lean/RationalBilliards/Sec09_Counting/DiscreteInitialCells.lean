/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FineCells
import RationalBilliards.Sec09_Counting.DiscreteGrid

/-!
# The initial cells of the discrete stage

Paper, tex 3943–3947: "For the first retained visit send the initial cells outright … This costs
the same linear rate, plus a fixed parameter cost once".

Here the number of the initial outcomes of a visit is counted.

* `GridLow.card_msg_le`: the messages at a visit `l`: the matching integer has `O(1 + l)` values,
  the finite part boundedly many, the cells of the plane `O(e^{2l})` in each coordinate;
* `GridLow.card_init_le`: an initial outcome is a message and a first matrix;
* (in `Sec09_Counting/DepthSizeFirstMatrices.lean`) `exists_depth_le`: `-c (1 + l) ≤ W_l ≤ 2 l + c`
  at the retained visits,
  from Forni's bound
  (`Cover.eucl_balCocycle_le`): the finest mesh of a visit is at least `e^{-2l}` up to a constant.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat12Disc

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 ExperimentCore DiscreteAssembly StratumDisc
  StageIncV3 ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p} {K : DiscreteConstants} {p₀ : ℝ}
  {S : Skeleton K p₀} {h : ℕ} {C : CodeIn P} {Kp : ℕ} {u : S.Msg → ℤ × (C.Cell × ℕ)}
  {cW : ℝ}

/-- the entries of an orthogonal projector are bounded by one -/
theorem abs_projCoord_le_one {d : ℕ} (Pl : Submodule ℝ (Fin d → ℝ)) (i : Fin (d * d)) :
    |projCoord rfl Pl i| ≤ 1 := by
  unfold projCoord
  simp only
  refine (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ _).trans ?_)
  refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
  simp

/-- the integers in a symmetric interval -/
lemma card_Icc_floor_le {M : ℝ} (hM : 0 ≤ M) :
    ((Finset.Icc ⌊-M⌋ ⌊M⌋).card : ℝ) ≤ 2 * M + 2 := by
  rw [Int.card_Icc]
  have h3 : (⌊-M⌋ : ℝ) > -M - 1 := Int.sub_one_lt_floor _
  have h4 : (⌊M⌋ : ℝ) ≤ M := Int.floor_le _
  have h6 : ((⌊M⌋ + 1 - ⌊-M⌋).toNat : ℝ) = (⌊M⌋ : ℝ) + 1 - ⌊-M⌋ := by
    have : ((⌊M⌋ + 1 - ⌊-M⌋).toNat : ℤ) = ⌊M⌋ + 1 - ⌊-M⌋ :=
      Int.toNat_of_nonneg (by linarith [Int.floor_le_floor (show -M ≤ M by linarith)])
    exact_mod_cast this
  rw [h6]; linarith

/-- the constant of the number of messages at a visit -/
noncomputable def GridLow.Cmsg (L : GridLow S h C Kp u) (cU R : ℝ) : ℝ :=
  (2 * cU + 2) * L.Nk * (2 * R + 2) ^ L.n

open Classical in
/-- **the number of messages at a visit** (tex 3943–3947: "send the initial cells outright") -/
theorem GridLow.card_msg_le (L : GridLow S h C Kp u) (F : GridFacts S C Kp u cW)
    (hu : Function.Injective u) {cU R : ℝ} (hcU : 0 ≤ cU) (hR : 0 ≤ R)
    (hm : ∀ N l ω, ω ∈ S.Ret N l → |((u (S.msg N l ω)).1 : ℝ)| ≤ cU * (1 + l))
    (hz : ∀ N l ω, ω ∈ S.Ret N l → ∀ i, |L.z (u (S.msg N l ω)) i| ≤ R * Real.exp (2 * l))
    (N l : ℕ) (T : Finset S.X) (hT : ∀ ω ∈ T, ω ∈ S.Ret N l) :
    ((T.image fun ω => S.msg N l ω).card : ℝ) ≤
      L.Cmsg cU R * (1 + l) * Real.exp ((2 * L.n) * l) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set B : ℝ := cU * (1 + l) with hB
  have hB0 : 0 ≤ B := by positivity
  set M : ℝ := R * Real.exp (2 * l) with hM
  have hM0 : 0 ≤ M := by positivity
  set Fin₂ := ((Finset.range L.Np ×ˢ (Finset.univ.image fun f : Fin p → Fin (⌈1 / C.δ⌉.toNat + 1) =>
    fun k => ((f k : ℕ) : ℤ)) ×ˢ Finset.range (Kp + 1) ×ˢ Finset.Icc (-1 : ℤ) 1 ×ˢ
      Finset.range 2) ×ˢ Finset.range L.nk) with hF2
  have hF2c : Fin₂.card ≤ L.Nk := by
    rw [hF2]
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc]
    have h1 : (Finset.univ.image fun f : Fin p → Fin (⌈1 / C.δ⌉.toNat + 1) =>
        fun k => ((f k : ℕ) : ℤ)).card ≤ Fintype.card (Fin p → Fin (⌈1 / C.δ⌉.toNat + 1)) :=
      Finset.card_image_le
    unfold GridLow.Nk
    calc _ ≤ L.Np * (Fintype.card (Fin p → Fin (⌈1 / C.δ⌉.toNat + 1)) *
          ((Kp + 1) * ((1 + 1 - (-1 : ℤ)).toNat * 2))) * L.nk := by gcongr
      _ = _ := by
          rw [show (1 + 1 - (-1 : ℤ)).toNat = 3 from rfl]; ring
  set Q : Finset (Fin L.n → ℤ) := Fintype.piFinset fun _ => Finset.Icc ⌊-M⌋ ⌊M⌋ with hQ
  have h1 : (T.image fun ω => S.msg N l ω).card ≤
      (Finset.Icc ⌊-B⌋ ⌊B⌋ ×ˢ Fin₂ ×ˢ Q).card := by
    refine Finset.card_le_card_of_injOn
      (fun c => ((u c).1, ((key0 C Kp (u c)).2, L.kc (u c)), bin 1 (L.z (u c)))) ?_ ?_
    · intro c hc
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hc
      have h2 := abs_le.1 (hm N l ω (hT ω hω))
      refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h2.2⟩,
        Finset.mem_product.2 ⟨L.key_mem F (hT ω hω), Fintype.mem_piFinset.2 fun i => ?_⟩⟩
      · have h3 : (⌊-B⌋ : ℝ) ≤ (u (S.msg N l ω)).1 := (Int.floor_le _).trans h2.1
        exact_mod_cast h3
      · have h3 := abs_le.1 (hz N l ω (hT ω hω) i)
        show ⌊L.z (u (S.msg N l ω)) i / 1⌋ ∈ _
        rw [div_one]
        exact Finset.mem_Icc.2 ⟨Int.floor_le_floor h3.1, Int.floor_le_floor h3.2⟩
    · intro c _ c' _ he
      have h2 := Prod.ext_iff.1 he
      have h3 := Prod.ext_iff.1 h2.2
      have h4 := Prod.ext_iff.1 h3.1
      exact hu (L.hcode _ _ (Prod.ext h2.1 h4.1) h4.2 h3.2)
  have h3 : (Q.card : ℝ) ≤ ((2 * R + 2) * Real.exp (2 * l)) ^ L.n := by
    rw [hQ, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((card_Icc_floor_le hM0).trans ?_) _
    have h8 : (1 : ℝ) ≤ Real.exp (2 * l) := Real.one_le_exp (by positivity)
    rw [hM]; linarith
  have h4 : ((Finset.Icc ⌊-B⌋ ⌊B⌋).card : ℝ) ≤ (2 * cU + 2) * (1 + l) :=
    (card_Icc_floor_le hB0).trans (by rw [hB]; linarith)
  have h5 : (Fin₂.card : ℝ) ≤ L.Nk := by exact_mod_cast hF2c
  rw [Finset.card_product, Finset.card_product] at h1
  calc ((T.image fun ω => S.msg N l ω).card : ℝ)
      ≤ ((Finset.Icc ⌊-B⌋ ⌊B⌋).card : ℝ) * ((Fin₂.card : ℝ) * (Q.card : ℝ)) := by exact_mod_cast h1
    _ ≤ ((2 * cU + 2) * (1 + l)) * (L.Nk * ((2 * R + 2) * Real.exp (2 * l)) ^ L.n) := by gcongr
    _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul, Cmsg,
          show (L.n : ℝ) * (2 * l) = 2 * L.n * l by ring]; ring

open Classical in
/-- **the number of the objects at a first visit** (tex 3943–3947) from the number of first
matrices -/
theorem GridLow.card_init_le (L : GridLow S h C Kp u) (F : GridFacts S C Kp u cW)
    (hu : Function.Injective u) {cU R Cm b : ℝ} (hcU : 0 ≤ cU) (hR : 0 ≤ R) (hCm : 0 ≤ Cm)
    (hm : ∀ N l ω, ω ∈ S.Ret N l → |((u (S.msg N l ω)).1 : ℝ)| ≤ cU * (1 + l))
    (hz : ∀ N l ω, ω ∈ S.Ret N l → ∀ i, |L.z (u (S.msg N l ω)) i| ≤ R * Real.exp (2 * l))
    (hO : ∀ o o' : S.O, S.mat o = S.mat o' → S.msgOf o = S.msgOf o' → o = o')
    (hmat : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
      ((T.image fun ω => S.mat (S.init N l ω)).card : ℝ) ≤ Cm * Real.exp (b * l))
    (N l : ℕ) (T : Finset S.X) (hT : ∀ ω ∈ T, ω ∈ S.Ret N l) :
    ((T.image fun ω => S.init N l ω).card : ℝ) ≤
      (Cm * L.Cmsg cU R) * (1 + l) * Real.exp ((2 * L.n + b) * l) := by
  have h1 : (T.image fun ω => S.init N l ω).card ≤ ((T.image fun ω => S.mat (S.init N l ω)) ×ˢ
      (T.image fun ω => S.msg N l ω)).card := by
    refine Finset.card_le_card_of_injOn (fun o => (S.mat o, S.msgOf o)) ?_ ?_
    · intro o ho
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 ho
      refine Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hω, ?_⟩
      show S.msgOf (S.init N l ω) ∈ _
      rw [← S.hmsg_init N l ω (hT ω hω)]
      exact Finset.mem_image_of_mem _ hω
    · intro o _ o' _ he
      have he' := Prod.ext_iff.1 he
      exact hO o o' he'.1 he'.2
  rw [Finset.card_product] at h1
  calc ((T.image fun ω => S.init N l ω).card : ℝ)
      ≤ ((T.image fun ω => S.mat (S.init N l ω)).card : ℝ) *
          ((T.image fun ω => S.msg N l ω).card : ℝ) := by exact_mod_cast h1
    _ ≤ (Cm * Real.exp (b * l)) * (L.Cmsg cU R * (1 + l) * Real.exp ((2 * L.n) * l)) :=
        mul_le_mul (hmat N l T hT) (L.card_msg_le F hu hcU hR hm hz N l T hT) (Nat.cast_nonneg _)
          (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring

/-- **the coordinates of the cells at a visit**: `|z| ≪ e^{2l}`, as the mesh of the visit is
`≫ e^{-2l}` and the entries of a projector are at most `1` -/
theorem PlaneCode.abs_z_le {hd : K.d = G.V.dV} {q : Bool} {Ret : ℕ → ℕ → Set (unitAreaLocus A)}
    {mt : ℕ → ℕ → unitAreaLocus A → ℤ} {n : ℕ} {z : ℕ → ℕ → unitAreaLocus A → Fin n → ℝ}
    (Pc : PlaneCode hd C q Ret mt z) {cU : ℝ}
    {N l : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ Ret N l) (hm : (mt N l ω : ℝ) ≤ 2 * l + cU)
    (i : Fin n) :
    |z N l ω i| ≤ (1 + Real.exp cU / C.c + 1 / C.cr) * Real.exp (2 * l) := by
  have hE : (1 : ℝ) ≤ Real.exp (2 * l) := Real.one_le_exp (by positivity)
  have hc := C.hc
  have hcr := C.hcr
  have key : ∀ (s x y : ℝ), 0 < s → |y * (Pc.Cz * s) - x| ≤ Pc.Cz * s → |x| ≤ 1 →
      |y| ≤ 1 + 1 / s := by
    intro s x y hs h1 h2
    have hC := Pc.hCz
    have h3 : 0 < Pc.Cz * s := by positivity
    have h4 : |y| * (Pc.Cz * s) ≤ Pc.Cz * s + 1 := by
      rw [← abs_of_pos h3, ← abs_mul, abs_of_pos h3]
      have := abs_sub_abs_le_abs_sub (y * (Pc.Cz * s)) x
      linarith
    have h5 : |y| ≤ 1 + 1 / (Pc.Cz * s) := by
      rw [← mul_le_mul_iff_left₀ h3, add_mul, one_mul, div_mul_cancel₀ _ h3.ne']
      exact h4
    refine h5.trans (add_le_add le_rfl (one_div_le_one_div_of_le hs ?_))
    exact le_mul_of_one_le_left hs.le hC
  have hA : 1 / sideA C (mt N l ω) ≤ Real.exp cU / C.c * Real.exp (2 * l) := by
    rw [sideA, Real.exp_neg, ← div_eq_mul_inv, one_div_div, div_mul_eq_mul_div, ← Real.exp_add]
    gcongr
    linarith
  have hF : 1 / sideF C q (mt N l ω) l ≤ (Real.exp cU / C.c + 1 / C.cr) * Real.exp (2 * l) := by
    unfold sideF
    split_ifs
    · rw [Real.exp_neg, ← div_eq_mul_inv, one_div_div, add_mul]
      have h1 : Real.exp (l : ℝ) ≤ Real.exp (2 * l) :=
        Real.exp_le_exp.2 (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
      have h2 : Real.exp (l : ℝ) / C.cr ≤ 1 / C.cr * Real.exp (2 * l) := by
        rw [one_div_mul_eq_div]; gcongr
      have h3 : 0 ≤ Real.exp cU / C.c * Real.exp (2 * l) := by positivity
      linarith
    · refine hA.trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
  have hFp : 0 < sideF C q (mt N l ω) l := by
    unfold sideF; split_ifs
    · positivity
    · exact sideA_pos C _
  have h9 : 0 ≤ 1 / C.cr * Real.exp (2 * l) := by positivity
  rcases Pc.hcov i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩
  · refine (key _ _ _ hFp (Pc.hz₁ N l ω hω i₁) (abs_projCoord_le_one _ _)).trans ?_
    rw [add_assoc, add_mul, one_mul]
    exact add_le_add hE hF
  · refine (key _ _ _ (sideA_pos C _) (Pc.hz₂ N l ω hω i₂) (abs_projCoord_le_one _ _)).trans ?_
    rw [add_assoc, add_mul, one_mul, add_mul]
    linarith

open Classical in
/-- **What is used of the visits for the initial cells** (proved: `Sat14Disc.initBd`): the depth of
a
retained visit `l` is at most `2 l + c` and has linear size, and the first matrices of the visit are
at most `C e^{2 d l}` in number -/
def InitBd (P : PlaqueAtlas G Wf p) (Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (H : ℕ → Set (unitAreaLocus
    A))
    (Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (W : ℕ → unitAreaLocus A → ℝ) : Prop :=
  ∃ cU Cm : ℝ, 0 ≤ cU ∧ 0 ≤ Cm ∧
    (∀ l ω, ω ∈ H l → PlaqueAtlasT.earlyPt P l ω ∈ Kc →
      |W l ω| ≤ cU * (1 + l) ∧ W l ω ≤ 2 * l + cU) ∧
    ∀ (l : ℕ) (T : Finset (unitAreaLocus A)),
      (∀ ω ∈ T, PlaqueAtlasT.earlyPt P l ω ∈ PlaqueAtlasT.hitReg P l ∧
        PlaqueAtlasT.earlyPt P l ω ∈ Kc ∧ PlaqueAtlasT.earlyPt P l ω ∈ Rg) →
      ((T.image fun ω => StageCodingV3.flatOf G (StageCodingV3.γret G l ω)⁻¹).card : ℝ) ≤
        Cm * Real.exp (2 * G.V.dV * l)

end Sat12Disc
end RationalBilliards
