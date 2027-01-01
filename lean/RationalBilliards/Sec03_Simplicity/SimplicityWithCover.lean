/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.HorocycleArcs
import RationalBilliards.Lyapunov.CocycleInCover
import RationalBilliards.Sec03_Simplicity.QuotientCocycle

/-!
# Theorem 1.11 for a measure with a marked cover

The cocycle on `B` with its backward and forward growth flags has the properties of Section 3.2 for
every exponent `0 < λ < 1` (`nonempty_simplicityData`, tex 1146–1191), so `simpleSpectrum_of_cover`
is Theorem 1.11 (tex 499–505) for `μ` with a marked cover, from the multiplicative ergodic theorem.
-/

open MeasureTheory Set Filter Matrix Topology Module
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat7

open Dynamics Moduli Ruelle79 Thm18

/-- the Euclidean norm of `Ruelle79` (there is a second `eucl` in the project) -/
local notation "eucl" => Ruelle79.eucl

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-! ### The backward flag -/

section Back

variable {p k : ℕ}

/-- the backward frame: the forward frame at the rotated point, carried back by the rotation -/
noncomputable def bk (Φ : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ)
    (x : unitAreaLocus A) : Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ :=
  (G.balCocycle rq x)ᵀ * Φ (rq • x)

lemma rq_orth (x : unitAreaLocus A) : (G.balCocycle rq x)ᵀ * G.balCocycle rq x = 1 :=
  balCocycle_rot_orth _ x

lemma rq_orth' (x : unitAreaLocus A) : G.balCocycle rq x * (G.balCocycle rq x)ᵀ = 1 :=
  mul_eq_one_comm.1 (rq_orth x)

variable {Φ : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin p ⊕ Fin k) ℝ}

lemma bk_orth (horth : ∀ x, (Φ x)ᵀ * Φ x = 1) (x : unitAreaLocus A) :
    (bk Φ x)ᵀ * bk Φ x = 1 := by
  rw [bk, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (G.balCocycle rq x), rq_orth', Matrix.one_mul, horth]

lemma bk_iso (hiso : ∀ x, Isotropic G.V.Jb (Φ x)) (x : unitAreaLocus A) :
    Isotropic G.V.Jb (bk Φ x) := by
  have h1 : G.balCocycle rq x * G.V.Jb * (G.balCocycle rq x)ᵀ = G.V.Jb := by
    calc G.balCocycle rq x * G.V.Jb * (G.balCocycle rq x)ᵀ
        = G.balCocycle rq x * ((G.balCocycle rq x)ᵀ * G.V.Jb * G.balCocycle rq x) *
            (G.balCocycle rq x)ᵀ := by rw [G.balCocycle_symp]
      _ = (G.balCocycle rq x * (G.balCocycle rq x)ᵀ) * G.V.Jb *
            (G.balCocycle rq x * (G.balCocycle rq x)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = G.V.Jb := by rw [rq_orth', Matrix.one_mul, Matrix.mul_one]
  show (bk Φ x)ᵀ * G.V.Jb * bk Φ x = 0
  have h2 : (Φ (rq • x))ᵀ * G.V.Jb * Φ (rq • x) = 0 := hiso _
  calc (bk Φ x)ᵀ * G.V.Jb * bk Φ x = (Φ (rq • x))ᵀ *
        (G.balCocycle rq x * G.V.Jb * (G.balCocycle rq x)ᵀ) * Φ (rq • x) := by
        rw [bk, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h1, h2]

lemma bk_meas (hΦ : Measurable Φ) : Measurable (bk Φ) := by
  have h1 : Measurable fun x : unitAreaLocus A => rq • x := (continuous_const_smul rq).measurable
  exact measurable_matrix_mul (measurable_matrix_transpose (G.measurable_balCocycle rq))
    (hΦ.comp h1)

lemma bk_comm {a b : SL(2, ℝ)} (hab : rq * a = b * rq) (x : unitAreaLocus A) :
    G.balCocycle a x * (G.balCocycle rq x)ᵀ =
      (G.balCocycle rq (a • x))ᵀ * G.balCocycle b (rq • x) := by
  have h1 : G.balCocycle rq (a • x) * G.balCocycle a x =
      G.balCocycle b (rq • x) * G.balCocycle rq x := by
    rw [← G.balCocycle_mul, ← G.balCocycle_mul, hab]
  calc G.balCocycle a x * (G.balCocycle rq x)ᵀ
      = (G.balCocycle rq (a • x))ᵀ * (G.balCocycle rq (a • x) * G.balCocycle a x) *
          (G.balCocycle rq x)ᵀ := by
        rw [← Matrix.mul_assoc, rq_orth, Matrix.one_mul]
    _ = _ := by
        rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, rq_orth', Matrix.mul_one]

lemma bk_mul {a b : SL(2, ℝ)} (hab : rq * a = b * rq) (x : unitAreaLocus A) :
    G.balCocycle a x * bk Φ x =
      (G.balCocycle rq (a • x))ᵀ * (G.balCocycle b (rq • x) * Φ (rq • x)) := by
  rw [bk, ← Matrix.mul_assoc, bk_comm hab, Matrix.mul_assoc]

lemma rq_smul {a b : SL(2, ℝ)} (hab : rq * a = b * rq) (x : unitAreaLocus A) :
    b • rq • x = rq • a • x := by rw [smul_smul, smul_smul, hab]

lemma qCoc_orth {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {Φx Φy : Matrix (Fin d) (Fin p ⊕ Fin k) ℝ} (hy : Φyᵀ * Φy = 1) :
    qCoc M Φx Φy = (Φyᵀ * (M * Φx)).toBlocks₂₂ := by
  rw [qCoc, hy, inv_one, Matrix.one_mul, Matrix.mul_assoc]

/-- the quotient cocycle of the backward flag is that of the forward flag at the rotated point -/
lemma bk_qCoc (horth : ∀ x, (Φ x)ᵀ * Φ x = 1) {a b : SL(2, ℝ)} (hab : rq * a = b * rq)
    (x : unitAreaLocus A) : qCoc (G.balCocycle a x) (bk Φ x) (bk Φ (a • x)) =
      qCoc (G.balCocycle b (rq • x)) (Φ (rq • x)) (Φ (b • rq • x)) := by
  rw [qCoc_orth (bk_orth horth _), qCoc_orth (horth _), bk_mul hab, rq_smul hab]
  congr 1
  conv_lhs => rw [bk]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (G.balCocycle rq (a • x)), rq_orth', Matrix.one_mul]

lemma eucl_uSL_le {s : ℝ} (hs : |s| ≤ 4) (x : unitAreaLocus A) (v : Fin (G.V.N - 2) → ℝ) :
    eucl (G.balCocycle (SL2.uSL s) x *ᵥ v) ≤ 9 * eucl v := by
  have h1 : eucl (G.balCocycle rq (SL2.uSL s • x) *ᵥ (G.balCocycle (SL2.uSL s) x *ᵥ v)) =
      eucl (G.balCocycle (SL2.uSL s) x *ᵥ v) := eucl_rot _ _ _
  rw [← h1, Matrix.mulVec_mulVec, ← G.balCocycle_mul, rq_uSL, G.balCocycle_mul,
    ← Matrix.mulVec_mulVec]
  refine (G.eucl_balCocycle_ubarSL_le (by rwa [abs_neg]) _ _).trans (le_of_eq ?_)
  congr 1
  exact eucl_rot _ _ _

variable {cH cL : ℝ}
  (hΦ : ∀ x ∈ flagSet G cH cL p k, IsFlagFrame (Φ x) (slowSub G cH x) (slowSub G cL x))
include hΦ

lemma bk_frame {a b : SL(2, ℝ)} (hab : rq * a = b * rq) (hb : b.1 0 1 = 0)
    {x : unitAreaLocus A} (hx : rq • x ∈ flagSet G cH cL p k) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin p) (Fin p) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      G.balCocycle a x * bk Φ x = bk Φ (a • x) * frameChange gh y gl := by
  obtain ⟨gh, y, gl, h1, h2, h3⟩ := frame_lower hΦ hb hx
  refine ⟨gh, y, gl, h1, h2, ?_⟩
  rw [bk_mul hab, h3, rq_smul hab, bk, Matrix.mul_assoc]

lemma exists_bk_H {x : unitAreaLocus A} (hx : rq • x ∈ flagSet G cH cL p k)
    {u : Fin (G.V.N - 2) → ℝ} (hu : u ∈ bslowSub G cH x) : ∃ c, u = bk Φ x *ᵥ Sum.elim c 0 := by
  have h1 := mem_bslowSub.1 hu
  rw [← (hΦ _ hx).spanH] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [Matrix.mulVecLin_apply, LabelGenFlags.submatrix_inl_mulVec] at hc
  rw [bk, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec, rq_orth, Matrix.one_mulVec]

lemma exists_bk_L {x : unitAreaLocus A} (hx : rq • x ∈ flagSet G cH cL p k)
    {u : Fin (G.V.N - 2) → ℝ} (hu : u ∈ bslowSub G cL x) : ∃ c, u = bk Φ x *ᵥ c := by
  have h1 := mem_bslowSub.1 hu
  rw [← (hΦ _ hx).spanL] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [Matrix.mulVecLin_apply] at hc
  rw [bk, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec, rq_orth, Matrix.one_mulVec]

end Back

/-- a vector orthogonal to the columns used is orthogonal to the combination -/
lemma mulVec_dot_eq_zero {d : ℕ} {ι : Type*} [Fintype ι] {M : Matrix (Fin d) ι ℝ} {c : ι → ℝ}
    {w : Fin d → ℝ} (h : ∀ s, c s = 0 ∨ M.col s ⬝ᵥ w = 0) : (M *ᵥ c) ⬝ᵥ w = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, dotProduct]
  refine Finset.sum_eq_zero fun s _ => ?_
  have e : (Mᵀ *ᵥ w) s = M.col s ⬝ᵥ w := rfl
  rw [e]
  rcases h s with h | h <;> rw [h]
  · rw [zero_mul]
  · rw [mul_zero]

/-- **`SimplicityData` for the cocycle on `B`** (tex 1146–1191), from the growth flags at
thresholds `-lam ∓ δ` when almost every point is regular for `lam`. -/
theorem nonempty_simplicityData (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    {lam δ : ℝ} (hδ : 0 < δ) (hlam : 2 * δ < lam) {p k : ℕ} (hk : 0 < k)
    (hdim : ∀ᵐ x ∂μ, x ∈ flagSet G (-lam - δ) (-lam + δ) p k)
    (hreg : ∀ᵐ x ∂μ, RegularAt G lam δ x)
    (hull : HullSymplectic μ G.V.Jb G.balCocycle p k) :
    Nonempty (SimplicityData (unitAreaLocus A) (G.V.N - 2) p k) := by
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  have hinv : ∀ h : SL(2, ℝ), MeasurePreserving (fun x : unitAreaLocus A => h • x) μ μ :=
    fun h => ⟨(continuous_const_smul h).measurable,
      Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ h⟩
  obtain ⟨Φ, hΦm, horth, hiso, hΦ⟩ := exists_flagFrame (G := G) (cH := -lam - δ) (cL := -lam + δ)
    (by linarith) (by linarith) p k hdim.exists
  have hrq : ∀ᵐ x ∂μ, rq • x ∈ flagSet G (-lam - δ) (-lam + δ) p k :=
    (hinv rq).quasiMeasurePreserving.ae hdim
  have hregrq : ∀ᵐ x ∂μ, RegularAt G lam δ (rq • x) :=
    (hinv rq).quasiMeasurePreserving.ae hreg
  have hD := measurableSet_flagSet (G := G) (-lam - δ) (-lam + δ) p k
  have hrqm : Measurable fun x : unitAreaLocus A => rq • x := (continuous_const_smul rq).measurable
  have ha : ∀ t : ℝ, (SL2.aSL t).1 0 1 = 0 := fun t => by simp [SL2.aSL, SL2.a]
  have hub : ∀ s : ℝ, (SL2.ubarSL s).1 0 1 = 0 := fun s => by simp [SL2.ubarSL, SL2.ubar]
  have hneg : (-1 : SL(2, ℝ)).1 0 1 = 0 := by simp
  have ea : ∀ t : ℝ, rq * SL2.aSL t = SL2.aSL (-t) * rq := fun t => by
    rw [rq_aSL, neg_neg]
  have en : rq * (-1 : SL(2, ℝ)) = -1 * rq := (SL2.neg_one_mul_comm _).symm
  have hjoint := Sat6.measurable_balCocycle_joint G
  refine ⟨{
    μ := μ
    prob := hprob
    pres := hinv
    meas_a := ((SL2.continuous_aSL.comp continuous_fst).smul continuous_snd).measurable
    meas_u := ((SL2.continuous_uSL.comp continuous_fst).smul continuous_snd).measurable
    meas_ubar := ((SL2.continuous_ubarSL.comp continuous_fst).smul continuous_snd).measurable
    J := G.V.Jb
    J_anti := G.V.Jb_anti
    J_det := Matrix.isUnit_det_of_left_inverse G.V.Jb_orth
    A := G.balCocycle
    A_one := G.balCocycle_one
    A_mul := G.balCocycle_mul
    A_symp := G.balCocycle_symp
    A_meas_a := hjoint.comp
      ((SL2.continuous_aSL.measurable.comp measurable_fst).prodMk measurable_snd)
    A_meas_u := hjoint.comp
      ((SL2.continuous_uSL.measurable.comp measurable_fst).prodMk measurable_snd)
    A_meas_ubar := hjoint.comp
      ((SL2.continuous_ubarSL.measurable.comp measurable_fst).prodMk measurable_snd)
    A_meas_neg := G.measurable_balCocycle _
    Φ := bk Φ
    Φ' := Φ
    Φ_meas := bk_meas hΦm
    Φ'_meas := hΦm
    Φ_iso := bk_iso hiso
    Φ'_iso := hiso
    Φ_inj := fun x => injective_of_orth (bk_orth horth x)
    Φ'_inj := fun x => injective_of_orth (horth x)
    reg := {x | rq • x ∈ flagSet G (-lam - δ) (-lam + δ) p k}
    reg_meas := hrqm hD
    reg_ae := hrq
    reg_a := fun t x hx => by
      show rq • SL2.aSL t • x ∈ flagSet G (-lam - δ) (-lam + δ) p k
      rw [← rq_smul (ea t)]; exact smul_mem_flagSet (ha _) hx
    reg_u := fun s x hx => by
      show rq • SL2.uSL s • x ∈ flagSet G (-lam - δ) (-lam + δ) p k
      rw [← rq_smul (rq_uSL s)]; exact smul_mem_flagSet (hub _) hx
    reg_neg := fun x hx => by
      show rq • (-1 : SL(2, ℝ)) • x ∈ flagSet G (-lam - δ) (-lam + δ) p k
      rw [← rq_smul en]; exact smul_mem_flagSet hneg hx
    reg' := flagSet G (-lam - δ) (-lam + δ) p k
    reg'_meas := hD
    reg'_ae := hdim
    reg'_a := fun t x hx => smul_mem_flagSet (ha _) hx
    reg'_ubar := fun s x hx => smul_mem_flagSet (hub _) hx
    reg'_neg := fun x hx => smul_mem_flagSet hneg hx
    Φ_a := fun t x hx => bk_frame hΦ (ea t) (ha _) hx
    Φ_u := fun s x hx => bk_frame hΦ (rq_uSL s) (hub _) hx
    Φ_neg := fun x hx => bk_frame hΦ en hneg hx
    Φ'_a := fun t x hx => frame_lower hΦ (ha _) hx
    Φ'_ubar := fun s x hx => frame_lower hΦ (hub _) hx
    Φ'_neg := fun x hx => frame_lower hΦ hneg hx
    transverse := ?_
    D_u_bdd := ?_
    D_a_sub := ?_
    D'_ubar_bdd := ?_
    D'_a_sub := ?_
    hull := hull }⟩
  · -- transversality
    filter_upwards [hdim, hrq, hreg] with x hx hx' hr
    refine blocks_isUnit (fun c hc => ?_) (fun c hc => ?_)
    · have hv : Φ x *ᵥ Sum.elim c 0 ∈ slowSub G (-lam - δ) x := by
        rw [← (hΦ x hx).spanH, ← LabelGenFlags.submatrix_inl_mulVec]; exact ⟨c, rfl⟩
      have h0 : Φ x *ᵥ Sum.elim c 0 = 0 := eq_zero_of_form hr.transH
        (fun w hw => form_eq_zero_of_slow (by linarith) hw hv) (fun w hw => by
          obtain ⟨c', rfl⟩ := exists_bk_H hΦ hx' hw
          refine mulVec_dot_eq_zero fun s => ?_
          rcases s with i | i
          · exact Or.inr (hc i)
          · exact Or.inl rfl)
      have h1 := injective_of_orth (horth x) (h0.trans (Matrix.mulVec_zero _).symm)
      funext i
      exact congrFun h1 (Sum.inl i)
    · have hv : Φ x *ᵥ c ∈ slowSub G (-lam + δ) x := by
        rw [← (hΦ x hx).spanL]; exact ⟨c, rfl⟩
      have h0 : Φ x *ᵥ c = 0 := eq_zero_of_form hr.transL
        (fun w hw => form_eq_zero_of_slow (by linarith) hw hv) (fun w hw => by
          obtain ⟨c', rfl⟩ := exists_bk_L hΦ hx' hw
          exact mulVec_dot_eq_zero fun s => Or.inr (hc s))
      exact injective_of_orth (horth x) (h0.trans (Matrix.mulVec_zero _).symm)
  · refine ⟨((k : ℝ) * (k * 9)) * (k * (k * 9)), fun s hs x _ => ?_⟩
    have hu : ∀ {s : ℝ}, |s| ≤ 4 → ∀ y z : unitAreaLocus A,
        absSum (qCoc (G.balCocycle (SL2.uSL s) y) (bk Φ y) (bk Φ z)) ≤ (k : ℝ) * (k * 9) := by
      intro s hs y z
      refine absSum_le_of_entry fun i j => ?_
      rw [qCoc_apply (bk_orth horth _)]
      refine (SpecBridge.abs_dot_le_eucl _ _).trans ?_
      rw [eucl_col_of_orth (bk_orth horth _), one_mul]
      refine (eucl_uSL_le hs y _).trans ?_
      rw [eucl_col_of_orth (bk_orth horth _), mul_one]
    have hs4 : |s| ≤ 4 := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    exact mul_le_mul (hu hs4 _ _) (hu (by rwa [abs_neg]) _ _) (absSum_nonneg _) (by positivity)
  · filter_upwards [hrq, hregrq] with x hx hr
    refine (quot_subexp hΦ hk hx hr).congr fun j => ?_
    rw [bk_qCoc horth (ea (tj j))]
  · refine ⟨((k : ℝ) * (k * 9)) * (k * (k * 9)), fun s hs x _ => ?_⟩
    have hs4 : |s| ≤ 4 := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    exact mul_le_mul (quot_bounded horth hs4 _ _) (quot_bounded horth (by rwa [abs_neg]) _ _)
      (absSum_nonneg _) (by positivity)
  · filter_upwards [hdim, hreg] with x hx hr
    exact quot_subexp hΦ hk hx hr

/-! ### Theorem 1.11 -/

/-- **The data of Section 3.2 exist for every exponent on `B`** (tex 1146–1191). -/
theorem exists_simplicityData (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (G : Cover (g := g) (κ := κ) μ)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (hc : G.ChartComparison Sp)
    (hull : ∀ m' k : ℕ, HullSymplectic μ G.V.Jb G.balCocycle m' k)
    (i : Fin Sp.p) (h0 : 0 < Sp.χ i) (h1 : Sp.χ i < 1) :
    ∃ N m' : ℕ, Nonempty (SimplicityData (unitAreaLocus A) N m' (Sp.k i)) := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨DB⟩ := G.nonempty_metData hMET hμ
  have hspec := ae_balanced_spectrum hMET hμ G Sp hc DB
  have hsymm := KZ.symm_of_met hMET hμ Sp (G.hodgeFrames Sp hc)
  set lam := Sp.χ i with hlam
  -- a gap around `±lam`
  have hgap : ∀ a : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, Sp.χ j ≠ a → 2 * δ ≤ |Sp.χ j - a| := by
    intro a
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : Sp.χ j = a
    · exact Eventually.of_forall fun δ h => absurd hj h
    · have h2 : 0 < |Sp.χ j - a| / 2 := by
        have := abs_pos.2 (sub_ne_zero.2 hj); positivity
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h2)] with δ hδ _
      linarith
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < lam / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos h0))
  have hlt2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 - lam :=
    nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 h1))
  obtain ⟨δ, hδ, hg1, hg2, hδ1, hδ2⟩ :=
    (hpos.and ((hgap lam).and ((hgap (-lam)).and (hlt1.and hlt2)))).exists
  have hδ0 : 0 < δ := hδ
  have hδlam : 2 * δ < lam := by linarith
  -- every exponent on `B` is an exponent on `𝒱_a`
  have hval : ∀ x, x ∈ DB.Δ → (∀ φ : ℝ → ℝ, ∑ i, (Sp.k i : ℝ) * φ (Sp.χ i) =
      ∑ r ∈ Finset.range (DB.s x), (Module.finrank ℝ (DB.W x r) : ℝ) * φ (DB.lam x r) +
        φ (-1) + φ 1) → ∀ r < DB.s x, ∃ j, Sp.χ j = DB.lam x r := by
    intro x hx hid r hr
    by_contra hno
    push Not at hno
    have h2 := hid fun v => if v = DB.lam x r then 1 else 0
    rw [Finset.sum_eq_zero fun j _ => by simp [hno j]] at h2
    have h3 : (1 : ℝ) ≤ Module.finrank ℝ (DB.W x r) := by
      exact_mod_cast Submodule.one_le_finrank_iff.2 (DB.W_ne_bot hx hr)
    have h4 := Finset.single_le_sum (f := fun r' => (Module.finrank ℝ (DB.W x r') : ℝ) *
      (if DB.lam x r' = DB.lam x r then (1 : ℝ) else 0)) (fun r' _ =>
        mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)) (Finset.mem_range.2 hr)
    simp only [ite_true, mul_one] at h4
    have h5 : ∀ v : ℝ, (0 : ℝ) ≤ if v = DB.lam x r then 1 else 0 := fun v => by
      split_ifs <;> norm_num
    linarith [h5 (-1), h5 1]
  have hreg : ∀ᵐ x ∂μ, RegularAt G lam δ x := by
    filter_upwards [hspec] with x ⟨hx, hid⟩
    refine regularAt_of_metData DB hx hδ0 hδlam (fun r hr => ?_) (fun r hr => ?_)
    · obtain ⟨j, hj⟩ := hval x hx hid r hr
      by_cases hjl : Sp.χ j = lam
      · exact Or.inr (Or.inl (hj ▸ hjl))
      · have h2 := hg1 j hjl
        rw [hj] at h2
        rcases le_abs.1 h2 with h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
    · obtain ⟨j, hj⟩ := hval x hx hid r hr
      by_cases hjl : Sp.χ j = -lam
      · exact Or.inr (Or.inl (hj ▸ hjl))
      · have h2 := hg2 j hjl
        rw [hj] at h2
        rcases le_abs.1 h2 with h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
  -- the dimensions of the growth sets
  let cnt : ℝ → ℝ := fun c => ∑ j, (Sp.k j : ℝ) * if Sp.χ j < c then 1 else 0
  have hdimc : ∀ c : ℝ, -1 < c → c < 1 → (∀ j, Sp.χ j ≠ c) → ∀ᵐ x ∂μ,
      (Module.finrank ℝ (slowSub G c x) : ℝ) = cnt c - 1 := by
    intro c hc1 hc2 hcj
    filter_upwards [hspec] with x ⟨hx, hid⟩
    rw [finrank_slowSub DB hx fun r hr h => by
      obtain ⟨j, hj⟩ := hval x hx hid r hr
      exact hcj j (hj.trans h)]
    have h2 := hid fun v => if v < c then 1 else 0
    simp only [hc1, ite_true, not_lt.2 hc2.le, ite_false, add_zero] at h2
    show _ = (∑ j, (Sp.k j : ℝ) * if Sp.χ j < c then 1 else 0) - 1
    rw [h2, Finset.sum_filter]
    push_cast
    rw [add_sub_cancel_right]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  have hrev : Sp.χ (Fin.rev i) = -lam := (hsymm i).1
  have hcH : ∀ j, Sp.χ j ≠ -lam - δ := fun j hj => by
    have h2 := hg2 j (by rw [hj]; linarith)
    rw [hj, show -lam - δ - -lam = -δ by ring, abs_neg, abs_of_pos hδ0] at h2
    linarith
  have hcL : ∀ j, Sp.χ j ≠ -lam + δ := fun j hj => by
    have h2 := hg2 j (by rw [hj]; linarith)
    rw [hj, show -lam + δ - -lam = δ by ring, abs_of_pos hδ0] at h2
    linarith
  have hcnt : cnt (-lam + δ) = cnt (-lam - δ) + Sp.k i := by
    have h2 : (Sp.k i : ℝ) = ∑ j, (Sp.k j : ℝ) * if j = Fin.rev i then 1 else 0 := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [(hsymm i).2]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    by_cases hj : j = Fin.rev i
    · subst hj
      rw [hrev, ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left rfl, zero_add]
    · have hj' : Sp.χ j ≠ -lam := fun h => hj (Sp.χ_anti.injective (h.trans hrev.symm))
      have h3 := hg2 j hj'
      rw [ite_eq_right hj, add_zero]
      rcases le_abs.1 h3 with h | h
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
  have hH := hdimc (-lam - δ) (by linarith) (by linarith) hcH
  have hL := hdimc (-lam + δ) (by linarith) (by linarith) hcL
  obtain ⟨x₀, hx₀⟩ := hH.exists
  refine ⟨_, Module.finrank ℝ (slowSub G (-lam - δ) x₀), nonempty_simplicityData (G := G) hμ hδ0
    hδlam (Sp.k_pos i) ?_ hreg (hull _ _)⟩
  filter_upwards [hH, hL] with x h2 h3
  refine ⟨by exact_mod_cast h2.trans hx₀.symm, ?_⟩
  have h4 : (Module.finrank ℝ (slowSub G (-lam + δ) x) : ℝ) =
      Module.finrank ℝ (slowSub G (-lam - δ) x₀) + Sp.k i := by rw [h3, hx₀, hcnt]; ring
  exact_mod_cast h4

/-- **All hypotheses of Theorem 1.11 (`KZ.Inputs`)** from: the chart spectrum `Sp` (the
multiplicative ergodic theorem in the chart formulation), `METStatement` ([Ru79]; proved:
`Sat19Met.met`), the marked cover with `ProperMod`, `L57R.RowSplit`, `StrictHodge` ((G)), and the
cited axioms [Fi17], [EFW18]. Neither the clause `1 > λ₁` nor the simplicity data is assumed. -/
theorem kzInputs_top_block (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (G : Cover (g := g) (κ := κ) μ)
    (hG : ProperMod G) (hRS : L57R.RowSplit G) (hst : StrictHodge G)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) :
    (∃ h : 0 < Sp.p, Sp.χ ⟨0, h⟩ = 1 ∧ Sp.k ⟨0, h⟩ = 1) ∧
      ∀ i, 0 < Sp.χ i → Sp.χ i < 1 →
        ∃ N m' : ℕ, Nonempty (SimplicityData (unitAreaLocus A) N m' (Sp.k i)) :=
  ⟨top_of_strictHodge hMET hμ G hG hRS hst Sp, exists_simplicityData hMET hμ G Sp
    (G.chartComparison_of Sp hRS (chartInputs G hG Sp))
    fun m' k => EFW18.hull_balanced hg hκ μ hμ herg G m' k⟩

/-- `KZ.InputsR` (the inputs of Theorem 1.11 used at the top level) without the hypotheses `top`,
`block`, `hodge` -/
noncomputable def kzInputsR (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (G : Cover (g := g) (κ := κ) μ)
    (hG : ProperMod G) (hRS : L57R.RowSplit G) (hst : StrictHodge G)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) :
    KZ.InputsR (g := g) (m := m) (κ := κ) A μ where
  spec := Sp
  top := (kzInputs_top_block hg hκ hMET hμ herg G hG hRS hst Sp).1
  block := (kzInputs_top_block hg hκ hMET hμ herg G hG hRS hst Sp).2
  hodge := hodgeFramesProper G hG hRS Sp

/-- **Theorem 1.11 (Simplicity)** (tex 499–505) for `μ` carrying a marked cover, from the chart
spectrum and the geometric inputs listed in `kzInputs_top_block`. -/
theorem simpleSpectrum_of_cover (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (G : Cover (g := g) (κ := κ) μ)
    (hG : ProperMod G) (hRS : L57R.RowSplit G) (hst : StrictHodge G)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) :
    KZ.SimpleSpectrum (g := g) (m := m) (κ := κ) A μ :=
  KZ.kz_simple_of_met hMET hg hκ hμ herg (kzInputsR hg hκ hMET hμ herg G hG hRS hst Sp)

end Sat7
end RationalBilliards
