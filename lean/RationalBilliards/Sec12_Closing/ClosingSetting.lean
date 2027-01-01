/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.StageSubspaces

/-!
# The setting of the closing argument on the stratum

Lemma 7.2 for almost every point (`ae_complete_of_inputs`, tex 2221–2223), also when the rank is
one and there are no relative directions (`ae_complete_of_dim_zero`); an isotropic `n`-plane in
dimension `2n` is Lagrangian (`mem_range_of_isotropic`); `Λ_gap`: the gaps that Theorem 1.11 gives.
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

namespace AssemblyLin

/-- moving a matrix across the dot product -/
lemma dot_mulVec_left {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (c : Fin b → ℝ) (w : Fin a → ℝ) :
    (M *ᵥ c) ⬝ᵥ w = c ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- an antisymmetric form changes sign under exchange -/
lemma anti_dot {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJa : Jᵀ = -J) (v w : Fin N → ℝ) :
    v ⬝ᵥ (J *ᵥ w) = -(w ⬝ᵥ (J *ᵥ v)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJa, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

/-- an antisymmetric form vanishes on the diagonal -/
lemma self_dot {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJa : Jᵀ = -J) (v : Fin N → ℝ) :
    v ⬝ᵥ (J *ᵥ v) = 0 := by
  have := anti_dot hJa v v
  linarith

/-- the transpose of an injective matrix is surjective -/
lemma transpose_mulVec_surjective {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hM : Function.Injective M.mulVec) : Function.Surjective Mᵀ.mulVec := by
  have hG : Function.Injective (Mᵀ * M).mulVec := by
    intro u v huv
    have h0 : (Mᵀ * M) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : (M *ᵥ (u - v)) ⬝ᵥ (M *ᵥ (u - v)) = 0 := by
      rw [dot_mulVec_left, Matrix.mulVec_mulVec, h0, dotProduct_zero]
    have h2 : M *ᵥ (u - v) = 0 := dotProduct_self_eq_zero.1 h1
    have h3 : u - v = 0 := hM (by rw [h2, Matrix.mulVec_zero])
    exact sub_eq_zero.1 h3
  have hU : IsUnit (Mᵀ * M) := Matrix.mulVec_injective_iff_isUnit.1 hG
  have hdet : IsUnit (Mᵀ * M).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  intro t
  refine ⟨M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ t), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- **An isotropic `n`-plane of a `2n`-dimensional symplectic space is Lagrangian**: a vector
`Ω`-orthogonal to it lies in it. -/
theorem mem_range_of_isotropic {d n : ℕ} (Jb : Matrix (Fin d) (Fin d) ℝ) (hJa : Jbᵀ = -Jb)
    (hJo : Jbᵀ * Jb = 1) (P : Matrix (Fin d) (Fin n) ℝ) (hP : Function.Injective P.mulVec)
    (hiso : Pᵀ * Jb * P = 0) (hdim : d = 2 * n) (α : Fin d → ℝ)
    (hα : ∀ u, α ⬝ᵥ (Jb *ᵥ (P *ᵥ u)) = 0) : ∃ u, α = P *ᵥ u := by
  set M := Jb * P with hMdef
  have hJinj : Function.Injective Jb.mulVec := fun u v h => by
    have := congrArg (fun w => Jbᵀ *ᵥ w) h
    simpa [Matrix.mulVec_mulVec, hJo] using this
  have hMinj : Function.Injective M.mulVec := fun u v h => by
    rw [hMdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    exact hP (hJinj h)
  have hdot : ∀ (β : Fin d → ℝ) (u : Fin n → ℝ), (Mᵀ *ᵥ β) ⬝ᵥ u = β ⬝ᵥ (M *ᵥ u) := by
    intro β u
    rw [dotProduct_comm, ← dot_mulVec_left, dotProduct_comm]
  have hker : ∀ β : Fin d → ℝ, (∀ u, β ⬝ᵥ (Jb *ᵥ (P *ᵥ u)) = 0) → Mᵀ *ᵥ β = 0 := by
    intro β hβ
    refine dotProduct_self_eq_zero.1 ?_
    rw [hdot, hMdef, ← Matrix.mulVec_mulVec, hβ]
  -- dimensions
  set T := (Mᵀ).mulVecLin with hT
  have hrT : LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.2 (transpose_mulVec_surjective M hMinj)
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrT, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  have hle : LinearMap.range P.mulVecLin ≤ LinearMap.ker T := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, hT, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hMdef,
      Matrix.transpose_mul, hJa, Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.neg_mulVec, hiso, Matrix.zero_mulVec, neg_zero]
  have hrP : finrank ℝ (LinearMap.range P.mulVecLin) = n := by
    rw [LinearMap.finrank_range_of_inj hP, Module.finrank_fin_fun]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hrP]; omega)
  have hαk : α ∈ LinearMap.ker T := hker α hα
  rw [← heq] at hαk
  obtain ⟨u, hu⟩ := hαk
  exact ⟨u, hu.symm⟩

/-- **The symplectic complement of the tautological plane is the balanced space**: a vector
`Ω`-orthogonal to `X` and `Y` (`Ω(X, Y) = 1`) lies in the span of an injective frame `Ψ` of
`N - 2` vectors that are `Ω`-orthogonal to `X` and `Y`. -/
theorem mem_range_of_perp_taut {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (hJa : Jᵀ = -J)
    (X Y : Fin N → ℝ) (hXY : X ⬝ᵥ (J *ᵥ Y) = 1) (Ψ : Matrix (Fin N) (Fin (N - 2)) ℝ)
    (hΨ : Function.Injective Ψ.mulVec)
    (hperp : ∀ c, X ⬝ᵥ (J *ᵥ (Ψ *ᵥ c)) = 0 ∧ Y ⬝ᵥ (J *ᵥ (Ψ *ᵥ c)) = 0) (a : Fin N → ℝ)
    (haX : X ⬝ᵥ (J *ᵥ a) = 0) (haY : Y ⬝ᵥ (J *ᵥ a) = 0) : ∃ c, a = Ψ *ᵥ c := by
  let f : (Fin N → ℝ) → ℝ × ℝ := fun v => (X ⬝ᵥ (J *ᵥ v), Y ⬝ᵥ (J *ᵥ v))
  let L : (Fin N → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := f
      map_add' := fun v w => by simp [f, Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c v => by simp [f, Matrix.mulVec_smul, dotProduct_smul] }
  have hYX : Y ⬝ᵥ (J *ᵥ X) = -1 := by rw [anti_dot hJa, hXY]
  have hsurj : LinearMap.range L = ⊤ := by
    refine LinearMap.range_eq_top.2 fun st => ⟨st.1 • Y - st.2 • X, ?_⟩
    change f _ = st
    simp only [f, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, hXY,
      hYX, self_dot hJa, smul_eq_mul]
    ext <;> simp
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at hrn
  have hle : LinearMap.range Ψ.mulVecLin ≤ LinearMap.ker L := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change f _ = 0
    simp only [f, Matrix.mulVecLin_apply, (hperp c).1, (hperp c).2]
    rfl
  have hrΨ : finrank ℝ (LinearMap.range Ψ.mulVecLin) = N - 2 := by
    rw [LinearMap.finrank_range_of_inj hΨ, Module.finrank_fin_fun]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hrΨ]; omega)
  have ha : a ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    change f a = 0
    simp only [f, haX, haY]
    rfl
  rw [← heq] at ha
  obtain ⟨c, hc⟩ := ha
  exact ⟨c, hc.symm⟩

end AssemblyLin

namespace Thm18

open Dynamics Moduli SectionToBox AssemblyLin

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace AssemblyLambda

/-- partial sums of the first `l` exponents (multiplicity one) -/
noncomputable def psum {p : ℕ} (χ : Fin p → ℝ) (l : ℕ) : ℝ :=
  ∑ i : Fin p, if (i : ℕ) < l then χ i else 0

/-- with all multiplicities one, `topSum` is the partial sum `psum` -/
lemma topSum_one {p : ℕ} (χ : Fin p → ℝ) (l : ℕ) :
    topSum χ (fun _ => 1) l = psum χ l := by
  unfold topSum psum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (∑ j ∈ Finset.univ.filter (fun j : Fin p => j < i), (1 : ℕ)) = (i : ℕ) := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [hc]
  by_cases h : (i : ℕ) < l
  · rw [show min 1 (l - (i : ℕ)) = 1 by omega]; simp [h]
  · rw [show min 1 (l - (i : ℕ)) = 0 by omega]; simp [h]

/-- one more exponent -/
lemma psum_succ {p : ℕ} (χ : Fin p → ℝ) (l : ℕ) :
    psum χ (l + 1) = psum χ l + if h : l < p then χ ⟨l, h⟩ else 0 := by
  unfold psum
  by_cases h : l < p
  · simp only [h, ↓reduceDIte]
    have e : ∀ i : Fin p, (if (i : ℕ) < l + 1 then χ i else 0) =
        (if (i : ℕ) < l then χ i else 0) + (if (⟨l, h⟩ : Fin p) = i then χ i else 0) := by
      intro i
      by_cases hi : (i : ℕ) < l
      · have : (⟨l, h⟩ : Fin p) ≠ i := fun e => by rw [← e] at hi; exact lt_irrefl _ hi
        simp [hi, show (i : ℕ) < l + 1 by omega, this]
      · by_cases hil : (i : ℕ) = l
        · have : (⟨l, h⟩ : Fin p) = i := Fin.ext hil.symm
          simp [this, hil]
        · have : (⟨l, h⟩ : Fin p) ≠ i := fun e => hil (by rw [← e])
          simp [hi, this, show ¬ (i : ℕ) < l + 1 by omega]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  · simp only [h, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (i : ℕ) < l := lt_of_lt_of_le i.2 (by omega)
    simp [this, show (i : ℕ) < l + 1 by omega]

/-- the partial sum over all exponents -/
lemma psum_all {p : ℕ} (χ : Fin p → ℝ) {l : ℕ} (hl : p ≤ l) : psum χ l = ∑ i, χ i := by
  unfold psum
  exact Finset.sum_congr rfl fun i _ => by simp [lt_of_lt_of_le i.2 hl]

end AssemblyLambda

open AssemblyLambda

section CoverSec

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

namespace Cover

/-- `coord_b ∘ ι_b = id` -/
theorem secCoord_secι {b : G.Cmp} (hb : b ∈ G.completeC) (w : Fin (G.V.dV - 1) → ℝ) :
    G.secCoord b (G.secι b w) = w := by
  have h := (LinearMap.exists_leftInverse_of_injective (G.secι b)
      (LinearMap.ker_eq_bot.2 (G.sec_spec hb).1)).choose_spec
  simp only [secCoord, hb, ↓reduceDIte]
  exact LinearMap.congr_fun h w

end Cover

end CoverSec

/-! ### Labellings, canonical flags, the split of the labels by `dim S(η)` -/

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **A labelling of `ν`** (Definition 2.4, tex 992–995): a measurable map `z ↦ lab z` such that
`lab z` is the label of `z` for `ν`-almost every `z`. -/
def IsLabelling {Z : Type*} [TopologicalSpace Z] [MulAction SL(2, ℝ) Z]
    [ContinuousSMul SL(2, ℝ) Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z)
    (lab : Z → Measure Z) : Prop :=
  Measurable lab ∧ ∀ᵐ z ∂ν, BackwardMoments.IsLabel (lab z) z

/-- `RelCocycle.NormRates` only sees the rates in degrees `b ≤ d`. -/
lemma RelCocycle.normRates_congr {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
    {d r : ℕ} (R : RelCocycle Ω d r) (Good : Measure Ω → Prop) {Λ Λ' : ℕ → ℝ}
    (h : ∀ b ≤ d, Λ b = Λ' b) (hN : R.NormRates Good Λ) : R.NormRates Good Λ' := by
  intro b hb ε hε
  rw [← h b hb]
  exact hN b hb ε hε

/-- **Uniform tightness of `ν_j = (a_{-j})_* ν`** (Lemma 2.3: "Tightness follows from the height
for the empty locus and properness of the immersion", tex 913–914), in the form used by
`ae_lateCompactReturns`: the height `f_∅` has compact sublevel sets (Lemma 2.1) and bounded
integrals (hypothesis of Theorem 1.10), so Markov's inequality applies uniformly in `j`. -/
theorem tight_bwd_of_height (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (ν : Measure (unitAreaLocus A))
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ l : ℕ, ν {x | SL2.aSL (-(l : ℝ)) • x ∉ K} ≤ ε := by
  have hreg0 := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  obtain ⟨C, hC, hCj⟩ := hheight ∅ (Or.inl rfl)
  have hT := BackwardMoments.isTightMeasureSet_of_lintegral_le hreg0.lsc.measurable
    (fun ℓ hℓ => (hreg0.compact_sublevel ℓ hℓ).1) hC
    (Set.range fun j : ℕ => ν.map fun x => SL2.aSL (-(j : ℝ)) • x)
    (by rintro _ ⟨j, rfl⟩; exact hCj j)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := hT ε hε
  refine ⟨K, hK, fun l => ?_⟩
  have h := hKε _ ⟨l, rfl⟩
  rwa [Measure.map_apply (measurable_smul_unitArea _) hK.isClosed.measurableSet.compl] at h

namespace StratumInputs

open LabelMeas

variable (I : StratumInputs 𝔐 μ)

/-! ### The exponents on `B` (Theorem 1.11) -/

/-- **All multiplicities are one** (Theorem 1.11, as in the proof of `kz_simple`). -/
theorem kz_k_eq_one : ∀ i, I.kzI.spec.k i = 1 := by
  obtain ⟨hp0, htop1, htopk⟩ := I.kzI.top
  have key : ∀ i, 0 < I.kzI.spec.χ i → I.kzI.spec.k i = 1 := by
    intro i hi
    rcases lt_or_ge (I.kzI.spec.χ i) 1 with h1 | h1
    · obtain ⟨N, m', ⟨P⟩⟩ := I.kzI.block i hi h1
      exact le_antisymm P.multiplicity_one (I.kzI.spec.k_pos i)
    · have h2 : I.kzI.spec.χ i ≤ I.kzI.spec.χ ⟨0, hp0⟩ :=
        I.kzI.spec.χ_anti.antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
      have h3 : i = ⟨0, hp0⟩ := I.kzI.spec.χ_anti.injective (le_antisymm h2 (htop1 ▸ h1))
      rw [h3]
      exact htopk
  intro i
  rcases lt_trichotomy (I.kzI.spec.χ i) 0 with h | h | h
  · have h' := key (Fin.rev i) (by rw [(I.kzI.symm i).1]; linarith)
    rwa [(I.kzI.symm i).2] at h'
  · exact absurd h (I.kzI.nonzero i)
  · exact key i h

/-- `Λ_l = λ_1 + ⋯ + λ_{l+1} - 1` with simple spectrum -/
theorem Λ_eq_psum (l : ℕ) : I.Λ l = psum I.kzI.spec.χ (l + 1) - 1 := by
  rw [I.Λ_eq, show I.kzI.spec.k = fun _ => 1 from funext I.kz_k_eq_one, topSum_one]

/-- the exponents sum to `0` (symmetric spectrum) -/
lemma sum_χ_eq_zero : ∑ i, I.kzI.spec.χ i = 0 := by
  have h : ∑ i, I.kzI.spec.χ i = ∑ i, I.kzI.spec.χ (Fin.revPerm i) :=
    (Equiv.sum_comp Fin.revPerm _).symm
  have h2 : ∑ i, I.kzI.spec.χ (Fin.revPerm i) = -∑ i, I.kzI.spec.χ i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (I.kzI.symm i).1
  linarith

/-- `Λ_0 = 0` (the top exponent is `1`) -/
theorem Λ_zero : I.Λ 0 = 0 := by
  obtain ⟨hp0, htop1, -⟩ := I.kzI.top
  rw [Λ_eq_psum, zero_add, show (1 : ℕ) = 0 + 1 from rfl, psum_succ]
  have : psum I.kzI.spec.χ 0 = 0 := by unfold psum; simp
  simp only [this, hp0, ↓reduceDIte, htop1]; ring

/-- **The number of exponents is at least `N`**, from the symmetry `Λ_{N-2} = Λ_0`. -/
theorem le_p [IsProbabilityMeasure μ] : I.G.V.N - 2 + 2 ≤ I.kzI.spec.p := by
  by_contra h
  have h1 := I.Λ_symm (l := 0) (Nat.zero_le _)
  rw [Nat.sub_zero, Λ_zero, Λ_eq_psum, psum_all _ (by omega), sum_χ_eq_zero] at h1
  norm_num at h1

/-- the exponents of the top half are positive -/
lemma χ_pos [IsProbabilityMeasure μ] (i : Fin I.kzI.spec.p) (hi : 2 * (i : ℕ) ≤ I.G.V.N - 2) :
    0 < I.kzI.spec.χ i := by
  have hp := I.le_p
  have hlt : i < Fin.rev i := by
    rw [Fin.lt_def, Fin.val_rev]; omega
  have h := I.kzI.spec.χ_anti hlt
  rw [(I.kzI.symm i).1] at h
  linarith

/-- `Λ_l ≥ 0` for `l ≤ N - 2`. -/
theorem Λ_nonneg [IsProbabilityMeasure μ] {l : ℕ} (hl : l ≤ I.G.V.N - 2) : 0 ≤ I.Λ l := by
  wlog h2 : 2 * l ≤ I.G.V.N - 2 generalizing l
  · rw [← I.Λ_symm hl]; exact this (Nat.sub_le _ _) (by omega)
  obtain ⟨hp0, htop1, -⟩ := I.kzI.top
  rw [Λ_eq_psum, sub_nonneg]
  unfold psum
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin I.kzI.spec.p)),
      0 ≤ if (i : ℕ) < l + 1 then I.kzI.spec.χ i else 0 := by
    intro i _
    split_ifs with hi
    · exact (I.χ_pos i (by omega)).le
    · exact le_rfl
  have := Finset.single_le_sum hnn (Finset.mem_univ (⟨0, hp0⟩ : Fin I.kzI.spec.p))
  simpa [htop1] using this

/-- `Λ_1 = λ_2 < 1` (the top exponent is simple) -/
theorem Λ_one_lt [IsProbabilityMeasure μ] : I.Λ 1 < 1 := by
  obtain ⟨hp0, htop1, -⟩ := I.kzI.top
  have hp := I.le_p
  rw [Λ_eq_psum, psum_succ, show (1 : ℕ) = 0 + 1 from rfl, psum_succ]
  have : psum I.kzI.spec.χ 0 = 0 := by unfold psum; simp
  have h1 : 0 + 1 < I.kzI.spec.p := by omega
  simp only [this, hp0, h1, ↓reduceDIte, htop1]
  have := I.kzI.spec.χ_anti (show (⟨0, hp0⟩ : Fin I.kzI.spec.p) < ⟨0 + 1, by omega⟩ from
    Fin.mk_lt_mk.2 (by omega))
  rw [htop1] at this
  linarith

/-- **Strict concavity of `Λ` on `0, …, N - 2`** (Theorem 1.11: `λ_i > λ_{i+1}`), in the form of
the hypothesis `hgap` of `ae_relFlag_stratum`. -/
theorem Λ_gap [IsProbabilityMeasure μ] : ∀ k, 0 < k → k < I.G.V.N - 2 →
    I.Λ (I.G.V.N - 2 - k - 1) + I.Λ (I.G.V.N - 2 - k + 1) < 2 * I.Λ (I.G.V.N - 2 - k) := by
  intro k hk0 hkD
  have hp := I.le_p
  set j := I.G.V.N - 2 - k with hj
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 : i + 1 < I.kzI.spec.p := by omega
  have h2 : i + 1 + 1 < I.kzI.spec.p := by omega
  rw [hi, Nat.add_sub_cancel, Λ_eq_psum, Λ_eq_psum, Λ_eq_psum, psum_succ _ (i + 1 + 1),
    psum_succ _ (i + 1)]
  simp only [h1, h2, ↓reduceDIte]
  have := I.kzI.spec.χ_anti (show (⟨i + 1, by omega⟩ : Fin I.kzI.spec.p) < ⟨i + 1 + 1, by omega⟩
    from Fin.mk_lt_mk.2 (by omega))
  linarith

/-! ### The passage to the negative stage `n` (F3) -/

/-- the deck element of a component carries the fundamental-domain point to the base point,
when the base point is on the good locus (`Cover.fiber`) -/
theorem cmpDeck_spec {b : I.G.Cmp} (hx : I.basePt b ∈ I.G.good) :
    I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0 := by
  have hex : ∃ γ : I.G.Γ, γ • I.G.sec (I.G.pr (I.G.Φ b 0)) = I.G.Φ b 0 :=
    I.G.fiber _ _ (I.G.pr_sec _ hx.2) (by rw [I.G.pr_sec _ hx.2]; exact hx.1)
  unfold cmpDeck
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- **The passage to the negative stage `n`, pointwise** (tex 2492–2499): at a complete component
whose base point is the deck translate of its fundamental-domain point and carries nested
full-rank frames up to `n` with `F_n` Lagrangian in `B`, and for a label with `S(η) = K`,
`W_n^- = π⁻¹F_n^⊥ ∩ y^⊥ ⊂ span(y, K, Ê_n) = W_n^+` (in section coordinates).  Linear algebra:
a vector `v ∈ y^⊥` has absolute part `t y + β` with `β ∈ B` (`mem_range_of_perp_taut`); if
`v ⊥_Ω F_n` then `β ⊥_Ω F_n` in `B`, so `β ∈ F_n` (Lagrangian); then `v - t y - (lift of β)`
lies in `K = S(η)`. -/
theorem stageWneg_le_stageWpos
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) {n : ℕ}
    {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0) (h : I.NestedAt Pf n (I.basePt b))
    (hlag : ∀ α : Fin (I.G.V.N - 2) → ℝ, (∀ u, α ⬝ᵥ (I.G.V.Jb *ᵥ (Pf n (I.basePt b) *ᵥ u)) = 0) →
      ∃ u, α = Pf n (I.basePt b) *ᵥ u)
    (η : Measure (unitAreaLocus A)) (hSK : I.relStab η = I.G.V.K) :
    I.stageWneg Pf n η b ≤ I.stageWpos (I.stageEpos Pf) n η b := by
  intro w hw
  rw [I.stageWneg_eq Pf b h η n le_rfl] at hw
  rw [I.stageWpos_eq Pf b h η n le_rfl, hSK]
  obtain ⟨x, hx⟩ : ∃ x, x = I.basePt b := ⟨_, rfl⟩
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = I.cmpDeck b := ⟨_, rfl⟩
  have hv : I.G.secι b w ∈ I.omegaPerp (LinearMap.range (I.absMap Pf n b)) := hw
  -- the second row of the component
  obtain ⟨-, -, hιy, hd⟩ := I.G.sec_spec hb
  have hy : I.G.secY b = I.G.ρ γ (I.G.dev (I.G.sec x)).2 := by
    have h0 := congrArg Prod.snd (hd 0)
    rw [← hγ, I.G.dev_deck] at h0
    rw [hγd, hx]
    exact h0.symm
  -- remove the deck transport
  set v' := (I.G.ρ γ).symm (I.G.secι b w) with hv'
  have hvv : I.G.secι b w = I.G.ρ γ v' := by rw [hv', LinearEquiv.apply_symm_apply]
  set Ψ := I.G.bframe (I.G.sec x) with hΨ
  set J := I.G.V.J
  set Xa := I.G.V.absP (I.G.dev (I.G.sec x)).1
  set Ya := I.G.V.absP (I.G.dev (I.G.sec x)).2
  set a := I.G.V.absP v' with ha
  have hXY : Xa ⬝ᵥ (J *ᵥ Ya) = 1 := I.G.dev_area _
  have hJa : Jᵀ = -J := I.G.V.J_anti
  have haY : a ⬝ᵥ (J *ᵥ Ya) = 0 := by
    have h1 := hιy w
    rw [hvv, hy, I.G.ρ_symp] at h1
    exact h1
  set t := Xa ⬝ᵥ (J *ᵥ a) with ht
  have hΨinj : Function.Injective Ψ.mulVec := fun c c' hc => by
    have := congrArg (fun z => (Ψᵀ * I.G.hodgeG (I.G.sec x)) *ᵥ z) hc
    simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc Ψᵀ, hΨ,
      I.G.bframe_orth] using this
  obtain ⟨c, hc⟩ := mem_range_of_perp_taut J hJa Xa Ya hXY Ψ hΨinj (I.G.bframe_perp _)
    (a - t • Ya)
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, hXY,
          smul_eq_mul, mul_one, sub_self])
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
          self_dot hJa, anti_dot hJa, haY, smul_eq_mul, mul_zero, neg_zero, sub_zero])
  -- `β = Ψ c` is `Ω`-orthogonal to `F_n` inside `B`
  have hcF : ∀ u, c ⬝ᵥ (I.G.V.Jb *ᵥ (Pf n x *ᵥ u)) = 0 := by
    intro u
    have h1 := hv _ ⟨u, rfl⟩
    simp only [absMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Matrix.mulVecLin_apply] at h1
    rw [hvv, ← hγd, ← hx, I.G.ρ_symp, VModel.Ωf_apply, VModel.absP_incl, ← ha] at h1
    have ha' : a = t • Ya + Ψ *ᵥ c := by rw [← hc]; abel
    rw [ha', add_dotProduct, smul_dotProduct, (I.G.bframe_perp _ _).2, smul_zero, zero_add,
      dot_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
    rwa [hΨ, I.G.bframe_symp] at h1
  obtain ⟨u₀, hu₀⟩ := hlag c (by rw [← hx]; exact hcF)
  rw [← hx] at hu₀
  -- the decomposition `v = t y + k + e`
  set e := I.liftMap Pf n b u₀ with he
  have heq : I.G.secι b w = t • I.G.secY b + (I.G.secι b w - t • I.G.secY b - e) + e := by abel
  have hk : I.G.secι b w - t • I.G.secY b - e ∈ I.G.V.K := by
    have he' : e = I.G.ρ γ (I.harmVec x (Pf n x *ᵥ u₀)
        (I.G.relCocycle.lift x (Pf n x) *ᵥ u₀)) := by
      simp only [he, liftMap, harmLin, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
        Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hγd, ← hx]
    rw [hvv, hy, he', ← map_smul, ← map_sub, ← map_sub]
    refine (I.G.ρ_K γ _ ?_).symm ▸ ?_
    · show I.G.V.absP _ = 0
      rw [map_sub, map_sub, map_smul, harmVec, VModel.absP_vec, ← ha, ← hu₀, ← hc]
      abel
    · show I.G.V.absP _ = 0
      rw [map_sub, map_sub, map_smul, harmVec, VModel.absP_vec, ← ha, ← hu₀, ← hc]
      abel
  refine ⟨I.G.secι b w, ?_, I.G.secCoord_secι hb w⟩
  rw [heq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hk)
  · exact Submodule.mem_sup_right ⟨u₀, rfl⟩

/-! ### `F_n` is Lagrangian at a base point where `F_n^{⊥_B} = F_{2n-n}` -/

/-- `dim B = N - 2` is even (`J_B` is an invertible antisymmetric matrix). -/
theorem even_dimB : Even (I.G.V.N - 2) := by
  have hJa := I.G.V.Jb_anti
  have hJo := I.G.V.Jb_orth
  have hdet1 : I.G.V.Jb.det * I.G.V.Jb.det = 1 := by
    have := congrArg Matrix.det hJo
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hdet0 : I.G.V.Jb.det ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdet1; exact zero_ne_one hdet1
  have h := congrArg Matrix.det hJa
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h
  have hpow : ((-1 : ℝ)) ^ (I.G.V.N - 2) = 1 := by
    have h2 : I.G.V.Jb.det * 1 = I.G.V.Jb.det * (-1) ^ (I.G.V.N - 2) := by
      rw [mul_one, mul_comm]; exact h
    exact (mul_left_cancel₀ hdet0 h2).symm
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 hpow

/-- `orthB` is symplectic for `J_B` (`bframe_mul_orthB`, `bframe_symp`, `ρabs_symp`), in the form
`O J_B Oᵀ = J_B`. -/
theorem orthB_Jb (FI : FlatInputs I.G) (x : unitAreaLocus A) :
    Cover.FlatBundle.orthB FI x * I.G.V.Jb * (Cover.FlatBundle.orthB FI x).transpose =
      I.G.V.Jb := by
  set O := Cover.FlatBundle.orthB FI x with hO
  have hsymp : O.transpose * I.G.V.Jb * O = I.G.V.Jb := by
    have h1 := Cover.FlatBundle.bframe_mul_orthB FI x
    rw [hO]
    calc (Cover.FlatBundle.orthB FI x).transpose * I.G.V.Jb * Cover.FlatBundle.orthB FI x
        = (Cover.FlatBundle.orthB FI x).transpose *
          ((I.G.bframe (Cover.FlatBundle.secB FI (Cover.FlatBundle.τB FI x))).transpose *
            I.G.V.J * I.G.bframe (Cover.FlatBundle.secB FI (Cover.FlatBundle.τB FI x))) *
          Cover.FlatBundle.orthB FI x := by rw [I.G.bframe_symp]
      _ = (I.G.bframe (Cover.FlatBundle.secB FI (Cover.FlatBundle.τB FI x)) *
            Cover.FlatBundle.orthB FI x).transpose * I.G.V.J *
          (I.G.bframe (Cover.FlatBundle.secB FI (Cover.FlatBundle.τB FI x)) *
            Cover.FlatBundle.orthB FI x) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (I.G.bframe (I.G.sec x)).transpose *
            ((I.G.ρabs (Cover.FlatBundle.dkB FI (I.G.sec x))).transpose * I.G.V.J *
              I.G.ρabs (Cover.FlatBundle.dkB FI (I.G.sec x))) * I.G.bframe (I.G.sec x) := by
          rw [h1, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [I.G.ρabs_symp, I.G.bframe_symp]
  have hOO : O * O.transpose = 1 := Cover.FlatBundle.orthB_mul_transpose FI x
  calc O * I.G.V.Jb * O.transpose = O * (O.transpose * I.G.V.Jb * O) * O.transpose := by
        rw [hsymp]
    _ = (O * O.transpose) * I.G.V.Jb * (O * O.transpose) := by simp only [Matrix.mul_assoc]
    _ = I.G.V.Jb := by rw [hOO, Matrix.one_mul, Matrix.mul_one]

private lemma iso_of_eq_dim (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    {k₁ n : ℕ} (e : k₁ = n) (h₁ : k₁ ≤ I.G.V.N - 2) (hn : n ≤ I.G.V.N - 2)
    (ω : Cover.FlatBundle FI 0)
    (h : (Cover.FlatBundle.frS FI k₁ (Fl k₁ h₁ ω).1).transpose * I.G.V.Jb *
      Cover.FlatBundle.frS FI n (Fl n hn ω).1 = 0) :
    (Cover.FlatBundle.frS FI n (Fl n hn ω).1).transpose * I.G.V.Jb *
      Cover.FlatBundle.frS FI n (Fl n hn ω).1 = 0 := by
  subst e
  exact h

/-- **The base points at which the stages are the paper's spaces**: `x` is on the good locus,
the canonical frames are nested of full rank up to `n = dim B / 2` at `x`
(`ae_nestedAt_canon`), and `F_n^{⊥_B} = F_{2n-n}` at `x` (`Cover.FlatBundle.ae_perpB_eq`). -/
def BaseGood (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (x : unitAreaLocus A) : Prop :=
  x ∈ I.G.good ∧ I.NestedAt (I.canonFrames FI Fl) ((I.G.V.N - 2) / 2) x ∧
    Cover.FlatBundle.perpB FI ((I.G.V.N - 2) / 2)
        (Fl ((I.G.V.N - 2) / 2) (Nat.div_le_self _ _) (Cover.FlatBundle.τB FI x)) =
      Fl (I.G.V.N - 2 - (I.G.V.N - 2) / 2) (Nat.sub_le _ _) (Cover.FlatBundle.τB FI x)

/-- At a good base point, `F_n` is Lagrangian in `B` (`n = dim B / 2`). -/
theorem lagrangian_of_baseGood (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    {x : unitAreaLocus A} (hx : I.BaseGood FI Fl x) (α : Fin (I.G.V.N - 2) → ℝ)
    (hα : ∀ u, α ⬝ᵥ (I.G.V.Jb *ᵥ (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x *ᵥ u)) = 0) :
    ∃ u, α = I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x *ᵥ u := by
  obtain ⟨-, hnest, hperp⟩ := hx
  obtain ⟨j, hj⟩ := I.even_dimB
  have hn : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have e : I.G.V.N - 2 - (I.G.V.N - 2) / 2 = (I.G.V.N - 2) / 2 := by omega
  have h1 := Cover.FlatBundle.perpB_orth FI ((I.G.V.N - 2) / 2) hn
    (Fl ((I.G.V.N - 2) / 2) hn (Cover.FlatBundle.τB FI x))
  rw [hperp] at h1
  have hQ := iso_of_eq_dim I FI Fl e (Nat.sub_le _ _) hn _ h1
  have hP : I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x =
      (Cover.FlatBundle.orthB FI x).transpose *
        Cover.FlatBundle.frS FI ((I.G.V.N - 2) / 2)
          (Fl ((I.G.V.N - 2) / 2) hn (Cover.FlatBundle.τB FI x)).1 := by
    simp only [canonFrames, hn, ↓reduceDIte]
    rfl
  refine mem_range_of_isotropic I.G.V.Jb I.G.V.Jb_anti I.G.V.Jb_orth _
    (hnest.1 _ le_rfl) ?_ (by omega) α hα
  rw [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1).transpose *
        Cover.FlatBundle.orthB FI x * I.G.V.Jb * ((Cover.FlatBundle.orthB FI x).transpose *
          Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1)
      = (Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1).transpose *
          (Cover.FlatBundle.orthB FI x * I.G.V.Jb * (Cover.FlatBundle.orthB FI x).transpose) *
          Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1 := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [I.orthB_Jb FI x, hQ]

/-! ### Canonical flags, good base points, Lemma 7.2 almost surely -/

/-- **The labels of one fixed `s = dim S(η)`** (F4; tex 2302–2303: restrict to "one positive set
of labels" on which `S` has fixed dimension, so that `Q = K ⊖ S(η)` is one space
`ℝ^{r - s}`): exceptional labels with `dim S(η) = s`. -/
def ExS (s : ℕ) (η : Measure (unitAreaLocus A)) : Prop :=
  BackwardMoments.IsExceptional id μ η ∧ finrank ℝ (I.relStab η) = s

/-- **The canonical flag of Proposition 5.3 over `ρ`**: exactly the conclusion of
`Cover.FlatBundle.ae_relFlag_stratum` (measurable sections `F_k` of the `k`-planes of `B` with
`U`-invariant graph measures, almost surely `U`-equivariant, the unique `U`-invariant lifts of
`ρ.map τB`; almost surely the lifted planes are the decaying lifts and the flag and its lifts
are nested).  The stage objects are built from `canonFrames FI Fl`. -/
def IsCanonFlag (FI : FlatInputs I.G) (ρ : Measure (unitAreaLocus A))
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) : Prop :=
  (∀ k hk, Measurable (Fl k hk)) ∧
  (∀ k hk ω, Cover.FlatBundle.piB FI k (Fl k hk ω).1 = ω) ∧
  (∀ k hk, ∀ t : ℝ, ((ρ.map (Cover.FlatBundle.τB FI)).map (Fl k hk)).map
      (fun z => SL2.uSL t • z) = (ρ.map (Cover.FlatBundle.τB FI)).map (Fl k hk)) ∧
  (∀ k hk, ∀ t : ℝ, ∀ᵐ ω ∂(ρ.map (Cover.FlatBundle.τB FI)),
      Fl k hk (SL2.uSL t • ω) = SL2.uSL t • Fl k hk ω) ∧
  (∀ k hk, ∀ ν' : Measure (Cover.FlatBundle.bSub FI k), IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      ν'.map (fun z => Cover.FlatBundle.piB FI k z.1) = ρ.map (Cover.FlatBundle.τB FI) →
      ν' = (ρ.map (Cover.FlatBundle.τB FI)).map (Fl k hk)) ∧
  ∀ᵐ x ∂ρ,
    (∀ k (hk : 0 < k) (h2k : 2 * k ≤ I.G.V.N - 2),
      I.Λ (k - 1) < I.Λ k ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ v : Fin k → ℝ,
        ‖kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x)
          (Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x) L v
          (I.G.relCocycle.lift x (Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x) *ᵥ v)‖ ≤
          Real.exp (-(I.Λ k - I.Λ (k - 1) - η) * L) * ‖v‖) ∧
      (∀ (v : Fin k → ℝ) (z : Fin I.G.V.r → ℝ), Tendsto (fun L : ℕ =>
        kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x)
          (Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x) L v z) atTop (𝓝 0) →
        z = I.G.relCocycle.lift x (Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x) *ᵥ v)) ∧
    (∀ k (h2k : 2 * (k + 1) ≤ I.G.V.N - 2), ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ,
      Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x =
        Cover.FlatBundle.relFrame FI (k + 1) (Fl (k + 1) (by omega)) x * c ∧
      I.G.relCocycle.lift x (Cover.FlatBundle.relFrame FI k (Fl k (by omega)) x) =
        I.G.relCocycle.lift x (Cover.FlatBundle.relFrame FI (k + 1) (Fl (k + 1) (by omega)) x) * c)

/-- **Almost every point is a good base point** for a canonical flag. From `ae_good`,
`ae_nestedAt_canon` and `Cover.FlatBundle.ae_perpB_eq` (Proposition 5.3 (i):
`F_k^{⊥_B} = F_{2n-k}`). -/
theorem ae_baseGood (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A) (FI : FlatInputs I.G)
    [𝔐.CoverFacts]
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : I.IsCanonFlag FI ν Fl) : ∀ᵐ x ∂ν, I.BaseGood FI Fl x := by
  obtain ⟨hm, hπ, hFU, -, hun, hae⟩ := hFl
  have hn : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hperp := Cover.FlatBundle.ae_perpB_eq FI ((I.G.V.N - 2) / 2)
    (fun a : 𝔐.excludedLoci x₀ => a.1) (fun a => 𝔐.height hg hκ a.1)
    (fun a => 𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)) ⟨∅, Or.inl rfl⟩ hn
    (ν.map (Cover.FlatBundle.τB FI)) (hm _ hn) (hπ _ hn) (hFU _ hn)
    (hm _ (Nat.sub_le _ _)) (hπ _ (Nat.sub_le _ _)) (hun _ (Nat.sub_le _ _))
  have hperp' := ae_of_ae_map (Cover.FlatBundle.measurable_τB FI).aemeasurable hperp
  have hnest := I.ae_nestedAt_canon FI Fl ν (hae.mono fun x hx => hx.2)
  filter_upwards [hgood, hnest, hperp'] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Lemma 7.2 almost surely for `ν` when `dim B + dim K = 0`** (F7: a Teichmüller curve in a
stratum with one zero).  There the relative cocycle acts on the zero space, so the contraction
hypothesis of `Cover.yperpEventually_of_contraction` holds trivially (`extNormSq 1` of an empty
matrix is `0`): (5.4) holds at every center over the good locus, and `complete_of` applies with
the late compact returns of `ae_lateCompactReturns`. -/
theorem ae_complete_of_dim_zero (hdr : I.G.V.N - 2 + I.G.V.r = 0)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1) (ρ : Measure (unitAreaLocus A))
    (hgood : ∀ᵐ x ∂ρ, x ∈ I.G.good)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ l : ℕ, ρ {x | SL2.aSL (-(l : ℝ)) • x ∉ K} ≤ ε) :
    ∀ᵐ x ∂ρ, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC := by
  have : IsEmpty (Fin (I.G.V.N - 2 + I.G.V.r)) := ⟨fun i => by have := i.2; omega⟩
  have hext : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A),
      extNormSq 1 (I.G.relCocycle.M h x) = 0 := by
    intro h x
    have hempty : {r : ℝ | ∃ P : Matrix (Fin (I.G.V.N - 2 + I.G.V.r)) (Fin 1) ℝ,
        gramDet P = 1 ∧ r = gramDet (I.G.relCocycle.M h x * P)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun r ⟨P, hP, _⟩ => ?_
      have h0 : gramDet P = 0 := by
        rw [gramDet, Matrix.det_unique]
        simp [Matrix.mul_apply]
      rw [h0] at hP
      exact zero_ne_one hP
    unfold extNormSq
    rw [hempty, Real.sSup_empty]
  filter_upwards [hgood, ae_lateCompactReturns ρ htight] with x hx hl p hp
  have hsec : I.G.YperpEventually (I.G.sec x) :=
    I.G.yperpEventually_of_contraction hrow hx one_pos le_rfl
      (Eventually.of_forall fun l => by rw [hext, Real.sqrt_zero]; positivity)
  obtain ⟨γ, hγ⟩ := I.G.fiber (I.G.sec x) p (by rw [I.G.pr_sec x hx.2, hp])
    (by rw [I.G.pr_sec x hx.2]; exact hx.1)
  refine I.complete_of p (by rw [← hγ]; exact I.G.yperpEventually_deck γ hsec) ?_
  obtain ⟨K, hK, hfr⟩ := hl
  exact ⟨K, hK, by rw [hp]; exact hfr⟩

/-- **Lemma 7.2 almost surely for `ν`** (`hcomplν`, tex 2221–2223), from the hypotheses of
Theorem 1.10 and the listed inputs: `StratumInputs.ae_complete` over the class
`{ν_s = (a_{-s})_* ν : s ≥ 0}` with
* the moment bound (2.2) from `BackwardMoments.sysmoment` (input `hlen`);
* the rates `Λ' b = Λ_b` for `b ≤ N - 2` and `0` above (F6: `Λ_b < 0` for `b > N - 2`), with
  `Λ' ≥ 0`, `Λ'_0 = 0`, `Λ'_1 < 1` (`Λ_nonneg`, `Λ_zero`, `Λ_one_lt`, from Theorem 1.11) and
  `NormRates` from `normRates_backwardClass_of_oseledets` (inputs `FI`, `O`);
* the good locus from the heights (`ae_good_of_heights`, input `hmb`);
* tightness from the empty-locus height (`tight_bwd_of_height`);
and the case `dim B + dim K = 0` separately (`ae_complete_of_dim_zero`, F7). -/
theorem ae_complete_of_inputs [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good) :
    ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have htight := tight_bwd_of_height hg hκ 𝔐 x₀ ν hheight
  by_cases hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r
  swap
  · exact I.ae_complete_of_dim_zero (by omega) hrow ν hgoodν htight
  -- heights
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  -- the moment bound (2.2)
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  -- the truncated rates (F6)
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛ0 : Λ' 0 < 1 := by
    simp only [Λ', Nat.zero_le, ↓reduceIte, I.Λ_zero, zero_lt_one]
  have hΛ1 : Λ' 1 < 1 := by
    by_cases h1 : 1 ≤ I.G.V.N - 2
    · simp only [Λ', h1, ↓reduceIte]; exact I.Λ_one_lt
    · simp only [Λ', h1, ↓reduceIte, zero_lt_one]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _
    (fun b hb => by simp only [Λ', hb, ↓reduceIte])
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgoodν Cb hCb (fun j a => hH a j))
  have h0 : SL2.aSL 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SL2.aSL, SL2.a]
  have hνν : backwardClass ν ν := ⟨0, le_rfl, by
    have e : (fun x : unitAreaLocus A => SL2.aSL (-0) • x) = id :=
      funext fun x => by rw [neg_zero, h0, one_smul]; rfl
    rw [e, Measure.map_id]⟩
  exact I.ae_complete hg hκ (backwardClass ν)
    (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) hC
    (by rintro ρ ⟨s, hs, rfl⟩; exact hCs s hs) Λ' hΛ' hnorm hΛ0 hΛ1 hdr hrow ν hνν hgoodν
    htight

end StratumInputs

end Thm18

end RationalBilliards
