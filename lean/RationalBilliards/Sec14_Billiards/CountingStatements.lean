/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.CircleLimit
import RationalBilliards.Sec15_LShape.GeometricInputs
import RationalBilliards.Sec14_Billiards.Squeeze

/-!
# Proposition 14.1 and the data of Section 15

The positivity of the constant ("Integrability", end; `lintegral_ne_zero_of_cylinders`) from a
closed regular geodesic (`HasClosedGeodesic`), and the statements of Section 15 about square-tiled
surfaces and the birth of cylinders, stated for given data (`STData.Lemma156`, `STData.McMullenWP`,
`Lemma154`). They are proved for the surfaces of the paper in the files `Sec15_LShape/*.lean`.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards

open Squeeze

/-! ### The linear action on the plane -/

/-- The linear action of a matrix of `SL(2, ℝ)` on the plane `ℂ = ℝ²`. -/
noncomputable def matAct (g : SL(2, ℝ)) (w : ℂ) : ℂ :=
  ⟨g 0 0 * w.re + g 0 1 * w.im, g 1 0 * w.re + g 1 1 * w.im⟩

lemma matAct_one (w : ℂ) : matAct 1 w = w := by
  apply Complex.ext <;> simp [matAct]

lemma matAct_mul (g h : SL(2, ℝ)) (w : ℂ) : matAct (g * h) w = matAct g (matAct h w) := by
  apply Complex.ext <;>
    simp [matAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `a_t r_θ` acts on the plane by `w ↦ a_t (e^{iθ} w)`. -/
lemma matAct_circle (t θ : ℝ) (w : ℂ) :
    matAct (SL2.aSL t * SL2.rSL θ) w = aAct t (Complex.exp (θ * Complex.I) * w) := by
  rw [matAct_mul]
  have he : Complex.exp (θ * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [he]
  apply Complex.ext <;>
    simp [matAct, aAct, SL2.aSL, SL2.rSL, SL2.a, SL2.r, Complex.mul_re, Complex.mul_im] <;> ring

lemma norm_matAct_le (h : SL(2, ℝ)) (v : ℂ) :
    ‖matAct h v‖ ≤ (|h 0 0| + |h 0 1| + |h 1 0| + |h 1 1|) * ‖v‖ := by
  have h1 : ‖matAct h v‖ ≤ |h 0 0 * v.re + h 0 1 * v.im| + |h 1 0 * v.re + h 1 1 * v.im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre := Complex.abs_re_le_norm v
  have him := Complex.abs_im_le_norm v
  have e1 : |h 0 0 * v.re + h 0 1 * v.im| ≤ |h 0 0| * ‖v‖ + |h 0 1| * ‖v‖ :=
    calc _ ≤ |h 0 0 * v.re| + |h 0 1 * v.im| := abs_add_le _ _
      _ = |h 0 0| * |v.re| + |h 0 1| * |v.im| := by rw [abs_mul, abs_mul]
      _ ≤ _ := by gcongr
  have e2 : |h 1 0 * v.re + h 1 1 * v.im| ≤ |h 1 0| * ‖v‖ + |h 1 1| * ‖v‖ :=
    calc _ ≤ |h 1 0 * v.re| + |h 1 1 * v.im| := abs_add_le _ _
      _ = |h 1 0| * |v.re| + |h 1 1| * |v.im| := by rw [abs_mul, abs_mul]
      _ ≤ _ := by gcongr
  linarith

lemma norm_le_two_of_mem_window {u : ℂ} (hu : u ∈ window) : ‖u‖ ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := hu
  have := Complex.norm_le_abs_re_add_abs_im u
  rw [abs_of_pos h1] at this
  linarith

lemma matAct_eq (g : SL(2, ℝ)) (w : ℂ) :
    matAct g w = ((g 0 0 * w.re + g 0 1 * w.im : ℝ) : ℂ) +
      ((g 1 0 * w.re + g 1 1 * w.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [matAct]

lemma continuous_matAct (w : ℂ) : Continuous fun g : SL(2, ℝ) => matAct g w := by
  have hc : ∀ i j : Fin 2, Continuous fun g : SL(2, ℝ) => (g : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    fun i j => (continuous_apply_apply i j).comp continuous_subtypeVal
  simp_rw [matAct_eq]
  exact (Complex.continuous_ofReal.comp (((hc 0 0).mul continuous_const).add
    ((hc 0 1).mul continuous_const))).add ((Complex.continuous_ofReal.comp
      (((hc 1 0).mul continuous_const).add ((hc 1 1).mul continuous_const))).mul continuous_const)

/-- Every nonzero vector of the plane is sent by some element of `SL(2, ℝ)` to `(0, 1/2)`. -/
lemma exists_matAct_eq {w : ℂ} (hw : w ≠ 0) :
    ∃ g : SL(2, ℝ), matAct g w = ⟨0, 1 / 2⟩ := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  rw [Complex.normSq_apply] at hn
  set n := w.re * w.re + w.im * w.im with hn_def
  refine ⟨⟨!![2 * w.im, -2 * w.re; w.re / (2 * n), w.im / (2 * n)], ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    field_simp
    ring
  · apply Complex.ext
    · simp [matAct]
      ring
    · simp [matAct]
      field_simp
      ring

/-! ### Normalization of lengths -/

/-- If `f(L)/L² → c` and `s > 0`, then `f(sL)/L² → s² c`. -/
lemma tendsto_comp_mul_div_sq {f : ℝ → ℝ} {c s : ℝ} (hs : 0 < s)
    (hf : Tendsto (fun L => f L / L ^ 2) atTop (𝓝 c)) :
    Tendsto (fun L => f (s * L) / L ^ 2) atTop (𝓝 (s ^ 2 * c)) := by
  have h1 : Tendsto (fun L => s * L) atTop atTop := tendsto_id.const_mul_atTop hs
  have h2 := (hf.comp h1).const_mul (s ^ 2)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have := hL.ne'
  have := hs.ne'
  simp only [Function.comp_apply]
  field_simp

/-! ### Positivity of the constant -/

/-- **Positivity** (Proposition 14.1, end of the step "Integrability": "Positivity follows from
the existence of a periodic cylinder on every compact translation surface [Vo03, Theorem 1.3]").
`μ` is an `SL(2, ℝ)`-invariant probability measure with support `M`; every point `z ∈ M` has a
nonempty, locally finite family of nonzero cylinder vectors `vec z`, and
`Ξ(g z) = ξ_{g z}(W)` is computed from `g · vec z` (equivariance).  Then `∫ Ξ dμ ≠ 0`: otherwise
`Ξ(g z) = 0` for almost every `z` and all `g` in a countable dense subset of `SL(2, ℝ)`, while
for any cylinder vector `w` of `z` the open set of `g` with `g w` in the interior of the window
is nonempty. -/
theorem lintegral_ne_zero_of_cylinders {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure SL(2, ℝ) Y μ] (M : Set Y)
    (hsupp : μ.support = M) (Cyl : Y → Type) (vec : ∀ z, Cyl z → ℂ)
    (hvec0 : ∀ z i, vec z i ≠ 0) (hfin : ∀ z ∈ M, ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite)
    (Ξ : Y → ℝ≥0∞) (hΞ : Measurable Ξ)
    (hsmul : ∀ z ∈ M, ∀ g : SL(2, ℝ), Ξ (g • z) = ENNReal.ofReal (xi fun i => matAct g (vec z i)))
    (hne : ∀ z ∈ M, Nonempty (Cyl z)) :
    ∫⁻ z, Ξ z ∂μ ≠ 0 := by
  intro h0
  have hae : ∀ᵐ z ∂μ, Ξ z = 0 := (lintegral_eq_zero_iff hΞ).1 h0
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense SL(2, ℝ)
  have hae' : ∀ᵐ z ∂μ, ∀ g ∈ D, Ξ (g • z) = 0 := by
    rw [ae_ball_iff hDc]
    intro g _
    have hnull : μ {z | ¬ Ξ z = 0} = 0 := ae_iff.1 hae
    have := measure_preimage_smul_null hnull g
    exact ae_iff.2 this
  have hM : ∀ᵐ z ∂μ, z ∈ M := by
    rw [← hsupp]
    exact Measure.support_mem_ae
  obtain ⟨z, hz, hzM⟩ := (hae'.and hM).exists
  obtain ⟨i⟩ := hne z hzM
  -- an element of `D` moving the cylinder vector `w` into the open window
  set U₀ : Set ℂ := {u | 0 < u.im ∧ u.im < 1 ∧ |u.re| < u.im} with hU₀
  have hU₀o : IsOpen U₀ := by
    have e : U₀ = {u : ℂ | (0 : ℝ) < u.im} ∩ ({u : ℂ | u.im < (1 : ℝ)} ∩
        {u : ℂ | |u.re| < u.im}) := rfl
    rw [e]
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_re) Complex.continuous_im))
  have hO : IsOpen ((fun g : SL(2, ℝ) => matAct g (vec z i)) ⁻¹' U₀) :=
    hU₀o.preimage (continuous_matAct _)
  obtain ⟨g₁, hg₁⟩ := exists_matAct_eq (hvec0 z i)
  have hg₁U : g₁ ∈ (fun g : SL(2, ℝ) => matAct g (vec z i)) ⁻¹' U₀ := by
    simp only [mem_preimage, hg₁, hU₀, mem_ofPred_eq]
    norm_num
  obtain ⟨g, hgU, hgD⟩ := hDd.inter_open_nonempty _ hO ⟨g₁, hg₁U⟩
  have h0' := hz g hgD
  rw [hsmul z hzM g, ENNReal.ofReal_eq_zero] at h0'
  -- but `ξ_{g z}(W) ≥ 1/2`
  set Rg := (|(g⁻¹ : SL(2, ℝ)) 0 0| + |(g⁻¹ : SL(2, ℝ)) 0 1| + |(g⁻¹ : SL(2, ℝ)) 1 0| +
    |(g⁻¹ : SL(2, ℝ)) 1 1|) * 2 with hRg
  have hsub : {j | matAct g (vec z j) ∈ window} ⊆ {j | ‖vec z j‖ ≤ Rg} := by
    intro j hj
    have hj' : matAct g (vec z j) ∈ window := hj
    have he : vec z j = matAct g⁻¹ (matAct g (vec z j)) := by
      rw [← matAct_mul, inv_mul_cancel, matAct_one]
    change ‖vec z j‖ ≤ Rg
    rw [he, hRg]
    refine (norm_matAct_le _ _).trans ?_
    gcongr
    exact norm_le_two_of_mem_window hj'
  have hfinA := (hfin z hzM Rg).subset hsub
  have hiA : i ∈ {j | matAct g (vec z j) ∈ window} := by
    have hgU' : matAct g (vec z i) ∈ U₀ := hgU
    obtain ⟨h1, h2, h3⟩ := hgU'
    exact ⟨h1, h2.le, h3.le⟩
  have hpos : 0 < ({j | matAct g (vec z j) ∈ window}.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hfinA).2 ⟨i, hiA⟩
  have hxi : 0 < xi fun j => matAct g (vec z j) := by
    unfold xi
    have : (0 : ℝ) ≤ ({j | -matAct g (vec z j) ∈ window}.ncard : ℝ) := Nat.cast_nonneg _
    positivity
  linarith

/-! ### Saddle connections and closed geodesics of the surfaces of a stratum -/

section Geodesics

open Dynamics

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- The holonomy vectors `V(α)` of the saddle connections of the translation structure `α`
(counted as a set, without multiplicity, as in [NRW20, §1]: "We denote the collection of all
holonomy vectors for `x` by `V(x)`"). -/
def saddleHol (α : TranslationStructure S₀ p₀ κ) : Set ℂ :=
  {c | ∃ γ : ℝ → S₀, IsSaddleConnection α γ c}

/-- `α` has a **closed regular geodesic**: a `1`-periodic path avoiding the marked points, with
constant nonzero velocity `c` in the flat structure ([Vo03, §2]: "Any geodesic joining a
nonsingular point to itself is called periodic (or closed)"). -/
def HasClosedGeodesic (α : TranslationStructure S₀ p₀ κ) : Prop :=
  ∃ (γ : ℝ → S₀) (c : ℂ), c ≠ 0 ∧ Continuous γ ∧ Function.Periodic γ 1 ∧
    (∀ t, γ t ∉ range p₀) ∧ (∀ t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) ∧
    ∀ t, pathVelocity α γ t = c

end Geodesics

/-! ### The statements used as hypotheses: Theorem 1.1 and three cited theorems -/

section Statements

open Dynamics Moduli

/-- **Theorem 1.1**, in the exact Lean form of `tendsto_circleProb`
(`Sec01_Theorems/CircleLimit.lean`), for
strata on a type in `Type`: it is proved in the project from Theorem 1.10 (see the `example` below),
which is proved (`Main.lean`). -/
def Theorem11 : Prop :=
  ∀ (g m : ℕ) (κ : Fin m → ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) [IsAbelianStratum g κ A],
    2 ≤ g → (∀ i, 1 ≤ κ i) → ∀ (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ),
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ →
    μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) →
    Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A)))

/-- `Theorem11` is exactly what `tendsto_circleProb` proves from Theorem 1.10
(`backward_moment_criterionStatement`, for some surface model of every stratum satisfying the (G)
hypothesis `SurfaceModel.CoverFacts`). -/
example (h18 : ∀ (g m : ℕ) (κ : Fin m → ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) [IsAbelianStratum g κ A] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A)),
    ∃ 𝔐 : SurfaceModel g κ A, 𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ) :
    Theorem11 := fun g m κ X _ _ _ _ _ _ _ _ _ A _ hg hκ x₀ μ hμ herg hsupp =>
  tendsto_circleProb hg hκ x₀ μ hμ herg hsupp (h18 g m κ X A hg hκ x₀ μ)

/-- **[NRW20, Theorem 2.2]** (Nevo–Rühr–Weiss, Adv. Math. 360 (2020), arXiv:1708.06263v3, p. 4;
attributed there to [EM01, Theorem 5.1]): "For any stratum `H`, any configuration `C`, any compact
set `B ⊂ R²`, any `x ∈ H`, and any `α₁ > 1`, `|V_C(x) ∩ B| ≪_{H,B,α₁} ℓ(x)^{-α₁}`." Here `V(x)` is
the set of holonomy vectors of saddle connections and `ℓ(x)` the length of a shortest one.  Stated
for the configuration "any saddle connection", `B` a closed disk, and `x` in the unit-area locus of
ordinary strata of genus `≥ 2`; `ℓ(x)^{-α₁}` is `𝔐.sysInv α₁ x` (with value `∞` if `sys x = 0`). -/
def NRW20Thm22 : Prop :=
  ∀ (g m : ℕ) (κ : Fin m → ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) [IsAbelianStratum g κ A],
    2 ≤ g → (∀ i, 1 ≤ κ i) → ∀ (𝔐 : SurfaceModel g κ A) (R α₁ : ℝ), 1 < α₁ →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : unitAreaLocus A,
      ((saddleHol (𝔐.α (x : X)) ∩ Metric.closedBall 0 R).encard : ℝ≥0∞) ≤ C * 𝔐.sysInv α₁ x

/-- **[Vo03, Theorem 1.3]** (Vorobets, *Periodic geodesics on translation surfaces*,
arXiv:math/0307249v1, p. 2): "Let `m` be the sum of multiplicities of singular points of a
translation surface `M`, and `S` be the area of `M`. Then there exists a cylinder of periodic
geodesics of length at most `β_m √S`, where `β_m = 2^{2^{4m}}`, and of area at least `S/m`." Only
the existence of one periodic (closed, nonsingular) geodesic is stated, for the surfaces of
ordinary strata of genus `≥ 2`. -/
def Vo03Thm13 : Prop :=
  ∀ (g m : ℕ) (κ : Fin m → ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) [IsAbelianStratum g κ A],
    2 ≤ g → (∀ i, 1 ≤ κ i) → ∀ (𝔐 : SurfaceModel g κ A) (x : unitAreaLocus A),
    HasClosedGeodesic (𝔐.α (x : X))

end Statements

/-! ### Situations (a) and (b) of Proposition 14.1: the bridge to an ordinary stratum -/

section Stratum

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]

variable {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **Proposition 14.1, step "Integrability"**: the moment bound
`sup_{t ≥ 1} ∫ ξ_{a_t k X}(W)^{6/5} dk < ∞`, from the charging of cylinders to saddle connections,
[NRW20, Theorem 2.2] with `α₁ = 5/4` and [NRW20, Theorem 2.3] (axiom
`NRW20.systole_circle_moment`) with `α₂ = 3/2 = (5/4)(6/5)`. -/
theorem circle_moment_of_charge (h22 : NRW20Thm22) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) (x₀ : unitAreaLocus A) (Ξ : unitAreaLocus A → ℝ≥0∞)
    (hΞ : Measurable Ξ) (R : ℝ) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hcharge : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀),
      Ξ z ≤ K * ((saddleHol (𝔐.α (z : X)) ∩ Metric.closedBall 0 R).encard : ℝ≥0∞)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t : ℝ, 1 ≤ t →
      ∫⁻ z, Ξ z ^ (6 / 5 : ℝ) ∂(circleProb t x₀ : Measure (unitAreaLocus A)) ≤ C := by
  obtain ⟨C, hC, hb⟩ := h22 g m κ X A hg hκ 𝔐 R (5 / 4) (by norm_num)
  obtain ⟨C', hC', hb'⟩ := NRW20.systole_circle_moment hg hκ 𝔐 {x₀} isCompact_singleton (3 / 2)
    (by norm_num) (by norm_num)
  have hKC : (K * C) ^ (6 / 5 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hK hC)
  refine ⟨(K * C) ^ (6 / 5 : ℝ) * C', ENNReal.mul_ne_top hKC hC', fun t ht => ?_⟩
  have hpt : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀),
      Ξ z ^ (6 / 5 : ℝ) ≤ (K * C) ^ (6 / 5 : ℝ) * 𝔐.sysInv (3 / 2) z := by
    intro z hz
    have h1 : Ξ z ≤ K * C * 𝔐.sysInv (5 / 4) z := by
      refine (hcharge z hz).trans ?_
      rw [mul_assoc]
      gcongr
      exact hb z
    calc Ξ z ^ (6 / 5 : ℝ) ≤ (K * C * 𝔐.sysInv (5 / 4) z) ^ (6 / 5 : ℝ) :=
          ENNReal.rpow_le_rpow h1 (by norm_num)
      _ = (K * C) ^ (6 / 5 : ℝ) * 𝔐.sysInv (3 / 2) z := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6 / 5)]
          congr 1
          unfold SurfaceModel.sysInv
          rw [← ENNReal.rpow_mul]
          norm_num
  change ∫⁻ z, Ξ z ^ (6 / 5 : ℝ) ∂(circleMeasure t x₀) ≤ _
  rw [lintegral_circleMeasure (hΞ.pow_const _), Moduli.circleAvg]
  have hmem : ∀ θ : ℝ, (SL2.aSL t * SL2.rSL θ) • x₀ ∈ closure (MulAction.orbit SL(2, ℝ) x₀) :=
    fun θ => subset_closure (MulAction.mem_orbit x₀ _)
  calc (ENNReal.ofReal (2 * π))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * π), Ξ ((SL2.aSL t * SL2.rSL θ) • x₀) ^ (6 / 5 : ℝ)
      ≤ (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc 0 (2 * π),
          (K * C) ^ (6 / 5 : ℝ) * 𝔐.sysInv (3 / 2) ((SL2.aSL t * SL2.rSL θ) • x₀) :=
        by gcongr with θ; exact hpt _ (hmem θ)
    _ = (K * C) ^ (6 / 5 : ℝ) * circleAvg t (fun y : unitAreaLocus A =>
          (ENNReal.ofReal (𝔐.sys y))⁻¹ ^ (3 / 2 : ℝ)) x₀ := by
        rw [lintegral_const_mul' _ _ hKC, Moduli.circleAvg]
        unfold SurfaceModel.sysInv
        ring
    _ ≤ (K * C) ^ (6 / 5 : ℝ) * C' := by gcongr; exact hb' x₀ rfl t (by linarith)

end Stratum

/-! ### Section 15: the two statements of `Sec15_LShape/Statements.lean` -/

section LShape

/-- **Lemma 15.2**, from the geometric inputs `LDiagInputs` of the table (unfolding in `H(2)`,
half-turn by Riemann–Hurwitz and Gauss–Bonnet, folding of the middle circle). No cited theorem
enters Lemma 15.2. -/
theorem Table.LShape_N_eq_diagonals_of_geometry {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (I : LDiagInputs (a, b) ⟨⟨ha, ha1⟩, ⟨hb, hb1⟩⟩) :
    ∃ K : ℝ, ∀ R : ℝ, |((Table.LShape a b).N R : ℝ) -
      ∑ p ∈ lPairs, ((Table.LShape a b).diagCount (Table.LShapeCorner a b p.1)
        (Table.LShapeCorner a b p.2) (R / 2) : ℝ)| ≤ K :=
  Table.LShape_N_eq_diagonals_of_inputs ha ha1 hb hb1 I

/-- (D) **Square-tiled surfaces in `H(2)`** (Section 15.2): the `n`-square surfaces up to
translation equivalence, the sums `S(Y)`, `P(Y)`, primitivity and the `SL₂(ℤ)`-orbits.  These
are the data fields of `STInputs`, without the facts. -/
structure STData where
  /-- Square-tiled surfaces in `H(2)`, up to translation equivalence. -/
  Surf : Type
  /-- The `n`-square surfaces. -/
  surfs : ℕ → Finset Surf
  /-- "`S(Y)` the sum of `w^{-2}` over the horizontal cylinder circumferences `w` on `Y`". -/
  S : Surf → ℝ
  /-- "`P(Y)` the sum of `(u+v)^{-2}` over the three pairs of loop lengths" (one-cylinder case,
  else `0`). -/
  P : Surf → ℝ
  /-- "the period lattice before normalization is `ℤ²`". -/
  prim : Surf → Prop
  /-- The `SL₂(ℤ)`-orbits. -/
  Orb : Type
  /-- The orbit of a surface. -/
  orbit : Surf → Orb
  /-- `SL₂(ℤ)` preserves `ℤ²`. -/
  prim_orbit : ∀ Y Y', orbit Y = orbit Y' → (prim Y ↔ prim Y')

namespace STData

variable (D : STData)

/-- **Lemma 15.6** (formulas (15.6)), for the data `D`.  Its proof in the paper uses the cylinder
diagrams of [LR06, Sections 2–3] ("each ordered positive triple of sum `w ∣ n` has twist weight
`w/3`…"; two-cylinder surfaces "have widths `u < v` and heights `r, s` with `ur + vs = n`, and `uv`
twists") and Ramanujan's identity; it is proved for the surfaces of the paper in
`Sec15_LShape/SquareTiledCounts.lean`. -/
def Lemma156 : Prop :=
  ∀ n, 0 < n → ((D.surfs n).card : ℝ) = LShapeArith.Dn n ∧
    ∑ Y ∈ D.surfs n, D.S Y = LShapeArith.Sn n ∧ ∑ Y ∈ D.surfs n, D.P Y = LShapeArith.Pn n

/-- (G, with [LR06]) **The reduction to primitive surfaces** (paragraph "Primitive orbits"):
"the period lattice of index `l` has a Hermite basis matrix `(u v; 0 w)` with `uw = l` and
`0 ≤ v < u`. Applying its inverse gives a primitive surface [LR06]. The `σ₁(l)` choices multiply
horizontal lengths by `u` in the forward direction, giving total weight `∑_{u∣l} u·l/u² = σ₁(l)`
for the weighted terms as well", i.e. `F_n = ∑_{ld=n} σ₁(l) F*_d`. -/
def Hermite : Prop :=
  ∀ n, 0 < n → stExcess D.S D.P n (D.surfs n) =
    ∑ d ∈ n.divisors, LShapeArith.sig 1 (n / d) * stExcess D.S D.P d (filterProp D.prim (D.surfs d))

/-- The structure `STInputs` of `Sec15_LShape/GeometricInputs.lean`, assembled from the data and the
two
facts. -/
def toSTInputs (h156 : D.Lemma156) (hH : D.Hermite) : STInputs where
  Surf := D.Surf
  surfs := D.surfs
  S := D.S
  P := D.P
  prim := D.prim
  Orb := D.Orb
  orbit := D.orbit
  prim_orbit := D.prim_orbit
  card_surfs := fun n hn => (h156 n hn).1
  sum_S := fun n hn => (h156 n hn).2.1
  sum_P := fun n hn => (h156 n hn).2.2
  prim_decomp := hH

/-- `O` is a primitive orbit of `n`-square surfaces. -/
def IsPrimOrbit (n : ℕ) (O : D.Orb) : Prop := ∃ Y ∈ D.surfs n, D.orbit Y = O ∧ D.prim Y

/-- `B(𝒪) = (n/|𝒪|) ∑_{Y ∈ 𝒪} (S(Y) + P(Y)/2)` (15.5). -/
noncomputable def B (n : ℕ) (O : D.Orb) : ℝ :=
  n / (filterProp (fun Y => D.orbit Y = O) (D.surfs n)).card *
    ∑ Y ∈ filterProp (fun Y => D.orbit Y = O) (D.surfs n), (D.S Y + D.P Y / 2)

/-- **McMullen's classification**, as quoted in the paper (Section 15.4, from [LR06, Section 2]):
"For odd `n ≥ 5` there are two primitive orbits, distinguished by one or three integral Weierstrass
points including the zero".  Only "one or three" is stated: every primitive orbit of odd degree
`n ≥ 5` has `wp O ∈ {1, 3}`, where `wp O` is the number of integral Weierstrass points, including
the zero, of the surfaces of `O`. -/
def McMullenWP (wp : D.Orb → ℕ) : Prop :=
  ∀ n, 5 ≤ n → Odd n → ∀ O, D.IsPrimOrbit n O → wp O = 1 ∨ wp O = 3

/-- (via [Le06]) **Lemma 15.5**: "For any area-one representative of `𝒪`, also after a fixed
determinant-one diagonal map, the augmented count is `(3/π) B(𝒪) L² + o(L²)`".  Its proof in the
paper: "The lattice orbit formula of Veech, as in [Le06, Lemma 2 and its proof], gives unoriented
density `3/π` per squared radius, split among cusps in proportion to cusp width". -/
def Lemma155 (IsModel : ℕ → ℝ × ℝ → D.Orb → Prop) (aug : ℝ × ℝ → ℝ → ℝ) : Prop :=
  ∀ n z0 O, IsModel n z0 O → Tendsto (fun L => aug z0 L / L ^ 2) atTop (𝓝 (3 / π * D.B n O))

end STData

/-- **Lemma 15.4** (birth of cylinders; its proof uses the facts of [HL06, LR06] on the saddle
loops of one-cylinder directions and [HL06, Section 5.4] on the core widths of the unfolding,
inside a flat-geometry argument): "For each fixed `L`, L-shaped tables arbitrarily close to the
square-tiled model realize at least its augmented count in actual nonaxial cylinders of length
strictly below `L`." -/
def Lemma154 (I2 : ∀ z (hz : z ∈ lParams), LDiagInputs z hz) {Orb : Type}
    (IsModel : ℕ → ℝ × ℝ → Orb → Prop) (aug : ℝ × ℝ → ℝ → ℝ) : Prop :=
  ∀ n z0 O, IsModel n z0 O → ∀ L ε : ℝ, 0 < ε →
    ∃ z, ∃ hz : z ∈ lParams, dist z z0 < ε ∧ aug z0 L ≤ ((I2 z hz).genCyl (Iio L)).ncard

/-- (G) "A finite list persists on an open subbox, by transversality of the open-side hits." -/
def DiagPersist : Prop :=
  ∀ z1 ∈ lParams, ∀ L : ℝ, ∃ W : Set (ℝ × ℝ), IsOpen W ∧ z1 ∈ W ∧
    ∀ z ∈ W ∩ lParams, (genDiag z1 (Iio L)).ncard ≤ (genDiag z (Iio L)).ncard

end LShape

end RationalBilliards
