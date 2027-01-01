/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L717_ProjectAndReturn

/-!
# The sheets of Lemma 7.17 on the stratum

One inner sheet for a field with `r = 1`, for `α ≥ 0` (`OneSheetE`) and `α < 0` (`NegSheetE`), with
the project-and-return maps of tex 2762–2826; the bound `O(e^j)` for the transport of `a_j` between
compact sets (`CocycleFloor`); a label carried by `M` has a nonzero lift (`lift_ne_zero_of_prob`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction CompactlySupported

namespace RationalBilliards
namespace GeomIn717

open Dynamics Moduli Thm18 Sheets717 In717Repair

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- **One inner sheet for a field with `r = 1`, `α ≥ 0`, on the paper's objects**.  The fields `U`,
`lift_apply`, `finite_O`, `O_le` of `OneSheetM` are **derived** (`toM`) from `measurableSet_O` (D)
and `injOn_O` (G/D: "the enlarged injective sheet", tex 2788).  The other fields are those of
`OneSheetM`, with the same classification and quotes (margin (G, tex 2785–2789); `PLm`, `PLξ`
((7.10), tex 2768–2771); `chi_eq` (G: "The multiplier is unchanged under recentering or transport",
tex 2777); `ne_of`, `zeta_le`, `xi_le` (G: §7.5, tex 2748–2756)). -/
structure OneSheetE (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (ξ ζn : ℤ → G.Mt → ℝ) (ξ0 ζ0n : G.Mt → ℝ) (e : ℕ → G.Mt → ℝ)
    (α : ℝ) (χ : G.Mt → ℝ) (χ0 : G.Mt → ℝ) where
  I : Set G.Mt
  O : Set G.Mt
  measurableSet_I : MeasurableSet I
  measurableSet_O : MeasurableSet O
  injOn_O : InjOn G.pr O
  δ : ℝ
  δ_pos : 0 < δ
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ E : Set G.Mt, MeasurableSet E → E ⊆ I →
    rhoLift G η ((j : ℤ) + L) (P L '' E) =
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂rhoLift G η j
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (retBack hP j x)
  PLξ : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ x ∈ I,
    ξ ((j : ℤ) + L) (P L x) = Real.exp (α * L) * ξ j x
  ne_of : ∀ j : ℕ, ∀ x ∈ I, ξ0 (retBack hP j x) ≠ 0 → ξ j x ≠ 0
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (retBack hP j x)
  xi_le : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| ≤ e j (retBack hP j x)

/-- `OneSheetM` from `OneSheetE`: `U = I`; `lift_apply`, `O_le` by
`Sheets717.rhoLift_inter_retBack`, `Sheets717.rhoLift_le_one`; `finite_O` from `O_le`. -/
noncomputable def OneSheetE.toM {hP : ProperModDeck G} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] (hgood : ∀ᵐ x ∂η, x ∈ G.good) {P : ℤ → G.Mt → G.Mt}
    {ξ ζn : ℤ → G.Mt → ℝ} {ξ0 ζ0n : G.Mt → ℝ} {e : ℕ → G.Mt → ℝ} {α : ℝ}
    {χ χ0 : G.Mt → ℝ} (S : OneSheetE hP η P ξ ζn ξ0 ζ0n e α χ χ0) :
    Glue18.OneSheetM (G.lift η) (projRet hP) (rhoLift G η) (retBack hP) P ξ ζn ξ0 ζ0n e α
      χ χ0 where
  U := S.I
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  measurableSet_O := S.measurableSet_O
  lift_apply j _ hE := rhoLift_inter_retBack hP η hgood j hE S.measurableSet_I
  finite_O _ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (rhoLift_le_one η _ S.measurableSet_O S.injOn_O)
  O_le k := rhoLift_le_one η k S.measurableSet_O S.injOn_O
  δ := S.δ
  δ_pos := S.δ_pos
  margin := S.margin
  PLm := S.PLm
  chi_eq := S.chi_eq
  PLξ := S.PLξ
  ne_of := S.ne_of
  zeta_le := S.zeta_le
  xi_le := S.xi_le

/-- **One inner sheet for a field with `r = 1`, `α < 0`, on the paper's objects**.  `U`,
`lift_apply`, `O_le` are derived (`toM`) from `measurableSet_O` (D) and `injOn_O` (G/D, tex 2788);
the other fields as in `NegSheetM` (tex 2808–2826). -/
structure NegSheetE {X' : Type*} [TopologicalSpace X'] [MeasurableSpace X']
    (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (ξ ζn : ℕ → G.Mt → ℝ) (ζ0n : G.Mt → ℝ) (e : ℕ → G.Mt → ℝ)
    (α : ℝ) (π : G.Mt → X') (ηX : ℕ → Measure X') (qinf : G.Mt → X') (Snull : Set X')
    (χ : G.Mt → ℝ) (χ0 : G.Mt → ℝ) where
  I : Set G.Mt
  O : Set G.Mt
  measurableSet_I : MeasurableSet I
  measurableSet_O : MeasurableSet O
  injOn_O : InjOn G.pr O
  δ : ℝ
  δ_pos : 0 < δ
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ E : Set G.Mt, MeasurableSet E → E ⊆ I →
    rhoLift G η ((j : ℤ) + L) (P L '' E) =
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂rhoLift G η j
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (retBack hP j x)
  proj : ∀ k : ℕ, ∀ B : Set X', MeasurableSet B → rhoLift G η k (O ∩ π ⁻¹' B) ≤ ηX k B
  lim : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| / |α| + ζn j x < δ →
    Tendsto (fun L : ℕ => π (P L x)) atTop (𝓝 (qinf x))
  lim_mem : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| / |α| + ζn j x < δ → qinf x ∈ Snull
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (retBack hP j x)
  xi_le : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| ≤ e j (retBack hP j x)

/-- `NegSheetM` from `NegSheetE` (`U = I`; `lift_apply`, `O_le` derived). -/
noncomputable def NegSheetE.toM {X' : Type*} [TopologicalSpace X'] [MeasurableSpace X']
    {hP : ProperModDeck G} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] (hgood : ∀ᵐ x ∂η, x ∈ G.good) {P : ℤ → G.Mt → G.Mt}
    {ξ ζn : ℕ → G.Mt → ℝ} {ζ0n : G.Mt → ℝ} {e : ℕ → G.Mt → ℝ} {α : ℝ}
    {π : G.Mt → X'} {ηX : ℕ → Measure X'} {qinf : G.Mt → X'} {Snull : Set X'}
    {χ χ0 : G.Mt → ℝ} (S : NegSheetE hP η P ξ ζn ζ0n e α π ηX qinf Snull χ χ0) :
    Glue18.NegSheetM (G.lift η) (projRet hP) (rhoLift G η) (retBack hP) P ξ ζn ζ0n e α π ηX
      qinf Snull χ χ0 where
  U := S.I
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  lift_apply j _ hE := rhoLift_inter_retBack hP η hgood j hE S.measurableSet_I
  O_le k := rhoLift_le_one η k S.measurableSet_O S.injOn_O
  δ := S.δ
  δ_pos := S.δ_pos
  margin := S.margin
  PLm := S.PLm
  chi_eq := S.chi_eq
  proj := S.proj
  lim := S.lim
  lim_mem := S.lim_mem
  zeta_le := S.zeta_le
  xi_le := S.xi_le

section Pinned

/-- the diagonal flow on the cover is measurable (`act_cont`) -/
theorem measurable_aSL_smul (t : ℝ) : Measurable fun p : G.Mt => SL2.aSL t • p :=
  (G.act_cont.comp (continuous_const.prodMk continuous_id)).measurable

variable (hP : ProperModDeck G) (R : G.Mt → G.Mt) (v : G.Mt → Fin G.V.dV → ℝ)
  (ξ0 ζ0n : G.Mt → ℝ)

/-- **The pinned spatial component `ζ_j`** (tex 2754: "In particular `ζ_j = e^{-j} ζ_0`"; the
`Q`-coordinates lie in `K`, which the deck matrices fix, `ρ_K`). -/
noncomputable def zetaP (j : ℕ) (x : G.Mt) : ℝ :=
  Real.exp (-(j : ℝ)) * ζ0n (retBack hP j x)

variable {hP R v ξ0 ζ0n}

/-- `ζ_j` is measurable -/
theorem measurable_zetaP (hζ : Measurable ζ0n) (j : ℕ) : Measurable (zetaP hP ζ0n j) :=
  measurable_const.mul (hζ.comp (measurable_retBack hP j))

variable (G) in
/-- **(G) The norm of the transport `A(a_j)` between compact sets is `O(e^j)`** (the full-space
bound behind (7.9), tex 2759–2761), in the ambient harmonic norms, for every vector.  A statement
about the Hodge bundle over the stratum only (both sides are deck invariant). -/
def CocycleFloor : Prop :=
  ∀ K₀ K₁ : Set (unitAreaLocus A), IsCompact K₀ → IsCompact K₁ → ∃ c : ℝ, 0 < c ∧
    ∀ (j : ℕ) (q : G.Mt), G.pr q ∈ K₀ → SL2.aSL (-(j : ℝ)) • G.pr q ∈ K₁ →
      ∀ w : Fin G.V.dV → ℝ,
        c * Real.exp (-(2 * (j : ℝ))) * G.harmQ q w ≤ G.harmQ (SL2.aSL (-(j : ℝ)) • q) w

end Pinned

/-- **Field `hm0`, derived**: a probability label carried by `M = supp μ` has a nonzero
counting lift (every fibre over `M` is nonempty). -/
theorem lift_ne_zero_of_prob (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hη : η (μ.support)ᶜ = 0) : G.lift η ≠ 0 := by
  intro h0
  have h := G.lift_apply η univ MeasurableSet.univ
  rw [h0] at h
  change (0 : ℝ≥0∞) = _ at h
  have hae : ∀ᵐ x ∂η, (1 : ℝ≥0∞) ≤ ((G.pr ⁻¹' {x} ∩ univ).encard : ℝ≥0∞) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hη] with x hx
    have hx' : x ∈ μ.support := by simpa using hx
    have hne : (G.pr ⁻¹' {x} ∩ univ).Nonempty := ⟨G.sec x, by simp [G.pr_sec x hx']⟩
    have h1 : (1 : ℕ∞) ≤ (G.pr ⁻¹' {x} ∩ univ).encard := Set.one_le_encard_iff_nonempty.2 hne
    exact_mod_cast h1
  have h2 := lintegral_mono_ae hae
  rw [← h, lintegral_const, measure_univ, mul_one] at h2
  exact absurd h2 (by norm_num)

end GeomIn717

namespace Thm18
namespace StratumInputs

open Dynamics Moduli Sheets717 In717Repair GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

variable {I : StratumInputs 𝔐 μ}

section Assembly

open LabelMeas SectionToBox ExperimentCore StratumExp Glue18 Meas77

variable (I : StratumInputs 𝔐 μ) in
/-- **(D) The `Q`-frame**: the coordinates `z ∈ Q` of (7.7) embed `Q` in `K` with `Q ∩ S = 0`
("`ζ_0 ∈ S ∩ Q = 0`", tex 2801; `Q` is a complement of the relative stabilizer). -/
structure QFrame717 (η : Measure (unitAreaLocus A)) (n : ℕ) where
  ιQ : (Fin n → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)
  hιQ : Function.Injective ιQ
  hιQK : ∀ q, ιQ q ∈ I.G.V.K
  hQS : LinearMap.range ιQ ⊓ I.relStab η = ⊥

end Assembly

end StratumInputs
end Thm18
end RationalBilliards
