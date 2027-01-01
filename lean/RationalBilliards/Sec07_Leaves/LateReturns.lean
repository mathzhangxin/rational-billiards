/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.SeveralBranches
import RationalBilliards.Sec07_Leaves.GenericSets

/-!
# Lemma 7.17 on the stratum: late returns and generic pairs

Almost sure decay implies decay in probability (`tendsto_measure_lt_abs`); by Lemmas 7.3 and 7.5
there is no generic pair related by `a_s R_z` with `s ≠ 0` (`false_of_genericPair_diag`), which
excludes the fields of the ray algebra in the proof of Lemma 7.17 (tex 2745–2830).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards

namespace StratumSym2

/-- **Decay in probability from almost sure decay** (proof of Lemma 7.17, "`|ξ_j|` decays
exponentially at compact returns, by (5.3)"; only the consequence "in probability" is used by the
mass arguments).  If `e_j → 0` almost everywhere for a finite measure, then
`η {δ' < |e_j|} → 0` for every `δ' > 0`. -/
theorem tendsto_measure_lt_abs {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω)
    [IsFiniteMeasure η] (e : ℕ → Ω → ℝ) (he : ∀ j, Measurable (e j))
    (hlim : ∀ᵐ x ∂η, Tendsto (fun j => e j x) atTop (𝓝 0)) {δ' : ℝ} (hδ' : 0 < δ') :
    Tendsto (fun j => η {x | δ' < |e j x|}) atTop (𝓝 0) := by
  have h := tendstoInMeasure_of_tendsto_ae (fun j => (he j).aestronglyMeasurable) hlim
    (ENNReal.ofReal δ') (ENNReal.ofReal_pos.2 hδ')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun j => measure_mono fun x hx => ?_
  have hx' : δ' < |e j x| := hx
  change ENNReal.ofReal δ' ≤ edist (e j x) 0
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_ofReal hx'.le

section ZeroOne

variable {Ω Y Z : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [TopologicalSpace Y]
  [MeasurableSpace Y] [MeasurableSpace Z]

/-- **One inner sheet with its frame data, for a field with `r = 1`, `α ≥ 0`** (proof of Lemma
7.17, "The spatial components" and "A field with `r = 1`, `α ≥ 0`", tex 2747–2779, 2804–2811). All
fields are geometric inputs (G) or definitions (D). Notation: `P L = a_{-L} g_L` and integer
indices (`ρ k = η̃_k`). -/
structure OneSheet (η : Measure Ω) (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω)
    (P : ℤ → Z → Z) (ξ ζn : ℤ → Z → ℝ) (ξ0 ζ0n : Ω → ℝ) (e : ℕ → Ω → ℝ) (α : ℝ) where
  /-- (G) the open set of `Y` over which the sheet lies. -/
  U : Set Y
  /-- (G) the selected inner sheet. -/
  I : Set Z
  /-- (G) its enlarged injective sheet. -/
  O : Set Z
  /-- (D) -/
  measurableSet_I : MeasurableSet I
  /-- (D) -/
  measurableSet_O : MeasurableSet O
  /-- (D) the counting lift on an injective sheet over `U`. -/
  lift_apply : ∀ (j : ℕ) (E : Set Ω), MeasurableSet E →
    ρ j (I ∩ q j ⁻¹' E) = η (E ∩ φ j ⁻¹' U)
  /-- (D) the injective sheet has finite mass (at most one) for the counting lifts. -/
  finite_O : ∀ J : ℕ, ρ J O ≠ ∞
  /-- (G) the margin of the sheet. -/
  δ : ℝ
  δ_pos : 0 < δ
  /-- (G) the displacement `f_α(L) ξ_j v + f_{-1}(L) ζ_j` and the margin. -/
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x < δ → P L x ∈ O
  /-- (G; S for `χ = 0`) formula (7.10) with `r = 1`. -/
  PL : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ E : Set Z, MeasurableSet E → E ⊆ I →
    ρ ((j : ℤ) + L) (P L '' E) = ρ j E
  /-- (G) formula (7.10), second part. -/
  PLξ : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ x ∈ I,
    ξ ((j : ℤ) + L) (P L x) = Real.exp (α * L) * ξ j x
  /-- (G) the scalar class is transported injectively. -/
  ne_of : ∀ j : ℕ, ∀ x ∈ I, ξ0 (q j x) ≠ 0 → ξ j x ≠ 0
  /-- (G) `ζ_j = e^{-j} ζ_0`. -/
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (q j x)
  /-- (G) `e j` bounds `|ξ_j|` on the sheet. -/
  xi_le : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| ≤ e j (q j x)

/-- **One inner sheet with its frame data, for a field with `r = 1`, `α < 0`** (proof of Lemma
7.17, tex 2813–2830).  All fields are (G) or (D).  Roles: `ρ k = η̃_k`; `π : Z → X` the
projection to the space `X` downstairs carrying `μ`; `ηX k` the projection of `(a_{-k})_* η`;
`P L = a_{-L} g_L` for positive integers `L`; `qinf` the limit map
`(h, t, z, u) ↦ (h, -B/α, D, u)` read downstairs; `Snull` a `μ`-null set. -/
structure NegSheet {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (η : Measure Ω)
    (φ : ℕ → Ω → Y) (ρ : ℕ → Measure Z) (q : ℕ → Z → Ω) (P : ℕ → Z → Z) (ξ ζn : ℕ → Z → ℝ)
    (ζ0n : Ω → ℝ) (e : ℕ → Ω → ℝ) (α : ℝ) (π : Z → X) (ηX : ℕ → Measure X) (qinf : Z → X)
    (Snull : Set X)
    where
  /-- (G) the open set of `Y` over which the sheet lies. -/
  U : Set Y
  /-- (G) the inner sheet. -/
  I : Set Z
  /-- (G) the enlarged injective sheet. -/
  O : Set Z
  /-- (D) -/
  measurableSet_I : MeasurableSet I
  /-- (D) the counting lift on an injective sheet over `U`. -/
  lift_apply : ∀ (j : ℕ) (E : Set Ω), MeasurableSet E →
    ρ j (I ∩ q j ⁻¹' E) = η (E ∩ φ j ⁻¹' U)
  /-- (G) the margin. -/
  δ : ℝ
  δ_pos : 0 < δ
  /-- (G) the displacement `f_α(L) ξ_j v + f_{-1}(L) ζ_j` and the margin. -/
  margin : ∀ j L : ℕ, 1 ≤ L → ∀ x ∈ I,
    |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x < δ → P L x ∈ O
  /-- (G; S for `χ = 0`) formula (7.10) with `r = 1`. -/
  PL : ∀ j L : ℕ, 1 ≤ L → ∀ F : Set Z, MeasurableSet F → F ⊆ I →
    ρ (j + L) (P L '' F) = ρ j F
  /-- (D) the counting lift restricted to the injective sheet projects below `ηX`. -/
  proj : ∀ k, ∀ B : Set X, MeasurableSet B → ρ k (O ∩ π ⁻¹' B) ≤ ηX k B
  /-- (G) "For all positive integers `L` the images under `P_L` remain in the same enlarged
  sheet and converge in fiber coordinates to `(h, -B/α, D, u)`" (on the points whose
  displacement fits the margin). -/
  lim : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| / |α| + ζn j x < δ →
    Tendsto (fun L : ℕ => π (P L x)) atTop (𝓝 (qinf x))
  /-- (G) "Its image is null for the affine measure. ...  The compact image remains null on
  projection" (the image of the limit map lies in the `μ`-null set `Snull`). -/
  lim_mem : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| / |α| + ζn j x < δ → qinf x ∈ Snull
  /-- (G) `ζ_j = e^{-j} ζ_0`. -/
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (q j x)
  /-- (G) `e j` bounds `|ξ_j|` on the sheet. -/
  xi_le : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| ≤ e j (q j x)

/-- **One inner sheet with its frame data, for the multiplier step** (proof of Lemma 7.17, "The
multiplier is trivial", tex 2781–2788, with (7.10) and the displacement, tex 2763–2779).  All
fields are (G) or (D).  Roles: `ρ k = η̃_k`, `P L = a_{-rL} g_L`, `χ` the logarithmic image
multiplier on the cover and `χ0` its value read at index zero, `disp L j` the size of the
horizontal displacement of `g_L` at index `j`, and `e j y` bounds the spatial components
`|ξ_j| + ‖ζ_j‖` at the lifts of `a_{-j} y`. -/
structure MultSheet (η : Measure Ω) (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω)
    (r : ℤ) (P : ℤ → Z → Z) (χ : Z → ℝ) (χ0 : Ω → ℝ) (disp : ℤ → ℕ → Z → ℝ)
    (e : ℕ → Ω → ℝ) where
  /-- (G) the open set of `Y` over which the sheet lies. -/
  U : Set Y
  /-- (G) the inner sheet. -/
  I : Set Z
  /-- (G) the enlarged injective sheet. -/
  O : Set Z
  /-- (D) -/
  measurableSet_I : MeasurableSet I
  /-- (D) the counting lift on an injective sheet over `U`. -/
  lift_apply : ∀ (j : ℕ) (E : Set Ω), MeasurableSet E →
    ρ j (I ∩ q j ⁻¹' E) = η (E ∩ φ j ⁻¹' U)
  /-- (D) "more than unit mass into the enlarged injective sheet": an injective sheet has mass
  at most one for the counting lift of a probability measure. -/
  O_le : ∀ k : ℤ, ρ k O ≤ 1
  /-- (G) the margin. -/
  δ : ℝ
  δ_pos : 0 < δ
  /-- (G) a point of the inner sheet whose displacement is less than the margin is mapped into
  the enlarged sheet. -/
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I, disp L j x < δ → P L x ∈ O
  /-- (G) formula (7.10): `η̃_{j+rL}(P_L E) = ∫_E e^{χ L} dη̃_j`. -/
  PL : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + r * L → ∀ E : Set Z, MeasurableSet E → E ⊆ I →
    ρ ((j : ℤ) + r * L) (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ρ j
  /-- (G) "The multiplier is unchanged under recentering or transport". -/
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (q j x)
  /-- (G) "The horizontal displacement is `f_α(L) ξ_j v + f_{-r}(L) ζ_j`": for fixed `L` it is
  bounded by a constant times the size of the spatial components. -/
  Dd : ℤ → ℝ
  disp_le : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I, disp L j x ≤ Dd L * e j (q j x)

end ZeroOne

end StratumSym2

namespace Thm18

open Dynamics Moduli SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

open BackwardMoments LabelMeas

/-- **Lemma 7.5 with a diagonal parameter, downstairs**: if `x = pr p` and
`x' = pr (a_s R_z p)` are both generic in positive time for the label `η` (`p` on a complete
component over the single-branch locus), then the map `a_s ∘ F` (`F` the translation downstairs)
preserves `η`.

Proof (tex 2313–2316): "For any such fixed parameter, the map is continuous on an open domain of
full measure containing the complete leaves [`RelTransDomain`; `a_s` is continuous], and it
conjugates `U` to itself with a constant change of time [`a_s u_t = u_{e^{2s} t} a_s`,
`R_z u_t = u_t R_z`].  Apply the mapping theorem to the empirical measures at the first point"
(`map_eq_of_generic_pair` with `c = e^{2s}`).

Hypotheses: `R` (G); `hz` (D); `η` (D); `hD` (Lemma 7.2 a.s. and the good locus, `ae_mem_D`); `hp`,
`hpΩ` (D); `h1`, `h2` the two generic points. -/
theorem map_eq_of_genericPair_diag {z : Fin I.G.V.dV → ℝ} (R : I.G.RelTransDomain z)
    (hz : z ∈ I.G.V.K) (s : ℝ) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hD : ∀ᵐ x ∂η, x ∈ R.D) {p : I.G.Mt} (hp : I.G.comp p ∈ I.G.completeC)
    (hpΩ : I.G.pr p ∈ I.G.Ωs) (h1 : IsPositiveGeneric η (I.G.pr p))
    (h2 : IsPositiveGeneric η (I.G.pr (SL2.aSL s • I.G.Rw z p))) :
    η.map (fun x => SL2.aSL s • R.map x) = η := by
  have : TopologicalSpace.PseudoMetrizableSpace (unitAreaLocus A) := by
    have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
    infer_instance
  have hcont : Continuous fun x : unitAreaLocus A => SL2.aSL s • x :=
    continuous_const.smul (f := fun _ : unitAreaLocus A => SL2.aSL s) continuous_id
  have hconj : ∀ t : ℝ, SL2.aSL s • R.map (SL2.uSL t • I.G.pr p) =
      SL2.uSL (Real.exp (2 * s) * t) • (SL2.aSL s • R.map (I.G.pr p)) := by
    intro t
    have hsp : I.G.comp (SL2.uSL t • p) ∈ I.G.completeC := by rw [I.G.comp_u]; exact hp
    have hsΩ : I.G.pr (SL2.uSL t • p) ∈ I.G.Ωs := by
      rw [I.G.pr_smul]; exact I.G.smul_Ωs _ _ hpΩ
    rw [← I.G.pr_smul, R.map_pr hsp hsΩ, R.map_pr hp hpΩ, I.G.Rw_uSL hp hz, I.G.pr_smul,
      smul_smul, SL2.aSL_mul_uSL_comm, mul_smul]
  have hR := R.map_pr hp hpΩ
  refine map_eq_of_generic_pair (fun t x => SL2.uSL t • x)
    (fun x => (SL2.continuous_uSL.smul continuous_const).measurable) η
    (fun x => SL2.aSL s • R.map x) (hcont.measurable.comp R.measurable_map)
    (hD.mono fun x hx => (hcont.continuousAt (x := R.map x)).comp (R.continuousAt_map hx))
    (Real.exp_pos _) (I.G.pr p) hconj
    (fun f => (h1 f).congr fun T => (div_eq_inv_mul _ _).symm) ?_
  have e : SL2.aSL s • R.map (I.G.pr p) = I.G.pr (SL2.aSL s • I.G.Rw z p) := by
    rw [hR, I.G.pr_smul]
  rw [e]
  exact fun f => (h2 f).congr fun T => (div_eq_inv_mul _ _).symm

/-- **Lemmas 7.3 and 7.5: no generic pair related by `a_s R_z` with `s ≠ 0`** ("If two
positive-time generic points of the same label are related by `a_q R_z`, then this element
stabilizes the label.  In particular `q = 0`, by Lemma 7.3", tex 2307–2310).

Hypotheses: `h73` (E: **Lemma 7.3**, "For almost every remaining label `η`, the stabilizer of `η`
among the maps `a_q R_w` contains no element with `q ≠ 0`", read downstairs: no `a_s ∘ F` with
`s ≠ 0` preserves `η`, for any realization `F` of `R_z` downstairs); `hR` (G: `RelTransDomain`);
`hgood` (Section 7b); `hC` (Lemma 7.2 a.s.); the pair (data). -/
theorem false_of_genericPair_diag (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (h73 : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s : ℝ} (hs : s ≠ 0) {z : Fin I.G.V.dV → ℝ} (hz : z ∈ I.G.V.K) {p : I.G.Mt}
    (hp : I.G.comp p ∈ I.G.completeC) (hpΩ : I.G.pr p ∈ I.G.Ωs)
    (hpg : IsPositiveGeneric η (I.G.pr p))
    (hqg : IsPositiveGeneric η (I.G.pr (SL2.aSL s • I.G.Rw z p))) : False := by
  obtain ⟨R⟩ := hR z hz
  exact h73 s hs z hz R
    (I.map_eq_of_genericPair_diag R hz s η (I.ae_mem_D R η hgood hC) hp hpΩ hpg hqg)

end StratumInputs

end Thm18

end RationalBilliards
