/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.StageObjects

/-!
# The forward contracting space of `𝓑` and the exceptional centres of Lemma 11.5

`fwdSub`: the lower space `N = Ê^-` of Lemma 11.4, defined from the relative cocycle as the forward
contracting subspace; `Exc115`: the exceptional set of centres of Lemma 11.5 at one scale, and its
cost at the matched centres (`measure_bad_centers_le`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace StageRelV7

open Dynamics Moduli Thm18 StratumRel RelDirections StageRelV6

section Fwd

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the cocycle identity for `relArel` -/
lemma relArel_mul (G : Cover (g := g) (κ := κ) μ) (a b : SL(2, ℝ)) (x : unitAreaLocus A)
    (v : Vrel G) : relArel G (a * b) x v = relArel G a (b • x) (relArel G b x v) := by
  simp only [relArel_apply, Matrix.mulVec_mulVec, RelCocycle.M_mul]

lemma relArel_one (G : Cover (g := g) (κ := κ) μ) (x : unitAreaLocus A) (v : Vrel G) :
    relArel G 1 x v = v := by
  simp only [relArel_apply, RelCocycle.M_one, Matrix.one_mulVec]

lemma aSL_succ (k : ℕ) : SL2.aSL ((k + 1 : ℕ) : ℝ) = SL2.aSL (k : ℝ) * SL2.aSL 1 := by
  rw [SL2.aSL_mul]; push_cast; rfl

/-- **The forward contracting subspace of `𝓑`** at `x`: the vectors whose forward transport
`M(a_k, x) v` decays exponentially.  "On affine regular points let `N = Ê^-` be the lifted forward
contracting balanced Lagrangian" (tex 4538–4539): `N` is defined here **intrinsically** from the
relative cocycle (`Cover.relCocycle`), by its forward characterization ("`N` is equivariant
under the lower triangular group by its forward characterization", tex 4567–4568). -/
def fwdSub (G : Cover (g := g) (κ := κ) μ) (x : unitAreaLocus A) : Submodule ℝ (Vrel G) where
  carrier := {v | ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ k : ℕ,
    ‖relArel G (SL2.aSL (k : ℝ)) x v‖ ≤ C * Real.exp (-(δ * k))}
  zero_mem' := ⟨1, one_pos, 0, fun k => by simp⟩
  add_mem' := by
    rintro u v ⟨δ₁, hδ₁, C₁, h₁⟩ ⟨δ₂, hδ₂, C₂, h₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, |C₁| + |C₂|, fun k => ?_⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : Real.exp (-(δ₁ * k)) ≤ Real.exp (-(min δ₁ δ₂ * k)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left δ₁ δ₂])
    have e2 : Real.exp (-(δ₂ * k)) ≤ Real.exp (-(min δ₁ δ₂ * k)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right δ₁ δ₂])
    rw [map_add]
    calc ‖relArel G (SL2.aSL (k : ℝ)) x u + relArel G (SL2.aSL (k : ℝ)) x v‖
        ≤ ‖relArel G (SL2.aSL (k : ℝ)) x u‖ + ‖relArel G (SL2.aSL (k : ℝ)) x v‖ := norm_add_le _ _
      _ ≤ C₁ * Real.exp (-(δ₁ * k)) + C₂ * Real.exp (-(δ₂ * k)) := add_le_add (h₁ k) (h₂ k)
      _ ≤ |C₁| * Real.exp (-(min δ₁ δ₂ * k)) + |C₂| * Real.exp (-(min δ₁ δ₂ * k)) := by
          refine add_le_add ?_ ?_
          · exact (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
          · exact (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le).trans
              (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
      _ = (|C₁| + |C₂|) * Real.exp (-(min δ₁ δ₂ * k)) := by ring
  smul_mem' := by
    rintro c v ⟨δ, hδ, C, h⟩
    refine ⟨δ, hδ, |c| * C, fun k => ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg c)

lemma mem_fwdSub {G : Cover (g := g) (κ := κ) μ} {x : unitAreaLocus A} {v : Vrel G} :
    v ∈ fwdSub G x ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ k : ℕ,
      ‖relArel G (SL2.aSL (k : ℝ)) x v‖ ≤ C * Real.exp (-(δ * k)) := Iff.rfl

/-- **`a_1`-equivariance of the forward contracting subspace, at every point**: `N_{a_1 x} =
M(a_1, x) N_x` (cocycle identity only). -/
theorem fwdSub_aSL_one (G : Cover (g := g) (κ := κ) μ) (x : unitAreaLocus A) :
    fwdSub G (SL2.aSL 1 • x) =
      (fwdSub G x).map (relArel G (SL2.aSL 1) x : Vrel G →ₗ[ℝ] Vrel G) := by
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨δ, hδ, C, h⟩
    refine ⟨(relArel G (SL2.aSL 1) x).symm w, ⟨δ, hδ, |C| * Real.exp δ +
      ‖relArel G (SL2.aSL ((0 : ℕ) : ℝ)) x ((relArel G (SL2.aSL 1) x).symm w)‖, fun k => ?_⟩,
      LinearEquiv.apply_symm_apply _ _⟩
    rcases k with _ | k
    · simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      have : 0 ≤ |C| * Real.exp δ := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      linarith
    · rw [aSL_succ, relArel_mul, LinearEquiv.apply_symm_apply]
      have hk := h k
      have hexp : Real.exp (-(δ * k)) = Real.exp δ * Real.exp (-(δ * ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h0 : 0 ≤ ‖relArel G (SL2.aSL ((0 : ℕ) : ℝ)) x ((relArel G (SL2.aSL 1) x).symm w)‖ :=
        norm_nonneg _
      have hp : 0 ≤ Real.exp (-(δ * ((k + 1 : ℕ) : ℝ))) := (Real.exp_pos _).le
      calc _ ≤ C * Real.exp (-(δ * k)) := hk
        _ ≤ |C| * Real.exp (-(δ * k)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ = |C| * Real.exp δ * Real.exp (-(δ * ((k + 1 : ℕ) : ℝ))) := by rw [hexp]; ring
        _ ≤ _ := by nlinarith
  · rintro ⟨v, ⟨δ, hδ, C, h⟩, rfl⟩
    refine ⟨δ, hδ, |C|, fun k => ?_⟩
    rw [← relArel_mul, ← aSL_succ]
    calc _ ≤ C * Real.exp (-(δ * ((k + 1 : ℕ) : ℝ))) := h (k + 1)
      _ ≤ |C| * Real.exp (-(δ * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp (-(δ * k)) := by
          gcongr
          nlinarith

/-- **the regular points of `N`**: the forward contracting subspace has the dimension `n` of a
Lagrangian of `B` (D: "On affine regular points", tex 4538) -/
def relGood (G : Cover (g := g) (κ := κ) μ) (n : ℕ) : Set (unitAreaLocus A) :=
  {x | Module.finrank ℝ (fwdSub G x) = n}

theorem relGood_aSL_one (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (x : unitAreaLocus A) :
    SL2.aSL 1 • x ∈ relGood G n ↔ x ∈ relGood G n := by
  show Module.finrank ℝ (fwdSub G (SL2.aSL 1 • x)) = n ↔ Module.finrank ℝ (fwdSub G x) = n
  rw [fwdSub_aSL_one, LinearEquiv.finrank_map_eq]

/-- **a measurable frame of `N`**: measurable in the point, spanning the forward contracting
subspace at regular points, `0` elsewhere -/
def IsMeasNfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ)
    (N : unitAreaLocus A → Fin n → Vrel G) : Prop :=
  Measurable N ∧ (∀ x ∈ relGood G n, Submodule.span ℝ (Set.range (N x)) = fwdSub G x) ∧
    ∀ x ∉ relGood G n, N x = 0

open Classical in
/-- **a frame of `N`** (a basis of the forward contracting subspace at regular points, `0`
elsewhere), **measurable in the point**: a measurable frame `IsMeasNfr` is chosen if there is one
(there always is: `Sat6.exists_isMeasNfr`), so that the measurability of `PhiH` is a theorem
(`Sat6.measurable_PhiH`).  A basis chosen point by point would not be measurable. -/
noncomputable def relNfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (x : unitAreaLocus A) :
    Fin n → Vrel G :=
  if hN : ∃ N, IsMeasNfr G n N then hN.choose x
  else if h : Module.finrank ℝ (fwdSub G x) = n then
    fun i => (Module.finBasisOfFinrankEq ℝ (fwdSub G x) h i : Vrel G)
  else 0

theorem span_relNfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ) {x : unitAreaLocus A}
    (hx : x ∈ relGood G n) : Submodule.span ℝ (Set.range (relNfr G n x)) = fwdSub G x := by
  have hx' : Module.finrank ℝ (fwdSub G x) = n := hx
  by_cases hN : ∃ N, IsMeasNfr G n N
  · simp only [relNfr, hN, dite_true]
    exact hN.choose_spec.2.1 x hx
  simp only [relNfr, hN, hx', dite_true, dite_false]
  have e : Set.range (fun i => ((Module.finBasisOfFinrankEq ℝ (fwdSub G x) hx' i : fwdSub G x) :
      Vrel G)) = (fwdSub G x).subtype '' Set.range (Module.finBasisOfFinrankEq ℝ (fwdSub G x)
        hx') := by
    rw [← Set.range_comp]; rfl
  rw [e, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]

end Fwd

section Model

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

theorem relNfr_N_a (G : Cover (g := g) (κ := κ) μ) (n : ℕ) :
    ∀ x ∈ relGood G n, Submodule.span ℝ (Set.range (relNfr G n (SL2.aSL 1 • x))) =
      (Submodule.span ℝ (Set.range (relNfr G n x))).map
        (relArel G (SL2.aSL 1) x : Vrel G →ₗ[ℝ] Vrel G) := by
  intro x hx
  rw [span_relNfr G n ((relGood_aSL_one G n x).2 hx), span_relNfr G n hx, fwdSub_aSL_one]

/-- **The relative plane model on the stratum with `N` and its regular set built from the
cocycle**: `RelPlaneModel` with `Arel = M(g, x)` of `Cover.relCocycle` (`relArel`), the lower
space `N = fwdSub` (forward contracting subspace), `Good = relGood` (`dim N = n`), the frame
`relNfr` (a basis of `N`); `good_a`, `N_a` are **proved** (`relGood_aSL_one`, `relNfr_N_a`).
The only data are the bundle chart of the walk space `Z`: `proj`, `plane` with their
equivariances (D: "Right translation makes it equivariant"; for the concrete trivialized bundle
`RelTriv` they hold by definition). -/
noncomputable def relPlaneModelFwd (G : Cover (g := g) (κ := κ) μ) {Z : Type*}
    [MulAction SL(2, ℝ) Z] (n : ℕ) (proj : Z → unitAreaLocus A) (plane : Z → Submodule ℝ (Vrel G))
    (hproj : ∀ (h : SL(2, ℝ)) z, proj (h • z) = h • proj z)
    (hplane : ∀ (h : SL(2, ℝ)) z,
      plane (h • z) = (plane z).map (relArel G h (proj z) : Vrel G →ₗ[ℝ] Vrel G)) :
    RelPlaneModel (unitAreaLocus A) Z (Vrel G) n :=
  relPlaneModelStratum G proj plane hproj hplane (relNfr G n) (relGood G n) (relGood_aSL_one G n)
    (relNfr_N_a G n)

/-- **The bundle of `d`-planes of `𝓑` over the stratum, trivialized by the cocycle**: pairs
`(x, P)` with `dim P = d`, with the action `h (x, P) = (h x, M(h, x) P)` (tex 4537: "Run the
forward walk on `d₀`-planes in `𝓑`"). -/
@[ext]
structure RelTriv (G : Cover (g := g) (κ := κ) μ) (d : ℕ) where
  /-- the base point -/
  x : unitAreaLocus A
  /-- the plane -/
  P : Submodule ℝ (Vrel G)
  /-- its dimension -/
  hP : Module.finrank ℝ P = d

lemma relArel_one_lin (G : Cover (g := g) (κ := κ) μ) (x : unitAreaLocus A) :
    (relArel G 1 x : Vrel G →ₗ[ℝ] Vrel G) = LinearMap.id :=
  LinearMap.ext fun v => relArel_one G x v

lemma relArel_mul_lin (G : Cover (g := g) (κ := κ) μ) (a b : SL(2, ℝ)) (x : unitAreaLocus A) :
    (relArel G (a * b) x : Vrel G →ₗ[ℝ] Vrel G) =
      (relArel G a (b • x) : Vrel G →ₗ[ℝ] Vrel G) ∘ₗ (relArel G b x : Vrel G →ₗ[ℝ] Vrel G) :=
  LinearMap.ext fun v => relArel_mul G a b x v

noncomputable instance (G : Cover (g := g) (κ := κ) μ) (d : ℕ) :
    MulAction SL(2, ℝ) (RelTriv G d) where
  smul h z := ⟨h • z.x, z.P.map (relArel G h z.x : Vrel G →ₗ[ℝ] Vrel G), by
    rw [LinearEquiv.finrank_map_eq]; exact z.hP⟩
  one_smul z := by
    ext1
    · exact one_smul _ _
    · show z.P.map (relArel G 1 z.x : Vrel G →ₗ[ℝ] Vrel G) = z.P
      rw [relArel_one_lin, Submodule.map_id]
  mul_smul a b z := by
    ext1
    · exact mul_smul _ _ _
    · show z.P.map (relArel G (a * b) z.x : Vrel G →ₗ[ℝ] Vrel G) =
        (z.P.map (relArel G b z.x : Vrel G →ₗ[ℝ] Vrel G)).map
          (relArel G a (b • z.x) : Vrel G →ₗ[ℝ] Vrel G)
      rw [relArel_mul_lin, Submodule.map_comp]

end Model

section External

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the column span of a matrix -/
def colSpan {D d : ℕ} (F : Matrix (Fin D) (Fin d) ℝ) : Submodule ℝ (Fin D → ℝ) :=
  Submodule.span ℝ (Set.range fun j i => F i j)

/-- **Oseledets' multiplicative ergodic theorem for the relative cocycle on `𝓑`, in the volume
form, with the spectrum of Theorem 1.11.**

Source [Oseledets 1968, Theorem; in the form of Ruelle 1979, Theorem 1.1 and Raghunathan
1979]: *for an invertible measurable cocycle `M(a_k, x)` over a measure-preserving map with
`log⁺‖M^{±1}‖ ∈ L¹`, at almost every `x` there are exponents `χ₁(x) ≥ … ≥ χ_D(x)` (with
multiplicity) and a filtration by the subspaces `V^{(j)}(x) = {v : lim (1/k) log ‖M(a_k,x)v‖
≤ χ_j(x)}`; the limit `lim (1/k) log ‖M(a_k, x) v‖` exists for every `v ≠ 0`, `dim V^{(j)}(x)`
is the number of exponents `≤ χ_j(x)`, and for a `p`-plane `P` with `P ∩ V^{(p+1)}(x) = 0`
(when `χ_p > χ_{p+1}`) the `p`-volume grows at the rate `χ₁ + … + χ_p`*.

Specialization (Theorem 1.11 and the structure of `𝓑 = π⁻¹B`): the exponents on `𝓑` are
`λ₁ ≥ … ≥ λ_n > 0` (absolute, positive), `0` with multiplicity `r = dim K` (the cocycle is the
identity on `K`), `-λ_n ≥ … ≥ -λ₁`; hence the subspace of negative exponents is the forward
contracting subspace `fwdSub` of dimension `n` (field `hdim`), and a `d₀ = n + r`-plane meeting it
trivially grows at the rate `Λ = λ₁ + … + λ_n = Λ_n` (field `hvol`, Euclidean volumes `gramDet` in
the coordinates of `Cover.relCocycle`).  Tex 4538, 4584–4587: "At an affine regular point the
unique fastest `d₀`-wedge in `𝓑` has exponent `Λ_n` … The top plane is `Ê^+ + K`, and the other
exterior components each contain a factor from `N`".  Nothing beyond the source's conclusion at
almost every point is asserted. -/
structure OseledetsRelX (G : Cover (g := g) (κ := κ) μ) (μ₀ : Measure (unitAreaLocus A))
    (n d₀ : ℕ) (Λ : ℝ) : Prop where
  hdim : ∀ᵐ x ∂μ₀, x ∈ relGood G n
  hvol : ∀ᵐ x ∂μ₀, ∀ F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin d₀) ℝ, 0 < gramDet F →
    IsCompl (colSpan F) (fwdSub G x) →
    Tendsto (fun k : ℕ => Real.log (gramDet (G.relCocycle.M (SL2.aSL (k : ℝ)) x * F)) /
      (2 * k)) atTop (𝓝 Λ)

/-- **The hypothesis `hosel` of Lemma 11.4 from Oseledets** (`OseledetsRelX`) and the comparison
of the `J`-volume increment `cJ` with the Euclidean volume increment in the coordinates of the
cocycle (`hcmpJ`, G/E: "the uniform systole moment allow the switch to the `J` norm"; it holds with
difference `0` when `cJ` is the Euclidean volume increment of a frame). `Fz` (D) is a frame of the
plane of `z`. -/
theorem hosel_of_oseledets (G : Cover (g := g) (κ := κ) μ) {Z : Type*}
    (μ₀ : Measure (unitAreaLocus A))
    (n d₀ : ℕ) (Λ : ℝ) (O : OseledetsRelX G μ₀ n d₀ Λ) (proj : Z → unitAreaLocus A)
    (plane : Z → Submodule ℝ (Vrel G)) (Fz : Z → Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin d₀) ℝ)
    (hFz : ∀ z, 0 < gramDet (Fz z) ∧ colSpan (Fz z) = plane z) (cJ : ℕ → Z → ℝ)
    (hcmpJ : ∀ᵐ x ∂μ₀, ∀ z, proj z = x → Tendsto (fun k : ℕ => (cJ k z -
      (Real.log (gramDet (G.relCocycle.M (SL2.aSL (k : ℝ)) x * Fz z)) -
        Real.log (gramDet (Fz z))) / 2) / k) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ₀, ∀ z, proj z = x →
      IsCompl (plane z) (Submodule.span ℝ (Set.range (relNfr G n x))) →
      Tendsto (fun k : ℕ => cJ k z / k) atTop (𝓝 Λ) := by
  filter_upwards [O.hdim, O.hvol, hcmpJ] with x hg hv hc z hz hcompl
  rw [span_relNfr G n hg] at hcompl
  have h1 := hv (Fz z) (hFz z).1 (by rw [(hFz z).2]; exact hcompl)
  have h2 := hc z hz
  have h3 : Tendsto (fun k : ℕ => Real.log (gramDet (Fz z)) / (2 * k)) atTop (𝓝 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (Real.log (gramDet (Fz z)) / 2)
    refine this.congr fun k => ?_
    rw [div_div]
  have h4 := h2.add (h1.sub h3)
  rw [zero_add, sub_zero] at h4
  refine h4.congr fun k => ?_
  ring

/-- **Eskin–Filip–Wright [EFW18, Definition 2.2 and Theorem 1.2(1)], for invariant annihilator
families of essential spans in `∧ⁿ𝓑`.**

Source (verbatim): Definition 2.2: "The algebraic hull for a cocycle `V → X` over an `A`-action
is the collection of all groups `G_x ⊂ GL(V_x)` such that `G_x` is the largest group preserving the
fibers of all the `A`-invariant line subbundles of tensor power constructions on `V`."  Theorem
1.2(1): "The algebraic hulls `A_{p(TM)}` and `A_{TM}` are the full group of endomorphisms that
respect the symplectic form, the tautological plane, and, in the case of `TM`, the kernel of the
map `p` from relative to absolute cohomology."  "An endomorphism respects `ker(p)` if it acts as
the identity on `ker(p)`; in that case it respects the symplectic form if the induced map on the
image in `H¹` preserves the symplectic form."  (Setting: an ergodic `SL(2,ℝ)`-invariant
probability measure on an affine invariant submanifold.)

Form used: the shears `v ↦ v + f(π v)`, `f : B → K` (zero on the tautological plane, which is not
in `B`), act as the identity on `K` and on absolute cohomology and preserve the tautological plane,
so they lie in the hull (tex 4553–4556, 4627–4631); the annihilator of an essential span of a
measurable family of `n`-frames whose span is `SL(2,ℝ)`-equivariant is an invariant subbundle of
the dual of `∧ⁿ𝓑` (a tensor construction; equivalently its determinant line is an invariant line,
"by exterior alternation", tex 4549–4551), so it is preserved at almost every point.  The
hypotheses of the source (invariance and ergodicity of `μ₀`, measurability of the family,
invariance of the subbundle) are kept as premises; nothing beyond the source is asserted.  The
measurability of the annihilator family of a jointly measurable frame family is the paper's "It is
measurable, for example as the range of the integral of the orthogonal projections" (tex
4544–4546).  The measure `ρ` on the parameter space is required to be s-finite: then for each `a`
the function `x ↦ ρ {s | a (Φ x s) ≠ 0}` is measurable (Tonelli) and the annihilator family is a
genuinely measurable subbundle, which is what the source constrains (for an arbitrary `ρ`, e.g.
counting measure on a discrete copy of the locus, the annihilator family need not be measurable).
-/
def EFW18X {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (μ₀ : Measure (unitAreaLocus A))
    (n : ℕ) : Prop :=
  (∀ h : SL(2, ℝ), μ₀.map (fun x => h • x) = μ₀) → ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀ →
  ∀ (S : Type) [MeasurableSpace S] (ρ : Measure S) [SFinite ρ]
    (Φ : unitAreaLocus A → S → Fin n → Vrel I.G),
    Measurable (fun p : unitAreaLocus A × S => Φ p.1 p.2) →
    (∀ (h : SL(2, ℝ)) x (a : Vrel I.G [⋀^Fin n]→ₗ[ℝ] ℝ),
      a ∈ essAnn ρ (Φ (h • x)) ↔
        a.compLinearMap (relArel I.G h x : Vrel I.G →ₗ[ℝ] Vrel I.G) ∈ essAnn ρ (Φ x)) →
    ∀ᵐ x ∂μ₀, ∀ a ∈ essAnn ρ (Φ x),
      ∀ f : (Fin (2 * ((I.G.V.N - 2) / 2)) → ℝ) →ₗ[ℝ] Vrel I.G, relPi I ∘ₗ f = 0 →
        a.compLinearMap (shear (relPi I) f) ∈ essAnn ρ (Φ x)

/-- the transported decaying frames over the whole group: `Φ_x(g) = A(g, x)⁻¹ N_{g x}` (the
generating lines of the essential span `𝒲_Z`, tex 4540–4543) -/
noncomputable def PhiH (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (x : unitAreaLocus A)
    (h : SL(2, ℝ)) : Fin n → Vrel G :=
  fun k => (relArel G h x).symm (relNfr G n (h • x) k)

lemma PhiH_smul (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (h : SL(2, ℝ)) (x : unitAreaLocus A)
    (g' : SL(2, ℝ)) :
    PhiH G n (h • x) g' = fun k => relArel G h x (PhiH G n x (g' * h) k) := by
  funext k
  simp only [PhiH]
  rw [mul_smul]
  apply (relArel G g' (h • x)).injective
  rw [LinearEquiv.apply_symm_apply, ← relArel_mul, LinearEquiv.apply_symm_apply]

/-- **The essential span over the group is equivariant** ("Right translation makes it
equivariant", tex 4546–4547), for a measure `ηH` on `SL(2, ℝ)` in the class of Haar measure,
whose null sets are invariant under right translation (`hqi`, D: "against an equivalent
probability measure"; Haar measure of the unimodular group `SL(2, ℝ)` is right invariant). -/
theorem essAnn_PhiH_smul (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (ηH : Measure SL(2, ℝ))
    (hqi : ∀ (h : SL(2, ℝ)) (s : Set SL(2, ℝ)), ηH ((fun g' => g' * h) ⁻¹' s) = 0 ↔ ηH s = 0)
    (h : SL(2, ℝ)) (x : unitAreaLocus A) (a : Vrel G [⋀^Fin n]→ₗ[ℝ] ℝ) :
    a ∈ essAnn ηH (PhiH G n (h • x)) ↔
      a.compLinearMap (relArel G h x : Vrel G →ₗ[ℝ] Vrel G) ∈ essAnn ηH (PhiH G n x) := by
  show (∀ᵐ s ∂ηH, a (PhiH G n (h • x) s) = 0) ↔
    (∀ᵐ s ∂ηH, a.compLinearMap (relArel G h x : Vrel G →ₗ[ℝ] Vrel G) (PhiH G n x s) = 0)
  have e : ∀ s, a (PhiH G n (h • x) s) =
      a.compLinearMap (relArel G h x : Vrel G →ₗ[ℝ] Vrel G) (PhiH G n x (s * h)) := by
    intro s
    rw [PhiH_smul]
    rfl
  simp only [e, ae_iff]
  exact hqi h {s | ¬ a.compLinearMap (relArel G h x : Vrel G →ₗ[ℝ] Vrel G) (PhiH G n x s) = 0}

end External

section Growth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The hypothesis `hshear` of Lemma 11.4 from [EFW18]** (`EFW18X`), for the essential span over
the group (`PhiH`, equivariant by `essAnn_PhiH_smul`), and the reduction to the horocycle `hhoro`
(Remark 11.3: "The same span is obtained for `g = u_s`. Indeed, `N` is equivariant under the lower
triangular group by its forward characterization, and multiplication of a lower triangular element
by `u_s` gives the open Haar-conull cell, with the central sign included. Fubini's theorem gives
this assertion before fixing `Z`"; "This justifies the reduction of the essential span from Haar
measure to the horocycle", tex 4566–4569, 4610–4620).  `hinv, herg` (D): `μ₀` is the affine measure
(invariant, ergodic: statement of Theorem 1.10); `ηH, hqi` (D): a measure in the Haar class,
s-finite (`[SFinite ηH]`, required by `EFW18X`; the paper's "equivalent probability measure");
`hΦm` (D): measurability of the generating frames ("It is measurable", tex 4544). -/
theorem hshear_of_EFW18 {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (μ₀ : Measure (unitAreaLocus A)) (n : ℕ) (EFW : EFW18X I μ₀ n)
    (hinv : ∀ h : SL(2, ℝ), μ₀.map (fun x => h • x) = μ₀)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀) (ηH : Measure SL(2, ℝ)) [SFinite ηH]
    (hqi : ∀ (h : SL(2, ℝ)) (s : Set SL(2, ℝ)), ηH ((fun g' => g' * h) ⁻¹' s) = 0 ↔ ηH s = 0)
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) => PhiH I.G n p.1 p.2)
    (hhoro : ∀ᵐ x ∂μ₀,
      essAnn ηH (PhiH I.G n x) = essAnn volume (fun s : ℝ => PhiH I.G n x (SL2.uSL s))) :
    ∀ᵐ x ∂μ₀, ∀ a ∈ essAnn volume (fun s : ℝ => PhiH I.G n x (SL2.uSL s)),
      ∀ f : (Fin (2 * ((I.G.V.N - 2) / 2)) → ℝ) →ₗ[ℝ] Vrel I.G, relPi I ∘ₗ f = 0 →
        a.compLinearMap (shear (relPi I) f) ∈
          essAnn volume (fun s : ℝ => PhiH I.G n x (SL2.uSL s)) := by
  filter_upwards [EFW hinv herg SL(2, ℝ) ηH (PhiH I.G n) hΦm
    (essAnn_PhiH_smul I.G n ηH hqi), hhoro] with x hx hh
  rw [← hh]
  exact hx

/-- **Lemma 11.4 (forward growth in degree `d₀`) on the stratum, with the plane model built from
the cocycle and the two external theorems stated as hypotheses.** In detail:
* the lower space `N`, its frame and regular set are **built** (`relPlaneModelFwd`: `N = fwdSub`,
  `Good = relGood`, `good_a`, `N_a` proved); the bundle chart `proj, plane, hproj, hplane` of the
  walk space `Z` (D) remains (for the trivialized bundle `RelTriv` it is constructed);
* `hgoodx` and `hosel` are **derived** (`hosel_of_oseledets`) from `O : OseledetsRelX` (Oseledets
  with the spectrum of Theorem 1.11) and the comparison `hcmpJ` with the frame `Fz, hFz` (D);
* `hshear` is **derived** (`hshear_of_EFW18`) from `EFW : EFW18X` (X: [EFW18, Def. 2.2, Thm
  1.2(1)]) with `hinv, herg` (D: the affine measure), `ηH, hqi, hΦm` (D), `hhoro` (Remark 11.3);
* all other hypotheses as in `rel_forward_growth_stratum` (star norm and systole moment: `hcmp`
  derived there by `hcmp_of_moment`; `hdense` E Lemma 4.1; `hclass` E/G). -/
theorem rel_forward_growth_stratum2 {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction SL(2, ℝ) Z] (Gw : GrowthSetup Z ι) (μ₀ : Measure (unitAreaLocus A))
    (proj : Z → unitAreaLocus A) (plane : Z → Submodule ℝ (Vrel I.G))
    (hproj : ∀ (h : SL(2, ℝ)) z, proj (h • z) = h • proj z)
    (hplane : ∀ (h : SL(2, ℝ)) z,
      plane (h • z) = (plane z).map (relArel I.G h (proj z) : Vrel I.G →ₗ[ℝ] Vrel I.G))
    (hπp : Measurable proj)
    (hBadm : MeasurableSet (relPlaneModelFwd I.G ((I.G.V.N - 2) / 2) proj plane hproj hplane).Bad)
    (hdim : ∀ z, Module.finrank ℝ (plane z) = (I.G.V.N - 2) / 2 + I.G.V.r) (Λ : ℝ)
    -- Oseledets (X) and the switch to the `J` norm
    (O : OseledetsRelX I.G μ₀ ((I.G.V.N - 2) / 2) ((I.G.V.N - 2) / 2 + I.G.V.r) Λ)
    (Fz : Z → Matrix (Fin (I.G.V.N - 2 + I.G.V.r)) (Fin ((I.G.V.N - 2) / 2 + I.G.V.r)) ℝ)
    (hFz : ∀ z, 0 < gramDet (Fz z) ∧ colSpan (Fz z) = plane z) (cJ : ℕ → Z → ℝ)
    (hcmpJ : ∀ᵐ x ∂μ₀, ∀ z, proj z = x → Tendsto (fun k : ℕ => (cJ k z -
      (Real.log (gramDet (I.G.relCocycle.M (SL2.aSL (k : ℝ)) x * Fz z)) -
        Real.log (gramDet (Fz z))) / 2) / k) atTop (𝓝 0))
    -- the star norm and the systole moment
    (nS nJ : ℕ → Z → ℝ) (Cz ℓr : unitAreaLocus A → ℝ)
    (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    (hc : ∀ (k : ℕ) z, Gw.c (SL2.aSL k) z = Real.log (nS k z / nS 0 z))
    (hcJ : ∀ (k : ℕ) z, cJ k z = Real.log (nJ k z / nJ 0 z))
    (hpos : ∀ k z, 0 < nJ k z) (hlow : ∀ k z, nJ k z ≤ nS k z)
    (hup : ∀ (k : ℕ) z, nS k z ≤ Cz (SL2.aSL k • proj z) * nJ k z)
    {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 ≤ q) (hCz : ∀ x, Cz x ≤ C₀ * Real.exp (q * ℓr x))
    {p : ℝ} (hp : 0 < p) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓr (SL2.aSL k • x))) ∂μ₀ ≤ M)
    -- [EFW18] (X) and the horocycle reduction
    (EFW : EFW18X I μ₀ ((I.G.V.N - 2) / 2))
    (hinv : ∀ h : SL(2, ℝ), μ₀.map (fun x => h • x) = μ₀)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀) (ηH : Measure SL(2, ℝ)) [SFinite ηH]
    (hqi : ∀ (h : SL(2, ℝ)) (s : Set SL(2, ℝ)), ηH ((fun g' => g' * h) ⁻¹' s) = 0 ↔ ηH s = 0)
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) =>
      PhiH I.G ((I.G.V.N - 2) / 2) p.1 p.2)
    (hhoro : ∀ᵐ x ∂μ₀, essAnn ηH (PhiH I.G ((I.G.V.N - 2) / 2) x) =
      essAnn volume (fun s : ℝ => PhiH I.G ((I.G.V.N - 2) / 2) x (SL2.uSL s)))
    -- Lemma 4.1 density, walk and classification
    (hdense : ∀ᵐ x ∂μ₀, FrameDense (relJ I) volume (fun s => frameOf (fun k => relPi I
      ((relPlaneModelFwd I.G ((I.G.V.N - 2) / 2) proj plane hproj hplane).Ψ x s k))))
    (hc_diag : ∃ b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, |Gw.c (SL2.aSL t) z| ≤ b)
    (hact_a : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hf_inv : ∀ (a : ι) (g : SL(2, ℝ)) (z : Z), Gw.f a (g • z) = ⊤ ↔ Gw.f a z = ⊤)
    (hclass : ∀ ν' : Measure Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | Gw.f a z = ⊤} = 0) → ν'.map proj = μ₀)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ⊤) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      Gw.toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Z | ε * N < |Gw.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤
          C * Real.exp (-c * N) :=
  rel_forward_growth_stratum I Gw μ₀ proj plane hproj hplane (relNfr I.G _) (relGood I.G _)
    (relGood_aSL_one I.G _) (relNfr_N_a I.G _) hπp hBadm hdim O.hdim cJ Λ
    (hosel_of_oseledets I.G μ₀ _ _ Λ O proj plane Fz hFz cJ hcmpJ) nS nJ Cz ℓr hℓr hc hcJ hpos
    hlow hup hC₀ hq hCz hp hM hmom
    (hshear_of_EFW18 I μ₀ _ EFW hinv herg ηH hqi hΦm hhoro) hdense hc_diag hact_a hf_inv hclass
    hε Cb hCb

end Growth

section Links

open MixedCase RelForecastTests

/-- **The link `hlink` of `h3_of_forward_growth` from the star norm** (derived, not assumed): if
the walk cocycle is the logarithmic increment of the star norm (`hc`, D: "Run the forward walk …
with the logarithmic increment of the norm `‖·‖_*`"), the Gram determinants are the squared
`J`-volumes of the wedge before and after transport (`hJ0`, `hJ1`, D: `gramDet` is the squared
`J`-volume in `J`-orthonormal coordinates), and the star norm is squeezed between the `J`
norm and `C_Z` times it (`hlow0`, `hlow1`, `hup`, G: "`‖w‖_J ≤ ‖w‖_* ≤ C^{d₀} r_Z^{-2d₀} ‖w‖_J`",
tex 4644–4646), then the comparison error is `Err = log C_Z` at the end point and the
transport of a nondegenerate wedge is nondegenerate. -/
theorem hlink_of_star {Zc Zp : Type*} (c : SL(2, ℝ) → Zp → ℝ) (Φ : Zc × ℝ → Zp) (N : ℕ)
    {d i : ℕ} (W : Zc × ℝ → Matrix (Fin d) (Fin i) ℝ)
    (T₂ : Zc → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ) (nS0 nJ0 : Zc × ℝ → ℝ)
    (nS1 nJ1 Cz1 : ℝ × (Zc × ℝ) → ℝ)
    (hc : ∀ t z b, c (SL2.aSL N * SL2.uSL t) (Φ (z, b)) = Real.log (nS1 (t, (z, b)) / nS0 (z, b)))
    (hJ0 : ∀ z b, gramDet (W (z, b)) = nJ0 (z, b) ^ 2)
    (hJ1 : ∀ t z b, gramDet (T₂ z b t * W (z, b)) = nJ1 (t, (z, b)) ^ 2)
    (hpos0 : ∀ z b, 0 < nJ0 (z, b)) (hpos1 : ∀ t z b, 0 < nJ1 (t, (z, b)))
    (hlow0 : ∀ z b, nJ0 (z, b) ≤ nS0 (z, b)) (hlow1 : ∀ t z b, nJ1 (t, (z, b)) ≤ nS1 (t, (z, b)))
    (hup : ∀ t z b, nS1 (t, (z, b)) ≤ Cz1 (t, (z, b)) * nJ1 (t, (z, b))) :
    (∀ t z b, 0 < gramDet (W (z, b)) → 0 < gramDet (T₂ z b t * W (z, b))) ∧
    (∀ t z b, 0 < gramDet (W (z, b)) →
      2 * c (SL2.aSL N * SL2.uSL t) (Φ (z, b)) - 2 * Real.log (Cz1 (t, (z, b))) ≤
        Real.log (gramDet (T₂ z b t * W (z, b))) - Real.log (gramDet (W (z, b)))) := by
  refine ⟨fun t z b _ => by rw [hJ1]; exact pow_pos (hpos1 t z b) 2, fun t z b _ => ?_⟩
  have h0 := hpos0 z b
  have h1 := hpos1 t z b
  have hS0 : 0 < nS0 (z, b) := h0.trans_le (hlow0 z b)
  have hS1 : 0 < nS1 (t, (z, b)) := h1.trans_le (hlow1 t z b)
  have hCz : 0 < Cz1 (t, (z, b)) := by
    by_contra hcon
    push Not at hcon
    have := hup t z b
    nlinarith
  rw [hc, hJ0, hJ1, Real.log_pow, Real.log_pow, Real.log_div hS1.ne' hS0.ne']
  have l0 := Real.log_le_log h0 (hlow0 z b)
  have l1 := Real.log_le_log hS1 (hup t z b)
  rw [Real.log_mul hCz.ne' h1.ne'] at l1
  push_cast
  linarith

/-- **The comparison error `hErr` from the systole moment** (Markov; derived): if
`Err ≤ log C₀ + q ℓ` (G: "`C_Z = C^{d₀} r_Z^{-2d₀}`", `ℓ = -log r` of the end point) and
`∫ e^{p ℓ} ≤ M` (the systole moment (2.2) at the end point distribution: "the uniform systole
moment allow the switch to the `J` norm"), then `{a < Err}` has mass at most
`M / e^{p (a - log C₀)/q}`. -/
theorem hErr_of_moment {Ω' : Type*} [MeasurableSpace Ω'] (ρ : Measure Ω') (ℓ : Ω' → ℝ)
    (hℓ : Measurable ℓ) {C₀ q p : ℝ} (hq : 0 < q) (hp : 0 < p) {M : ℝ≥0∞}
    (hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (p * ℓ ω)) ∂ρ ≤ M) (Err : Ω' → ℝ)
    (hErr : ∀ ω, Err ω ≤ Real.log C₀ + q * ℓ ω) (a : ℝ) :
    ρ {ω | a < Err ω} ≤ M / ENNReal.ofReal (Real.exp (p * (a - Real.log C₀) / q)) := by
  set t := p * (a - Real.log C₀) / q with ht
  have hsub : {ω | a < Err ω} ⊆
      {ω | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (p * ℓ ω))} := by
    intro ω hω
    have h1 : a - Real.log C₀ < q * ℓ ω := by
      have := hErr ω; simp only [mem_ofPred_eq] at hω; linarith
    have h2 : t ≤ p * ℓ ω := by
      rw [ht, div_le_iff₀ hq]
      nlinarith
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2)
  have hpos : ENNReal.ofReal (Real.exp t) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos t
  have hmk := mul_meas_ge_le_lintegral₀
    (f := fun ω => ENNReal.ofReal (Real.exp (p * ℓ ω))) (μ := ρ)
    ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (hℓ.const_mul p))).aemeasurable) (ENNReal.ofReal (Real.exp t))
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ((mul_le_mul_right (measure_mono hsub) _).trans hmk).trans hmom

end Links

section Centers

open MixedCase RelForecastTests

/-- **The output of Lemma 11.5 at one scale: the exceptional set of centers.**  A probability
space of earlier centers `Z` (the original measure `ρ_j`), the transports `T z s = A(a_R u_s)`,
a parameter space `P` with the admissible parameters `S` (hyperplanes `K₀` and pencils
`W(s) = v + s w`) and their frames `Mf, vf, wf`; a measurable set `B` of mass `≤ bound` off
which (11.5) holds simultaneously for all admissible parameters ("Outside mass `Ce^{-cm}` under
`ρ_j`, simultaneously for all these pencils and hyperplanes", tex 4697–4699).  Built from
Lemma 11.4 by `Exc115.ofStar`. -/
structure Exc115 (Λ D η' : ℝ) (L m d i : ℕ) : Type 1 where
  Z : Type
  [mZ : MeasurableSpace Z]
  ν : Measure Z
  T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ
  P : Type
  S : Set P
  Mf : Z → P → Matrix (Fin d) (Fin i) ℝ
  vf : Z → P → Fin d → ℝ
  wf : Z → P → Fin d → ℝ
  B : Set Z
  hBm : MeasurableSet B
  bound : ℝ
  hνB : ν.real B ≤ bound
  hoff : ∀ z, z ∉ B → ∀ p ∈ S, (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
    Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p))) <
      Real.exp (Λ * (L * m) - D * m)}).toReal ≤ η'

attribute [instance] Exc115.mZ

/-- the threshold `m₀` of Lemma 11.5 (`rel_two_interval_of_forward_growth`): it depends only on
the constants -/
noncomputable def m0_115 {Λ ε D c₁ C c₄ C₅ : ℝ} {L : ℕ} (hc₁ : 0 < c₁) (hC : 0 < C) (hc₄ : 0 < c₄)
    (hC₅ : 0 ≤ C₅) (hε : 0 < ε) (hε1 : ε * (L + 3) < (D - 1) / 2) (hε2 : ε * L < (2 - D) / 2) :
    ℕ :=
  Classical.choose (StageRelV6.rel_two_interval_of_forward_growth (Λ := Λ) hc₁ hC hc₄ hC₅ hε hε1
    hε2)

/-- **Lemma 11.5 with the second interval from Lemma 11.4 and the links derived from the star
norm**: the exceptional set of centers.  Inputs: those of
`StageRelV6.rel_two_interval_of_forward_growth` (classified there:
`hfac, hS, hM, hvw, hcont, hmeas, H1, H4` and the constants), with `hgrowth` (Lemma 11.4 at the
intermediate planes, e.g. `rel_forward_growth_stratum2`), and in place of `Err, hpos, hlink, hErr`:
* the star norm (D/G): `nS0, nJ0` (start), `nS1, nJ1, Cz1` (end) with `hc` (D, the walk cocycle
  is the star increment), `hJ0, hJ1` (D, Gram = squared `J`-volume), `hpos0, hpos1` (G,
  nondegenerate wedges), `hlow0, hlow1, hup` (G, "`‖w‖_J ≤ ‖w‖_* ≤ C^{d₀} r_Z^{-2d₀} ‖w‖_J`");
  `hlink`, `hpos` are **derived** (`hlink_of_star`);
* the systole moment at the end point ((2.2)): `ℓ, hℓ, C₀, q, pm, hq, hpm, Mm, hmom` and `hCz` (G:
  `log C_Z ≤ log C₀ + q ℓ`), `hee` (D, order of choices); `hErr` is **derived** (`hErr_of_moment`).
-/
noncomputable def Exc115.ofStar {Λ ε D c₁ C c₄ C₅ : ℝ} {L : ℕ} (hc₁ : 0 < c₁) (hC : 0 < C)
    (hc₄ : 0 < c₄) (hC₅ : 0 ≤ C₅) (hε : 0 < ε) (hε1 : ε * (L + 3) < (D - 1) / 2)
    (hε2 : ε * L < (2 - D) / 2) (m : ℕ) (hm : m0_115 (Λ := Λ) hc₁ hC hc₄ hC₅ hε hε1 hε2 ≤ m)
    (Z : Type) [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {d i : ℕ} (T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (T₁ : Z → ℝ → Matrix (Fin d) (Fin d) ℝ) (T₂ : Z → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hfac : ∀ z b t, T z (b + Real.exp (-(2 * m)) * t) = T₂ z b t * T₁ z b)
    (P : Type) [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] (S : Set P) (hS : S.Nonempty)
    (Mf : Z → P → Matrix (Fin d) (Fin i) ℝ) (vf wf : Z → P → Fin d → ℝ)
    (hM : ∀ z, ∀ p ∈ S, gramDet (Mf z p) = 1)
    (hvw : ∀ z, ∀ p ∈ S, Real.sqrt (gramDet (snocCol (Mf z p) (vf z p))) +
      Real.sqrt (gramDet (snocCol (Mf z p) (wf z p))) = 1)
    (hcont : ∀ z s, Continuous fun p =>
      Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p))))
    (hmeas : ∀ Θ : Z → P, Measurable Θ →
      Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (snocCol (Mf q.1 (Θ q.1))
        (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1))))) ∧
      Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (T q.1 q.2 * snocCol (Mf q.1 (Θ q.1))
        (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1))))))
    {e₁ e₃ e₄ : ℝ} (he₁ : 0 ≤ e₁) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄)
    (H1 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
      (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
      ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤
          gramDet (T₁ p.2.1 p.2.2 * Mf p.2.1 (Θ p.2.1)) ∧
        ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} ≤
        ENNReal.ofReal e₁)
    (Zp : Type) [MeasurableSpace Zp] (cw : SL(2, ℝ) → Zp → ℝ)
    (Φ : (Z → P) → Z × ℝ → Zp) (hΦ : ∀ Θ : Z → P, Measurable Θ → Measurable (Φ Θ))
    {N : ℕ} (hN : (N : ℝ) = (L - 1) * m) {εg ε' eg ee : ℝ}
    (hgrowth : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
      (unifShear.prod ((ν.prod unifStep).map (Φ Θ))).real
        {p : ℝ × Zp | εg * N < |cw (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤ eg)
    -- the star norm
    (nS0 nJ0 : (Z → P) → Z × ℝ → ℝ) (nS1 nJ1 Cz1 : (Z → P) → ℝ × (Z × ℝ) → ℝ)
    (hc : ∀ Θ t z b, cw (SL2.aSL N * SL2.uSL t) (Φ Θ (z, b)) =
      Real.log (nS1 Θ (t, (z, b)) / nS0 Θ (z, b)))
    (hJ0 : ∀ Θ z b, gramDet (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z))) =
      nJ0 Θ (z, b) ^ 2)
    (hJ1 : ∀ Θ t z b, gramDet (T₂ z b t *
      (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z)))) = nJ1 Θ (t, (z, b)) ^ 2)
    (hpos0 : ∀ Θ z b, 0 < nJ0 Θ (z, b)) (hpos1 : ∀ Θ t z b, 0 < nJ1 Θ (t, (z, b)))
    (hlow0 : ∀ Θ z b, nJ0 Θ (z, b) ≤ nS0 Θ (z, b))
    (hlow1 : ∀ Θ t z b, nJ1 Θ (t, (z, b)) ≤ nS1 Θ (t, (z, b)))
    (hup : ∀ Θ t z b, nS1 Θ (t, (z, b)) ≤ Cz1 Θ (t, (z, b)) * nJ1 Θ (t, (z, b)))
    -- the systole moment at the end point
    (ℓ : (Z → P) → ℝ × (Z × ℝ) → ℝ) (hℓ : ∀ Θ : Z → P, Measurable Θ → Measurable (ℓ Θ))
    {C₀ q pm : ℝ} (hq : 0 < q) (hpm : 0 < pm) {Mm : ℝ≥0∞}
    (hmom : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (pm * ℓ Θ ω)) ∂(unifShear.prod (ν.prod unifStep)) ≤ Mm)
    (hCz : ∀ Θ ω, Real.log (Cz1 Θ ω) ≤ Real.log C₀ + q * ℓ Θ ω)
    (hee : Mm / ENNReal.ofReal (Real.exp (pm * (ε' * N - Real.log C₀) / q)) ≤ ENNReal.ofReal ee)
    (hee0 : 0 ≤ ee)
    (hslack : Real.log c₄ + 2 * ((L - 1) * m * (Λ - ε)) ≤ 2 * ((L - 1) * m * (Λ - εg - ε')))
    (he₃' : eg + ee ≤ e₃)
    (H4 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
      (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
      ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 *
          snocCol (Mf p.2.1 (Θ p.2.1)) (wf p.2.1 (Θ p.2.1))))
        ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ ENNReal.ofReal e₄)
    {η' : ℝ} (hη' : 0 < η') :
    Exc115 Λ D η' L m d i :=
  have hex := Classical.choose_spec (StageRelV6.rel_two_interval_of_forward_growth (Λ := Λ) hc₁ hC
    hc₄ hC₅ hε hε1 hε2) m hm Z ν T T₁ T₂ hfac P S hS Mf vf wf hM hvw hcont hmeas he₁ he₃ he₄ H1
    Zp cw Φ hΦ hN hgrowth (fun Θ p => Real.log (Cz1 Θ p))
    (fun Θ t z b => (hlink_of_star cw (Φ Θ) N
      (fun q => T₁ q.1 q.2 * snocCol (Mf q.1 (Θ q.1)) (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1)))
      T₂ (nS0 Θ) (nJ0 Θ) (nS1 Θ) (nJ1 Θ) (Cz1 Θ) (hc Θ) (hJ0 Θ) (hJ1 Θ) (hpos0 Θ) (hpos1 Θ)
      (hlow0 Θ) (hlow1 Θ) (hup Θ)).1 t z b)
    (fun Θ t z b => (hlink_of_star cw (Φ Θ) N
      (fun q => T₁ q.1 q.2 * snocCol (Mf q.1 (Θ q.1)) (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1)))
      T₂ (nS0 Θ) (nJ0 Θ) (nS1 Θ) (nJ1 Θ) (Cz1 Θ) (hc Θ) (hJ0 Θ) (hJ1 Θ) (hpos0 Θ) (hpos1 Θ)
      (hlow0 Θ) (hlow1 Θ) (hup Θ)).2 t z b)
    (fun Θ hΘ hΘS => (hErr_of_moment _ (ℓ Θ) (hℓ Θ hΘ) hq hpm (hmom Θ hΘ hΘS) _ (hCz Θ)
      (ε' * N)).trans hee)
    hee0 hslack he₃' H4 hη'
  { Z := Z
    ν := ν
    T := T
    P := P
    S := S
    Mf := Mf
    vf := vf
    wf := wf
    B := Classical.choose hex
    hBm := (Classical.choose_spec hex).1
    bound := 4 * (e₁ + e₃ + e₄ + 4 * Real.exp (-(ε * m))) / η'
    hνB := (Classical.choose_spec hex).2.1
    hoff := (Classical.choose_spec hex).2.2 }

/-- **The cost of the centers in the exceptional set** ("The tests themselves cost
`O(e^{-c₃m})` in the unrestricted experiment", tex 4884–4885): if the distribution of the
centers of the rows is dominated by `C` times the original measure (`hdom`, G/D), the rows whose
centers lie in the exceptional set `B` of Lemma 11.5 have mass at most `C ν(B)`. -/
theorem measure_bad_centers_le {Ω' Zc : Type*} [MeasurableSpace Ω'] [MeasurableSpace Zc]
    (ρ : Measure Ω') (ν : Measure Zc) (ctr : Ω' → Zc) (hctr : Measurable ctr) (Cd : ℝ≥0∞)
    (hdom : ρ.map ctr ≤ Cd • ν) {B : Set Zc} (hB : MeasurableSet B) :
    ρ (ctr ⁻¹' B) ≤ Cd * ν B := by
  rw [← Measure.map_apply hctr hB]
  exact (hdom B).trans (le_of_eq (by rw [smul_apply, smul_eq_mul]))

end Centers

end StageRelV7
end RationalBilliards
