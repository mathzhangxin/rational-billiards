/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The linear correction before radial normalization (Section 8.3 and Lemma 8.3)

The linear algebra of the equation (8.7), "Solve `v₀ = R_T h₀ π_D (x + v₀)`": the corrected point
lies in `D'` (`correction_mem_graph`), every point of `D'` arises, and the solution is unique,
linear in `x` and small. The change of variables: section volume as cone measure
(`sectionMeasure`), and "The section Jacobian" (`sectionMeasure_inter_preimage_le`).
-/

open MeasureTheory Set Module
open scoped ENNReal Pointwise

namespace RationalBilliards

/-! ### The correction equation (8.7) -/

section Correction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The corrected point lies in `D'`.**  Paper: "`x + v₀ ∈ D'` because `R_T` is the identity
modulo `D`."  Here `D' = {u + h u : u ∈ D}` is the graph of `h = h₀ : D → 𝒩 ⊕ Q` (8.5), `N`
stands for `𝒩 ⊕ Q`, and:
* `hπ`, `hπmem` (D): "`π_D` the projection onto `D` along `𝒩 ⊕ Q`";
* `hh` (D): `h₀` takes values in `𝒩 ⊕ Q`;
* `hR`: `R_T` is the identity modulo `D`;
* `hv`: the equation (8.7).
No linearity of the three maps is needed. -/
theorem correction_mem_graph (D N : Submodule ℝ V) (πD h R : V → V)
    (hπ : ∀ d ∈ D, ∀ n ∈ N, πD (d + n) = d) (hπmem : ∀ v, πD v ∈ D)
    (hh : ∀ u ∈ D, h u ∈ N) (hR : ∀ v, R v - v ∈ D)
    {x v₀ : V} (hx : x ∈ D) (hv : v₀ = R (h (πD (x + v₀)))) :
    x + v₀ = πD (x + v₀) + h (πD (x + v₀)) := by
  set u := πD (x + v₀) with hu
  have hd : x + (R (h u) - h u) ∈ D := D.add_mem hx (hR _)
  have hn : h u ∈ N := hh u (hπmem _)
  have hsum : x + v₀ = (x + (R (h u) - h u)) + h u := by rw [hv]; abel
  have hu' : u = x + (R (h u) - h u) := by
    rw [hu]
    conv_lhs => rw [hsum]
    exact hπ _ hd _ hn
  rw [hsum]
  congr 1
  exact hu'.symm

/-- **Every point of `D'` is a corrected point.**  For `x' = u + h u ∈ D'` the point
`x = x' - R h π_D x'` lies in `D` and `v₀ = R h π_D x'` solves (8.7) with `x + v₀ = x'`.  This is
the inverse `M⁻¹ = I - R_T h₀ π_D` of the map `M` of the paper, restricted to `D'`. -/
theorem correction_surj (D N : Submodule ℝ V) (πD h R : V → V)
    (hπ : ∀ d ∈ D, ∀ n ∈ N, πD (d + n) = d)
    (hh : ∀ u ∈ D, h u ∈ N) (hR : ∀ v, R v - v ∈ D) {u : V} (hu : u ∈ D) :
    ∃ x ∈ D, ∃ v₀, v₀ = R (h (πD (x + v₀))) ∧ x + v₀ = u + h u ∧
      x = (u + h u) - R (h (πD (u + h u))) := by
  have hπu : πD (u + h u) = u := hπ u hu _ (hh u hu)
  refine ⟨(u + h u) - R (h u), ?_, R (h u), ?_, sub_add_cancel _ _, by rw [hπu]⟩
  · have : u + h u - R (h u) = u - (R (h u) - h u) := by abel
    rw [this]
    exact D.sub_mem hu (hR _)
  · rw [sub_add_cancel, hπu]

/-- **`v₀ = o(1)`.**  If `‖R_T h₀ π_D‖ ≤ ε < 1` ("`‖R_T h₀‖ = o(1)` by (5.3) at the terminal
source", an input (E)+(G)), a solution of (8.7) has `‖v₀‖ ≤ ε / (1 - ε) ‖x‖`. -/
theorem correction_norm_le (A : V →L[ℝ] V) {ε : ℝ} (hA : ‖A‖ ≤ ε) (hε : ε < 1) {x v₀ : V}
    (hv : v₀ = A (x + v₀)) : ‖v₀‖ ≤ ε / (1 - ε) * ‖x‖ := by
  have h1 : ‖v₀‖ ≤ ε * (‖x‖ + ‖v₀‖) := by
    calc ‖v₀‖ = ‖A (x + v₀)‖ := by rw [← hv]
      _ ≤ ‖A‖ * ‖x + v₀‖ := A.le_opNorm _
      _ ≤ ε * (‖x‖ + ‖v₀‖) :=
          mul_le_mul hA (norm_add_le _ _) (norm_nonneg _) ((norm_nonneg A).trans hA)
  have h2 : 0 < 1 - ε := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith

/-- the solution of (8.7) is unique when `‖R_T h₀ π_D‖ < 1` -/
theorem correction_unique (A : V →L[ℝ] V) (hA : ‖A‖ < 1) {x v₀ v₁ : V}
    (hv₀ : v₀ = A (x + v₀)) (hv₁ : v₁ = A (x + v₁)) : v₀ = v₁ := by
  have h1 : v₀ - v₁ = A (v₀ - v₁) := by
    conv_lhs => rw [hv₀, hv₁]
    rw [← map_sub]
    congr 1
    abel
  have h2 : ‖v₀ - v₁‖ ≤ ‖A‖ * ‖v₀ - v₁‖ := by
    conv_lhs => rw [h1]
    exact A.le_opNorm _
  have h3 : ‖v₀ - v₁‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖v₀ - v₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have := mul_lt_mul_of_pos_right hA hpos
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- **"The operator to invert is within `o(1)` of the identity."**  For `‖A‖ < 1`
(`A = R_T h₀ π_D`) the operator `I - A` has a two-sided inverse `M = (I - A)⁻¹` (Neumann
series), and `v₀ = M x - x` solves `v₀ = A (x + v₀)`. -/
theorem correction_exists [CompleteSpace V] (A : V →L[ℝ] V) (hA : ‖A‖ < 1) :
    ∃ M : V →L[ℝ] V, (∀ v, M (v - A v) = v) ∧ (∀ v, M v - A (M v) = v) ∧
      ∀ x, M x - x = A (x + (M x - x)) := by
  set U : (V →L[ℝ] V)ˣ := Units.oneSub A hA with hU
  have hval : (U : V →L[ℝ] V) = 1 - A := Units.val_oneSub A hA
  have h1 : ∀ v, U.inv (v - A v) = v := fun v => by
    have h : U.inv * (1 - A) = 1 := by rw [← hval]; exact U.inv_val
    exact congrArg (fun f : V →L[ℝ] V => f v) h
  have h2 : ∀ v, U.inv v - A (U.inv v) = v := fun v => by
    have h : (1 - A) * U.inv = 1 := by rw [← hval]; exact U.val_inv
    exact congrArg (fun f : V →L[ℝ] V => f v) h
  refine ⟨U.inv, h1, h2, fun x => ?_⟩
  rw [add_sub_cancel]
  have := h2 x
  rw [sub_eq_iff_eq_add] at this ⊢
  rw [add_comm]
  exact this

/-- **The linear correction (8.7), assembled.**  Paper: "Solve
`v₀ = R_T h₀ π_D (x + v₀)` … The operator to invert is within `o(1)` of the identity.  Thus
`v₀ = o(1)`, and `x + v₀ ∈ D'` because `R_T` is the identity modulo `D`.  At fixed labels and
matrix this is a linear map differing from inclusion by `o(1)` … For precision write
`M = (I - R_T h₀ π_D)⁻¹|_D`."

With the hypotheses of `correction_mem_graph` and `‖R h π_D‖ ≤ ε < 1` there is a continuous
linear `M` with: `M x - x` solves (8.7); `M` is inverted by `I - R h π_D`; `M` maps `D` into the
graph `D'` of `h`, onto it, and `‖M x - x‖ ≤ ε / (1 - ε) ‖x‖`. -/
theorem correction_linear [CompleteSpace V] (D N : Submodule ℝ V) (πD h R : V →L[ℝ] V)
    (hπ : ∀ d ∈ D, ∀ n ∈ N, πD (d + n) = d) (hπmem : ∀ v, πD v ∈ D)
    (hh : ∀ u ∈ D, h u ∈ N) (hR : ∀ v, R v - v ∈ D) {ε : ℝ}
    (hA : ‖R ∘L h ∘L πD‖ ≤ ε) (hε : ε < 1) :
    ∃ M : V →L[ℝ] V, (∀ x, M x - x = R (h (πD (x + (M x - x))))) ∧
      (∀ v, M (v - R (h (πD v))) = v) ∧
      (∀ x ∈ D, M x = πD (M x) + h (πD (M x))) ∧
      (∀ u ∈ D, ∃ x ∈ D, M x = u + h u) ∧
      ∀ x, ‖M x - x‖ ≤ ε / (1 - ε) * ‖x‖ := by
  obtain ⟨M, hM1, -, hM3⟩ := correction_exists (R ∘L h ∘L πD) (hA.trans_lt hε)
  have hM3' : ∀ x, M x - x = R (h (πD (x + (M x - x)))) := hM3
  refine ⟨M, hM3', hM1, fun x hx => ?_, fun u hu => ?_, fun x => ?_⟩
  · have := correction_mem_graph D N πD h R hπ hπmem hh hR hx (hM3' x)
    rwa [add_sub_cancel] at this
  · obtain ⟨x, hx, v₀, hv₀, hsum, -⟩ := correction_surj D N πD h R hπ hh hR hu
    refine ⟨x, hx, ?_⟩
    have huniq : v₀ = M x - x :=
      correction_unique (R ∘L h ∘L πD) (hA.trans_lt hε) hv₀ (hM3 x)
    rw [← hsum, huniq, add_sub_cancel]
  · exact correction_norm_le (R ∘L h ∘L πD) hA hε (hM3 x)

end Correction

/-! ### The projective section map -/

section SectionMap

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- the projective section map `x ↦ M x / ℓ'(M x)` of the paper (`ℓ' = Ω(·, y')|_{D'}`) -/
noncomputable def sectionMap (M : E → E') (l' : E' → ℝ) (x : E) : E' := (l' (M x))⁻¹ • M x

end SectionMap

/-! ### Section volume as cone measure, and the section Jacobian -/

section SectionMeasure

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E']

/-- the truncated cone `{t x : x ∈ B, 0 < t ≤ r}` over a subset `B` of the section `{ℓ = 1}`,
written as `{v : 0 < ℓ v ≤ r, v / ℓ v ∈ B}` -/
def coneSet (l : E → ℝ) (r : ℝ) (B : Set E) : Set E :=
  {v | 0 < l v ∧ l v ≤ r ∧ (l v)⁻¹ • v ∈ B}

/-- **Section volume as cone measure**: the measure of `B` is the `μ`-volume of the cone
`{t x : x ∈ B ∩ {ℓ = 1}, 0 < t ≤ 1}`.  This is the definition of the flat section volume through
"the cone parametrization `(t, x) ↦ t x`", which "has volume element
`t^{D_*-1} dt dℋ^{D_*-1}(x) / ‖ℓ‖` for `t > 0`": the cone measure is `ℋ^{D_*-1} / (D_* ‖ℓ‖)` on
the section.  The measure is carried by `{ℓ = 1}`. -/
noncomputable def sectionMeasure (μ : Measure E) (l : E → ℝ) : Measure E :=
  (μ.restrict {v | 0 < l v ∧ l v ≤ 1}).map fun v => (l v)⁻¹ • v

private lemma measurable_radial (l : E →L[ℝ] ℝ) : Measurable fun v : E => (l v)⁻¹ • v :=
  l.continuous.measurable.inv.smul measurable_id

lemma measurableSet_coneSet (l : E →L[ℝ] ℝ) (r : ℝ) {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet (coneSet l r B) := by
  change MeasurableSet ({v | 0 < l v} ∩ ({v | l v ≤ r} ∩ (fun v => (l v)⁻¹ • v) ⁻¹' B))
  exact (measurableSet_lt measurable_const l.continuous.measurable).inter
    ((measurableSet_le l.continuous.measurable measurable_const).inter (measurable_radial l hB))

lemma sectionMeasure_apply (μ : Measure E) (l : E →L[ℝ] ℝ) {B : Set E} (hB : MeasurableSet B) :
    sectionMeasure μ l B = μ (coneSet l 1 B) := by
  rw [sectionMeasure, Measure.map_apply (measurable_radial l) hB,
    Measure.restrict_apply (measurable_radial l hB)]
  congr 1
  ext v
  simp only [coneSet, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  tauto

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma coneSet_eq_smul (l : E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (B : Set E) :
    coneSet l r B = r • coneSet l 1 B := by
  ext v
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [coneSet, mem_ofPred_eq, map_smul, smul_eq_mul]
  have h1 : (r⁻¹ * l v)⁻¹ • r⁻¹ • v = (l v)⁻¹ • v := by
    rw [smul_smul, mul_inv, inv_inv, mul_assoc, mul_comm r, mul_assoc, inv_mul_cancel₀ hr.ne',
      mul_one]
  rw [h1]
  have h2 : 0 < r⁻¹ * l v ↔ 0 < l v := by
    constructor
    · intro h
      have := mul_pos hr h
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
    · exact fun h => mul_pos (inv_pos.2 hr) h
  have h3 : r⁻¹ * l v ≤ 1 ↔ l v ≤ r := by
    rw [inv_mul_le_iff₀ hr, mul_one]
  rw [h2, h3]

lemma measure_coneSet (μ : Measure E) [μ.IsAddHaarMeasure] (l : E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    {B : Set E} (hB : MeasurableSet B) :
    μ (coneSet l r B) = ENNReal.ofReal (r ^ finrank ℝ E) * sectionMeasure μ l B := by
  rw [coneSet_eq_smul l hr, Measure.addHaar_smul_of_nonneg μ hr.le, sectionMeasure_apply μ l hB]

/-- **The section Jacobian, upper bound.**  Paper: "The section Jacobian is
`|det_{D,D'} M| ‖ℓ'‖ / (‖ℓ‖ |ℓ'(M x)|^{D_*})`.  Indeed, the cone parametrization `(t, x) ↦ t x`
has volume element `t^{D_*-1} dt dℋ^{D_*-1}(x) / ‖ℓ‖` for `t > 0`, and the new radius is
`t ℓ'(M x)`."

Roles: `E = D`, `E' = D'` with Lebesgue measures `μ`, `μ'`; `M : D → D'` the linear correction;
`l = ℓ`, `l' = ℓ'`; `hκ` (D) defines `κ = |det_{D,D'} M|⁻¹`; `Dom` is a measurable part of the
section `ℓ = 1` on which the radial denominator satisfies `0 < ℓ'(M x) ≤ R` ("the radial
denominator stays close to one on the chosen patches").

Conclusion: the image of the section volume of `Dom` under the projective section map is at most
`κ R^{D_*}` times the section volume of `D'`, i.e. the inverse Jacobian is at most
`R^{D_*} / |det M|` in the cone normalizations.  Proof: the linear map `M` sends the cone over
`Dom ∩ Φ⁻¹ B` into the cone of height `R` over `B`, because "the new radius is `t ℓ'(M x)`". -/
theorem sectionMeasure_inter_preimage_le (μ : Measure E) (μ' : Measure E') [μ'.IsAddHaarMeasure]
    (M : E ≃L[ℝ] E') {κ : ℝ≥0∞} (hκ : μ.map M = κ • μ') (l : E →L[ℝ] ℝ) (l' : E' →L[ℝ] ℝ)
    {Dom : Set E} (hDomm : MeasurableSet Dom) {R : ℝ} (hR : 0 < R)
    (hDom : ∀ x ∈ Dom, l x = 1 ∧ 0 < l' (M x) ∧ l' (M x) ≤ R) {B : Set E'}
    (hB : MeasurableSet B) :
    sectionMeasure μ l (Dom ∩ sectionMap M l' ⁻¹' B) ≤
      κ * ENNReal.ofReal (R ^ finrank ℝ E') * sectionMeasure μ' l' B := by
  have hΦ : Measurable (sectionMap M l') :=
    ((l'.continuous.comp M.continuous).measurable.inv).smul M.continuous.measurable
  have hS : MeasurableSet (Dom ∩ sectionMap M l' ⁻¹' B) := hDomm.inter (hΦ hB)
  have hsub : coneSet l 1 (Dom ∩ sectionMap M l' ⁻¹' B) ⊆ M ⁻¹' coneSet l' R B := by
    rintro v ⟨ht0, ht1, hxD, hxB⟩
    obtain ⟨x, hx⟩ : ∃ x, x = (l v)⁻¹ • v := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = l v := ⟨_, rfl⟩
    rw [← hx] at hxD hxB
    rw [← ht] at ht0 ht1
    obtain ⟨-, hr0, hrR⟩ := hDom x hxD
    have hv : v = t • x := by rw [hx, ht, smul_smul, mul_inv_cancel₀ (ht ▸ ht0).ne', one_smul]
    have hMv : M v = t • M x := by rw [hv, map_smul]
    have hlMv : l' (M v) = t * l' (M x) := by rw [hMv, map_smul, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlMv]; exact mul_pos ht0 hr0
    · rw [hlMv]
      calc t * l' (M x) ≤ 1 * R := mul_le_mul ht1 hrR hr0.le zero_le_one
        _ = R := one_mul R
    · have : (l' (M v))⁻¹ • M v = sectionMap M l' x := by
        rw [sectionMap, hlMv, hMv, smul_smul]
        congr 1
        field_simp
      rw [this]
      exact hxB
  calc sectionMeasure μ l (Dom ∩ sectionMap M l' ⁻¹' B)
      = μ (coneSet l 1 (Dom ∩ sectionMap M l' ⁻¹' B)) := sectionMeasure_apply μ l hS
    _ ≤ μ (M ⁻¹' coneSet l' R B) := measure_mono hsub
    _ = (μ.map M) (coneSet l' R B) :=
        (Measure.map_apply M.continuous.measurable (measurableSet_coneSet l' R hB)).symm
    _ = κ * μ' (coneSet l' R B) := by rw [hκ, smul_apply, smul_eq_mul]
    _ = κ * ENNReal.ofReal (R ^ finrank ℝ E') * sectionMeasure μ' l' B := by
        rw [measure_coneSet μ' l' hR hB, mul_assoc]

end SectionMeasure

end RationalBilliards
