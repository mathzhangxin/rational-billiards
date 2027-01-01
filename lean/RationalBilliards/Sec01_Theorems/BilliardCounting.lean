/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CylinderCounting
import RationalBilliards.Sec14_Billiards.PolygonConstant
import RationalBilliards.Sec14_Billiards.RectangleUnfolding
import RationalBilliards.Sec15_LShape.LSurfaceInStratum
import RationalBilliards.Sec15_LShape.BirthOfCylinders

/-!
# Theorem 1.4 for every rational polygon, and the L-shaped tables

Paper v14, tex 316–363.

* `exists_scaled`, `normalize`: lengths of a translation surface divided by the square root of its
  area; the result is a `MarkedSurface`;
* `surfQ hQ hr`: (D) **the marked translation surface `X_Q`** (tex 316–322), constructed;
* `ccyl_indep`: `c_cyl(μ_X)` depends on the surface `X` only;
* **`theorem_1_4_table`**: Theorem 1.4 for every rational polygonal domain, for `X_Q`, `μ_{X_Q}`;
* `groupOrder_lshape`, `area_lshape`: `|G_Q| = 4` and area one for `Q(a, b)`;
* `lSurf`: the surface of genus two with one double zero of the L-shaped table, as a
  `MarkedSurface`; `lSurf_ordinary`: it falls under the first case of `μ_X`.

No `sorry`.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat19

open Moduli Sec13 Sat13 Sat18Cnt

/-! ### Division of the lengths -/

section Scale

variable {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {m : ℕ} {q₀ : Fin m → T₀}
  {κ : Fin m → ℕ}

/-- the form `r ω`, and its area -/
theorem exists_scaled (α : TranslationStructure T₀ q₀ κ) {r : ℝ} (hr : 0 < r) :
    ∃ β : TranslationStructure T₀ q₀ κ,
      (∀ (x : T₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        β.complexCovector x v = r * α.complexCovector x v) ∧
      flatArea β = ENNReal.ofReal (r ^ 2) * flatArea α := by
  obtain ⟨β, hβ⟩ := exists_const_smul α (c := r) (by exact_mod_cast hr.ne')
  have h1 : α.IsLinearlyDeformedBy (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β := fun x v => by
    rw [TranslationStructure.realCovector_def, hβ, TranslationStructure.realCovector_def]
    ext i
    fin_cases i <;> simp
  refine ⟨β, hβ, ?_⟩
  rw [flatArea_deformed h1, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    abs_of_nonneg (sq_nonneg r)]

/-- the identity carries the geodesics of `ω` to those of `r ω`, velocities multiplied by `r` -/
theorem geoEquiv_scaled {α β : TranslationStructure T₀ q₀ κ} {r : ℝ} (hr : 0 < r)
    (h : ∀ (x : T₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      β.complexCovector x v = r * α.complexCovector x v) :
    Sat18.GeoEquiv α β (Homeomorph.refl T₀) (Sat18.dil r hr.ne') where
  map γ c hγ t := by
    refine ⟨(hγ t).avoid, (hγ t).diff, ?_⟩
    have h1 : pathVelocity β γ t = r * pathVelocity α γ t := h _ _
    refine h1.trans ?_
    rw [(hγ t).vel]
    exact (Complex.real_smul (x := r) (z := c)).symm
  inv γ c hγ t := by
    refine ⟨(hγ t).avoid, (hγ t).diff, ?_⟩
    have h1 : pathVelocity β γ t = r * pathVelocity α γ t := h _ _
    have h2 : pathVelocity β γ t = c := (hγ t).vel
    refine (Sat18.dil r hr.ne').injective ?_
    rw [LinearEquiv.apply_symm_apply, ← h2, h1]
    exact Complex.real_smul (x := r) (z := pathVelocity α γ t)

end Scale

/-! ### The surface `X_Q` -/

section Table

variable {Q : Table} (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational)

include hQ hr in
lemma unitArea_pos : 0 < (Q.groupOrder : ℝ) * Q.area := by
  have : Finite Q.reflGroup := hr.to_subtype
  have : 0 < Q.groupOrder := Nat.card_pos
  exact mul_pos (by exact_mod_cast this) (area_pos hQ)

include hQ hr in
lemma unitScale_pos : 0 < unitScale Q := inv_pos.2 (Real.sqrt_pos.2 (unitArea_pos hQ hr))

/-- (D) the translation structure of `X_Q`: "We divide its lengths by `√A`" -/
noncomputable def normQ : TranslationStructure (XQ hQ hr) (xqP hQ hr) (xqK hQ hr) :=
  (exists_scaled (xqTS hQ hr) (unitScale_pos hQ hr)).choose

lemma normQ_spec : (∀ (x : XQ hQ hr) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      (normQ hQ hr).complexCovector x v = unitScale Q * (xqTS hQ hr).complexCovector x v) ∧
      flatArea (normQ hQ hr) = ENNReal.ofReal (unitScale Q ^ 2) * flatArea (xqTS hQ hr) :=
  (exists_scaled (xqTS hQ hr) (unitScale_pos hQ hr)).choose_spec

/-- (D) **the marked translation surface `X_Q`** (tex 316–322): the unfolding of `Q`, glued from the
copies `g Q`, `g ∈ G_Q`, with lengths divided by `√A`, `A = |G_Q| area(Q)`, marked at the images of
all the vertices of `Q` -/
noncomputable def surfQ : MarkedSurface where
  T₀ := XQ hQ hr
  m := xqN hQ hr
  κ := xqK hQ hr
  q₀ := xqP hQ hr
  β := normQ hQ hr
  inj := xq_inj hQ hr
  pos := (by omega : 1 ≤ 2).trans (two_le_xqN hQ hr)
  area := by
    have h := unitArea_pos hQ hr
    rw [(normQ_spec hQ hr).2, xq_area, ← ENNReal.ofReal_mul (sq_nonneg _), unitScale, inv_pow,
      Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]

/-- (D) `X_Q` is the scaled unfolding -/
noncomputable def placedQ : Placed hQ hr (surfQ hQ hr).β where
  pos := unitScale_pos hQ hr
  f := Homeomorph.refl _
  equiv := geoEquiv_scaled (unitScale_pos hQ hr) (normQ_spec hQ hr).1

/-- (14.3), tex 5594–5595: the cylinders of `X_Q` of circumference at most `R/√A` are those of the
unfolding of circumference at most `R` -/
lemma surfQ_count (R : ℝ) :
    (Q.unfolding.count R : ℕ∞) = (surfQ hQ hr).N (R / √(Q.groupOrder * Q.area)) :=
  count_placed hQ hr (placedQ hQ hr) R

end Table

/-! ### Theorem 1.3 for a surface -/

section Surface

variable {Z : MarkedSurface}

/-- Theorem 1.3 in terms of the surface -/
theorem asymptotic_surface {g : ℕ} {P : StratumPt g Z.κ}
    (hP : P.IsPt Z) {ν : Measure P.𝔐.Stratum} (h : IsMuX P ν) :
    (∀ L, Z.N L < ⊤) ∧ Tendsto (fun L : ℝ => ((Z.N L).toNat : ℝ) / L ^ 2) atTop
      (𝓝 (π * (ccyl ν (cylN P.𝔐)).toReal)) := by
  have h1 := h.theorem_1_3
  exact ⟨fun L => by rw [← hP.count]; exact h1.finite L, by
    simpa only [hP.count] using h1.asymptotic⟩

/-- **`c_cyl(μ_X)` depends on the surface only**, not on the level cover that describes the
stratum -/
theorem ccyl_indep {g g' : ℕ} {P : StratumPt g Z.κ}
    {P' : StratumPt g' Z.κ} (hP : P.IsPt Z) (hP' : P'.IsPt Z) {ν : Measure P.𝔐.Stratum}
    {ν' : Measure P'.𝔐.Stratum} (h : IsMuX P ν) (h' : IsMuX P' ν') :
    ccyl ν (cylN P.𝔐) = ccyl ν' (cylN P'.𝔐) := by
  have h1 := tendsto_nhds_unique (asymptotic_surface hP h).2
    (asymptotic_surface hP' h').2
  exact (ENNReal.toReal_eq_toReal_iff' (h.theorem_1_3).lt_top.ne
    (h'.theorem_1_3).lt_top.ne).1 (mul_left_cancel₀ Real.pi_ne_zero h1)

end Surface

/-! ### Theorem 1.4 -/

/-- **Theorem 1.4** (tex 324–331, Remark 1.5 (1)) for every rational polygonal domain `Q`:
`N_Q(R) ~ C_Q R²`, `C_Q = π c_cyl(μ_{X_Q}) / (|G_Q|² area(Q))`, `0 < C_Q < ∞` (`C_Q` is a real
number), where `X_Q = surfQ hQ hr` is a point `P` of its stratum and `ν = μ_{X_Q}`. -/
theorem theorem_1_4_table {Q : Table} (hQ : Q.IsPolygonalDomain)
    (hr : Q.IsRational) {g : ℕ} {P : StratumPt g (surfQ hQ hr).κ} (hP : P.IsPt (surfQ hQ hr))
    {ν : Measure P.𝔐.Stratum} (h : IsMuX P ν) :
    (∀ R, (Q.billiard.familiesUpTo R).Finite) ∧ 0 < CQ Q (ccyl ν (cylN P.𝔐)) ∧
      Tendsto (fun R => (Q.N R : ℝ) / R ^ 2) atTop (𝓝 (CQ Q (ccyl ν (cylN P.𝔐)))) :=
  theorem_1_4_constant Q hQ hr (h.theorem_1_3) fun R _ => by
    rw [hP.count]; exact surfQ_count hQ hr R

/-! ### The group and the area of the L-shaped table -/

section LTable

/-- a table with horizontal and vertical sides, of both kinds, has `|G_Q| = 4` -/
theorem groupOrder_axis {Q : Table}
    (h : ∀ e ∈ Q.sides, (∃ r : ℝ, r ≠ 0 ∧ e.2 - e.1 = (r : ℂ)) ∨
      ∃ r : ℝ, r ≠ 0 ∧ e.2 - e.1 = r * Complex.I)
    (h₁ : ∃ e ∈ Q.sides, ∃ r : ℝ, r ≠ 0 ∧ e.2 - e.1 = (r : ℂ))
    (h₂ : ∃ e ∈ Q.sides, ∃ r : ℝ, r ≠ 0 ∧ e.2 - e.1 = r * Complex.I) : Q.groupOrder = 4 := by
  have hR : ∀ r : ℝ, r ≠ 0 → linRefl (r : ℂ) = el (true, false) := fun r hr =>
    LinearIsometryEquiv.ext fun z => by rw [linRefl_real hr, el_apply]; simp
  have hI : ∀ r : ℝ, r ≠ 0 → linRefl (r * Complex.I) = el (false, true) := fun r hr =>
    LinearIsometryEquiv.ext fun z => by rw [linRefl_imag hr, el_apply]; simp
  have hmul : ∀ p q, el p * el q = el (xor p.1 q.1, xor p.2 q.2) := fun p q =>
    LinearIsometryEquiv.ext fun z => by
      obtain ⟨x, y⟩ := p
      obtain ⟨x', y'⟩ := q
      rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, el_apply, el_apply, el_apply]
      cases x <;> cases y <;> cases x' <;> cases y' <;> simp
  have hone : el (false, false) = 1 := by simp [el]
  have key : (Q.reflGroup : Set (ℂ ≃ₗᵢ[ℝ] ℂ)) = range el := by
    apply Set.Subset.antisymm
    · intro g hg
      replace hg : g ∈ Q.reflGroup := hg
      unfold Table.reflGroup at hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨e, he, rfl⟩ := hx
        rcases h e he with ⟨r, hr, e1⟩ | ⟨r, hr, e1⟩
        · rw [e1, hR r hr]; exact mem_range_self _
        · rw [e1, hI r hr]; exact mem_range_self _
      | one => exact ⟨_, hone⟩
      | mul x y _ _ hx hy =>
        obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        exact ⟨_, (hmul p q).symm⟩
      | inv x _ hx =>
        obtain ⟨p, rfl⟩ := hx
        refine ⟨p, (inv_eq_of_mul_eq_one_left ?_).symm⟩
        rw [hmul]; simpa using hone
    · obtain ⟨e, he, r, hr, e1⟩ := h₁
      obtain ⟨e', he', r', hr', e1'⟩ := h₂
      have a1 : el (true, false) ∈ Q.reflGroup := by
        rw [← hR r hr, ← e1]; exact Q.linRefl_mem he
      have a2 : el (false, true) ∈ Q.reflGroup := by
        rw [← hI r' hr', ← e1']; exact Q.linRefl_mem he'
      rintro _ ⟨⟨x, y⟩, rfl⟩
      cases x <;> cases y
      · rw [hone]; exact one_mem _
      · exact a2
      · exact a1
      · have := mul_mem a1 a2
        rw [hmul] at this; exact this
  have h1 : Nat.card Q.reflGroup = (range el).ncard := by rw [← key]; rfl
  rw [Table.groupOrder, h1, ← image_univ, ncard_image_of_injective _ el_injective, ncard_univ]
  simp

variable {a b : ℝ}

lemma lScale_pos (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) : 0 < Table.lScale a b :=
  div_pos one_pos (Real.sqrt_pos.2 (add_pos hb (mul_pos ha (sub_pos.2 hb1))))

/-- "For the L-shaped tables `Q(a, b)` … `|G_Q| = 4`" (tex 365) -/
theorem groupOrder_lshape (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1) :
    (Table.LShape a b).groupOrder = 4 := by
  have hs := lScale_pos ha hb hb1
  refine groupOrder_axis (fun e he => ?_)
    ⟨(⟨0, 0⟩, ⟨Table.lScale a b, 0⟩), by simp [Table.LShape], Table.lScale a b, hs.ne',
      by apply Complex.ext <;> simp⟩
    ⟨(⟨Table.lScale a b, 0⟩, ⟨Table.lScale a b, Table.lScale a b * b⟩), by simp [Table.LShape],
      Table.lScale a b * b, by positivity, by apply Complex.ext <;> simp⟩
  simp only [Table.LShape, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨Table.lScale a b, hs.ne', by apply Complex.ext <;> simp⟩
  · right; exact ⟨Table.lScale a b * b, by positivity, by apply Complex.ext <;> simp⟩
  · left
    exact ⟨Table.lScale a b * a - Table.lScale a b, by nlinarith, by apply Complex.ext <;> simp⟩
  · right
    exact ⟨Table.lScale a b - Table.lScale a b * b, by nlinarith, by apply Complex.ext <;> simp⟩
  · left; exact ⟨-(Table.lScale a b * a), by nlinarith, by apply Complex.ext <;> simp⟩
  · right; exact ⟨-Table.lScale a b, by linarith, by apply Complex.ext <;> simp⟩

lemma volume_box (a b : ℝ) (ha : 0 ≤ a) :
    volume (Ioo 0 a ×ℂ Ioo 0 b) = ENNReal.ofReal (a * b) := by
  have h1 := Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ioo (a := (0 : ℝ)) (b := a)).prod
      (measurableSet_Ioo (a := (0 : ℝ)) (b := b))).nullMeasurableSet
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
    sub_zero, ← ENNReal.ofReal_mul ha] at h1
  exact h1

/-- "rescaled to have area one" (tex 381) -/
theorem area_lshape (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1) :
    (Table.LShape a b).area = 1 := by
  have hs := lScale_pos ha hb hb1
  have hA : 0 < b + a * (1 - b) := add_pos hb (mul_pos ha (sub_pos.2 hb1))
  have hs2 : Table.lScale a b ^ 2 * (b + a * (1 - b)) = 1 := by
    rw [Table.lScale, div_pow, one_pow, Real.sq_sqrt hA.le]; field_simp
  set s := Table.lScale a b with hsd
  have hi : (Ioo 0 s ×ℂ Ioo 0 (s * b)) ∩ (Ioo 0 (s * a) ×ℂ Ioo 0 s) =
      Ioo 0 (s * a) ×ℂ Ioo 0 (s * b) := by
    ext z
    simp only [mem_inter_iff, Complex.mem_reProdIm, mem_Ioo]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, -⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨h1.1, by nlinarith⟩, h2⟩, h1, ⟨h2.1, by nlinarith⟩⟩
  have hm : MeasurableSet (Ioo 0 (s * a) ×ℂ Ioo 0 s) :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have h1 := measure_union_add_inter (μ := volume) (Ioo 0 s ×ℂ Ioo 0 (s * b)) hm
  rw [hi, volume_box _ _ hs.le, volume_box _ _ (by positivity), volume_box _ _ (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
  have h2 : volume ((Ioo 0 s ×ℂ Ioo 0 (s * b)) ∪ (Ioo 0 (s * a) ×ℂ Ioo 0 s)) =
      ENNReal.ofReal 1 := by
    refine (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := s * a * (s * b)))).1 ?_
    rw [h1, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1
    linear_combination hs2
  change (volume ((Ioo 0 s ×ℂ Ioo 0 (s * b)) ∪ (Ioo 0 (s * a) ×ℂ Ioo 0 s))).toReal = 1
  rw [h2, ENNReal.ofReal_one, ENNReal.toReal_one]

end LTable

/-! ### The L-shaped surface of genus two -/

namespace LSurf

variable (D : PolySystem.Dims)

/-- (D) the area of the L -/
noncomputable def ar : ℝ := D.a₀ * D.b₀ + D.a₁ * D.b₀ + D.a₀ * D.b₁

lemma ar_pos : 0 < ar D := by
  have := D.ha₀; have := D.ha₁; have := D.hb₀; have := D.hb₁
  unfold ar; positivity

/-- (D) the form of area one -/
noncomputable def norm : TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ) :=
  (exists_scaled D.trans (inv_pos.2 (Real.sqrt_pos.2 (ar_pos D)))).choose

lemma norm_spec : flatArea (norm D) = ENNReal.ofReal (((√(ar D))⁻¹) ^ 2) * flatArea D.trans :=
  (exists_scaled D.trans (inv_pos.2 (Real.sqrt_pos.2 (ar_pos D)))).choose_spec.2

/-- (D) **the L-shaped surface** with sides identified by translations, any side lengths, scaled to
area one and marked at its double zero: an explicit point of `H(2)` -/
noncomputable def lSurf : MarkedSurface where
  T₀ := D.Sf
  m := 1
  κ := ![2]
  q₀ := D.zero
  β := norm D
  inj := D.zero_spec.1
  pos := le_rfl
  area := by
    have h := ar_pos D
    have h2 : flatArea D.trans = ENNReal.ofReal (ar D) := D.flatArea_trans
    rw [norm_spec, h2, ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow, Real.sq_sqrt h.le,
      inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]

/-- it falls under the first case of `μ_X`: genus two, one double zero -/
lemma ordinary : IsOrdinary 2 (lSurf D).κ :=
  ⟨le_rfl, fun i => by change 1 ≤ (![2] : Fin 1 → ℕ) i; fin_cases i; exact one_le_two⟩

end LSurf

end Sat19
end RationalBilliards
