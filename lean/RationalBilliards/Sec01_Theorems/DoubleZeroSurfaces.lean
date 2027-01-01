/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.BilliardCounting
import RationalBilliards.Sec01_Theorems.UnfoldingExamples
import RationalBilliards.Sec14_Billiards.LaidSurfaceSimpleCorners
import RationalBilliards.Sec15_LShape.CylinderCountZeroMarked
import RationalBilliards.Sec15_LShape.BirthOfCylinders

/-!
# Polygonal surfaces with double zeros as marked translation surfaces

Paper v14, Theorem 1.9 (ii) (tex 440–447) and Remark 1.5 (4) (tex 365–371).

* `cylCount_scaled`: the cylinders after division of the lengths;
* `dzSurf`, `dzSurf_N`: a polygonal surface of area one with `g - 1` vertices of angle `6 π`
  (`PolySystem.IsDZ g`) as a `MarkedSurface` with `g - 1` double zeros; the counting functions
  agree;
* `noPrescribedRate_marked`: Theorem 1.9 (ii) for marked translation surfaces;
* `lSurf_N`: the counting function of the L-shaped surface of `H(2)`;
* **`lshape_cut`**: `N_{X_Q}(L) = 2 N_X(L) + O(1)` for the L-shaped table `Q(a, b)`, `X` the same
  surface marked at its zero only: "five regular points, which cut every cylinder of the underlying
  surface of genus two into two" (off the two axes).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Function Asymptotics Metric
open scoped Manifold ENNReal Real

namespace RationalBilliards
namespace Sat19

open Dynamics Moduli Sat18Cnt Sat18 PolySystem

/-! ### Cylinders and lengths -/

section Scaled

variable {S T : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S]
  [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T] {m n : ℕ}
  {p₀ : Fin m → S} {κ : Fin m → ℕ} {q₀ : Fin n → T} {κ' : Fin n → ℕ}
  {α : TranslationStructure S p₀ κ} {β : TranslationStructure T q₀ κ'}

/-- the cylinders of a surface after multiplication of the lengths by `r` -/
theorem cylCount_scaled {f : S ≃ₜ T} {r : ℝ} (hr : 0 < r) (h : GeoEquiv α β f (dil r hr.ne'))
    (R : ℝ) : cylCount α R = cylCount β (r * R) := by
  rw [cylCount_eq, cylCount_eq, ← h.cylEquiv.injective.encard_image]
  congr 1
  have hn : ∀ C, ‖cvec (h.cylEquiv C)‖ = r * ‖cvec C‖ := fun C => by
    rw [← norm_dil hr]
    rcases h.cvec_cylEquiv C with h2 | h2
    · exact congrArg _ h2
    · exact (congrArg _ h2).trans (norm_neg _)
  ext C
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [mem_ofPred_eq, hn]; exact mul_le_mul_of_nonneg_left hC hr.le
  · intro hC
    refine ⟨h.cylEquiv.symm C, ?_, Equiv.apply_symm_apply _ _⟩
    have h3 := hn (h.cylEquiv.symm C)
    rw [Equiv.apply_symm_apply] at h3
    rw [mem_ofPred_eq, h3] at hC
    exact le_of_mul_le_mul_left hC hr

end Scaled

/-! ### Polygonal surfaces with double zeros -/

section DZ

variable {ι : Type} {S : PolySystem ι}

/-- the cylinders of a polygonal surface marked at its vertices only are its families -/
theorem cylCount_of_marks [Finite ι] {H : GeoSys S} (h0 : ∀ i, S.marked i = ∅) {m : ℕ}
    {p₀ : Fin m → H.Space} {κ : Fin m → ℕ} (hinj : Injective p₀)
    (hord : ∀ i, H.order (p₀ i) = κ i + 1) (hreg : ∀ x, x ∉ range p₀ → H.order x = 1)
    (hr : range p₀ = H.corners) (L : ℝ) :
    cylCount (H.translationStructure hinj hord hreg) L = S.count L := by
  have h1 : H.obs = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨i, z, hz, hzm, -⟩
    rw [h0 i] at hzm; exact absurd hzm (Finset.notMem_empty _)
  have K : H.Marks p₀ κ := ⟨hinj, hord, hreg, by rw [h1, union_empty]; exact hr⟩
  have h2 := (laid_of_marks K).count_eq L
  rw [one_mul] at h2
  exact h2.symm

/-- **a polygonal surface of area one with `g - 1` double zeros as a marked translation surface**:
`g - 1` marked points, all of order two, with the same counting function -/
theorem exists_dzSurf [Finite ι] [Nonempty ι] {g : ℕ} (hg : 2 ≤ g) (h : S.IsDZ g)
    (ha : S.area = 1) :
    ∃ Z : MarkedSurface, Z.m = g - 1 ∧ (∀ i, Z.κ i = 2) ∧ ∀ L, Z.N L = S.count L := by
  have H := h.geoSys
  obtain ⟨p₀, h1, h2⟩ := H.exists_marking h.zeros
  obtain ⟨h3, h4⟩ := order_marking h H h2 (κ := fun _ => 2) fun _ => rfl
  exact ⟨⟨H.Space, g - 1, fun _ => 2, p₀, H.translationStructure h1 h3 h4, h1, by omega,
    by rw [H.flatArea_eq h1 h3 h4]; exact (congrArg _ ha).trans ENNReal.ofReal_one⟩, rfl,
    fun _ => rfl, cylCount_of_marks h.marked h1 h3 h4 h2⟩

end DZ

/-- the surfaces of Theorem 1.9 (ii), with the shape of their vertices (`noPrescribedRate_surfaces_
of_genus_two` with `IsDZ` in the conclusion) -/
theorem noPrescribedRate_isDZ
    (h₂ : ∀ ρ : ℝ → ℝ, (∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) → Tendsto ρ atTop (𝓝 0) →
      ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι), S.IsDZ 2 ∧ 0 < S.area ∧
        ¬ ConvergesAtRate S.rate (majorant ρ)) {ρ : ℝ → ℝ}
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) {g : ℕ} (hg : 2 ≤ g) :
    ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι), S.IsDZ g ∧ S.area = 1 ∧
      ∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun L => |(S.count L : ℝ) / L ^ 2 - c| / ρ L) := by
  obtain ⟨ι₀, _, S₀, h1, h2, h3⟩ := h₂ ρ hρ hρ0
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨ι, _, S, h4, h5, h6⟩ := exists_isDZ_of_genus_two hρ
    (A := S₀.area) ⟨ι₀, inferInstance, S₀, h1, rfl, h3⟩ n (by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : 0 < S.area := by rw [h5]; exact mul_pos hn h2
  have hc : 0 < (Real.sqrt S.area)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hA)
  have h7 : (S.scale (Real.sqrt S.area)⁻¹).area = 1 := by
    rw [PolySystem.area_scale, inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']
  refine ⟨ι, inferInstance, _, h4.scale hc, h7, fun b hb => ?_⟩
  refine h6 (PolySystem.convergesAtRate_of_scale hc h4.surf hρ ⟨b, ?_⟩)
  obtain ⟨M, hM⟩ := hb
  rw [eventually_map] at hM
  refine IsBigO.of_bound M ?_
  filter_upwards [hM, eventually_ge_atTop 1] with L hL hL1
  have h8 := (hρ L hL1).1
  have h9 : ρ L ≤ majorant ρ L := le_majorant_self hρ L hL1
  rw [div_le_iff₀ h8] at hL
  have hM0 : 0 ≤ M := by
    by_contra h
    have := abs_nonneg (((S.scale (Real.sqrt S.area)⁻¹).count L : ℝ) / L ^ 2 - b)
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (h8.trans_le h9)]
  exact hL.trans (mul_le_mul_of_nonneg_left h9 hM0)

/-- the surface of genus two of Theorem 1.9 (ii) (tex 6222–6230), from Theorem 1.9 (i) and the first
equality of Lemma 15.2; the first half of the proof of `noPrescribedRate_surfaces_of_table` -/
theorem genus_two_of_table
    (H : ∀ ρ : ℝ → ℝ, (∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) → Tendsto ρ atTop (𝓝 0) →
      ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
        ¬ IsBoundedUnder (· ≤ ·) atTop
          (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R)) (ρ : ℝ → ℝ)
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι), S.IsDZ 2 ∧ 0 < S.area ∧
      ¬ ConvergesAtRate S.rate (majorant ρ) := by
  have hX : LShapeUnfoldsStatement := lShapeUnfolds lShapeHalfCount
  have hr : ∀ R, 1 ≤ R → 0 < majorant ρ R ∧ majorant ρ R ≤ 1 := fun R hR =>
    ⟨majorant_pos hρ R hR, majorant_le_one hρ R (by linarith)⟩
  obtain ⟨a, b, ha, ha1, hb, hb1, hbad⟩ :=
    H (majorant ρ) hr (majorant_tendsto_zero hρ hρ0)
  obtain ⟨ι, _, X, h1, h2, h3⟩ := hX a b ha ha1 hb hb1
  refine ⟨ι, inferInstance, X, h1, h2, fun ⟨c, hc⟩ => hbad (c / 8) ?_⟩
  have h4 : (fun R : ℝ => (R ^ 2)⁻¹) =O[atTop] majorant ρ := by
    refine IsBigO.of_bound (ρ 1)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h5 := majorant_ge_inv hρ R hR
    have h6 := (hρ 1 le_rfl).1
    have hR0 : 0 < R := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (majorant_pos hρ R hR)]
    calc (R ^ 2)⁻¹ ≤ R⁻¹ := by
          apply inv_anti₀ hR0; nlinarith
      _ = (ρ 1)⁻¹ * (ρ 1 / R) := by field_simp
      _ ≤ (ρ 1)⁻¹ * majorant ρ R := by gcongr
  have h5 := IsBigO.majorant_comp_div hρ two_pos hc
  have h6 : (fun R => ((Table.LShape a b).N R : ℝ) / R ^ 2 - c / 8) =O[atTop] majorant ρ := by
    refine ((h3.trans h4).add (h5.const_mul_left (1 / 8))).congr_left fun R => ?_
    ring
  obtain ⟨K, hK⟩ := h6.bound
  refine ⟨K, ?_⟩
  rw [eventually_map]
  filter_upwards [hK, eventually_ge_atTop (1 : ℝ)] with R hR hR1
  have h7 := majorant_pos hρ R hR1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h7] at hR
  rwa [div_le_iff₀ h7]

/-- **Theorem 1.9 (ii) for marked translation surfaces** (tex 440–447): "For every `g ≥ 2` there is
a translation surface `Y` of area one and genus `g`, with `g - 1` double zeros and no other marked
points, such that, for every `c ∈ ℝ`, `limsup |N_Y(L)/L² - c| / ρ(L) = ∞`" -/
theorem noPrescribedRate_marked
    (H : ∀ ρ : ℝ → ℝ, (∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) → Tendsto ρ atTop (𝓝 0) →
      ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ c : ℝ,
        ¬ IsBoundedUnder (· ≤ ·) atTop
          (fun R => |((Table.LShape a b).N R : ℝ) / R ^ 2 - c| / ρ R)) {ρ : ℝ → ℝ}
    (hρ : ∀ R, 1 ≤ R → 0 < ρ R ∧ ρ R ≤ 1) (hρ0 : Tendsto ρ atTop (𝓝 0)) {g : ℕ} (hg : 2 ≤ g) :
    ∃ Z : MarkedSurface, IsAdmissibleAbelianStratum g Z.κ ∧ Z.m = g - 1 ∧ (∀ i, Z.κ i = 2) ∧
      (∀ L, Z.N L < ⊤) ∧ ∀ c : ℝ, ¬ IsBoundedUnder (· ≤ ·) atTop
        (fun L => |((Z.N L).toNat : ℝ) / L ^ 2 - c| / ρ L) := by
  obtain ⟨ι, _, S, h1, h2, h3⟩ := noPrescribedRate_isDZ (genus_two_of_table H) hρ hρ0 hg
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [PolySystem.area, finsum_of_isEmpty] at h2
    exact zero_ne_one h2
  obtain ⟨Z, e1, e2, e3⟩ := exists_dzSurf hg h1 h2
  refine ⟨Z, ⟨by omega, Z.pos, ?_⟩, e1, e2, fun L => ?_, fun c => ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      e1, smul_eq_mul]
    omega
  · rw [e3]; exact ENat.natCast_lt_top _
  · simp only [e3, ENat.toNat_natCast]; exact h3 c

/-! ### The L-shaped surface -/

section L

/-- the counting function of the L-shaped surface of area one -/
theorem lSurf_N (D : PolySystem.Dims) (L : ℝ) :
    (LSurf.lSurf D).N ((√(LSurf.ar D))⁻¹ * L) = D.surf.count L := by
  have hr := inv_pos.2 (Real.sqrt_pos.2 (LSurf.ar_pos D))
  have h1 := geoEquiv_scaled (α := D.trans) (β := LSurf.norm D) hr
    (exists_scaled D.trans hr).choose_spec.1
  have h2 := cylCount_scaled hr h1 L
  have h3 := cylCount_of_marks D.isDZ.marked D.zero_spec.1 D.zero_order.1 D.zero_order.2
    D.zero_spec.2 L
  exact h2.symm.trans h3

variable {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)

/-- (D) **the underlying surface of genus two** of `X_Q`, `Q = Q(a, b)`: area one, marked at its
double zero only (tex 5656–5663).  It is defined as the L with opposite sides glued; that this is
the unfolding with the regular marked points forgotten is `forgetsRegular_lshape`
(`Sec01_Theorems/ForgettingRegularMarks.lean`) -/
noncomputable def lX : MarkedSurface := LSurf.lSurf (lDims ha ha1 hb hb1)

lemma ar_lDims : LSurf.ar (lDims ha ha1 hb hb1) = 1 :=
  (PolySystem.Dims.area_surf _).symm.trans (area_lDims ha ha1 hb hb1)

lemma lX_N (L : ℝ) : (lX ha ha1 hb hb1).N L = (lDims ha ha1 hb hb1).surf.count L := by
  have h := lSurf_N (lDims ha ha1 hb hb1) L
  rwa [ar_lDims, Real.sqrt_one, inv_one, one_mul] at h

/-- **the five regular marked points cut the cylinders of the underlying surface into two** (tex
365–367, Lemma 15.2, tex 5664–5688), as an identity of counting functions up to the bounded number
of cylinders in the two axis directions: `N_{X_Q}(L) = 2 N_X(L) + O(1)` -/
theorem lshape_cut (hQ : (Table.LShape a b).IsPolygonalDomain)
    (hr : (Table.LShape a b).IsRational) : ∃ K : ℝ, ∀ L,
      |(((surfQ hQ hr).N L).toNat : ℝ) - 2 * (((lX ha ha1 hb hb1).N L).toNat : ℝ)| ≤ K := by
  obtain ⟨-, K, hK⟩ := Table.unfolding_identityG hQ hr
  obtain ⟨K', hK'⟩ := lShapeHalfCount a b ha ha1 hb hb1
  refine ⟨4 * (K + K'), fun L => ?_⟩
  have h1 := surfQ_count hQ hr (2 * L)
  have h2 : 2 * L / √((Table.LShape a b).groupOrder * (Table.LShape a b).area) = L := by
    rw [groupOrder_lshape ha hb ha1 hb1, area_lshape ha hb ha1 hb1, mul_one, Nat.cast_ofNat,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    ring
  rw [h2] at h1
  have h3 := hK (2 * L)
  have h4 := hK' (2 * L)
  rw [groupOrder_lshape ha hb ha1 hb1] at h3
  rw [show 2 * L / 2 = L by ring] at h4
  rw [← h1, lX_N, ENat.toNat_natCast, ENat.toNat_natCast]
  rw [abs_le] at h3 h4 ⊢
  push_cast at h3
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end L

end Sat19
end RationalBilliards
