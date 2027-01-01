/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.HaarToHorocycle

/-!
# Haar measure on `SL(2, ℝ)` in the cell coordinates `± a_t ū_r u_s`

Remark 11.3 (tex 4566–4569): "multiplication of a lower triangular element by `u_s` gives the open
Haar-conull cell, with the central sign included. Fubini's theorem gives this assertion".
`haar_null_iff_cell`: a measurable set is Haar-null if and only if its preimages under
`(t, r, s) ↦ ± a_t ū_r u_s` are Lebesgue-null.
-/

open MeasureTheory Set
open scoped MatrixGroups ENNReal

namespace RationalBilliards
namespace HaarCells

open Top17

/-! ### Matrices of the cell coordinates -/

/-- the real sign `±1` attached to `ε` -/
noncomputable def sgnR (ε : Bool) : ℝ := if ε then -1 else 1

lemma lowSL_val (ε : Bool) (t r : ℝ) :
    (lowSL ε t r).1 = !![sgnR ε * Real.exp t, 0; sgnR ε * Real.exp (-t) * r,
      sgnR ε * Real.exp (-t)] := by
  have h : (lowSL ε t r).1 = (sgnSL ε).1 * SL2.a t * SL2.ubar r := rfl
  rw [h]
  cases ε <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sgnSL, sgnR, SL2.a, SL2.ubar, Matrix.mul_apply, Fin.sum_univ_two]

lemma cellSL_val (ε : Bool) (p : ℝ × ℝ × ℝ) :
    (cellSL ε p).1 = !![sgnR ε * Real.exp p.1, sgnR ε * Real.exp p.1 * p.2.2;
      sgnR ε * Real.exp (-p.1) * p.2.1, sgnR ε * Real.exp (-p.1) * (1 + p.2.1 * p.2.2)] := by
  have h : (cellSL ε p).1 = (lowSL ε p.1 p.2.1).1 * (SL2.uSL p.2.2).1 := rfl
  rw [h, lowSL_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2.uSL, SL2.u, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma sgnR_xor (ε ε₀ : Bool) : sgnR (xor ε ε₀) = sgnR ε * sgnR ε₀ := by
  cases ε <;> cases ε₀ <;> simp [sgnR]

/-- left multiplication by `± a_t ū_r` and right multiplication by `u_s` act on the cell
coordinates by an affine map -/
lemma lowSL_mul_cellSL_mul_uSL (ε ε₀ : Bool) (p₀ : ℝ × ℝ × ℝ) (t r s : ℝ) :
    lowSL ε t r * cellSL ε₀ p₀ * SL2.uSL s =
      cellSL (xor ε ε₀) (p₀.1 + t, p₀.2.1 + Real.exp (2 * p₀.1) * r, p₀.2.2 + s) := by
  apply Subtype.ext
  rw [cellSL_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    lowSL_val, cellSL_val, sgnR_xor]
  have e2 : Real.exp (-t - p₀.1) = Real.exp (-t) * Real.exp (-p₀.1) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have e5 : Real.exp (p₀.1 * 2) = Real.exp p₀.1 * Real.exp p₀.1 := by
    rw [← Real.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2.uSL, SL2.u, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first
    | done
    | ring_nf; done
    | (ring_nf; simp only [e2, e5, Real.exp_neg, Real.exp_add]
       have hx : Real.exp p₀.1 ≠ 0 := (Real.exp_pos _).ne'
       have hy : Real.exp t ≠ 0 := (Real.exp_pos _).ne'
       first | (field_simp; done) | (field_simp; ring))

lemma cellSL_val_entries (ε : Bool) (p : ℝ × ℝ × ℝ) :
    (cellSL ε p).1 0 0 = sgnR ε * Real.exp p.1 ∧
    (cellSL ε p).1 0 1 = sgnR ε * Real.exp p.1 * p.2.2 ∧
    (cellSL ε p).1 1 0 = sgnR ε * Real.exp (-p.1) * p.2.1 ∧
    (cellSL ε p).1 1 1 = sgnR ε * Real.exp (-p.1) * (1 + p.2.1 * p.2.2) := by
  rw [cellSL_val]; simp

/-- every element with `g₁₁ ≠ 0` lies in the open cell `± a_t ū_r u_s` -/
lemma exists_cellSL_eq (g : SL(2, ℝ)) (hg : g.1 0 0 ≠ 0) :
    ∃ (ε : Bool) (p : ℝ × ℝ × ℝ), cellSL ε p = g := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    exact h
  refine ⟨decide (g.1 0 0 < 0), (Real.log |g.1 0 0|, g.1 0 0 * g.1 1 0, g.1 0 1 / g.1 0 0), ?_⟩
  have hax : 0 < |g.1 0 0| := abs_pos.2 hg
  have hsx : sgnR (decide (g.1 0 0 < 0)) * |g.1 0 0| = g.1 0 0 := by
    rcases lt_or_ge (g.1 0 0) 0 with h | h
    · simp [sgnR, h, abs_of_neg h]
    · simp [sgnR, not_lt.2 h, abs_of_nonneg h]
  have he : Real.exp (Real.log |g.1 0 0|) = |g.1 0 0| := Real.exp_log hax
  have he' : Real.exp (-Real.log |g.1 0 0|) = |g.1 0 0|⁻¹ := by rw [Real.exp_neg, he]
  have hsx' : sgnR (decide (g.1 0 0 < 0)) * |g.1 0 0|⁻¹ = (g.1 0 0)⁻¹ := by
    rcases lt_or_ge (g.1 0 0) 0 with h | h
    · simp [sgnR, h, abs_of_neg h, inv_neg]
    · simp [sgnR, not_lt.2 h, abs_of_nonneg h]
  obtain ⟨h00, h01, h10, h11⟩ := cellSL_val_entries (decide (g.1 0 0 < 0))
    (Real.log |g.1 0 0|, g.1 0 0 * g.1 1 0, g.1 0 1 / g.1 0 0)
  simp only [he, he'] at h00 h01 h10 h11
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Fin.zero_eta, h00, hsx]
  · rw [Fin.zero_eta, Fin.mk_one, h01, hsx]; field_simp
  · rw [Fin.zero_eta, Fin.mk_one, h10, hsx', ← mul_assoc, inv_mul_cancel₀ hg, one_mul]
  · rw [Fin.mk_one, h11, hsx']
    field_simp
    linear_combination (-1 : ℝ) * hdet

/-! ### Lebesgue measure and the affine maps of the cell coordinates -/

/-- `volume` on `ℝ³` is scaled by `|c|⁻¹` under `(t, r, s) ↦ (t, c r, s)` -/
lemma map_volume_scale (c : ℝ) (hc : c ≠ 0) :
    (volume : Measure (ℝ × ℝ × ℝ)).map (fun p => (p.1, c * p.2.1, p.2.2)) =
      ENNReal.ofReal |c⁻¹| • volume := by
  have h1 : (volume : Measure (ℝ × ℝ)).map (Prod.map (fun x => c * x) id) =
      ENNReal.ofReal |c⁻¹| • volume := by
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (measurable_const_mul c)
      measurable_id, Real.map_volume_mul_left hc, Measure.map_id, Measure.prod_smul_left]
  have h2 : (fun p : ℝ × ℝ × ℝ => (p.1, c * p.2.1, p.2.2)) =
      Prod.map id (Prod.map (fun x => c * x) id) := rfl
  rw [h2, Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.map_prod_map _ _ measurable_id
    ((measurable_const_mul c).prodMap measurable_id), Measure.map_id, h1,
    Measure.prod_smul_right]

/-- an affine map `p ↦ a + (p.1, c p.2.1, p.2.2)` with `c ≠ 0` preserves Lebesgue null sets -/
lemma volume_affine_preimage_eq_zero_iff (a : ℝ × ℝ × ℝ) (c : ℝ) (hc : c ≠ 0)
    {X : Set (ℝ × ℝ × ℝ)} (hX : MeasurableSet X) :
    volume ((fun p : ℝ × ℝ × ℝ => a + (p.1, c * p.2.1, p.2.2)) ⁻¹' X) = 0 ↔ volume X = 0 := by
  have hL : Measurable fun p : ℝ × ℝ × ℝ => (p.1, c * p.2.1, p.2.2) :=
    measurable_fst.prodMk (((measurable_fst.comp measurable_snd).const_mul c).prodMk
      (measurable_snd.comp measurable_snd))
  have hY : MeasurableSet ((fun p : ℝ × ℝ × ℝ => a + p) ⁻¹' X) :=
    (measurable_const_add a) hX
  have h : (fun p : ℝ × ℝ × ℝ => a + (p.1, c * p.2.1, p.2.2)) ⁻¹' X =
      (fun p : ℝ × ℝ × ℝ => (p.1, c * p.2.1, p.2.2)) ⁻¹' ((fun p => a + p) ⁻¹' X) := rfl
  rw [h, ← Measure.map_apply hL hY, map_volume_scale c hc, smul_apply,
    measure_preimage_add, smul_eq_mul, mul_eq_zero]
  simp [hc]

/-! ### The complement of the open cell is Haar-null -/

/-- the Haar measure on `SL(2, ℝ)` used in the paper (Remark 11.3: "the open Haar-conull cell") -/
noncomputable def ηSL : Measure SL(2, ℝ) := Measure.haar

instance : ηSL.IsHaarMeasure := by unfold ηSL; infer_instance

lemma mul_ubarSL_val_00 (g : SL(2, ℝ)) (r : ℝ) :
    (g * SL2.ubarSL r).1 0 0 = g.1 0 0 + g.1 0 1 * r := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [SL2.ubarSL, SL2.ubar, Matrix.mul_apply, Fin.sum_univ_two]

lemma continuous_entry (i j : Fin 2) : Continuous fun g : SL(2, ℝ) => g.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)

/-- the complement `{g₁₁ = 0}` of the open cell is null for every left invariant `s`-finite
measure: its right translates by `ū_r`, `r ∈ ℝ`, are pairwise disjoint -/
lemma measure_entry00_eq_zero (μ : Measure SL(2, ℝ)) [SFinite μ] [μ.IsMulLeftInvariant] :
    μ {g : SL(2, ℝ) | g.1 0 0 = 0} = 0 := by
  set C : Set SL(2, ℝ) := {g | g.1 0 0 = 0}
  have hC : MeasurableSet C :=
    measurableSet_eq_fun (continuous_entry 0 0).measurable measurable_const
  let X : ℝ → Set SL(2, ℝ) := fun r => (fun g => g * SL2.ubarSL r) ⁻¹' C
  have hXm : ∀ r, MeasurableSet (X r) := fun r => (measurable_mul_const _) hC
  have hXd : Pairwise (Function.onFun Disjoint X) := by
    intro r r' hrr'
    refine Set.disjoint_left.2 fun g hg hg' => ?_
    have h1 : g.1 0 0 + g.1 0 1 * r = 0 := by rw [← mul_ubarSL_val_00]; exact hg
    have h2 : g.1 0 0 + g.1 0 1 * r' = 0 := by rw [← mul_ubarSL_val_00]; exact hg'
    have h01 : g.1 0 1 = 0 := by
      have : g.1 0 1 * (r - r') = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hrr')
    have h00 : g.1 0 0 = 0 := by rw [h01, zero_mul, add_zero] at h1; exact h1
    have hdet := g.2
    rw [Matrix.det_fin_two, h00, h01] at hdet
    norm_num at hdet
  by_contra hpos
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hXm hXd
  have huniv : {r : ℝ | 0 < μ (X r)} = Set.univ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact pos_iff_ne_zero.2 fun h0 => hpos ((measure_mul_right_null μ _).1 h0)
  rw [huniv] at hcount
  exact Cardinal.not_countable_real hcount

/-! ### Fubini over `SL(2, ℝ) × ℝ³` -/

/-- `(g, (t, r, s)) ↦ ± a_t ū_r · g · u_s` -/
noncomputable def twist (ε : Bool) (q : SL(2, ℝ) × (ℝ × ℝ × ℝ)) : SL(2, ℝ) :=
  lowSL ε q.2.1 q.2.2.1 * q.1 * SL2.uSL q.2.2.2

lemma continuous_twist (ε : Bool) : Continuous (twist ε) := by
  unfold twist lowSL
  exact (((continuous_const.mul (SL2.continuous_aSL.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_ubarSL.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
    continuous_fst).mul (SL2.continuous_uSL.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))

/-- the slice over a fixed `(t, r, s)`: left and right translates of `S` -/
lemma haar_slice_eq_zero_iff (μ : Measure SL(2, ℝ)) [SFinite μ] [μ.IsMulLeftInvariant]
    (ε : Bool) (S : Set SL(2, ℝ)) (p : ℝ × ℝ × ℝ) :
    μ ((fun g => (g, p)) ⁻¹' (twist ε ⁻¹' S)) = 0 ↔ μ S = 0 := by
  have h : (fun g => (g, p)) ⁻¹' (twist ε ⁻¹' S) =
      (fun g => lowSL ε p.1 p.2.1 * g) ⁻¹' ((fun g => g * SL2.uSL p.2.2) ⁻¹' S) := rfl
  rw [h, measure_preimage_mul, measure_mul_right_null]

/-- the slice over a fixed `g` in the open cell: an affine preimage of a cell preimage -/
lemma volume_slice_eq_zero_iff (ε ε₀ : Bool) (p₀ : ℝ × ℝ × ℝ) {S : Set SL(2, ℝ)}
    (hS : MeasurableSet S) :
    volume (Prod.mk (cellSL ε₀ p₀) ⁻¹' (twist ε ⁻¹' S)) = 0 ↔
      volume (cellSL (xor ε ε₀) ⁻¹' S) = 0 := by
  have h : Prod.mk (cellSL ε₀ p₀) ⁻¹' (twist ε ⁻¹' S) =
      (fun p : ℝ × ℝ × ℝ => p₀ + (p.1, Real.exp (2 * p₀.1) * p.2.1, p.2.2)) ⁻¹'
        (cellSL (xor ε ε₀) ⁻¹' S) := by
    ext p
    simp only [Set.mem_preimage, twist, lowSL_mul_cellSL_mul_uSL]
    rfl
  rw [h, volume_affine_preimage_eq_zero_iff _ _ (Real.exp_pos _).ne'
    ((continuous_cellSL _).measurable hS)]

/-! ### The Haar class in the cell coordinates -/

/-- **`hcell` for an arbitrary left Haar measure**: a measurable set is Haar-null iff its
preimages under both sign branches of `(t, r, s) ↦ ± a_t ū_r u_s` are Lebesgue-null. -/
theorem haar_null_iff_cell (μ : Measure SL(2, ℝ)) [μ.IsHaarMeasure] (S : Set SL(2, ℝ))
    (hS : MeasurableSet S) :
    μ S = 0 ↔ ∀ ε : Bool, (volume : Measure (ℝ × ℝ × ℝ)) (cellSL ε ⁻¹' S) = 0 := by
  have hK : ∀ ε, MeasurableSet (twist ε ⁻¹' S) := fun ε => (continuous_twist ε).measurable hS
  have hne : (ae (volume : Measure (ℝ × ℝ × ℝ))).NeBot := ae_neBot.2 (NeZero.ne _)
  -- the product measure of `twist ε ⁻¹' S` vanishes iff `μ S = 0` (slices over `ℝ³`)
  have key1 : ∀ ε, (μ.prod volume) (twist ε ⁻¹' S) = 0 ↔ μ S = 0 := by
    intro ε
    rw [Measure.prod_apply_symm (hK ε)]
    constructor
    · intro h0
      have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hK ε))).1 h0
      obtain ⟨p, hp⟩ := hae.exists
      exact (haar_slice_eq_zero_iff μ ε S p).1 hp
    · intro h0
      rw [lintegral_congr fun p => (haar_slice_eq_zero_iff μ ε S p).2 h0, lintegral_zero]
  -- ... iff almost every slice over `SL(2, ℝ)` is Lebesgue-null
  have key2 : ∀ ε, (μ.prod volume) (twist ε ⁻¹' S) = 0 ↔
      ∀ᵐ g ∂μ, volume (Prod.mk g ⁻¹' (twist ε ⁻¹' S)) = 0 := fun ε =>
    Measure.measure_prod_null (hK ε)
  have hC : ∀ᵐ g ∂μ, g.1 0 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using measure_entry00_eq_zero μ
  constructor
  · intro h0
    have hae : ∀ᵐ g ∂μ, ∀ ε, volume (Prod.mk g ⁻¹' (twist ε ⁻¹' S)) = 0 := by
      rw [ae_all_iff]
      exact fun ε => (key2 ε).1 ((key1 ε).2 h0)
    obtain ⟨g, hg, hgS⟩ := (hC.and hae).exists
    obtain ⟨ε₀, p₀, rfl⟩ := exists_cellSL_eq g hg
    intro ε
    have h := (volume_slice_eq_zero_iff (xor ε ε₀) ε₀ p₀ hS).1 (hgS _)
    rwa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h
  · intro h
    refine (key1 true).1 ((key2 true).2 ?_)
    filter_upwards [hC] with g hg
    obtain ⟨ε₀, p₀, rfl⟩ := exists_cellSL_eq g hg
    exact (volume_slice_eq_zero_iff true ε₀ p₀ hS).2 (h _)

/-! ### The three hypotheses of the ergodic theorem used for Remark 11.3, for `ηSL` -/

/-- `[SFinite ηH]` for `ηH = ηSL` -/
instance sFinite_ηSL : SFinite ηSL := inferInstance

/-- `hqi` for `ηH = ηSL`: right translations preserve Haar null sets -/
theorem hqi_ηSL :
    ∀ (h : SL(2, ℝ)) (s : Set SL(2, ℝ)), ηSL ((fun g' => g' * h) ⁻¹' s) = 0 ↔ ηSL s = 0 :=
  fun h _ => measure_mul_right_null ηSL h

/-- `hcell` for `ηH = ηSL`: Haar measure is in the Lebesgue class in the cell coordinates
`± a_t ū_r u_s` -/
theorem hcell_ηSL :
    ∀ S : Set SL(2, ℝ), MeasurableSet S →
      (ηSL S = 0 ↔ ∀ ε : Bool, (volume : Measure (ℝ × ℝ × ℝ)) (Top17.cellSL ε ⁻¹' S) = 0) :=
  fun S hS => haar_null_iff_cell ηSL S hS

end HaarCells
end RationalBilliards
