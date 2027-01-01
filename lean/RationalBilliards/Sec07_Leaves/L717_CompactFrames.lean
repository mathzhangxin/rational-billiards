/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_Boxes
import RationalBilliards.Sec07_Leaves.F77_Coordinates
import RationalBilliards.Sec07_Leaves.L717_SheetsOnStratum

/-!
# Lemma 7.17: sheets with compact endpoint frames

A sheet whose decay bound holds up to a constant `C` gives one with the exact bound on countably
many disjoint copies of the measure (`copies`). "Undo the time change" in the coordinates (7.7)
(`aSL_smul_PsiN`), and (7.10) on one conditional measure (`PLm_fiber_PsiN`). Tex 2763–2826.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction CompactlySupported

namespace RationalBilliards
namespace Sheets717D

/-! ### 1. Copies -/

section Copies

variable {Z : Type*} [MeasurableSpace Z]

/-- **Countably many disjoint copies of a measure**: `ν` placed on every slice `{n} × Z`. -/
noncomputable def copies (ν : Measure Z) : Measure (ℕ × Z) :=
  Measure.sum fun n : ℕ => ν.map (Prod.mk n)

/-- the mass of a set inside one slice is the mass of its section -/
theorem copies_apply_of_subset (ν : Measure Z) {n : ℕ} {F : Set (ℕ × Z)}
    (hF : F ⊆ {n} ×ˢ univ) : copies ν F = ν (Prod.mk n ⁻¹' F) := by
  rw [copies, Measure.sum_apply_of_countable, tsum_eq_single n]
  · exact (measurableEmbedding_prodMk_left n).map_apply ν F
  · intro k hk
    rw [(measurableEmbedding_prodMk_left k).map_apply ν F]
    convert measure_empty (μ := ν)
    ext z
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hz
    exact hk (hF hz).1

/-- on a measurable set inside one slice, `copies ν` is the copy of `ν` -/
theorem restrict_copies (ν : Measure Z) {n : ℕ} {F : Set (ℕ × Z)} (hF : F ⊆ {n} ×ˢ univ) :
    (copies ν).restrict F = (ν.map (Prod.mk n)).restrict F := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    copies_apply_of_subset ν (inter_subset_right.trans hF),
    (measurableEmbedding_prodMk_left n).map_apply]

/-- set integrals inside one slice -/
theorem setLIntegral_copies (ν : Measure Z) {n : ℕ} {F : Set (ℕ × Z)} (hFm : MeasurableSet F)
    (hF : F ⊆ {n} ×ˢ univ) (f : ℕ × Z → ℝ≥0∞) :
    ∫⁻ p in F, f p ∂copies ν = ∫⁻ z in Prod.mk n ⁻¹' F, f (n, z) ∂ν := by
  rw [restrict_copies ν hF, Measure.restrict_map measurable_prodMk_left hFm,
    (measurableEmbedding_prodMk_left n).lintegral_map]

/-- `ξ` divided by `n + 1` on the slice `n` -/
noncomputable def scl {ι : Type*} (ξ : ι → Z → ℝ) : ι → ℕ × Z → ℝ := fun j p =>
  ξ j p.2 / ((p.1 : ℝ) + 1)

/-- a family read on the second coordinate -/
def onC {ι β : Type*} (f : ι → Z → β) : ι → ℕ × Z → β := fun j p => f j p.2

/-- a family of maps acting slice by slice -/
def PC {ι : Type*} (P : ι → Z → Z) : ι → ℕ × Z → ℕ × Z := fun L p => (p.1, P L p.2)

theorem measurable_scl {ι : Type*} {ξ : ι → Z → ℝ} (h : ∀ j, Measurable (ξ j)) (j : ι) :
    Measurable (scl ξ j) :=
  ((h j).comp measurable_snd).div ((measurable_from_top.comp measurable_fst).add_const 1)

theorem measurable_onC {ι β : Type*} [MeasurableSpace β] {f : ι → Z → β}
    (h : ∀ j, Measurable (f j)) (j : ι) : Measurable (onC f j) :=
  (h j).comp measurable_snd

theorem measurable_PC {ι : Type*} {P : ι → Z → Z} {L : ι} (h : Measurable (P L)) :
    Measurable (PC P L) :=
  measurable_fst.prodMk (h.comp measurable_snd)

lemma natCast_add_one_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

omit [MeasurableSpace Z] in
lemma mem_slice {n : ℕ} {S : Set Z} {p : ℕ × Z} (hp : p ∈ ({n} : Set ℕ) ×ˢ S) :
    p.1 = n ∧ p.2 ∈ S := ⟨hp.1, hp.2⟩

omit [MeasurableSpace Z] in
lemma slice_subset {n : ℕ} (S : Set Z) : ({n} : Set ℕ) ×ˢ S ⊆ {n} ×ˢ univ :=
  prod_mono subset_rfl (subset_univ _)

omit [MeasurableSpace Z] in
lemma preimage_slice {n : ℕ} (S : Set Z) : Prod.mk n ⁻¹' (({n} : Set ℕ) ×ˢ S) = S := by
  ext z; simp

omit [MeasurableSpace Z] in
lemma image_PC {ι : Type*} (P : ι → Z → Z) (L : ι) {n : ℕ} {E : Set (ℕ × Z)}
    (hE : E ⊆ {n} ×ˢ univ) :
    PC P L '' E ⊆ {n} ×ˢ univ ∧ Prod.mk n ⁻¹' (PC P L '' E) = P L '' (Prod.mk n ⁻¹' E) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hE hp).1, mem_univ _⟩
  · ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      have h1 : p.1 = n := (hE hp).1
      refine ⟨p.2, ?_, ?_⟩
      · show (n, p.2) ∈ E
        rw [← h1]
        exact hp
      · exact (Prod.mk.inj hpx).2
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(n, z), hz, rfl⟩

/-- the scaled quantity is bounded by `e` once `C ≤ n + 1` -/
lemma abs_div_le_of_le {a b C : ℝ} {n : ℕ} (hC : 0 < C) (hn : C ≤ (n : ℝ) + 1)
    (h : |a| ≤ C * b) : |a / ((n : ℝ) + 1)| ≤ b := by
  have hn0 := natCast_add_one_pos n
  have hb : 0 ≤ b := by
    by_contra hb
    push Not at hb
    have : C * b < 0 := mul_neg_of_pos_of_neg hC hb
    linarith [abs_nonneg a]
  rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  calc |a| ≤ C * b := h
    _ ≤ ((n : ℝ) + 1) * b := mul_le_mul_of_nonneg_right hn hb
    _ = b * ((n : ℝ) + 1) := mul_comm _ _

/-- the margin condition for the scaled quantity implies the original one (`ζ ≥ 0`) -/
lemma margin_scl {a b z δ : ℝ} {n : ℕ} (hz : 0 ≤ z)
    (h : a * |b / ((n : ℝ) + 1)| + z < δ / ((n : ℝ) + 1)) : a * |b| + z < δ := by
  have hn0 := natCast_add_one_pos n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  rw [abs_div, abs_of_pos hn0, lt_div_iff₀ hn0] at h
  have e1 : (a * (|b| / ((n : ℝ) + 1)) + z) * ((n : ℝ) + 1) = a * |b| + z * ((n : ℝ) + 1) := by
    field_simp
  rw [e1] at h
  have : z ≤ z * ((n : ℝ) + 1) := le_mul_of_one_le_right hz hn1
  linarith

end Copies

/-! ### Sheets with a constant, moved to a copy -/

section ToCopy

open In717Repair

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Z]
  {Ωd : Type*} [TopologicalSpace Ωd] [MeasurableSpace Ωd] {m : Measure Ω}
  {ηd : Measure Ωd} {φ : ℕ → Ω → Y} {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω} {qd : ℕ → Z → Ωd}
  {P : ℤ → Z → Z} {ξ ζn : ℕ → Z → ℝ} {ξ0 ζ0n : Ω → ℝ} {ξ0d : Ωd → ℝ} {e : ℕ → Ω → ℝ}
  {χ : Z → ℝ} {χ0 : Ω → ℝ} {C : ℝ}

/-- **A sheet of the field `r = 0`, `α = 1` whose decay bound holds up to the constant `C`**,
moved to the slice `{n} × Z` with `ξ / (n + 1)`: there the bound holds exactly.  `ζ ≥ 0` on the
sheet (D: `ζn` is the norm `‖ζ_j‖`) is used to keep the margin. -/
noncomputable def zeroOneToCopy
    (S : ZeroOneSheetD m ηd φ ρ q qd P ξ ζn ξ0 ζ0n ξ0d (fun j y => C * e j y) χ χ0)
    (hC : 0 < C) (n : ℕ) (hn : C ≤ (n : ℝ) + 1) (hζ : ∀ j, ∀ x ∈ S.I, 0 ≤ ζn j x) :
    ZeroOneSheetD m ηd φ (fun k => copies (ρ k)) (onC q) (onC qd) (PC P) (scl ξ) (onC ζn)
      ξ0 ζ0n ξ0d e (fun p => χ p.2) χ0 where
  U := S.U
  I := {n} ×ˢ S.I
  O := {n} ×ˢ S.O
  measurableSet_I := (measurableSet_singleton n).prod S.measurableSet_I
  I_subset_O := prod_mono subset_rfl S.I_subset_O
  lift_apply j E hE := by
    rw [copies_apply_of_subset _ (inter_subset_left.trans (slice_subset _)), ← S.lift_apply j E hE]
    congr 1
    ext z
    simp [onC]
  O_le k := by
    rw [copies_apply_of_subset _ (slice_subset _), preimage_slice]
    exact S.O_le k
  δ := S.δ / ((n : ℝ) + 1)
  δ_pos := div_pos S.δ_pos (natCast_add_one_pos n)
  margin L j p hp h := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    refine ⟨h1, S.margin L j p.2 h2 ?_⟩
    have h' : |RationalBilliards.fInt 1 L| * |ξ j p.2 / ((n : ℝ) + 1)| +
        |RationalBilliards.fInt 0 L| * ζn j p.2 < S.δ / ((n : ℝ) + 1) := by
      simpa [scl, onC, h1] using h
    exact margin_scl (mul_nonneg (abs_nonneg _) (hζ j _ h2)) h'
  PLm L j E hE hEI := by
    have hEs : E ⊆ {n} ×ˢ univ := hEI.trans (slice_subset _)
    obtain ⟨hi1, hi2⟩ := image_PC P L hEs
    have hE0 : Prod.mk n ⁻¹' E ⊆ S.I := fun z hz => (hEI hz).2
    rw [copies_apply_of_subset _ hi1, hi2,
      S.PLm L j _ (measurable_prodMk_left hE) hE0,
      setLIntegral_copies _ hE hEs _]
  chi_eq j p hp := S.chi_eq j p.2 hp.2
  PLξ L j p hp := by
    simp only [scl, PC]
    rw [S.PLξ L j p.2 hp.2, mul_div_assoc]
  ne_of j p hp h := div_ne_zero (S.ne_of j p.2 hp.2 h) (natCast_add_one_pos _).ne'
  ne_d j p hp h := S.ne_d j p.2 hp.2 (fun h0 => h (by simp [scl, h0]))
  zeta_le j p hp := S.zeta_le j p.2 hp.2
  xi_le j p hp := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    show |ξ j p.2 / ((p.1 : ℝ) + 1)| ≤ e j (q j p.2)
    rw [h1]
    exact abs_div_le_of_le hC hn (S.xi_le j p.2 h2)
  proj_d j F hF := by
    rw [copies_apply_of_subset _ (hF.trans (slice_subset _))]
    refine (S.proj_d j _ fun z hz => (hF hz).2).trans (measure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(n, z), hz, rfl⟩
  xi0_d K hK := by
    obtain ⟨Cx, hCx⟩ := S.xi0_d K hK
    refine ⟨Cx * ((n : ℝ) + 1), fun j p hp hk => ?_⟩
    obtain ⟨h1, h2⟩ := mem_slice hp
    have := hCx j p.2 h2 hk
    have hn0 := natCast_add_one_pos n
    simp only [onC, scl, h1] at hk ⊢
    rw [abs_div, abs_of_pos hn0]
    calc |ξ0d (qd j p.2)| ≤ Cx * Real.exp (2 * j) * |ξ j p.2| := this
      _ = Cx * ((n : ℝ) + 1) * Real.exp (2 * j) * (|ξ j p.2| / ((n : ℝ) + 1)) := by
        field_simp

/-- **A sheet of a field with `r = 1`, `α ≥ 0` whose decay bound holds up to `C`**, moved to the
slice `{n} × Z` with `ξ / (n + 1)` (as `zeroOneToCopy`). -/
noncomputable def oneToCopy {ξ ζn : ℤ → Z → ℝ} {α : ℝ}
    (S : Glue18.OneSheetM m φ ρ q P ξ ζn ξ0 ζ0n (fun j y => C * e j y) α χ χ0)
    (hC : 0 < C) (n : ℕ) (hn : C ≤ (n : ℝ) + 1) (hζ : ∀ j : ℕ, ∀ x ∈ S.I, 0 ≤ ζn j x) :
    Glue18.OneSheetM m φ (fun k => copies (ρ k)) (onC q) (PC P) (scl ξ) (onC ζn) ξ0 ζ0n e α
      (fun p => χ p.2) χ0 where
  U := S.U
  I := {n} ×ˢ S.I
  O := {n} ×ˢ S.O
  measurableSet_I := (measurableSet_singleton n).prod S.measurableSet_I
  measurableSet_O := (measurableSet_singleton n).prod S.measurableSet_O
  lift_apply j E hE := by
    rw [copies_apply_of_subset _ (inter_subset_left.trans (slice_subset _)), ← S.lift_apply j E hE]
    congr 1
    ext z
    simp [onC]
  finite_O J := by
    rw [copies_apply_of_subset _ (slice_subset _), preimage_slice]
    exact S.finite_O J
  O_le k := by
    rw [copies_apply_of_subset _ (slice_subset _), preimage_slice]
    exact S.O_le k
  δ := S.δ / ((n : ℝ) + 1)
  δ_pos := div_pos S.δ_pos (natCast_add_one_pos n)
  margin L j p hp h := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    refine ⟨h1, S.margin L j p.2 h2 ?_⟩
    have h' : |RationalBilliards.fInt α L| * |ξ j p.2 / ((n : ℝ) + 1)| +
        |RationalBilliards.fInt (-1) L| * ζn j p.2 < S.δ / ((n : ℝ) + 1) := by
      simpa [scl, onC, h1] using h
    exact margin_scl (mul_nonneg (abs_nonneg _) (hζ j _ h2)) h'
  PLm L j hjL E hE hEI := by
    have hEs : E ⊆ {n} ×ˢ univ := hEI.trans (slice_subset _)
    obtain ⟨hi1, hi2⟩ := image_PC P L hEs
    have hE0 : Prod.mk n ⁻¹' E ⊆ S.I := fun z hz => (hEI hz).2
    rw [copies_apply_of_subset _ hi1, hi2,
      S.PLm L j hjL _ (measurable_prodMk_left hE) hE0, setLIntegral_copies _ hE hEs _]
  chi_eq j p hp := S.chi_eq j p.2 hp.2
  PLξ L j hjL p hp := by
    simp only [scl, PC]
    rw [S.PLξ L j hjL p.2 hp.2, mul_div_assoc]
  ne_of j p hp h := div_ne_zero (S.ne_of j p.2 hp.2 h) (natCast_add_one_pos _).ne'
  zeta_le j p hp := S.zeta_le j p.2 hp.2
  xi_le j p hp := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    show |ξ j p.2 / ((p.1 : ℝ) + 1)| ≤ e j (q j p.2)
    rw [h1]
    exact abs_div_le_of_le hC hn (S.xi_le j p.2 h2)

omit [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Z] in
lemma lim_scl {a b z δ : ℝ} {n : ℕ} (hz : 0 ≤ z)
    (h : |b / ((n : ℝ) + 1)| / a + z < δ / ((n : ℝ) + 1)) : |b| / a + z < δ := by
  rw [div_eq_inv_mul] at h ⊢
  exact margin_scl hz h

/-- **A sheet of a field with `r = 1`, `α < 0` whose decay bound holds up to `C`**, moved to the
slice `{n} × Z` with `ξ / (n + 1)`. -/
noncomputable def negToCopy {X' : Type*} [TopologicalSpace X'] [MeasurableSpace X'] {α : ℝ}
    {π : Z → X'} {ηX : ℕ → Measure X'} {qinf : Z → X'} {Snull : Set X'}
    (S : Glue18.NegSheetM m φ ρ q P ξ ζn ζ0n (fun j y => C * e j y) α π ηX qinf Snull χ χ0)
    (hC : 0 < C) (n : ℕ) (hn : C ≤ (n : ℝ) + 1) (hζ : ∀ j : ℕ, ∀ x ∈ S.I, 0 ≤ ζn j x) :
    Glue18.NegSheetM m φ (fun k => copies (ρ k)) (onC q) (PC P) (scl ξ) (onC ζn) ζ0n e α
      (fun p => π p.2) ηX (fun p => qinf p.2) Snull (fun p => χ p.2) χ0 where
  U := S.U
  I := {n} ×ˢ S.I
  O := {n} ×ˢ S.O
  measurableSet_I := (measurableSet_singleton n).prod S.measurableSet_I
  lift_apply j E hE := by
    rw [copies_apply_of_subset _ (inter_subset_left.trans (slice_subset _)), ← S.lift_apply j E hE]
    congr 1
    ext z
    simp [onC]
  O_le k := by
    rw [copies_apply_of_subset _ (slice_subset _), preimage_slice]
    exact S.O_le k
  δ := S.δ / ((n : ℝ) + 1)
  δ_pos := div_pos S.δ_pos (natCast_add_one_pos n)
  margin L j p hp h := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    refine ⟨h1, S.margin L j p.2 h2 ?_⟩
    have h' : |RationalBilliards.fInt α L| * |ξ j p.2 / ((n : ℝ) + 1)| +
        |RationalBilliards.fInt (-1) L| * ζn j p.2 < S.δ / ((n : ℝ) + 1) := by
      simpa [scl, onC, h1] using h
    exact margin_scl (mul_nonneg (abs_nonneg _) (hζ j _ h2)) h'
  PLm L j hjL E hE hEI := by
    have hEs : E ⊆ {n} ×ˢ univ := hEI.trans (slice_subset _)
    obtain ⟨hi1, hi2⟩ := image_PC P L hEs
    have hE0 : Prod.mk n ⁻¹' E ⊆ S.I := fun z hz => (hEI hz).2
    rw [copies_apply_of_subset _ hi1, hi2,
      S.PLm L j hjL _ (measurable_prodMk_left hE) hE0, setLIntegral_copies _ hE hEs _]
  chi_eq j p hp := S.chi_eq j p.2 hp.2
  proj k B hB := by
    rw [copies_apply_of_subset _ (inter_subset_left.trans (slice_subset _))]
    refine le_trans (le_of_eq ?_) (S.proj k B hB)
    congr 1
    ext z
    simp
  lim j p hp h := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    refine S.lim j p.2 h2 (lim_scl (n := n) (hζ j _ h2) ?_)
    simpa [scl, onC, h1] using h
  lim_mem j p hp h := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    refine S.lim_mem j p.2 h2 (lim_scl (n := n) (hζ j _ h2) ?_)
    simpa [scl, onC, h1] using h
  zeta_le j p hp := S.zeta_le j p.2 hp.2
  xi_le j p hp := by
    obtain ⟨h1, h2⟩ := mem_slice hp
    show |ξ j p.2 / ((p.1 : ℝ) + 1)| ≤ e j (q j p.2)
    rw [h1]
    exact abs_div_le_of_le hC hn (S.xi_le j p.2 h2)

end ToCopy

/-! ### The consumer of the field `r = 0`, `α = 1`, re-proved for sheets with constants -/

section ConsumerDC

open In717Repair

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Z]
  {Ωd : Type*} [TopologicalSpace Ωd] [MeasurableSpace Ωd]

/-- **One inner sheet of the field `r = 0`, `α = 1` in compact endpoint frames**: a
`ZeroOneSheetD` for the decay bound `C · e` with a constant `C > 0` depending on the sheet ("`|ξ_j|`
decays exponentially at compact returns", "In compact endpoint frames …", tex 2754–2757), and
`ζ ≥ 0` on the sheet (D: `ζn = ‖ζ_j‖`). -/
structure ZeroOneSheetDC (m : Measure Ω) (ηd : Measure Ωd) (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z)
    (q : ℕ → Z → Ω) (qd : ℕ → Z → Ωd) (P : ℤ → Z → Z) (ξ ζn : ℕ → Z → ℝ) (ξ0 ζ0n : Ω → ℝ)
    (ξ0d : Ωd → ℝ) (e : ℕ → Ω → ℝ) (χ : Z → ℝ) (χ0 : Ω → ℝ) where
  C : ℝ
  C_pos : 0 < C
  sheet : ZeroOneSheetD m ηd φ ρ q qd P ξ ζn ξ0 ζ0n ξ0d (fun j y => C * e j y) χ χ0
  zeta_nonneg : ∀ j, ∀ x ∈ sheet.I, 0 ≤ ζn j x

lemma le_ceil_add_one (C : ℝ) : C ≤ ((⌈C⌉₊ : ℕ) : ℝ) + 1 :=
  (Nat.le_ceil C).trans (le_add_of_nonneg_right zero_le_one)

/-- the sheet moved to the copy `⌈C⌉₊` -/
noncomputable def ZeroOneSheetDC.toCopy {m : Measure Ω} {ηd : Measure Ωd} {φ : ℕ → Ω → Y}
    {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω} {qd : ℕ → Z → Ωd} {P : ℤ → Z → Z} {ξ ζn : ℕ → Z → ℝ}
    {ξ0 ζ0n : Ω → ℝ} {ξ0d : Ωd → ℝ} {e : ℕ → Ω → ℝ} {χ : Z → ℝ} {χ0 : Ω → ℝ}
    (S : ZeroOneSheetDC m ηd φ ρ q qd P ξ ζn ξ0 ζ0n ξ0d e χ χ0) :
    ZeroOneSheetD m ηd φ (fun k => copies (ρ k)) (onC q) (onC qd) (PC P) (scl ξ) (onC ζn)
      ξ0 ζ0n ξ0d e (fun p => χ p.2) χ0 :=
  zeroOneToCopy S.sheet S.C_pos ⌈S.C⌉₊ (le_ceil_add_one S.C) S.zeta_nonneg

end ConsumerDC

/-! ### 3. The successor sheet interface on the marked cover -/

section EnlargeOne

/-- **Enlarging the source set of a sheet by a set that the returns do not visit** (field `r = 1`,
`α ≥ 0`): the only field involving `U` is `lift_apply`, whose right side does not change. -/
def oneEnlarge {Ω Y Z : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Z]
    {m : Measure Ω} {φ : ℕ → Ω → Y} {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω} {P : ℤ → Z → Z}
    {ξ ζn : ℤ → Z → ℝ} {ξ0 ζ0n : Ω → ℝ} {e : ℕ → Ω → ℝ} {α : ℝ} {χ : Z → ℝ} {χ0 : Ω → ℝ}
    (S : Glue18.OneSheetM m φ ρ q P ξ ζn ξ0 ζ0n e α χ χ0) (G₀ : Set Y)
    (hG₀ : ∀ j, m (φ j ⁻¹' G₀ᶜ) = 0) : Glue18.OneSheetM m φ ρ q P ξ ζn ξ0 ζ0n e α χ χ0 :=
  { S with
    U := S.U ∪ G₀ᶜ
    lift_apply := fun j E hE => by
      rw [S.lift_apply j E hE]
      refine le_antisymm (measure_mono (inter_subset_inter_right _
        (preimage_mono subset_union_left))) ?_
      calc m (E ∩ φ j ⁻¹' (S.U ∪ G₀ᶜ))
          ≤ m (E ∩ φ j ⁻¹' S.U ∪ φ j ⁻¹' G₀ᶜ) := measure_mono fun y hy => by
            rcases hy.2 with h | h
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr h
        _ ≤ m (E ∩ φ j ⁻¹' S.U) + m (φ j ⁻¹' G₀ᶜ) := measure_union_le _ _
        _ = m (E ∩ φ j ⁻¹' S.U) := by rw [hG₀, add_zero] }

/-- as `oneEnlarge`, for the sheets of a field with `r = 1`, `α < 0` -/
def negEnlarge {Ω Y Z X' : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Z]
    [TopologicalSpace X'] [MeasurableSpace X']
    {m : Measure Ω} {φ : ℕ → Ω → Y} {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω} {P : ℤ → Z → Z}
    {ξ ζn : ℕ → Z → ℝ} {ζ0n : Ω → ℝ} {e : ℕ → Ω → ℝ} {α : ℝ} {π : Z → X'}
    {ηX : ℕ → Measure X'} {qinf : Z → X'} {Snull : Set X'} {χ : Z → ℝ} {χ0 : Ω → ℝ}
    (S : Glue18.NegSheetM m φ ρ q P ξ ζn ζ0n e α π ηX qinf Snull χ χ0) (G₀ : Set Y)
    (hG₀ : ∀ j, m (φ j ⁻¹' G₀ᶜ) = 0) :
    Glue18.NegSheetM m φ ρ q P ξ ζn ζ0n e α π ηX qinf Snull χ χ0 :=
  { S with
    U := S.U ∪ G₀ᶜ
    lift_apply := fun j E hE => by
      rw [S.lift_apply j E hE]
      refine le_antisymm (measure_mono (inter_subset_inter_right _
        (preimage_mono subset_union_left))) ?_
      calc m (E ∩ φ j ⁻¹' (S.U ∪ G₀ᶜ))
          ≤ m (E ∩ φ j ⁻¹' S.U ∪ φ j ⁻¹' G₀ᶜ) := measure_mono fun y hy => by
            rcases hy.2 with h | h
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr h
        _ ≤ m (E ∩ φ j ⁻¹' S.U) + m (φ j ⁻¹' G₀ᶜ) := measure_union_le _ _
        _ = m (E ∩ φ j ⁻¹' S.U) := by rw [hG₀, add_zero] }

end EnlargeOne

section SheetsF

open Dynamics Moduli Thm18 Sheets717 GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- **One inner sheet of the field `r = 0`, `α = 1` on the marked cover, in compact endpoint
frames**: a `ZeroOneSheetE` whose field `xi_le` holds for the bound `C · e₀` with a constant
`C > 0` of the sheet.  Quote: "`|ξ_j|` decays exponentially at compact returns, by (5.4).  In
compact endpoint frames we also have `|ξ_0| ≤ C e^{2j} |ξ_j|`" (tex 2754–2757); the chart norm of
`ξ_j` and the Hodge norm of (5.4) agree up to a constant on each compact set ("On compact sets all
comparisons between flat and Hodge norms are uniform", tex 812).  `zeta_nonneg` (D): `ζn = ‖ζ_j‖`.
All other fields, classification and quotes as in `ZeroOneSheetE`. -/
structure ZeroOneSheetF (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (ξ ζn : ℕ → G.Mt → ℝ) (ξ0 ζ0n : G.Mt → ℝ)
    (ξ0d : unitAreaLocus A → ℝ) (e : ℕ → G.Mt → ℝ) (χ χ0 : G.Mt → ℝ) where
  C : ℝ
  C_pos : 0 < C
  sheet : ZeroOneSheetE hP η P ξ ζn ξ0 ζ0n ξ0d (fun j y => C * e j y) χ χ0
  zeta_nonneg : ∀ j, ∀ x ∈ sheet.I, 0 ≤ ζn j x

/-- `ZeroOneSheetDC` from `ZeroOneSheetF` (`U, lift_apply, O_le, proj_d` derived by
`ZeroOneSheetE.toD`). -/
noncomputable def ZeroOneSheetF.toDC {hP : ProperModDeck G} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] (hgood : ∀ᵐ x ∂η, x ∈ G.good) {P : ℤ → G.Mt → G.Mt}
    {ξ ζn : ℕ → G.Mt → ℝ} {ξ0 ζ0n : G.Mt → ℝ} {ξ0d : unitAreaLocus A → ℝ}
    {e : ℕ → G.Mt → ℝ} {χ χ0 : G.Mt → ℝ} (S : ZeroOneSheetF hP η P ξ ζn ξ0 ζ0n ξ0d e χ χ0) :
    ZeroOneSheetDC (G.lift η) η (projRet hP) (rhoLift G η) (retBack hP) (qdRet G) P ξ ζn ξ0
      ζ0n ξ0d e χ χ0 where
  C := S.C
  C_pos := S.C_pos
  sheet := S.sheet.toD hgood
  zeta_nonneg := S.zeta_nonneg

/-- **One inner sheet for a field with `r = 1`, `α ≥ 0`, in compact endpoint frames**: `xi_le` for
`C · e` with `C > 0` per sheet (same quotes as `ZeroOneSheetF`), `ζ ≥ 0` on the sheet (D). -/
structure OneSheetF (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (ξ ζn : ℤ → G.Mt → ℝ) (ξ0 ζ0n : G.Mt → ℝ) (e : ℕ → G.Mt → ℝ)
    (α : ℝ) (χ : G.Mt → ℝ) (χ0 : G.Mt → ℝ) where
  C : ℝ
  C_pos : 0 < C
  sheet : OneSheetE hP η P ξ ζn ξ0 ζ0n (fun j y => C * e j y) α χ χ0
  zeta_nonneg : ∀ j : ℕ, ∀ x ∈ sheet.I, 0 ≤ ζn j x

/-- **One inner sheet for a field with `r = 1`, `α < 0`, in compact endpoint frames**: `xi_le` for
`C · e` with `C > 0` per sheet. -/
structure NegSheetF {X' : Type*} [TopologicalSpace X'] [MeasurableSpace X']
    (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (ξ ζn : ℕ → G.Mt → ℝ) (ζ0n : G.Mt → ℝ) (e : ℕ → G.Mt → ℝ)
    (α : ℝ) (π : G.Mt → X') (ηX : ℕ → Measure X') (qinf : G.Mt → X') (Snull : Set X')
    (χ : G.Mt → ℝ) (χ0 : G.Mt → ℝ) where
  C : ℝ
  C_pos : 0 < C
  sheet : NegSheetE hP η P ξ ζn ζ0n (fun j y => C * e j y) α π ηX qinf Snull χ χ0

end SheetsF

end Sheets717D

namespace Thm18
namespace StratumInputs

open Dynamics Moduli Sheets717 In717Repair GeomIn717 Sheets717D

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

variable (I : StratumInputs 𝔐 μ) (hP : ProperModDeck I.G) in
/-- **Data of the step "A field with `r = 1`, `α ≥ 0`" in compact endpoint frames**: the sheets
are `OneSheetF` (per-sheet constant in `xi_le`). The other fields are the sheets and the
coefficient. The sheets are asked to cover `C ∩ G₀` for one set `G₀` that the returns visit almost
surely (`hG₀`), not every point of `C`: "any event of positive mass at index zero has images with
mass bounded below in some inner sheet along a subsequence of late returns" (tex 2783–2785) uses
the sheets along the returns only, and (7.10) holds at typical points. -/
structure FieldOnePosDataD (η : Measure (unitAreaLocus A)) (α : ℝ) (ξ0 : I.G.Mt → ℝ) where
  κr : ℝ
  hκr : 0 < κr
  P : ℤ → I.G.Mt → I.G.Mt
  ξ : ℤ → I.G.Mt → ℝ
  ζn : ℤ → I.G.Mt → ℝ
  hξm : ∀ j, Measurable (ξ j)
  hζnm : ∀ j, Measurable (ζn j)
  χ : I.G.Mt → ℝ
  χ0 : I.G.Mt → ℝ
  hχ0 : Measurable χ0
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  e : ℕ → I.G.Mt → ℝ
  he : ∀ j, Measurable (e j)
  hdec : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j : ℕ => Real.exp (κr * j) * e j y) atTop (𝓝 0)
  /-- the points where the sheets are asked (a conull set of the returns) -/
  G₀ : Set I.G.Mt
  hG₀ : ∀ j, I.G.lift η (projRet hP j ⁻¹' G₀ᶜ) = 0
  hsheets : ∀ C : Set I.G.Mt, IsCompact C → ∃ (N : ℕ)
    (S : Fin N → OneSheetF hP η P ξ ζn ξ0 ζ0n e α χ χ0),
    C ∩ G₀ ⊆ ⋃ i, (S i).sheet.I

variable {I : StratumInputs 𝔐 μ}

/-- **`FieldOnePosDataB` from `FieldOnePosDataD`** (the consumer of the step "A field with
`r = 1`, `α ≥ 0`" re-used): `Y = M̃`, `φ = projRet`, `hret` from Corollary 4.5; the sheet space is
`Z = ℕ × M̃` with `ρ k = copies η̃_k`, and each sheet is moved to its copy `{⌈C⌉₊} × M̃` with
`ξ / (⌈C⌉₊ + 1)` (`Sheets717D.oneToCopy`). -/
noncomputable def FieldOnePosDataD.toB {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] [IsFiniteMeasure μ] {α : ℝ} {ξ0 : I.G.Mt → ℝ}
    (D : FieldOnePosDataD I hP η α ξ0) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ))) :
    I.FieldOnePosDataB η α ξ0 where
  κr := D.κr
  hκr := D.hκr
  Y := I.G.Mt
  Z := ℕ × I.G.Mt
  φ := projRet hP
  ρ k := copies (rhoLift I.G η k)
  q := onC (retBack hP)
  hq j := (measurable_retBack hP j).comp measurable_snd
  P := PC D.P
  ξ := scl D.ξ
  ζn := onC D.ζn
  hξm := measurable_scl D.hξm
  hζnm := measurable_onC D.hζnm
  χ p := D.χ p.2
  χ0 := D.χ0
  hχ0 := D.hχ0
  ζ0n := D.ζ0n
  hζ0 := D.hζ0
  e := D.e
  he := D.he
  hdec := D.hdec
  hret := returnsL_projRet hP η hgood hgen
  hsheets C hC := by
    have hG₀ne : D.G₀.Nonempty := by
      by_contra h0
      have h := D.hG₀ 0
      rw [not_nonempty_iff_eq_empty.1 h0, compl_empty, preimage_univ,
        Measure.measure_univ_eq_zero] at h
      have hsupp : ∀ᵐ x ∂η, x ∈ μ.support := hgood.mono fun x hx => hx.2
      exact lift_ne_zero_of_prob η (ae_iff.1 hsupp) h
    obtain ⟨y₁, hy₁⟩ := hG₀ne
    obtain ⟨N, S, hS⟩ := D.hsheets (C ∪ {y₁}) (hC.union isCompact_singleton)
    obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 (hS ⟨Or.inr rfl, hy₁⟩)
    refine ⟨N, fun i => oneEnlarge (oneToCopy ((S i).sheet.toM hgood) (S i).C_pos ⌈(S i).C⌉₊
      (le_ceil_add_one _) (S i).zeta_nonneg) D.G₀ D.hG₀, fun y hy => ?_⟩
    by_cases hy0 : y ∈ D.G₀
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS ⟨Or.inl hy, hy0⟩)
      exact mem_iUnion.2 ⟨i, Or.inl hi⟩
    · exact mem_iUnion.2 ⟨i₁, Or.inr hy0⟩

variable (I) in
/-- **Data of the step "A field with `r = 1`, `α < 0`" in compact endpoint frames**: sheets
`NegSheetF`. The other fields are the sheets and the coefficient. The sheets cover `C ∩ G₀` as in
`FieldOnePosDataD`. -/
structure FieldOneNegDataD (hP : ProperModDeck I.G) (η : Measure (unitAreaLocus A)) (α : ℝ) where
  X' : Type
  [tX : TopologicalSpace X']
  [t2X : T2Space X']
  [lcX : LocallyCompactSpace X']
  [scX : SecondCountableTopology X']
  [mX : MeasurableSpace X']
  [bX : BorelSpace X']
  P : ℤ → I.G.Mt → I.G.Mt
  hPm : ∀ L : ℕ, Measurable (P L)
  ξ : ℕ → I.G.Mt → ℝ
  ζn : ℕ → I.G.Mt → ℝ
  hξm : ∀ j, Measurable (ξ j)
  hζnm : ∀ j, Measurable (ζn j)
  χ : I.G.Mt → ℝ
  χ0 : I.G.Mt → ℝ
  hχ0 : Measurable χ0
  hζ : ∀ j x, 0 ≤ ζn j x
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  e : ℕ → I.G.Mt → ℝ
  he : ∀ j, Measurable (e j)
  π : I.G.Mt → X'
  hπ : Measurable π
  μX : Measure X'
  [fμX : IsFiniteMeasure μX]
  [oμX : μX.OuterRegular]
  ηX : ℕ → Measure X'
  [fηX : ∀ k, IsFiniteMeasure (ηX k)]
  qinf : I.G.Mt → X'
  hqinf : Measurable qinf
  Snull : Set X'
  hnull : μX Snull = 0
  hdec : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j => e j y) atTop (𝓝 0)
  havg : ∀ j : ℕ, ∀ ψ : CompactlySupportedContinuousMap X' ℝ, (∀ x, 0 ≤ ψ x) →
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, ∫ x, ψ x ∂(ηX (j + (L + 1))))
      atTop (𝓝 (∫ x, ψ x ∂μX))
  /-- the points where the sheets are asked (a conull set of the returns) -/
  G₀ : Set I.G.Mt
  hG₀ : ∀ j, I.G.lift η (projRet hP j ⁻¹' G₀ᶜ) = 0
  hsheets : ∀ C : Set I.G.Mt, IsCompact C → ∃ (N : ℕ)
    (S : Fin N → NegSheetF hP η P ξ ζn ζ0n e α π ηX qinf Snull χ χ0),
    C ∩ G₀ ⊆ ⋃ i, (S i).sheet.I

attribute [instance] FieldOneNegDataD.tX FieldOneNegDataD.t2X FieldOneNegDataD.lcX
  FieldOneNegDataD.scX FieldOneNegDataD.mX FieldOneNegDataD.bX FieldOneNegDataD.fμX
  FieldOneNegDataD.oμX FieldOneNegDataD.fηX

/-- **`FieldOneNegDataB` from `FieldOneNegDataD`** (the sheet space `Z = ℕ × M̃`, Polish since `M̃`
is, and each sheet moved to its copy by `Sheets717D.negToCopy`). -/
noncomputable def FieldOneNegDataD.toB {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] [IsFiniteMeasure μ] [PolishSpace I.G.Mt] {α : ℝ}
    (D : FieldOneNegDataD I hP η α) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ))) :
    I.FieldOneNegDataB η α where
  Y := I.G.Mt
  Z := ℕ × I.G.Mt
  X' := D.X'
  φ := projRet hP
  ρ k := copies (rhoLift I.G η k)
  q := onC (retBack hP)
  hq j := (measurable_retBack hP j).comp measurable_snd
  P := PC D.P
  hP L := measurable_PC (D.hPm L)
  ξ := scl D.ξ
  ζn := onC D.ζn
  hξm := measurable_scl D.hξm
  hζnm := measurable_onC D.hζnm
  χ p := D.χ p.2
  χ0 := D.χ0
  hχ0 := D.hχ0
  hζ j p := D.hζ j p.2
  ζ0n := D.ζ0n
  hζ0 := D.hζ0
  e := D.e
  he := D.he
  π p := D.π p.2
  hπ := D.hπ.comp measurable_snd
  μX := D.μX
  ηX := D.ηX
  qinf p := D.qinf p.2
  hqinf := D.hqinf.comp measurable_snd
  Snull := D.Snull
  hnull := D.hnull
  hdec := D.hdec
  havg := D.havg
  hret := returnsL_projRet hP η hgood hgen
  hsheets C hC := by
    have hG₀ne : D.G₀.Nonempty := by
      by_contra h0
      have h := D.hG₀ 0
      rw [not_nonempty_iff_eq_empty.1 h0, compl_empty, preimage_univ,
        Measure.measure_univ_eq_zero] at h
      have hsupp : ∀ᵐ x ∂η, x ∈ μ.support := hgood.mono fun x hx => hx.2
      exact lift_ne_zero_of_prob η (ae_iff.1 hsupp) h
    obtain ⟨y₁, hy₁⟩ := hG₀ne
    obtain ⟨N, S, hS⟩ := D.hsheets (C ∪ {y₁}) (hC.union isCompact_singleton)
    obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 (hS ⟨Or.inr rfl, hy₁⟩)
    refine ⟨N, fun i => negEnlarge (negToCopy ((S i).sheet.toM hgood) (S i).C_pos ⌈(S i).C⌉₊
      (le_ceil_add_one _) (fun j x _ => D.hζ j x)) D.G₀ D.hG₀, fun y hy => ?_⟩
    by_cases hy0 : y ∈ D.G₀
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS ⟨Or.inl hy, hy0⟩)
      exact mem_iUnion.2 ⟨i, Or.inl hi⟩
    · exact mem_iUnion.2 ⟨i₁, Or.inr hy0⟩

end StratumInputs
end Thm18

namespace Sheets717D

/-! ### 4. The chart normalization of the paper, pinned -/

section Pinned

open Dynamics Moduli Thm18 Sheets717 GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

variable (hP : ProperModDeck G) (v : G.Mt → Fin G.V.dV → ℝ) (ξ0 : G.Mt → ℝ)

/-- the points over the good locus at which the field `ξ₀ v` is deck equivariant ("Each vector
has a unique lift, hence its field is equivariant", tex 2741–2742) -/
def eqvGood : Set G.Mt :=
  {p | G.pr p ∈ G.good ∧ ∀ γ : G.Γ, ξ0 (γ • p) • v (γ • p) = ξ0 p • G.ρ γ (v p)}

/-- **`ξ₀` made equivariant everywhere**: `ξ₀` on `eqvGood`, `0` elsewhere (equal to `ξ₀`
almost everywhere, `ae_xi0Q_eq`). -/
noncomputable def xi0Q : G.Mt → ℝ := (eqvGood v ξ0).indicator ξ0

/-- **The horizontal displacement at index zero**: `W₀ = ξ₀ v` ("the generator `v` of unit
quotient norm in its scalar summand", tex 2747; the component `ξ_0` of the field at the origin). -/
noncomputable def W0 (y : G.Mt) : Fin G.V.dV → ℝ := xi0Q v ξ0 y • v y

/-- **The chart-normalized spatial component `ξ_j`** (tex 2747–2753: "In a marked chart take
the generator `v` … using the same frame on the whole enlarged fiber.  The two spatial components
of the field at the moving origin are … `ξ_j = e^h(B + αt)`.  Under transport they transform by
`e^{-j} A(a_{-j})`"): at a point `x` of index `j`, the index-zero point is `a_j x` and the
displacement is `e^{-j} W₀(a_j x)` (in the marked cover the transport is the identity of `V`, the
first row scales by `e^{-j}`); `ξ_j(x)` is its coefficient on the generator, normalized by the
chart (Euclidean) norm, so `|ξ_j(x)| = e^{-j} ‖W₀(a_j x)‖` (`abs_xiC`). -/
noncomputable def xiC (j : ℕ) (x : G.Mt) : ℝ :=
  Real.exp (-(j : ℝ)) * xi0Q v ξ0 (SL2.aSL (j : ℝ) • x) * ‖v (SL2.aSL (j : ℝ) • x)‖

/-- **The decay bound `e₀` at index zero** (Hodge norm at the moving point): `e^{-j}` times the
ambient harmonic norm of `W₀(y)` at `a_{-j} y` ("`|ξ_j|` decays exponentially at compact returns,
by (5.4)", tex 2754–2755). -/
noncomputable def e0C (j : ℕ) (y : G.Mt) : ℝ :=
  Real.exp (-(j : ℝ)) * Real.sqrt (G.harmQ (SL2.aSL (-(j : ℝ)) • y) (W0 v ξ0 y))

/-- **`|ξ_0|` read downstairs**, in the Hodge norm at the point (deck invariant): the harmonic
norm of `W₀` at the locally bounded section ("the fixed probability measure `η` would give mass
bounded below to `{0 < |ξ_0| ≤ C e^{-2j}}`", tex 2798–2799). -/
noncomputable def xi0dC (y : unitAreaLocus A) : ℝ :=
  Real.sqrt (G.harmQ (lsec hP y) (W0 v ξ0 (lsec hP y)))

variable {hP v ξ0}

lemma rho_mul_apply (δ γ : G.Γ) (w : Fin G.V.dV → ℝ) : G.ρ (δ * γ) w = G.ρ δ (G.ρ γ w) := by
  rw [map_mul]; rfl

lemma smul_mem_eqvGood {p : G.Mt} (hp : p ∈ eqvGood v ξ0) (γ : G.Γ) :
    γ • p ∈ eqvGood v ξ0 := by
  refine ⟨by rw [G.pr_deck]; exact hp.1, fun δ => ?_⟩
  rw [← mul_smul, hp.2 (δ * γ), rho_mul_apply, ← map_smul (G.ρ δ) (ξ0 (γ • p)), hp.2 γ,
    map_smul]

lemma smul_mem_eqvGood_iff {p : G.Mt} (γ : G.Γ) : γ • p ∈ eqvGood v ξ0 ↔ p ∈ eqvGood v ξ0 := by
  refine ⟨fun h => ?_, fun h => smul_mem_eqvGood h γ⟩
  have := smul_mem_eqvGood h γ⁻¹
  rwa [inv_smul_smul] at this

/-- `W₀` is deck equivariant everywhere -/
theorem W0_deck (γ : G.Γ) (p : G.Mt) : W0 v ξ0 (γ • p) = G.ρ γ (W0 v ξ0 p) := by
  by_cases hp : p ∈ eqvGood v ξ0
  · simp only [W0, xi0Q, indicator_of_mem (smul_mem_eqvGood hp γ), indicator_of_mem hp]
    rw [hp.2 γ, map_smul]
  · have hp' : γ • p ∉ eqvGood v ξ0 := fun h => hp ((smul_mem_eqvGood_iff γ).1 h)
    simp only [W0, xi0Q, indicator_of_notMem hp', indicator_of_notMem hp, zero_smul, map_zero]

lemma W0_eq_zero_of_not_good {p : G.Mt} (hp : G.pr p ∉ G.good) : W0 v ξ0 p = 0 := by
  have : p ∉ eqvGood v ξ0 := fun h => hp h.1
  simp [W0, xi0Q, indicator_of_notMem this]

lemma measurableSet_eqvGood (hv : Measurable v) (hξ0 : Measurable ξ0) :
    MeasurableSet (eqvGood v ξ0) := by
  have : eqvGood v ξ0 = G.pr ⁻¹' G.good ∩
      ⋂ γ : G.Γ, {p | ξ0 (γ • p) • v (γ • p) = ξ0 p • G.ρ γ (v p)} := by
    ext p; simp [eqvGood]
  rw [this]
  refine (G.pr_cont.measurable measurableSet_good).inter (MeasurableSet.iInter fun γ => ?_)
  have hd : Measurable fun p : G.Mt => γ • p := (G.deck_cont γ).measurable
  have hρ : Measurable (G.ρ γ) :=
    (G.ρ γ).toLinearMap.continuous_of_finiteDimensional.measurable
  exact measurableSet_eq_fun ((hξ0.comp hd).smul (hv.comp hd)) (hξ0.smul (hρ.comp hv))

lemma measurable_xi0Q (hv : Measurable v) (hξ0 : Measurable ξ0) : Measurable (xi0Q v ξ0) :=
  hξ0.indicator (measurableSet_eqvGood hv hξ0)

lemma measurable_W0 (hv : Measurable v) (hξ0 : Measurable ξ0) : Measurable (W0 v ξ0) :=
  (measurable_xi0Q hv hξ0).smul hv

lemma measurable_e0C (hv : Measurable v) (hξ0 : Measurable ξ0) (j : ℕ) :
    Measurable (e0C v ξ0 j) := by
  have hc : Measurable fun q : G.Mt × (Fin G.V.dV → ℝ) => G.harmQ q.1 q.2 :=
    G.continuous_harmQ.measurable
  have h1 := hc.comp ((measurable_aSL_smul (-(j : ℝ))).prodMk (measurable_W0 hv hξ0))
  exact measurable_const.mul h1.sqrt

lemma measurable_xi0dC (hv : Measurable v) (hξ0 : Measurable ξ0) :
    Measurable (xi0dC hP v ξ0) := by
  have hc : Measurable fun q : G.Mt × (Fin G.V.dV → ℝ) => G.harmQ q.1 q.2 :=
    G.continuous_harmQ.measurable
  exact (hc.comp ((measurable_lsec hP).prodMk ((measurable_W0 hv hξ0).comp
    (measurable_lsec hP)))).sqrt

lemma e0C_nonneg (j : ℕ) (y : G.Mt) : 0 ≤ e0C v ξ0 j y :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- `|ξ_j(x)| = e^{-j} ‖W₀(a_j x)‖` -/
theorem abs_xiC (j : ℕ) (x : G.Mt) :
    |xiC v ξ0 j x| = Real.exp (-(j : ℝ)) * ‖W0 v ξ0 (SL2.aSL (j : ℝ) • x)‖ := by
  rw [xiC, W0, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (norm_nonneg _), mul_assoc]

lemma harmQ_zero (q : G.Mt) : G.harmQ q 0 = 0 := by
  have := G.harmQ_smul q 0 0
  simpa using this

lemma aSL_neg_smul_aSL (t : ℝ) (x : G.Mt) : SL2.aSL (-t) • SL2.aSL t • x = x := by
  rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

lemma pr_aSL_good {j : ℕ} {x : G.Mt} (hx : G.pr x ∈ G.good) :
    G.pr (SL2.aSL (j : ℝ) • x) ∈ G.good := by
  rw [G.pr_smul]; exact (G.smul_mem_good_iff _ _).2 hx

/-- over a good point, the return to index zero is a deck translate of `a_j x` -/
theorem exists_deck_retBack {j : ℕ} {x : G.Mt} (hx : G.pr x ∈ G.good) :
    ∃ γ : G.Γ, γ • (SL2.aSL (j : ℝ) • x) = retBack hP j x := by
  have hg := pr_aSL_good (j := j) hx
  refine G.fiber _ _ ?_ hg.1
  rw [retBack, G.pr_deck, pr_lsec hP (by rw [← G.pr_smul]; exact hg.2), G.pr_smul]

/-- over a good point, the section at the projected endpoint is a deck translate of `a_j x` -/
theorem exists_deck_lsec {j : ℕ} {x : G.Mt} (hx : G.pr x ∈ G.good) :
    ∃ γ : G.Γ, γ • (SL2.aSL (j : ℝ) • x) = lsec hP (qdRet G j x) := by
  have hg := pr_aSL_good (j := j) hx
  refine G.fiber _ _ ?_ hg.1
  rw [qdRet, pr_lsec hP (by rw [← G.pr_smul]; exact hg.2), G.pr_smul]

/-- the harmonic norm of the displacement at `x` is that of `W₀` at `a_{-j}` of the returned
point (deck invariance of the harmonic norm, `harmQ_deck`) -/
theorem harmQ_retBack {j : ℕ} {x : G.Mt} (hx : G.pr x ∈ G.good) :
    G.harmQ (SL2.aSL (-(j : ℝ)) • retBack hP j x) (W0 v ξ0 (retBack hP j x)) =
      G.harmQ x (W0 v ξ0 (SL2.aSL (j : ℝ) • x)) := by
  obtain ⟨γ, hγ⟩ := exists_deck_retBack (hP := hP) (j := j) hx
  rw [← hγ, W0_deck, ← G.deck_comm, aSL_neg_smul_aSL, G.harmQ_deck]

/-- `ξ_j = 0` over the bad locus -/
lemma xiC_eq_zero_of_not_good {j : ℕ} {x : G.Mt} (hx : G.pr x ∉ G.good) : xiC v ξ0 j x = 0 := by
  have h : G.pr (SL2.aSL (j : ℝ) • x) ∉ G.good := by
    rw [G.pr_smul]; exact fun h => hx ((G.smul_mem_good_iff _ _).1 h)
  have : SL2.aSL (j : ℝ) • x ∉ eqvGood v ξ0 := fun h' => h h'.1
  simp [xiC, xi0Q, indicator_of_notMem this]

/-- **Sheet field `xi_le` with a per-sheet constant, derived** from the flat/Hodge comparison on
compact sets (`Cover.harmQ_comparable_on_compact`, tex 812). -/
theorem xi_le_C {L : Set G.Mt} (hL : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ x ∈ L, |xiC v ξ0 j x| ≤ C * e0C v ξ0 j (retBack hP j x) := by
  obtain ⟨K, hK, hcmp⟩ := G.harmQ_comparable_on_compact L hL
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, fun j x hxL => ?_⟩
  by_cases hx : G.pr x ∈ G.good
  · rw [abs_xiC, e0C, harmQ_retBack hx]
    set w := W0 v ξ0 (SL2.aSL (j : ℝ) • x)
    have h1 : ‖w‖ ≤ Real.sqrt K * Real.sqrt (G.harmQ x w) := by
      rw [← Real.sqrt_mul hK.le, ← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_le_sqrt (hcmp x hxL w).1
    calc Real.exp (-(j : ℝ)) * ‖w‖
        ≤ Real.exp (-(j : ℝ)) * (Real.sqrt K * Real.sqrt (G.harmQ x w)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.sqrt K * (Real.exp (-(j : ℝ)) * Real.sqrt (G.harmQ x w)) := by ring
  · rw [xiC_eq_zero_of_not_good hx, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (e0C_nonneg _ _)

lemma W0_ne_zero_of_xiC {j : ℕ} {x : G.Mt} (h : xiC v ξ0 j x ≠ 0) :
    W0 v ξ0 (SL2.aSL (j : ℝ) • x) ≠ 0 := by
  intro h0
  apply h
  rw [← abs_eq_zero, abs_xiC, h0, norm_zero, mul_zero]

/-- **Sheet field `ne_of`, derived** ("the scalar class is transported as a class", tex 2758). -/
theorem xiC_ne_zero (hv0 : ∀ y, v y ≠ 0) (j : ℕ) (x : G.Mt)
    (h : xi0Q v ξ0 (retBack hP j x) ≠ 0) : xiC v ξ0 j x ≠ 0 := by
  have hb : retBack hP j x ∈ eqvGood v ξ0 := by
    by_contra hb
    exact h (indicator_of_notMem hb ξ0)
  have hx : G.pr x ∈ G.good := by
    have h1 := hb.1
    rw [retBack, G.pr_deck, pr_lsec hP (G.smul_mem_support _ (G.pr_mem x))] at h1
    exact (G.smul_mem_good_iff _ _).1 h1
  obtain ⟨γ, hγ⟩ := exists_deck_retBack (hP := hP) (j := j) hx
  have hW : W0 v ξ0 (retBack hP j x) ≠ 0 := smul_ne_zero h (hv0 _)
  rw [← hγ, W0_deck] at hW
  have hW' : W0 v ξ0 (SL2.aSL (j : ℝ) • x) ≠ 0 := fun h0 => hW (by rw [h0, map_zero])
  intro h0
  apply hW'
  have := abs_xiC (v := v) (ξ0 := ξ0) j x
  rw [h0, abs_zero, eq_comm, mul_eq_zero] at this
  exact norm_eq_zero.1 (this.resolve_left (Real.exp_pos _).ne')

/-- **Sheet field `ne_d`, derived** (for every `x`). -/
theorem xi0dC_ne_zero (j : ℕ) (x : G.Mt) (h : xiC v ξ0 j x ≠ 0) :
    xi0dC hP v ξ0 (qdRet G j x) ≠ 0 := by
  have hW := W0_ne_zero_of_xiC h
  have hx : G.pr x ∈ G.good := by
    by_contra hx
    exact h (xiC_eq_zero_of_not_good hx)
  obtain ⟨γ, hγ⟩ := exists_deck_lsec (hP := hP) (j := j) hx
  rw [xi0dC, ← hγ, W0_deck, G.harmQ_deck]
  exact (Real.sqrt_pos.2 (G.harmQ_pos _ hW)).ne'

/-- **Field `hdec0`, derived** from (5.4) (Lemma 5.6, `Cover.YperpEventually`) at the point and
`v ⊥ y` ("`W⁺ ⊂ y^⊥`"). -/
theorem tendsto_e0C {y : G.Mt} (hY : G.YperpEventually y)
    (hperp : G.V.Ωf (v y) (G.dev y).2 = 0) :
    Tendsto (fun j : ℕ => e0C v ξ0 j y) atTop (𝓝 0) := by
  obtain ⟨C, δ, hδ, hev⟩ := hY
  set w := W0 v ξ0 y
  have hw : G.V.Ωf w (G.dev y).2 = 0 := by
    simp only [w, W0, map_smul, LinearMap.smul_apply, hperp, smul_zero]
  have hlim : Tendsto (fun l : ℕ => |C| * Real.exp (-(δ * l)) * Real.sqrt (G.harmQ y w))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ => Real.exp (-(δ * l))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)))
      simpa [Function.comp_def] using this
    simpa using (h1.const_mul |C|).mul_const (Real.sqrt (G.harmQ y w))
  refine squeeze_zero' (Eventually.of_forall fun l => e0C_nonneg l y) ?_ hlim
  filter_upwards [hev] with l hl
  have hl' := hl w hw
  have he : Real.exp (-(l : ℝ)) = Real.sqrt (Real.exp (-(2 * (l : ℝ)))) := by
    rw [show -(2 * (l : ℝ)) = -(l : ℝ) + -(l : ℝ) by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [e0C, he, ← Real.sqrt_mul (Real.exp_pos _).le]
  calc Real.sqrt (Real.exp (-(2 * (l : ℝ))) * G.harmQ (SL2.aSL (-(l : ℝ)) • y) w)
      ≤ Real.sqrt ((C * Real.exp (-(δ * l))) ^ 2 * G.harmQ y w) := Real.sqrt_le_sqrt hl'
    _ = |C| * Real.exp (-(δ * l)) * Real.sqrt (G.harmQ y w) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]

/-- `ξ₀` equals its equivariant modification almost everywhere -/
theorem ae_xi0Q_eq {η : Measure (unitAreaLocus A)} (hgood : ∀ᵐ x ∂η, x ∈ G.good)
    (heq : ∀ γ : G.Γ, ∀ᵐ p ∂(G.lift η), ξ0 (γ • p) • v (γ • p) = ξ0 p • G.ρ γ (v p)) :
    ∀ᵐ p ∂(G.lift η), xi0Q v ξ0 p = ξ0 p := by
  filter_upwards [StratumCharts.ae_lift_of_ae G η hgood, ae_all_iff.2 heq] with p h1 h2
  exact indicator_of_mem (s := eqvGood v ξ0) ⟨h1, h2⟩ ξ0

end Pinned

section PinnedSheets

open Dynamics Moduli Thm18 Sheets717 GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- **One inner sheet of the field `r = 0`, `α = 1` with the chart-normalized scalar components
pinned**: `ξ_j = xiC` (chart norm, tex 2747–2753), `ζ_j = zetaP` (`ζ_j = e^{-j} ζ_0`). -/
structure ZeroOneSheetQ (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (v : G.Mt → Fin G.V.dV → ℝ) (ξ0 ζ0n : G.Mt → ℝ)
    (χ χ0 : G.Mt → ℝ) where
  I : Set G.Mt
  O : Set G.Mt
  measurableSet_I : MeasurableSet I
  measurableSet_O : MeasurableSet O
  I_subset_O : I ⊆ O
  injOn_O : InjOn G.pr O
  O_cpt : ∃ L : Set G.Mt, IsCompact L ∧ O ⊆ L
  δ : ℝ
  δ_pos : 0 < δ
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |fInt 1 L| * |xiC v ξ0 j x| + |fInt 0 L| * zetaP hP ζ0n j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ) (E : Set G.Mt), MeasurableSet E → E ⊆ I →
    rhoLift G η j (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂(rhoLift G η j)
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (retBack hP j x)
  PLξ : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I, xiC v ξ0 j (P L x) = Real.exp L * xiC v ξ0 j x

end PinnedSheets

end Sheets717D

namespace Sheets717D

/-! ### 5. Formula (7.10) from the product structure (7.7) -/

section Formula710

/-- **(7.10), first formula, on one conditional measure, from (7.7)** ("Indeed, `g_L` fixes the
fiber data and preserves the ray, so integrate (7.7)", tex 2772–2773).  The conditional measure
is `ν = c · (Θ ⊗ du) ∘ Ψ⁻¹` (formula (7.7), `Ψ` the coordinates, an injective measurable map);
`G` is the time-`L` map `g_L` on the coordinates `(h, t, z)`, which preserves the ray of `Θ` with
image multiplier `k` (`Θ (G S) = k Θ S`); the lift `P` fixes `u` ("Lift `g_L` fixing `u`",
tex 2765).  Then `ν (P E) = k ν (E)` for every measurable `E` in the range of the coordinates. -/
theorem measure_image_conj {Bs Us Zt : Type*} [MeasurableSpace Bs] [MeasurableSpace Us]
    [MeasurableSpace Zt] (Θ : Measure Bs) (lam : Measure Us) [SFinite lam]
    {Ψ : Bs × Us → Zt} (hΨ : MeasurableEmbedding Ψ) (c : ℝ≥0∞) (Gm : Bs ≃ᵐ Bs) (k : ℝ≥0∞)
    (hG : ∀ S : Set Bs, MeasurableSet S → Θ (Gm '' S) = k * Θ S) (P : Zt → Zt)
    (hP : ∀ b u, P (Ψ (b, u)) = Ψ (Gm b, u)) {E : Set Zt} (hEr : E ⊆ range Ψ) :
    (c • (Θ.prod lam).map Ψ) (P '' E) = k * (c • (Θ.prod lam).map Ψ) E := by
  set S := Ψ ⁻¹' E with hS
  have hE : E = Ψ '' S := (image_preimage_eq_of_subset hEr).symm
  have hPE : P '' E = Ψ '' (Prod.map Gm id '' S) := by
    rw [hE, image_image, image_image]
    exact image_congr fun p _ => hP p.1 p.2
  have hmap : Θ.map Gm.symm = k • Θ := by
    ext T hT
    rw [Gm.symm.map_apply, smul_apply, smul_eq_mul, ← hG T hT,
      MeasurableEquiv.image_eq_preimage_symm]
  have himg : Prod.map Gm id '' S = Prod.map Gm.symm id ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      show (Gm.symm (Gm q.1), q.2) ∈ S
      rw [Gm.symm_apply_apply]
      exact hq
    · intro hp
      refine ⟨(Gm.symm p.1, p.2), hp, ?_⟩
      show (Gm (Gm.symm p.1), p.2) = p
      rw [Gm.apply_symm_apply]
  have hprod : (Θ.prod lam) (Prod.map Gm id '' S) = k * (Θ.prod lam) S := by
    have h1 : (Θ.map Gm.symm).prod (lam.map id) = (Θ.prod lam).map (Prod.map Gm.symm id) :=
      Measure.map_prod_map Θ lam Gm.symm.measurable measurable_id
    have hme : MeasurableEmbedding (Prod.map Gm.symm (id : Us → Us)) :=
      (Gm.symm.prodCongr (MeasurableEquiv.refl Us)).measurableEmbedding
    rw [himg, ← hme.map_apply, ← h1, hmap, Measure.map_id, Measure.prod_smul_left, smul_apply,
      smul_eq_mul]
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hΨ.map_apply, hΨ.map_apply, hPE,
    preimage_image_eq _ hΨ.injective, hprod, ← hS]
  ring

/-- with a multiplier constant on the set, the integral in (7.10) is the multiplier times the
mass ("`χ` is the logarithmic image multiplier at parameter one on each fiber", tex 2771) -/
theorem setLIntegral_exp_const {Zt : Type*} [MeasurableSpace Zt] (ν : Measure Zt) {E : Set Zt}
    (hE : MeasurableSet E) (χ : Zt → ℝ) (χb L : ℝ) (hχ : ∀ x ∈ E, χ x = χb) :
    ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ν =
      ENNReal.ofReal (Real.exp (χb * L)) * ν E := by
  rw [setLIntegral_congr_fun hE (fun x hx => by rw [hχ x hx]), setLIntegral_const]

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {m : Measure X} {π : X → B}
  {β : Measure B} {κ : B → Measure X}

/-- set integrals against a disintegrated measure are integrals of the set integrals against the
conditional measures (formula (7.1), `m = ∫ κ_b dβ`) -/
theorem lintegral_set_of_fibers (h : IsFiberDisintegration m π β κ) {E : Set X}
    (hE : MeasurableSet E) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in E, f x ∂m = ∫⁻ b, ∫⁻ x in E, f x ∂κ b ∂β := by
  have hbind : m = β.bind κ := by
    ext S hS
    rw [Measure.bind_apply hS h.measurable_kappa.aemeasurable, h.measure_eq S hS]
  rw [← lintegral_indicator hE, hbind,
    Measure.lintegral_bind h.measurable_kappa.aemeasurable (hf.indicator hE).aemeasurable]
  exact lintegral_congr fun b => lintegral_indicator hE f

/-- **(7.10), first formula, assembled over the disintegration** ("integrate (7.7)",
tex 2772): if almost every conditional measure satisfies `κ_b (P E) = ∫_E f dκ_b`, then so does
`m`. -/
theorem measure_image_of_fibers (h : IsFiberDisintegration m π β κ) {E F : Set X}
    (hE : MeasurableSet E) (hF : MeasurableSet F) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfib : ∀ᵐ b ∂β, κ b F = ∫⁻ x in E, f x ∂κ b) :
    m F = ∫⁻ x in E, f x ∂m := by
  rw [h.measure_eq F hF, lintegral_congr_ae hfib, lintegral_set_of_fibers h hE hf]

/-- **(7.10), first formula, transported from index zero to index `j`** ("In the original marked
frame the measure at index `j` just shifts `h` by `-j`", tex 2700–2701): if `ρ_j = T_* ρ_0` for a
measurable equivalence `T` (here `a_{-j}`), `P_j ∘ T = T ∘ P_0` and `χ_j ∘ T = χ_0`, then (7.10) at
index zero for `T⁻¹ E` gives (7.10) at index `j` for `E`. -/
theorem PLm_transport {Z : Type*} [MeasurableSpace Z] (ρ0 : Measure Z) (T : Z ≃ᵐ Z)
    {P0 P : Z → Z} (hconj : ∀ x, P (T x) = T (P0 x)) {χ0 χ : Z → ℝ} (hχ : ∀ x, χ (T x) = χ0 x)
    (L : ℝ) (E : Set Z)
    (h0 : ρ0 (P0 '' (T ⁻¹' E)) = ∫⁻ x in T ⁻¹' E, ENNReal.ofReal (Real.exp (χ0 x * L)) ∂ρ0) :
    (ρ0.map T) (P '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂(ρ0.map T) := by
  have hpre : T ⁻¹' (P '' E) = P0 '' (T ⁻¹' E) := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨T.symm y, by simpa using hy, T.injective ?_⟩
      rw [← hconj, T.apply_symm_apply, hyx]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨T z, hz, hconj z⟩
  rw [T.map_apply, hpre, h0, T.measurableEmbedding.restrict_map,
    T.measurableEmbedding.lintegral_map]
  simp only [hχ]

end Formula710

open Dynamics Moduli Thm18 Sheets717 in
/-- **(7.10), first formula, at index `j` from index zero, for the paper's measures**:
`η̃_j = (a_{-j})_* (lift η)` (`Cover.lift_map_smul`), so with `P_j = a_{-j} P_0 a_j` and
`χ_j = χ_0 ∘ a_j`, (7.10) for the counting lift at index zero on `a_j E` gives (7.10) for `η̃_j` on
`E`. -/
theorem PLm_rhoLift {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
    [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
    {G : Cover (g := g) (κ := κ) μ} (η : Measure (unitAreaLocus A)) (j : ℕ)
    (P0 : G.Mt → G.Mt) (χ0 : G.Mt → ℝ) (L : ℝ) (E : Set G.Mt)
    (h0 : G.lift η (P0 '' ((fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' E)) =
      ∫⁻ x in (fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' E,
        ENNReal.ofReal (Real.exp (χ0 x * L)) ∂(G.lift η)) :
    rhoLift G η j ((fun x => SL2.aSL (-(j : ℝ)) • P0 (SL2.aSL (j : ℝ) • x)) '' E) =
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ0 (SL2.aSL (j : ℝ) • x) * L)) ∂(rhoLift G η j) := by
  let T : G.Mt ≃ᵐ G.Mt :=
    { toEquiv := MulAction.toPerm (SL2.aSL (-(j : ℝ)))
      measurable_toFun := (G.continuous_smul_const _).measurable
      measurable_invFun := (G.continuous_smul_const _).measurable }
  have hT : ∀ x, T x = SL2.aSL (-(j : ℝ)) • x := fun _ => rfl
  have hinv : ∀ x : G.Mt, SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • x = x := fun x => by
    rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have hρ : rhoLift G η j = (G.lift η).map T := by
    rw [rhoLift_natCast, G.lift_map_smul]
    rfl
  rw [hρ]
  refine PLm_transport (G.lift η) T (P0 := P0) (fun x => by simp only [hT, hinv]) (χ0 := χ0)
    (fun x => by simp only [hT, hinv]) L E ?_
  exact h0

/-! ### The chart inverse of the coordinates (7.7) -/

section ChartConj

open Classical in
/-- **The lift of a map of the coordinates through the chart inverse** ("Lift `g_L` fixing `u` in
one frame chosen for the entire enlarged fiber", tex 2765): on the range of the coordinates `Ψ`,
`x ↦ Ψ (G b, u)` where `(b, u) = Ψ⁻¹ x`; the identity off the range. -/
noncomputable def chartConj {Bs Us Zt : Type*} [Nonempty (Bs × Us)] (Ψ : Bs × Us → Zt)
    (Gm : Bs → Bs) (x : Zt) : Zt :=
  if x ∈ range Ψ then Ψ (Gm (Function.invFun Ψ x).1, (Function.invFun Ψ x).2) else x

/-- on the range of injective coordinates, `chartConj` is the lift of `G` fixing `u` -/
theorem chartConj_apply {Bs Us Zt : Type*} [Nonempty (Bs × Us)] {Ψ : Bs × Us → Zt}
    (hΨ : Function.Injective Ψ) (Gm : Bs → Bs) (b : Bs) (u : Us) :
    chartConj Ψ Gm (Ψ (b, u)) = Ψ (Gm b, u) := by
  simp only [chartConj, mem_range_self, ↓reduceIte]
  rw [Function.leftInverse_invFun hΨ (b, u)]

open Dynamics Moduli Thm18 GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **"Undo the time change"** in the coordinates (7.7): `a_s Ψ((h, t, z), u) = Ψ((h + s, t, z), u)`
(`PsiN` is `a_h H_{te + ι_Q z + Mu} Z₀`, tex 2681–2683). -/
theorem aSL_smul_PsiN (D : I.CoordData dw dq) (q : I.G.Mt) (s h t : ℝ) (z : Fin dq → ℝ)
    (u : Fin (dw + 1) → ℝ) :
    SL2.aSL s • PsiN D q ((h, t, z), u) = PsiN D q ((h + s, t, z), u) := by
  simp only [PsiN]
  rw [← mul_smul, SL2.aSL_mul, add_comm s h]

/-- **(7.10), first formula, on one conditional measure in the coordinates `PsiN`**: for a center
with the frame conditions (`NFrame`, D), the conditional measure `c (Θ ⊗ du) ∘ Ψ⁻¹` of (7.7) and
a map `G` of the coordinates `(h, t, z)` preserving the ray of `Θ` with image multiplier `k`, the
lift `chartConj Ψ G` multiplies the mass of every measurable set in the range of `Ψ` by `k`. -/
theorem PLm_fiber_PsiN (I7 : Sec7Inputs I.G) {D : I.CoordData dw dq} {p : I.G.Mt}
    (hp : NFrame D p) (Θ : Measure (ℝ × ℝ × (Fin dq → ℝ))) (c : ℝ≥0∞)
    (Gm : (ℝ × ℝ × (Fin dq → ℝ)) ≃ᵐ (ℝ × ℝ × (Fin dq → ℝ))) (k : ℝ≥0∞)
    (hG : ∀ S, MeasurableSet S → Θ (Gm '' S) = k * Θ S) {E : Set I.G.Mt}
    (hEr : E ⊆ range (PsiN D p)) :
    (c • (Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p))
        (chartConj (PsiN D p) Gm '' E) =
      k * (c • (Θ.prod (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p)) E :=
  measure_image_conj Θ volume (hp.measurableEmbedding_PsiN I7) c Gm k hG _
    (fun b u => chartConj_apply hp.injective_PsiN Gm b u) hEr

end ChartConj

end Sheets717D
end RationalBilliards
