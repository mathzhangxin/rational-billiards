/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ForecastTests
import RationalBilliards.Sec10_Mixed.TestsAndCosts

/-!
# The mixed forecast (Lemma 10.2)

The proof of Lemma 10.2 in abstract form: the two tests (10.4) (`MixedForecast.MixedTests`); a
failing test makes one operator of each alternative large (`mixed_failure_norm_lower`); the bounds
for the application of Lemma 7.6 (`mixed_alternative_bounds`); the row test (10.5) for `ℓ = 0` at a
pair of labels where it fails (`mixed_row_label_le`), by Fubini over the chords parallel to `y`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RationalBilliards

namespace MixedForecast

/-! ### Testing a moving normal: the alternatives -/

section Alternatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The formulas for the application of Lemma 7.6** (step "Testing a moving normal").  The
alternatives are vectors `a z₀ + z'`, `z' ∈ Q'`.  If the rescaled terminal displacement `δ` is
within `e₁` of `-Ω(H₀x, q_j) z₀ + Δ₀x` (formula (10.3)) and within `ζ` of the alternative
`a z₀ + z'` (the list of Lemma 7.6), then `|Ω(H₀x + a p, q_j)| ≤ ‖c₀‖(e₁ + ζ)` and
`‖Δ₀x - z'‖ ≤ ‖c_Q‖(e₁ + ζ)`: "On rows assigned to the alternative, `|Ω(H₀x+ap, q_j)| ≤ ζ`,
`‖𝖡'_{z'}x‖ ≤ ζ`.  The plus sign in the first test comes from the minus sign in (10.3)."

Hypotheses:
* `c₀`, `cQ`, `hc₀z`, `hc₀Q`, `hcQz`, `hcQQ` (G): the bounded coordinates of the direct sum
  `ℝ z₀ ⊕ Q'` of the labelled kernel (the alternatives "are vectors `a z₀ + z'` with `z' ∈ Q'`").
* `hpq` (D): the normalization `Ω(p, q_j) = 1` (Section 10.1).
* `hΔx` (D): "`w = Δx ∈ Q'`"; `hz'` (D): `z' ∈ Q'`.
* `h103` ((10.3) `eq:mixeddisp`, formalized as `MixedCase.mixed_displacement`).
* `hlist` (Lemma 7.6 `finite_list_of_displacements`): the row is assigned to an alternative within
  `ζ`. -/
theorem mixed_alternative_bounds (Ω : V →L[ℝ] V →L[ℝ] ℝ) (c₀ : V →L[ℝ] ℝ) (cQ : V →L[ℝ] V)
    (z₀ : V) (Q' : Submodule ℝ V) (hc₀z : c₀ z₀ = 1) (hc₀Q : ∀ v ∈ Q', c₀ v = 0)
    (hcQz : cQ z₀ = 0) (hcQQ : ∀ v ∈ Q', cQ v = v) {p q h₀ Δx z' δ : V} {a e₁ ζ : ℝ}
    (hpq : Ω p q = 1) (hΔx : Δx ∈ Q') (hz' : z' ∈ Q')
    (h103 : ‖δ - (-(Ω h₀ q) • z₀ + Δx)‖ ≤ e₁) (hlist : ‖δ - (a • z₀ + z')‖ ≤ ζ) :
    |Ω (h₀ + a • p) q| ≤ ‖c₀‖ * (e₁ + ζ) ∧ ‖Δx - z'‖ ≤ ‖cQ‖ * (e₁ + ζ) := by
  set r : V := (-(Ω h₀ q) • z₀ + Δx) - (a • z₀ + z') with hr
  have hrn : ‖r‖ ≤ e₁ + ζ := by
    have : r = (δ - (a • z₀ + z')) - (δ - (-(Ω h₀ q) • z₀ + Δx)) := by rw [hr]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hsub : Δx - z' ∈ Q' := Q'.sub_mem hΔx hz'
  have hrr : r = (-(Ω h₀ q) - a) • z₀ + (Δx - z') := by rw [hr, sub_smul]; abel
  refine ⟨?_, ?_⟩
  · have hc : c₀ r = -(Ω h₀ q) - a := by
      rw [hrr, map_add, map_smul, hc₀z, hc₀Q _ hsub, smul_eq_mul, mul_one, add_zero]
    have hΩ : Ω (h₀ + a • p) q = Ω h₀ q + a := by
      rw [map_add, map_smul, add_apply, smul_apply,
        hpq, smul_eq_mul, mul_one]
    have h1 : |c₀ r| ≤ ‖c₀‖ * ‖r‖ := by
      rw [← Real.norm_eq_abs]; exact c₀.le_opNorm r
    rw [hc] at h1
    rw [hΩ]
    have h2 : |Ω h₀ q + a| = |-(Ω h₀ q) - a| := by rw [← abs_neg]; ring_nf
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_left hrn (norm_nonneg _))
  · have hc : cQ r = Δx - z' := by
      rw [hrr, map_add, map_smul, hcQz, smul_zero, zero_add, hcQQ _ hsub]
    rw [← hc]
    exact (cQ.le_opNorm r).trans (mul_le_mul_of_nonneg_left hrn (norm_nonneg _))

end Alternatives

/-! ### Testing a moving normal: a failing test gives a large operator -/

section Tests

variable {V Wq Wd : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq] [NormedAddCommGroup Wd]
  [InnerProductSpace ℝ Wd]

/-- **The two tests (10.4)** `eq:mixedtests` for `H = [H]_{D̄}`, `Δ`, `φ = Ω(·, y)`, a row `x` with
`φ(x) = 1`, the generator `g = [p̂]_{D̄}`, the scales `r_j`, `t_j`, the tolerance `τ` and the
constants `C_u`, `C_w` implicit in "`|u| ≪ r_j`", "`‖w‖ ≪ t_j`":
`‖[H]_{D̄} - φ ⊗ [u p̂]_{D̄}‖ ≤ τ r_j` with `|u| ≤ C_u r_j`, and
`‖Δ - φ ⊗ w‖ ≤ τ t_j` with `w = Δx`, `‖w‖ ≤ C_w t_j`. -/
def MixedTests (H : V →L[ℝ] Wq) (Δ : V →L[ℝ] Wd) (φ : V →L[ℝ] ℝ) (x : V) (g : Wq)
    (rj tj τ Cu Cw : ℝ) : Prop :=
  (∃ u : ℝ, |u| ≤ Cu * rj ∧ ∀ v, ‖H v - φ v • (u • g)‖ ≤ τ * rj * ‖v‖) ∧
    ‖Δ x‖ ≤ Cw * tj ∧ ∀ v, ‖Δ v - φ v • Δ x‖ ≤ τ * tj * ‖v‖

/-- **Small operators for an alternative give the tests** (contrapositive of "A failure at fixed
tolerance implies a fixed positive lower bound for at least one of the two operator norms for
each alternative, at late visits").  If `𝖡_a = L₀ + φ ⊗ a g` (`L₀ = [H₀]_{D̄}`) and
`𝖡'_{z'} = Δ₀ - φ ⊗ z'` both have norm `≤ σ`, with `σ(1 + ‖φ‖‖x‖) ≤ τ c` and `≤ τ c_r`, then the
tests (10.4) hold for `[H] = (dα) L₀`, `Δ = d Δ₀`, `r_j = c d |α|`, `t_j = c_r d`: "the factors
returning them to the graph meshes are `dα` and `d` … Evaluating at `x` changes the proposed
constant in the second test to `Δx` at cost at most `dζ`.  The same evaluation and bounded
projection onto `[p̂]_{D̄}` give the prescribed choice of `u` if the first operator norm is small."

Hypotheses:
* `hx` (D): `φ(x) = Ω(x, y) = 1` on the section.
* `hg`, `hg₀`, `hg₀g` (G): "The generator `[p̂]_{D̄}` has norm bounded below" (by `g₀ > 0`).
* `ha`, `hz'` (Lemma 7.6 + (10.1)): "`|a| ≪ c + O(ζ)`, `‖z'‖ ≪ c_r + O(ζ)`, by choosing centers
  from actual displacements", as bounds `A`, `Z`.
* `hτc`, `hτcr`, `hCu`, `hCw` (D): the choice of `σ` small given the tolerance and the mesh
  constants ("with `σ` depending on the fixed mesh constant and the tolerance").
* `hB`, `hB'` (D): the operator bounds being contradicted. -/
theorem mixed_tests_of_small_norms (L₀ : V →L[ℝ] Wq) (Δ₀ : V →L[ℝ] Wd) (φ : V →L[ℝ] ℝ)
    {x : V} (hx : φ x = 1) {g : Wq} (hg : g ≠ 0) {d α a σ c cr τ Cu Cw A Z g₀ : ℝ} {z' : Wd}
    (hd : 0 < d) (hσ : 0 ≤ σ) (hg₀ : 0 < g₀) (hg₀g : g₀ ≤ ‖g‖) (ha : |a| ≤ A) (hz' : ‖z'‖ ≤ Z)
    (hτc : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * c) (hτcr : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * cr)
    (hCu : σ * ‖x‖ / g₀ + A ≤ Cu * c) (hCw : σ * ‖x‖ + Z ≤ Cw * cr)
    (hB : ∀ v, ‖L₀ v + φ v • (a • g)‖ ≤ σ * ‖v‖)
    (hB' : ∀ v, ‖Δ₀ v - φ v • z'‖ ≤ σ * ‖v‖) :
    MixedTests ((d * α) • L₀) (d • Δ₀) φ x g (c * d * |α|) (cr * d) τ Cu Cw := by
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hK : 0 ≤ 1 + ‖φ‖ * ‖x‖ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- the first test
    have hL : ∀ v, ‖((d * α) • L₀) v - φ v • ((-(d * α) * a) • g)‖ ≤ (|d * α| * σ) * ‖v‖ := by
      intro v
      have e : ((d * α) • L₀) v - φ v • ((-(d * α) * a) • g) =
          (d * α) • (L₀ v + φ v • (a • g)) := by
        simp only [smul_apply, smul_add, smul_smul]
        rw [sub_eq_add_neg, ← neg_smul]
        congr 2
        ring
      rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB v) (abs_nonneg _)
    obtain ⟨h1, h2⟩ := MixedCase.test_coeff_choice ((d * α) • L₀) φ hx hg hL
    refine ⟨inner ℝ (((d * α) • L₀) x) g / ‖g‖ ^ 2, ?_, fun v => ?_⟩
    · -- `|u| ≤ |dα| (σ‖x‖/g₀ + A)`
      have hLx : ‖((d * α) • L₀) x‖ ≤ |d * α| * (σ * ‖x‖ + |a| * ‖g‖) := by
        rw [smul_apply, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h3 := hB x
        rw [hx, one_smul] at h3
        have h4 : ‖L₀ x‖ ≤ ‖L₀ x + a • g‖ + ‖a • g‖ := by
          have := norm_sub_le (L₀ x + a • g) (a • g)
          rwa [add_sub_cancel_right] at this
        rw [norm_smul, Real.norm_eq_abs] at h4
        linarith
      set u := inner ℝ (((d * α) • L₀) x) g / ‖g‖ ^ 2
      have h5 : |u| * ‖g‖ ≤ |d * α| * (σ * ‖x‖ + |a| * ‖g‖) := h2.trans hLx
      have h6 : |u| ≤ |d * α| * (σ * ‖x‖ / ‖g‖ + |a|) := by
        rw [← le_div_iff₀ hg0] at h5
        refine h5.trans (le_of_eq ?_)
        field_simp
      have h7 : σ * ‖x‖ / ‖g‖ ≤ σ * ‖x‖ / g₀ :=
        div_le_div_of_nonneg_left (by positivity) hg₀ hg₀g
      calc |u| ≤ |d * α| * (σ * ‖x‖ / ‖g‖ + |a|) := h6
        _ ≤ |d * α| * (Cu * c) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = Cu * (c * d * |α|) := by
            rw [abs_mul, abs_of_pos hd]; ring
    · refine (h1 v).trans ?_
      calc |d * α| * σ * (1 + ‖φ‖ * ‖x‖) * ‖v‖ = |d * α| * (σ * (1 + ‖φ‖ * ‖x‖)) * ‖v‖ := by
            ring
        _ ≤ |d * α| * (τ * c) * ‖v‖ := by gcongr
        _ = τ * (c * d * |α|) * ‖v‖ := by rw [abs_mul, abs_of_pos hd]; ring
  · -- the size of `w = Δx`
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    have h3 := hB' x
    rw [hx, one_smul] at h3
    have h4 : ‖Δ₀ x‖ ≤ ‖Δ₀ x - z'‖ + ‖z'‖ := norm_le_norm_sub_add _ _
    calc d * ‖Δ₀ x‖ ≤ d * (σ * ‖x‖ + Z) := by
          refine mul_le_mul_of_nonneg_left ?_ hd.le; linarith
      _ ≤ d * (Cw * cr) := mul_le_mul_of_nonneg_left hCw hd.le
      _ = Cw * (cr * d) := by ring
  · -- the second test
    have hΔ : ∀ v, ‖(d • Δ₀) v - φ v • (d • z')‖ ≤ (d * σ) * ‖v‖ := by
      intro v
      have e : (d • Δ₀) v - φ v • (d • z') = d • (Δ₀ v - φ v • z') := by
        simp only [smul_apply, smul_sub, smul_comm (φ v) d z']
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB' v) hd.le
    intro v
    refine (MixedCase.test_vec_choice (d • Δ₀) φ hx hΔ v).trans ?_
    calc d * σ * (1 + ‖φ‖ * ‖x‖) * ‖v‖ = d * (σ * (1 + ‖φ‖ * ‖x‖)) * ‖v‖ := by ring
      _ ≤ d * (τ * cr) * ‖v‖ := by gcongr
      _ = τ * (cr * d) * ‖v‖ := by ring

/-- **A failing test gives, for each alternative, one large operator** ("A failure at fixed
tolerance implies a fixed positive lower bound for at least one of the two operator norms for
each alternative, at late visits").  Same hypotheses as `mixed_tests_of_small_norms`, except
that the tests are assumed to fail. -/
theorem mixed_failure_norm_lower (L₀ : V →L[ℝ] Wq) (Δ₀ : V →L[ℝ] Wd) (φ : V →L[ℝ] ℝ)
    {x : V} (hx : φ x = 1) {g : Wq} (hg : g ≠ 0) {d α a σ c cr τ Cu Cw A Z g₀ : ℝ} {z' : Wd}
    (hd : 0 < d) (hσ : 0 ≤ σ) (hg₀ : 0 < g₀) (hg₀g : g₀ ≤ ‖g‖) (ha : |a| ≤ A) (hz' : ‖z'‖ ≤ Z)
    (hτc : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * c) (hτcr : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * cr)
    (hCu : σ * ‖x‖ / g₀ + A ≤ Cu * c) (hCw : σ * ‖x‖ + Z ≤ Cw * cr)
    (hfail : ¬ MixedTests ((d * α) • L₀) (d • Δ₀) φ x g (c * d * |α|) (cr * d) τ Cu Cw) :
    (∃ v, σ * ‖v‖ < ‖L₀ v + φ v • (a • g)‖) ∨ (∃ v, σ * ‖v‖ < ‖Δ₀ v - φ v • z'‖) := by
  by_contra hcon
  push Not at hcon
  exact hfail (mixed_tests_of_small_norms L₀ Δ₀ φ hx hg hd hσ hg₀ hg₀g ha hz' hτc hτcr hCu hCw
    hcon.1 hcon.2)

end Tests

/-! ### The length test -/

/-- **Fubini over the chords parallel to `y`** (first cube coordinate), for a measurable subset
`E` of the unit cube: if around each point of `E` at most `δ` of the chord of half-length `h`
lies in `E`, then `vol(E) ≤ m δ`, where `m h ≥ 1` ("Slice … by chords parallel to `y`, working on
intervals of horocycle length at most one", "Fubini's theorem").  No inputs. -/
theorem volume_le_of_chords {p : ℕ} (E : Set (Fin (p + 1) → ℝ)) (hE : MeasurableSet E)
    (hEc : E ⊆ Icc (0 : Fin (p + 1) → ℝ) 1) {h δ : ℝ} (hh : 0 < h) (m : ℕ) (hm : 1 ≤ m * h)
    (hc : ∀ x ∈ E, volume {s : ℝ | s ∈ Icc (-h) h ∧ x + s • Pi.single 0 1 ∈ E} ≤
      ENNReal.ofReal δ) :
    volume E ≤ m * ENNReal.ofReal δ := by
  obtain ⟨e, he⟩ : ∃ e : (Fin (p + 1) → ℝ) ≃ᵐ ℝ × (Fin p → ℝ),
      e = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 := ⟨_, rfl⟩
  have hmp : MeasurePreserving e := by
    rw [he]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
  have hsymm : ∀ c z, e.symm (c, z) = (0 : Fin (p + 1)).insertNth c z := fun c z => by
    rw [he]
    rfl
  have hshift : ∀ c s z, e.symm (c + s, z) = e.symm (c, z) + s • Pi.single 0 1 := by
    intro c s z
    rw [hsymm, hsymm]
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [Fin.succ_ne_zero]
  rw [← (hmp.symm e).measure_preimage_equiv E, Measure.volume_eq_prod]
  have hvol1 : volume (Icc (0 : Fin p → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  have hmain := graph_volume_le (volume : Measure (Fin p → ℝ)) (e.symm ⁻¹' E)
    (e.symm.measurable hE) (Zc := Icc (0 : Fin p → ℝ) 1) measurableSet_Icc (a := 0)
    (δ := δ) hh m ?_ ?_
  · rw [hvol1, mul_one] at hmain
    exact hmain
  · rintro ⟨c, z⟩ hcz
    have hcube := hEc hcz
    rw [hsymm] at hcube
    refine ⟨⟨?_, ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩
    · simpa using hcube.1 0
    · have := hcube.2 0
      simp only [Fin.insertNth_apply_same, Pi.one_apply] at this
      linarith
    · simpa using hcube.1 k.succ
    · simpa using hcube.2 k.succ
  · intro c z hcz
    have hx : e.symm (c, z) ∈ E := hcz
    refine le_of_eq_of_le ?_ (hc _ hx)
    congr 1
    ext s
    simp only [mem_ofPred_eq, mem_preimage]
    rw [hshift]

/-! ### Assembly at a fixed pair of labels -/

section Assembly

variable {V Wq Wd Λ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq] [NormedAddCommGroup Wd]
  [InnerProductSpace ℝ Wd] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- the row `x(t) = x₀ + ∑ tᵢ wᵢ` of the section cube -/
def cubeRow {p : ℕ} (x₀ : V) (w : Fin p → V) (t : Fin p → ℝ) : V := x₀ + ∑ i, t i • w i

lemma map_cubeRow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →L[ℝ] W)
    {p : ℕ} (x₀ : V) (w : Fin p → V) (t : Fin p → ℝ) :
    B (cubeRow x₀ w t) = affineCube (B x₀) (fun i => B (w i)) t := by
  simp [cubeRow, affineCube, map_sum]

/-- **Lemma 10.2, the row test (10.5) for `ℓ = 0`, at a fixed pair of labels where it fails.**
"For `ℓ = 0` the time conclusion gives `|Ω(x, y'-y)| ≪ ζ` at all retained rows": a retained row
`x(t)` lies on the section (`Ω(x(t), y) = 1`) and its time `-log Ω(x(t), y')` is within `ζ ≤ 1`
of the vanishing limiting time, so `|Ω(x(t), y'-y)| ≤ 2ζ` (`row_witness_le`).  Then
`mixed_row_forecast` (the radical of the form on `D̃` and the linear strip argument) bounds the
volume of the retained rows by `(4p+4)(2ζ)/((τ/2)/(‖x₀‖C_y+‖y‖+1))`.

Hypotheses: those of `MixedCase.mixed_row_forecast`, with `hy'` (D) the decomposition of `y' - y`
along `D̃`, and `hRet` (Lemma 7.6 with a vanishing limiting time): the retained rows are on the
section and have time within `ζ` of `0`. -/
theorem mixed_row_label_le (Ω : V →L[ℝ] V →L[ℝ] ℝ) (hΩ : ∀ v, Ω v v = 0) (S : Submodule ℝ V)
    (hS : ∀ s ∈ S, ∀ v, Ω s v = 0) {x₀ y z₀ ph : V} {α : ℝ} (hxy : Ω x₀ y = 1)
    (hmx : Ω (α • ph + z₀) x₀ = 0) (hmy : Ω (α • ph + z₀) y = 0)
    {p : ℕ} (w : Fin p → V) (cy : Fin p → ℝ) {Cy : ℝ} (hy : y = ∑ k, cy k • w k)
    (hCy : ∑ k, |cy k| ≤ Cy) {a b c τ ζ : ℝ} {s e y' : V} (hs : s ∈ S) (hτ : 0 < τ)
    (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hy' : y' - y = a • x₀ + b • y + s + c • (α • ph + z₀) + e)
    (hfail : τ ≤ Metric.infDist (y' - y) ((S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ V) : Set V))
    (hsmall : |c| * |α| * ‖ph‖ + (1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖y‖) * ‖e‖ ≤ τ / 2)
    (Ret : Set (Fin p → ℝ))
    (hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin p → ℝ) 1 ∧ Ω (cubeRow x₀ w t) y = 1 ∧
      0 < Ω (cubeRow x₀ w t) y' ∧ |-Real.log (Ω (cubeRow x₀ w t) y') - 0| ≤ ζ) :
    volume Ret ≤ ENNReal.ofReal ((4 * p + 4) * (2 * ζ) / ((τ / 2) / (‖x₀‖ * Cy + ‖y‖ + 1))) := by
  rw [hy'] at hfail
  have h := MixedCase.mixed_row_forecast Ω hΩ S hS hxy hmx hmy w cy hy hCy hs hτ
    (by positivity : (0 : ℝ) ≤ 2 * ζ) hfail hsmall
  refine le_trans (measure_mono fun t ht => ?_) h
  obtain ⟨htI, h1, h2, h3⟩ := hRet t ht
  refine ⟨htI, ?_⟩
  have hw := row_witness_le h1 h2 h3 hζ1
  rw [neg_zero, Real.exp_zero, one_mul, mul_one] at hw
  rw [← hy', map_sub]
  exact hw

end Assembly

end MixedForecast

end RationalBilliards
