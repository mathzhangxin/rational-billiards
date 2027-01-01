/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ForecastTests
import RationalBilliards.Sec04_Walks.GrowthShear
import RationalBilliards.Sec11_Relative.Forecast
import RationalBilliards.Sec06_TwoInterval.Simultaneity

/-!
# The tests of Lemmas 11.5 and 11.6 in abstract form

"The common intersection of the spaces `D + ker ξ_i` is `D`, and
`dist(w, D) ≤ C max_i dist(w, D + ker ξ_i)`" (`dist_le_mul_max_dist_ker`); at a row where the
forecast fails the pencil `p₀ ∧ (𝖡_a(x+ty))_𝓑` has normalization `≫ e^{-m}`; the deterministic part
of the two-interval estimate of Lemma 11.5 (`rel_pencil_pointwise`) and the row test of Lemma 11.6.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

namespace RationalBilliards

namespace RelForecastTests

open MixedCase RelDirections

/-! ### Lemma 11.6: distances to the spaces `D + ker ξ_i` -/

section Distances

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- a continuous linear map vanishing on a nonempty set `s` is bounded by `‖f‖ dist(·, s)` -/
lemma norm_apply_le_mul_infDist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V →L[ℝ] F) {s : Set V} (hs : s.Nonempty) (hf : ∀ v ∈ s, f v = 0) (w : V) :
    ‖f w‖ ≤ ‖f‖ * Metric.infDist w s := by
  rcases (norm_nonneg f).lt_or_eq with hpos | hzero
  · rw [← div_le_iff₀' hpos]
    refine (Metric.le_infDist hs).2 fun y hy => ?_
    rw [div_le_iff₀' hpos, dist_eq_norm]
    have : f w = f (w - y) := by rw [map_sub, hf y hy, sub_zero]
    rw [this]
    exact f.le_opNorm _
  · have h := f.le_opNorm w
    rw [← hzero, zero_mul] at h ⊢
    exact h

/-- **The uniform bound `dist(w, D) ≤ C max_i dist(w, D + ker ξ_i)`** (Lemma 11.6).  In the
bounded direct sum `V = D ⊕ Q ⊕ (absolute complement)`, write
`w ≡ ∑ᵢ cᵢ(w) eᵢ + ab(w) (mod D)` with `cᵢ = ξᵢ ∘ (Q-coordinate)`, `eᵢ` the dual basis of `Q`
and `ab` the absolute coordinate.  Then some `i` has
`dist(w, D) ≤ (q + 1) C dist(w, D + ker ξ_i)`.  Paper: "The common intersection of the spaces
`D + ker ξ_i` is `D`, and `dist(w, D) ≤ C max_i dist(w, D + ker ξ_i)`.  Here the kernel is in
`K`.  This follows in the bounded direct sum of `D`, `Q` and an absolute complement, using
compact lift slopes."

Hypotheses:
* `hdec`, `hcD`, `habD` (D): the direct sum decomposition modulo `D`.
* `hcK` (D): `cᵢ` kills `ker ξᵢ` ("`ξ_1, …, ξ_{dim Q}` an orthonormal basis of `Q*`, extended by
  zero on `S`", `K₀ i = ker ξ_i ⊆ K = S ⊕ Q`); `habK` (D): "the kernel is in `K`", killed by the
  absolute coordinate.
* `he` (D): unit dual basis vectors (orthonormal basis); `hc`, `hab` (G): "using compact lift
  slopes", the coordinates are uniformly bounded by `C`.
* `hq` (D): `Q ≠ 0` ("assume `Q ≠ 0`"). -/
theorem dist_le_mul_max_dist_ker (D : Submodule ℝ V) {q : ℕ} (hq : 0 < q)
    (K₀ : Fin q → Submodule ℝ V) (c : Fin q → V →L[ℝ] ℝ) (e : Fin q → V) (ab : V →L[ℝ] V)
    (hdec : ∀ w, w - (∑ i, c i w • e i + ab w) ∈ D)
    (hcD : ∀ i, ∀ v ∈ D, c i v = 0) (hcK : ∀ i, ∀ v ∈ K₀ i, c i v = 0)
    (habD : ∀ v ∈ D, ab v = 0) (habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0)
    (he : ∀ i, ‖e i‖ ≤ 1) {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) (hab : ‖ab‖ ≤ C) (w : V) :
    ∃ i, Metric.infDist w D ≤ ((q : ℝ) + 1) * C * Metric.infDist w (D ⊔ K₀ i : Submodule ℝ V) := by
  classical
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => Metric.infDist w ((D ⊔ K₀ i : Submodule ℝ V) : Set V)) hne
  refine ⟨i₀, ?_⟩
  set M := Metric.infDist w ((D ⊔ K₀ i₀ : Submodule ℝ V) : Set V) with hM
  have hM0 : 0 ≤ M := Metric.infDist_nonneg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hab
  have hsupne : ∀ i, ((D ⊔ K₀ i : Submodule ℝ V) : Set V).Nonempty :=
    fun i => ⟨0, (D ⊔ K₀ i).zero_mem⟩
  -- vanishing on the sums
  have hcsup : ∀ i, ∀ v ∈ (D ⊔ K₀ i : Submodule ℝ V), c i v = 0 := by
    intro i v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, hcD i y hy, hcK i z hz, add_zero]
  have habsup : ∀ v ∈ (D ⊔ K₀ i₀ : Submodule ℝ V), ab v = 0 := by
    intro v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, habD y hy, habK i₀ z hz, add_zero]
  have hci : ∀ i, |c i w| ≤ C * M := by
    intro i
    have h1 := norm_apply_le_mul_infDist (c i) (hsupne i) (hcsup i) w
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul (hc i) (hi₀ i (Finset.mem_univ _)) Metric.infDist_nonneg hC0)
  have habw : ‖ab w‖ ≤ C * M :=
    (norm_apply_le_mul_infDist ab (hsupne i₀) habsup w).trans
      (mul_le_mul_of_nonneg_right hab hM0)
  -- the distance to `D`
  have hD := Metric.infDist_le_dist_of_mem (x := w) (hdec w)
  rw [dist_eq_norm, sub_sub_cancel] at hD
  refine hD.trans ?_
  calc ‖∑ i, c i w • e i + ab w‖ ≤ ∑ i, ‖c i w • e i‖ + ‖ab w‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ ∑ _i : Fin q, C * M + C * M := by
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) habw
        rw [norm_smul, Real.norm_eq_abs]
        calc |c i w| * ‖e i‖ ≤ (C * M) * 1 :=
              mul_le_mul (hci i) (he i) (norm_nonneg _) (by positivity)
          _ = C * M := mul_one _
    _ = ((q : ℝ) + 1) * C * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Distances

/-! ### Lemma 11.6: the row forecast -/

section Rows

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Lemma 11.6, row failure at a fixed pair of labels.**  If the row forecast
`dist(y' - y, Ê_n + S) ≤ τ` fails, then `β = Ω(·, y'-y)|_D` has a unit vector of `D` with
`|β(x)| ≥ κ(τ-δ) - ‖Ω‖δ`: "note that `dist(y', D) = O(cd)`, and that on `D` the restriction of
the form has a uniformly bounded inverse modulo its radical, by the nondegenerate pair of rows".
"The time bound implies `|β(x)| ≪ ζ` at the considered rows" (`row_witness_le`), and "The linear
strip estimate therefore handles row failure": the retained rows have volume at most
`(4p+4)(2ζ)/((κ(τ-δ) - ‖Ω‖δ)/C_b)`.

Hypotheses:
* `hu`, `hy'`, `he` (G: graph meshes): `y' - y = u + e`, `u ∈ D`, `‖e‖ ≤ δ`.
* `hnd` (G + D): bounded inverse modulo the radical `R = Ê_n + S`.
* `hfail` (D): the row forecast fails.
* `hbasis` (G): the section basis has bounded inverse; `hσ` (late visits): `δ` small.
* `hRet` (Lemma 7.6, vanishing limiting time): retained rows are on the section and have time
  `-log Ω(x, y')` within `ζ ≤ 1` of `0`. -/
theorem rel_row_label_le (Ω : V →L[ℝ] V →L[ℝ] ℝ) (D R : Submodule ℝ V) (y y' u e : V)
    (hu : u ∈ D) (hy' : y' - y = u + e) {κ τ δ : ℝ} (hκ : 0 ≤ κ) (he : ‖e‖ ≤ δ)
    (hnd : ∀ v ∈ D, ∃ x ∈ D, ‖x‖ ≤ 1 ∧ κ * Metric.infDist v (R : Set V) ≤ |Ω x v|)
    (hfail : τ ≤ Metric.infDist (y' - y) (R : Set V))
    {p : ℕ} (x₀ : V) (w : Fin p → V) {Cb : ℝ} (hCb : 0 < Cb)
    (hbasis : ∀ x ∈ D, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (a : Fin p → ℝ),
      x = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb)
    (hσ : 0 < κ * (τ - δ) - ‖Ω‖ * δ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1)
    (Ret : Set (Fin p → ℝ))
    (hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin p → ℝ) 1 ∧ Ω (x₀ + ∑ i, t i • w i) y = 1 ∧
      0 < Ω (x₀ + ∑ i, t i • w i) y' ∧ |-Real.log (Ω (x₀ + ∑ i, t i • w i) y') - 0| ≤ ζ) :
    volume Ret ≤
      ENNReal.ofReal ((4 * p + 4) * (2 * ζ) / ((κ * (τ - δ) - ‖Ω‖ * δ) / Cb)) := by
  have hfail' : τ ≤ Metric.infDist (y' - y)
      ((Submodule.span ℝ {(0 : V)} ⊔ R : Submodule ℝ V) : Set V) := by
    rwa [Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq]
  obtain ⟨x, hxD, hx1, hxbig⟩ :=
    row_functional_lower Ω D R 0 (y' - y) u e D.zero_mem hu hy' hκ he hnd hfail' 0
  rw [zero_mul, sub_zero] at hxbig
  set β : V →L[ℝ] ℝ := Ω.flip (y' - y) with hβ
  have hβx : ∀ v, β v = Ω v (y' - y) := fun v => by simp [hβ]
  obtain ⟨a₀, a, hxa, hab⟩ := hbasis x hxD hx1
  have hbig := exists_big_coeff β.toLinearMap x₀ w x a₀ a hxa hCb hab hσ
    (by rw [ContinuousLinearMap.coe_coe, hβx, Real.norm_eq_abs]; exact hxbig)
  simp only [ContinuousLinearMap.coe_coe] at hbig
  have haff : ∀ t : Fin p → ℝ, β (x₀ + ∑ i, t i • w i) = β x₀ + ∑ i, t i • β (w i) := by
    intro t
    simp [map_sum]
  refine le_trans (measure_mono fun t ht => ?_) (strip_measure_le (β x₀) (fun i => β (w i))
    (div_pos hσ hCb) (by positivity : (0 : ℝ) ≤ 2 * ζ) hbig)
  obtain ⟨htI, h1, h2, h3⟩ := hRet t ht
  refine ⟨htI, ?_⟩
  have hw := row_witness_le h1 h2 h3 hζ
  rw [neg_zero, Real.exp_zero, one_mul, mul_one] at hw
  rw [← haff, hβx, Real.norm_eq_abs, map_sub]
  exact hw

end Rows

/-! ### Lemma 11.6: the graph forecast -/

/-- Fubini over the chords parallel to `y` (a copy of `MixedForecast.volume_le_of_chords`, whose
file is not imported here) -/
private theorem volume_le_of_chords' {p : ℕ} (E : Set (Fin (p + 1) → ℝ)) (hE : MeasurableSet E)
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

section Graph

variable {V Wq Λ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Lemma 11.6, the graph test for one alternative `z_a`.**  Cube coordinates
`t ∈ [0,1]^{p+1}` on the exactly flat section (first coordinate along `y`, one cube unit `= 1/h`
horocycle units), `x(t) = x₀ + ∑ tᵢ wᵢ`, `𝖡 = 𝖡_a` with `‖[𝖡 x₀]‖` or some `‖[𝖡 wₖ]‖ ≥ σ`, and
`A` the retained rows assigned to the alternative.  For `m` larger than an `m₀` depending only
on the constants, `vol(A) ≤ (4(p+1)+4) e^{-m}/σ + q M h δ`: "The rows with
`dist(𝖡_a x, D) ≤ e^{-m}` have fraction `O_σ(e^{-m})`.  For each remaining row some coordinate
has `dist(𝖡_a x, D + ker ξ_i) ≫ e^{-m}`.  Slice this set by chords parallel to `y` … At one
retained center of a nonempty slice take a unit wedge `p₀` of `P₊ + ker ξ_i`.  Then
`p₀ ∧ (𝖡_a(x+ty))_𝓑` has pencil normalization at least a compact multiple of `e^{-m}` … Hence
(11.4) places every such retained row in the strict test at the chosen center, for large `m` …
The length is `O(e^{-c₁m})`.  Integrate over the other coordinates and sum over the finitely
many coordinates".

Hypotheses (for each `m ≥ m₀`):
* `hquot` (D): `πD` realizes the quotient norm of `V/D`.
* `hdist` (E: `dist_le_mul_max_dist_ker`, with `Ck = (q+1)C`).
* `hbig` (failure of the graph forecast, via the bounded section basis).
* `hA`, `hAc` (D): measurable assigned rows in the cube.
* `hpen` (G): "by the distance formula at `t = 0`": the pencil `pen i x = p₀ ∧ (𝖡_a x)_𝓑` at a
  center has norm `≥ c₂ dist(𝖡_a x, D + ker ξ_i)` ("The wedge `p₀` is the same in flat coordinates
  and is bounded in the chart along the interval").
* `htest`: at every center, (Lemma 11.5 `eq:Ntwo`) the transports `T` along the chord satisfy the
  two-interval estimate with threshold `e^{Λ_n R - D_loss m}`, `R = L m`, and exceptional length
  `δ`, and ((11.4) = `rel_wedge_upper` with `v = ζ = e^{-(D_loss+2)m}`) the other rows of the chord
  assigned to the alternative ("All other rows of the slice assigned to this alternative satisfy
  `|ξ_i Γ_j 𝖡_a(x+ty)| ≤ ζ`, with their own `Γ_j`") have transported pencil at most
  `C₁ e^{(Λ_n+ε)R}(e^{-(λ_n-ε)R} + ζ)`.
* `hL`, `hεL` (D): "`L λ_n > D_loss + 2`", "use `2εL < 1/2`". -/
theorem rel_graph_test_le {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L : ℕ} (hc₂ : 0 < c₂) (hCk : 0 < Ck)
    (hC₁ : 0 ≤ C₁) (hL : Dl + 2 < L * lam) (hε : 0 ≤ ε) (hεL : 2 * ε * L < 1) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ (Dsub : Submodule ℝ V) {q : ℕ} (K₀ : Fin q → Submodule ℝ V) (πD : V →L[ℝ] Wq)
      (_hquot : ∀ v, ‖πD v‖ = Metric.infDist v (Dsub : Set V))
      (_hdist : ∀ v, ∃ i, Metric.infDist v (Dsub : Set V) ≤
        Ck * Metric.infDist v ((Dsub ⊔ K₀ i : Submodule ℝ V) : Set V))
      (B : V →L[ℝ] V) {p : ℕ} (x₀ : V) (w : Fin (p + 1) → V) {σ h δ : ℝ} (_hσ : 0 < σ)
      (_hbig : σ ≤ ‖πD (B x₀)‖ ∨ ∃ k, σ ≤ ‖πD (B (w k))‖) (_hh : 0 < h) (M : ℕ)
      (_hM : 1 ≤ M * h) (A : Set (Fin (p + 1) → ℝ)) (_hA : MeasurableSet A)
      (_hAc : A ⊆ Icc (0 : Fin (p + 1) → ℝ) 1) (pen : Fin q → (Fin (p + 1) → ℝ) → Λ)
      (_hpen : ∀ i, ∀ t ∈ A, c₂ * Metric.infDist (B (x₀ + ∑ k, t k • w k))
        ((Dsub ⊔ K₀ i : Submodule ℝ V) : Set V) ≤ ‖pen i t‖)
      (_htest : ∀ i, ∀ x ∈ A, ∃ (T : ℝ → Λ →L[ℝ] Λ) (B₁ : Λ),
        (∀ v w : Λ, ‖v‖ + ‖w‖ = 1 →
          volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
            ‖T σ' (v + σ' • w)‖ < Real.exp (Λn * (L * m) - Dl * m)} ≤ ENNReal.ofReal δ) ∧
        ∀ s ∈ Icc (-h) h, x + s • Pi.single 0 1 ∈ A →
          ‖T (s / h) (pen i x + (s / h) • B₁)‖ ≤ C₁ * Real.exp ((Λn + ε) * (L * m)) *
            (Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(Dl + 2) * m))),
      volume A ≤ ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) / σ) +
        q * (M * ENNReal.ofReal (h * δ)) := by
  classical
  obtain ⟨m₀, hm₀⟩ := rel_retained_in_test (Λ := Λn) (lam := lam) (ε := ε) (D := Dl)
    (C₁ := C₁) (c₀ := c₂ / Ck) (L := L) (div_pos hc₂ hCk) hC₁ hL hε hεL
  refine ⟨m₀, fun m hm Dsub q K₀ πD hquot hdist B p x₀ w σ h δ hσ hbig hh M hM A hA hAc pen
    hpen htest => ?_⟩
  set κ := Real.exp (-(m : ℝ)) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  set f : (Fin (p + 1) → ℝ) → V := fun t => B (x₀ + ∑ k, t k • w k) with hf
  have hfc : Continuous f := by
    rw [hf]
    exact B.continuous.comp (by fun_prop)
  have hfaff : ∀ t, πD (f t) = πD (B x₀) + ∑ k, t k • πD (B (w k)) := by
    intro t
    simp [hf, map_sum]
  -- the strip
  have hstrip := strip_measure_le (πD (B x₀)) (fun k => πD (B (w k))) hσ hκ0.le hbig
  -- the remaining rows, by coordinate
  set Rem : Fin q → Set (Fin (p + 1) → ℝ) := fun i =>
    A ∩ {t | κ / Ck < Metric.infDist (f t) ((Dsub ⊔ K₀ i : Submodule ℝ V) : Set V)} with hRem
  have hRemm : ∀ i, MeasurableSet (Rem i) := by
    intro i
    exact hA.inter (isOpen_lt continuous_const
      ((Metric.continuous_infDist_pt _).comp hfc)).measurableSet
  have hcover : A ⊆ {t : Fin (p + 1) → ℝ | t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
      ‖πD (B x₀) + ∑ k, t k • πD (B (w k))‖ ≤ κ} ∪ ⋃ i, Rem i := by
    intro t ht
    by_cases hk : ‖πD (f t)‖ ≤ κ
    · left
      refine ⟨hAc ht, ?_⟩
      rw [← hfaff]
      exact hk
    · right
      obtain ⟨i, hi⟩ := hdist (f t)
      refine mem_iUnion.2 ⟨i, ht, ?_⟩
      rw [hquot] at hk
      show κ / Ck < Metric.infDist (f t) ((Dsub ⊔ K₀ i : Submodule ℝ V) : Set V)
      rw [div_lt_iff₀ hCk, mul_comm]
      exact lt_of_lt_of_le (not_le.1 hk) hi
  -- one coordinate: the chord test
  have hone : ∀ i, volume (Rem i) ≤ M * ENNReal.ofReal (h * δ) := by
    intro i
    refine volume_le_of_chords' (Rem i) (hRemm i) (fun t ht => hAc ht.1) hh
      M hM fun x hx => ?_
    obtain ⟨T, B₁, h2int, htr⟩ := htest i x hx.1
    have hB₀ : c₂ / Ck * κ ≤ ‖pen i x‖ := by
      have h1 := hpen i x hx.1
      have h2 : κ / Ck < Metric.infDist (f x) ((Dsub ⊔ K₀ i : Submodule ℝ V) : Set V) := hx.2
      calc c₂ / Ck * κ = c₂ * (κ / Ck) := by ring
        _ ≤ c₂ * Metric.infDist (f x) ((Dsub ⊔ K₀ i : Submodule ℝ V) : Set V) :=
            mul_le_mul_of_nonneg_left h2.le hc₂.le
        _ ≤ ‖pen i x‖ := h1
    have hη := hm₀ m hm
    have hw := chord_window_le T hh (mul_pos (div_pos hc₂ hCk) hκ0) (by
      rw [hκ] at hB₀ ⊢
      exact hη) h2int (pen i x) B₁ hB₀ {s | x + s • Pi.single 0 1 ∈ Rem i}
      (fun s hs hsI => htr s hsI hs.1)
    exact hw
  calc volume A ≤ volume ({t : Fin (p + 1) → ℝ | t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
        ‖πD (B x₀) + ∑ k, t k • πD (B (w k))‖ ≤ κ} ∪ ⋃ i, Rem i) := measure_mono hcover
    _ ≤ volume {t : Fin (p + 1) → ℝ | t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
        ‖πD (B x₀) + ∑ k, t k • πD (B (w k))‖ ≤ κ} + ∑ i, volume (Rem i) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ _ := by
        refine add_le_add hstrip ?_
        calc ∑ i, volume (Rem i) ≤ ∑ _i : Fin q, M * ENNReal.ofReal (h * δ) :=
              Finset.sum_le_sum fun i _ => hone i
          _ = q * (M * ENNReal.ofReal (h * δ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Graph

/-! ### Lemma 11.6: assembly at a pair of labels and over the labels -/

section Assembly

variable {V Wq Λ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The graph forecast (11.6)**, divided by `d`: some `z ∈ Q` with `‖z‖ ≤ C_z c` and
`‖[H/d]_{V/D} - φ ⊗ [z]_{V/D}‖ ≤ τ c` (then `w = d z` gives (11.6) with `‖w‖ ≪ cd`). -/
def RelGraphTest (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ) (πD : V →L[ℝ] Wq) (Q : Submodule ℝ V)
    (τ c Cz : ℝ) : Prop :=
  ∃ z ∈ Q, ‖z‖ ≤ Cz * c ∧ ∀ v, ‖πD (Hd v) - φ v • πD z‖ ≤ τ * c * ‖v‖

end Assembly

/-! ### Lemma 11.5: wedges with a common subplane -/

section Wedges

variable {d i : ℕ}

/-- the norm of `p₀ ∧ u` (the frame `[M | u]`) is the volume of `M` times the length of the
residual of `u` orthogonal to the columns of `M` -/
private lemma sqrt_gramDet_snocCol_eq (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ)
    (c : Fin i → ℝ) (hc : M.transpose *ᵥ (u - M *ᵥ c) = 0) :
    Real.sqrt (gramDet (snocCol M u)) = Real.sqrt (gramDet M) * eucl (u - M *ᵥ c) := by
  rw [← gramDet_snocCol_sub M u c, gramDet_snocCol_of_orth _ _ hc,
    Real.sqrt_mul (gramDet_nonneg M)]
  rfl

/-- **Subadditivity of `u ↦ ‖p₀ ∧ u‖`** (used for "The change of input costs …") -/
theorem sqrt_gramDet_snocCol_add_le (M : Matrix (Fin d) (Fin i) ℝ) (a b : Fin d → ℝ) :
    Real.sqrt (gramDet (snocCol M (a + b))) ≤
      Real.sqrt (gramDet (snocCol M a)) + Real.sqrt (gramDet (snocCol M b)) := by
  rcases (gramDet_nonneg M).lt_or_eq with hM | hM
  · obtain ⟨ca, hca⟩ := exists_orth_residual M hM a
    obtain ⟨cb, hcb⟩ := exists_orth_residual M hM b
    have he : (a + b) - M *ᵥ (ca + cb) = (a - M *ᵥ ca) + (b - M *ᵥ cb) := by
      rw [Matrix.mulVec_add]; abel
    have hab : M.transpose *ᵥ ((a + b) - M *ᵥ (ca + cb)) = 0 := by
      rw [he, Matrix.mulVec_add, hca, hcb, add_zero]
    rw [sqrt_gramDet_snocCol_eq M _ _ hab, sqrt_gramDet_snocCol_eq M _ _ hca,
      sqrt_gramDet_snocCol_eq M _ _ hcb, ← mul_add, he]
    exact mul_le_mul_of_nonneg_left (eucl_add_le _ _) (Real.sqrt_nonneg _)
  · rw [gramDet_snocCol_eq_zero M _ hM.symm, gramDet_snocCol_eq_zero M _ hM.symm,
      gramDet_snocCol_eq_zero M _ hM.symm, Real.sqrt_zero, add_zero]

/-- **Homogeneity of `u ↦ ‖p₀ ∧ u‖`** -/
theorem sqrt_gramDet_snocCol_smul (M : Matrix (Fin d) (Fin i) ℝ) (r : ℝ) (a : Fin d → ℝ) :
    Real.sqrt (gramDet (snocCol M (r • a))) = |r| * Real.sqrt (gramDet (snocCol M a)) := by
  rcases (gramDet_nonneg M).lt_or_eq with hM | hM
  · obtain ⟨ca, hca⟩ := exists_orth_residual M hM a
    have he : r • a - M *ᵥ (r • ca) = r • (a - M *ᵥ ca) := by
      rw [Matrix.mulVec_smul, smul_sub]
    have hra : M.transpose *ᵥ (r • a - M *ᵥ (r • ca)) = 0 := by
      rw [he, Matrix.mulVec_smul, hca, smul_zero]
    rw [sqrt_gramDet_snocCol_eq M _ _ hra, sqrt_gramDet_snocCol_eq M _ _ hca, he, eucl_smul]
    ring
  · rw [gramDet_snocCol_eq_zero M _ hM.symm, gramDet_snocCol_eq_zero M _ hM.symm,
      Real.sqrt_zero, mul_zero]

/-- **The pencil lemma for `p₀ ∧ (v + b w)`**: if `‖p₀ ∧ v‖ + ‖p₀ ∧ w‖ = 1` and `0 < r ≤ 1/4`, the
parameters `b ∈ [-2, 2]` with `‖p₀ ∧ (v + b w)‖ ≤ r` lie in an interval of length `16 r` (the
step "`‖φ_b‖ ≥ e^{-εm}` outside a short interval of parameters `b`" of Proposition 6.1). -/
theorem wedge_pencil_small_set (M : Matrix (Fin d) (Fin i) ℝ) (v w : Fin d → ℝ)
    (hvw : Real.sqrt (gramDet (snocCol M v)) + Real.sqrt (gramDet (snocCol M w)) = 1) {r : ℝ}
    (hr4 : r ≤ 1 / 4) :
    ∃ b₀ : ℝ, {b : ℝ | b ∈ Icc (-2 : ℝ) 2 ∧ Real.sqrt (gramDet (snocCol M (v + b • w))) ≤ r} ⊆
      Icc (b₀ - 8 * r) (b₀ + 8 * r) := by
  set N : (Fin d → ℝ) → ℝ := fun u => Real.sqrt (gramDet (snocCol M u)) with hN
  have hadd : ∀ a b, N (a + b) ≤ N a + N b := sqrt_gramDet_snocCol_add_le M
  have hsmul : ∀ (c : ℝ) a, N (c • a) = |c| * N a := sqrt_gramDet_snocCol_smul M
  have hsub : ∀ a b, N (a - b) ≤ N a + N b := by
    intro a b
    have := hadd a ((-1 : ℝ) • b)
    rwa [hsmul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at this
  by_cases hne : ∃ b₀ : ℝ, b₀ ∈ Icc (-2 : ℝ) 2 ∧ N (v + b₀ • w) ≤ r
  · obtain ⟨b₀, hb₀, hb₀r⟩ := hne
    refine ⟨b₀, ?_⟩
    rintro b ⟨-, hbr⟩
    have h1 : N v ≤ r + 2 * N w := by
      have e : v = (v + b₀ • w) - b₀ • w := by abel
      calc N v = N ((v + b₀ • w) - b₀ • w) := by rw [← e]
        _ ≤ N (v + b₀ • w) + N (b₀ • w) := hsub _ _
        _ ≤ r + 2 * N w := by
          rw [hsmul]
          have h := mul_le_mul_of_nonneg_right (abs_le.2 hb₀) (Real.sqrt_nonneg
            (gramDet (snocCol M w)))
          linarith
    have hw : 1 / 4 ≤ N w := by
      have : N v + N w = 1 := hvw
      linarith
    have h2 : |b - b₀| * N w ≤ 2 * r := by
      have e : (b - b₀) • w = (v + b • w) - (v + b₀ • w) := by rw [sub_smul]; abel
      calc |b - b₀| * N w = N ((b - b₀) • w) := (hsmul _ _).symm
        _ = N ((v + b • w) - (v + b₀ • w)) := by rw [e]
        _ ≤ N (v + b • w) + N (v + b₀ • w) := hsub _ _
        _ ≤ 2 * r := by
          have : N (v + b • w) ≤ r := hbr
          linarith
    have h3 : |b - b₀| ≤ 8 * r := by
      have h := mul_le_mul_of_nonneg_left hw (abs_nonneg (b - b₀))
      linarith
    rw [abs_le] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · exact ⟨0, fun b hb => (hne ⟨b, hb⟩).elim⟩

end Wedges

/-! ### Lemma 11.5: the pointwise two-interval bound -/

/-- the slack arithmetic of Lemma 11.5: for `a < D < b`, eventually
`K e^{-a m} - C e^{-b m} ≥ e^{-D m}` -/
private lemma eventually_exp_gap {K C a b D : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (ha : a < D)
    (hb : D < b) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Real.exp (-(D * m)) ≤ K * Real.exp (-(a * m)) - C * Real.exp (-(b * m)) := by
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (Real.log (2 / K) / (D - a))
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (Real.log (C + 1) / (b - D))
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  have hm1 : (m₁ : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hm2 : (m₂ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hDa : 0 < D - a := by linarith
  have hbD : 0 < b - D := by linarith
  -- `K e^{-am} ≥ 2 e^{-Dm}`
  have h1 : 2 * Real.exp (-(D * m)) ≤ K * Real.exp (-(a * m)) := by
    have hlog : Real.log (2 / K) < (D - a) * m := by
      rw [div_lt_iff₀ hDa] at hm₁
      have := mul_le_mul_of_nonneg_right hm1 hDa.le
      linarith
    have h2K : 2 / K < Real.exp ((D - a) * m) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 / K)]
      exact Real.exp_lt_exp.2 hlog
    rw [div_lt_iff₀ hK] at h2K
    have e : Real.exp ((D - a) * m) * Real.exp (-(D * m)) = Real.exp (-(a * m)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * Real.exp (-(D * m)) ≤ (Real.exp ((D - a) * m) * K) * Real.exp (-(D * m)) :=
          mul_le_mul_of_nonneg_right h2K.le (Real.exp_pos _).le
      _ = K * Real.exp (-(a * m)) := by rw [← e]; ring
  -- `C e^{-bm} ≤ e^{-Dm}`
  have h2 : C * Real.exp (-(b * m)) ≤ Real.exp (-(D * m)) := by
    have hlog : Real.log (C + 1) < (b - D) * m := by
      rw [div_lt_iff₀ hbD] at hm₂
      have := mul_le_mul_of_nonneg_right hm2 hbD.le
      linarith
    have hC1 : C + 1 < Real.exp ((b - D) * m) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < C + 1)]
      exact Real.exp_lt_exp.2 hlog
    have e : Real.exp ((b - D) * m) * Real.exp (-(b * m)) = Real.exp (-(D * m)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc C * Real.exp (-(b * m)) ≤ Real.exp ((b - D) * m) * Real.exp (-(b * m)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-(D * m)) := e
  linarith

/-- **Lemma 11.5, the pointwise two-interval bound.**  `M` is a frame of `P₊ + K₀` (volume
wedge `p₀`), the pencil is `p₀ ∧ (v + s w)`, `T₁ = A(a_m u_b, Z)`, `T₂ = A(a_N u_t, a_m u_b Z)`
with `N = (L-1)m`, so that `T₂ T₁ = A(a_R u_s, Z)` with `R = L m`, `s = b + r`, `|r| ≤ e^{-2m}`.
If the slacks are small (`ε (L+3) < (D_loss-1)/2`, `ε L < (2-D_loss)/2`) then for large `m`, at
every sample where the following bounds hold, the transported pencil exceeds the threshold:
`‖T₂ T₁ (p₀ ∧ (v + s w))‖ ≥ e^{Λ_n R - D_loss m}`.  Paper: "We follow the proof of
Proposition 6.1 and verify the changed first-interval estimate … Thus the first-interval loss
exponent is `1` in place of `γ`, with arbitrarily small slack.  The second-interval estimate is
(11.2) applied to the transported simple wedge at the intermediate base point … The change of
input costs `O(e^{(Λ_n+ε)R-2m})` … Choosing all slacks small compared with `(D_loss-1)/L` and
`(2-D_loss)/L` proves the integrated estimate."

Hypotheses at the sample:
* `hjac` (Section 6 absolute bound, lift estimate of Proposition 5.3; G: "the component with all
  `n` absolute slots"): `Jac_J(A'|_{P₊+K₀}) ≥ c₁ e^{(Λ_n-2ε)m}` (squared).
* `hT`, `hinv` (G: "the explicit bound (eq:shear) at the two endpoints and the systole moment
  there"): `‖(A')⁻¹‖_J ≤ C e^{(1+ε)m}`.
* `hgrow` (Lemma 11.4 (11.2) `eq:Rgrowth` at the intermediate base point): the transported simple
  wedge grows at rate `Λ_n - ε` over time `N`.
* `hsmall` (D: `b` outside the short interval of `wedge_pencil_small_set`).
* `hchange` (Lemma 5.5 in degree `d₀`, with the bounded-time shear at the start):
  `‖T₂ T₁ (p₀ ∧ w)‖ ≤ C₅ e^{(Λ_n+ε)R}`.
* `hr` (D): the change of input `r = s - b` has `|r| ≤ e^{-2m}`. -/
theorem rel_pencil_pointwise {Λ ε D c₁ C c₄ C₅ : ℝ} {L : ℕ} (hc₁ : 0 < c₁) (hC : 0 < C)
    (hc₄ : 0 < c₄) (hC₅ : 0 ≤ C₅) (hε : 0 ≤ ε) (hε1 : ε * (L + 3) < (D - 1) / 2)
    (hε2 : ε * L < (2 - D) / 2) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ {d i : ℕ} (T₁ T₂ : Matrix (Fin d) (Fin d) ℝ)
      (M : Matrix (Fin d) (Fin i) ℝ) (v w : Fin d → ℝ) (b r κ : ℝ),
      0 < gramDet M →
      c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) * gramDet M ≤ gramDet (T₁ * M) →
      (∀ x, eucl x ≤ κ * eucl (T₁ *ᵥ x)) → 0 ≤ κ → κ ≤ C * Real.exp ((1 + ε) * m) →
      c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) * gramDet (T₁ * snocCol M (v + b • w)) ≤
        gramDet (T₂ * (T₁ * snocCol M (v + b • w))) →
      Real.exp (-(ε * m)) ≤ Real.sqrt (gramDet (snocCol M (v + b • w))) →
      Real.sqrt (gramDet (T₂ * T₁ * snocCol M w)) ≤ C₅ * Real.exp ((Λ + ε) * (L * m)) →
      |r| ≤ Real.exp (-(2 * m)) →
      Real.exp (Λ * (L * m) - D * m) ≤
        Real.sqrt (gramDet (T₂ * T₁ * snocCol M (v + (b + r) • w))) := by
  set K := Real.sqrt (c₁ * c₄) / C with hK
  have hK0 : 0 < K := div_pos (Real.sqrt_pos.2 (mul_pos hc₁ hc₄)) hC
  have hεL3 : 0 ≤ ε * ((L : ℝ) + 3) := by positivity
  have hεL : 0 ≤ ε * (L : ℝ) := by positivity
  obtain ⟨m₀, hm₀⟩ := eventually_exp_gap (K := K) (C := C₅) (a := 1 + ε * (L + 3))
    (b := 2 - ε * L) (D := D) hK0 hC₅ (by linarith) (by linarith)
  refine ⟨m₀, fun m hm d i T₁ T₂ M v w b r κ hM hjac hT hκ hinv hgrow hsm hchange hr => ?_⟩
  set u := v + b • w with hu
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the first interval: loss exponent one
  have h1 := first_interval_loss_one T₁ M u hM hC hjac hT hκ hinv
  -- the volume of `p₀ ∧ u` is not small
  have hX : Real.exp (-(ε * m)) ^ 2 ≤ gramDet (snocCol M u) := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le hsm 2
    rwa [Real.sq_sqrt (gramDet_nonneg _)] at h
  -- the second interval
  have hG : (c₁ * c₄ / C ^ 2) * Real.exp (2 * (Λ * (L * m) - (1 + ε * (L + 3)) * m)) ≤
      gramDet (T₂ * T₁ * snocCol M u) := by
    have e : Real.exp (2 * (Λ * (L * m) - (1 + ε * (L + 3)) * m)) =
        Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
          (Real.exp (2 * ((Λ - 1 - 3 * ε) * m)) * Real.exp (-(ε * m)) ^ 2) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e, Matrix.mul_assoc]
    refine le_trans ?_ hgrow
    have hpos : 0 ≤ c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) := by positivity
    calc c₁ * c₄ / C ^ 2 * (Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
          (Real.exp (2 * ((Λ - 1 - 3 * ε) * m)) * Real.exp (-(ε * m)) ^ 2))
        = c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
          (c₁ / C ^ 2 * Real.exp (2 * ((Λ - 1 - 3 * ε) * m)) * Real.exp (-(ε * m)) ^ 2) := by
          ring
      _ ≤ c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
          (c₁ / C ^ 2 * Real.exp (2 * ((Λ - 1 - 3 * ε) * m)) * gramDet (snocCol M u)) := by
          gcongr
      _ ≤ c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) * gramDet (T₁ * snocCol M u) :=
          mul_le_mul_of_nonneg_left h1 hpos
  have hGs : K * Real.exp (Λ * (L * m) - (1 + ε * (L + 3)) * m) ≤
      Real.sqrt (gramDet (T₂ * T₁ * snocCol M u)) := by
    have e : K * Real.exp (Λ * (L * m) - (1 + ε * (L + 3)) * m) = Real.sqrt
        ((c₁ * c₄ / C ^ 2) * Real.exp (2 * (Λ * (L * m) - (1 + ε * (L + 3)) * m))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq hC.le, show 2 * (Λ * (L * m) - (1 + ε * (L + 3)) * m) =
          (Λ * (L * m) - (1 + ε * (L + 3)) * m) + (Λ * (L * m) - (1 + ε * (L + 3)) * m) by ring,
        Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le, hK]
    rw [e]
    exact Real.sqrt_le_sqrt hG
  -- the change of input
  set T := T₂ * T₁ with hT'
  have hlin : T * snocCol M (v + (b + r) • w) = snocCol (T * M) (T *ᵥ u + r • (T *ᵥ w)) := by
    rw [mul_snocCol, hu, add_smul, ← add_assoc, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hlin' : T * snocCol M u = snocCol (T * M) (T *ᵥ u) := mul_snocCol _ _ _
  have hlinw : T * snocCol M w = snocCol (T * M) (T *ᵥ w) := mul_snocCol _ _ _
  have htri := sqrt_gramDet_snocCol_add_le (T * M) (T *ᵥ u + r • (T *ᵥ w)) (-r • (T *ᵥ w))
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero, sqrt_gramDet_snocCol_smul,
    abs_neg, ← hlin', ← hlinw, ← hlin] at htri
  have hrw : |r| * Real.sqrt (gramDet (T * snocCol M w)) ≤
      C₅ * Real.exp (-((2 - ε * L) * m)) * Real.exp (Λ * (L * m)) := by
    have e : C₅ * Real.exp (-((2 - ε * L) * m)) * Real.exp (Λ * (L * m)) =
        Real.exp (-(2 * m)) * (C₅ * Real.exp ((Λ + ε) * (L * m))) := by
      rw [mul_comm (Real.exp (-(2 * (m : ℝ)))), mul_assoc, mul_assoc, ← Real.exp_add,
        ← Real.exp_add]
      congr 2
      ring
    rw [e]
    exact mul_le_mul hr hchange (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hgap := hm₀ m hm
  have e1 : Real.exp (Λ * (L * m) - D * m) = Real.exp (-(D * m)) * Real.exp (Λ * (L * m)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : K * Real.exp (Λ * (L * m) - (1 + ε * (L + 3)) * m) =
      K * Real.exp (-((1 + ε * (L + 3)) * m)) * Real.exp (Λ * (L * m)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e2] at hGs
  have hEp := Real.exp_pos (Λ * (L * m))
  have hfin : Real.exp (-(D * m)) * Real.exp (Λ * (L * m)) ≤
      K * Real.exp (-((1 + ε * (L + 3)) * m)) * Real.exp (Λ * (L * m)) -
        C₅ * Real.exp (-((2 - ε * L) * m)) * Real.exp (Λ * (L * m)) := by
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right hgap hEp.le
  rw [e1]
  linarith

/-! ### Lemma 11.5: the integrated estimate for a tested pencil -/

/-! The randomisation of the shear (copied from `Sec06_TwoInterval/TwoInterval.lean`, where it is
private). -/

private lemma ae_unifShear_mem' : ∀ᵐ a ∂unifShear, a ∈ Set.Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private lemma two_inv_eq'' : (2 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ := by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- the uniform law on `[-1, 1]` is dominated by twice any translate by `|r| ≤ 1` of the uniform
law on `[-2, 2]` -/
private lemma unifShear_le_unifStep_add' {E : Set ℝ} (hE : MeasurableSet E) {r : ℝ}
    (hr : |r| ≤ 1) : unifShear E ≤ 2 * unifStep {b | b + r ∈ E} := by
  have hE' : MeasurableSet {b : ℝ | b + r ∈ E} := (measurable_id.add_const r) hE
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have hsub : (fun b : ℝ => b + r) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1) ⊆
      {b : ℝ | b + r ∈ E} ∩ Set.Icc (-2 : ℝ) 2 := by
    rintro b ⟨hb1, hb2, hb3⟩
    exact ⟨hb1, by linarith, by linarith⟩
  calc unifShear E = 2 * ((4 : ℝ≥0∞)⁻¹ * volume (E ∩ Set.Icc (-1 : ℝ) 1)) := by
        rw [unifShear, smul_apply, Measure.restrict_apply hE, smul_eq_mul, two_inv_eq'', mul_assoc]
    _ = 2 * ((4 : ℝ≥0∞)⁻¹ * volume ((fun b : ℝ => b + r) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1))) := by
        rw [measure_preimage_add_right]
    _ ≤ 2 * ((4 : ℝ≥0∞)⁻¹ * volume ({b : ℝ | b + r ∈ E} ∩ Set.Icc (-2 : ℝ) 2)) := by
        gcongr
    _ = 2 * unifStep {b | b + r ∈ E} := by
        rw [unifStep, smul_apply, Measure.restrict_apply hE', smul_eq_mul]

/-- **randomisation**: a uniform shear `s ∈ [-1, 1]` is dominated by twice the law of
`b + η t`, `b` uniform in `[-2, 2]`, `t` uniform in `[-1, 1]` (jointly with an independent
point), for `|η| ≤ 1` -/
private lemma randomise' {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {B : Set (Z × ℝ)} (hB : MeasurableSet B) {η : ℝ} (hη : |η| ≤ 1) :
    (ν.prod unifShear) B ≤
      2 * (unifShear.prod (ν.prod unifStep)) {p | (p.2.1, p.2.2 + η * p.1) ∈ B} := by
  have hmap : Measurable fun p : ℝ × (Z × ℝ) => (p.2.1, p.2.2 + η * p.1) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add (measurable_fst.const_mul η))
  have hB' : MeasurableSet {p : ℝ × (Z × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈ B} := hmap hB
  rw [Measure.prod_apply hB']
  have key : ∀ᵐ t ∂unifShear, (2 : ℝ≥0∞)⁻¹ * (ν.prod unifShear) B ≤
      (ν.prod unifStep) (Prod.mk t ⁻¹' {p : ℝ × (Z × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈ B}) := by
    filter_upwards [ae_unifShear_mem'] with t ht
    have ht' : |η * t| ≤ 1 := by
      rw [abs_mul]
      calc |η| * |t| ≤ 1 * 1 :=
            mul_le_mul hη (abs_le.2 ht) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hBt : MeasurableSet
        (Prod.mk t ⁻¹' {p : ℝ × (Z × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈ B}) :=
      measurable_prodMk_left hB'
    rw [Measure.prod_apply hBt, Measure.prod_apply hB,
      ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun z => ?_
    have h := unifShear_le_unifStep_add' (measurable_prodMk_left (x := z) hB) ht'
    calc (2 : ℝ≥0∞)⁻¹ * unifShear (Prod.mk z ⁻¹' B)
        ≤ (2 : ℝ≥0∞)⁻¹ * (2 * unifStep {b | b + η * t ∈ Prod.mk z ⁻¹' B}) := by gcongr
      _ = unifStep {b | b + η * t ∈ Prod.mk z ⁻¹' B} := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = _ := rfl
  calc (ν.prod unifShear) B
      = 2 * ∫⁻ _, (2 : ℝ≥0∞)⁻¹ * (ν.prod unifShear) B ∂unifShear := by
        rw [lintegral_const, measure_univ, mul_one, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ _ := by
        gcongr 2 * ?_
        exact lintegral_mono_ae key

universe u

/-- **Lemma 11.5, integrated estimate for a measurably chosen pencil and hyperplane.**  `ν` is
the law of the earlier center `z`, `(M z, v z, w z)` a measurably chosen frame of `P₊ + K₀` (unit
volume) and normalized pencil `‖p₀ ∧ v‖ + ‖p₀ ∧ w‖ = 1`, `T z s = A(a_R u_s, z)`, `R = L m`.
Randomize `s = b + e^{-2m} t` (`b` uniform in `[-2,2]`, `t` uniform in `[-1,1]`), so that
`T z s = T₂ z b t * T₁ z b` with `T₁ = A(a_m u_b, z)`, `T₂ = A(a_N u_t, a_m u_b z)`.  If the
first-interval bounds, the second-interval growth and the degree-`d₀` bound fail only on
randomized events of masses `e₁`, `e₃`, `e₄`, then for large `m` the set of `(z, s)` where
`‖A(a_R u_s, z)(p₀ ∧ (v + s w))‖ < e^{Λ_n R - D_loss m}` has `(ν ⊗ unif)`-mass at most
`2(e₁ + e₃ + e₄ + 4 e^{-εm})`.  Paper: "We follow the proof of Proposition 6.1 … proves the
integrated estimate."  The proof is that of Proposition 6.1: randomisation, the pointwise bound
`rel_pencil_pointwise` outside the exceptional events, the pencil lemma
`wedge_pencil_small_set` for the parameters `b`, and a union bound.

Hypotheses:
* `hfac` (D): the cocycle identity `a_R u_s = (a_N u_t)(a_m u_b)` for `s = b + e^{-2m} t`.
* `hM`, `hvw` (D): unit volume wedge of `P₊ + K₀`; normalized pencil.
* `hpm`, `hB` (D): measurability of the chosen pencil and of the exceptional set.
* `H1` (see `rel_pencil_pointwise`): "Outside exponentially small mass, uniformly over `K₀`,
  `Jac_J(A'|_{P₊+K₀}) ≫ e^{(Λ_n-2ε)m}`, `‖(A')⁻¹‖_J ≪ e^{(1+ε)m}` … These bounds concern the
  original measure, before any pencil test."
* `H3` (Lemma 11.4 (11.2) at the intermediate base point, "before drawing `t`").
* `H4` (Lemma 5.5 in degree `d₀`, "allowing `e^{εR}` distortion … by the systole moment").
* the slack conditions `hε1`, `hε2` (D): "Choosing all slacks small compared with
  `(D_loss - 1)/L` and `(2 - D_loss)/L`". -/
theorem rel_two_interval_tested {Λ ε D c₁ C c₄ C₅ : ℝ} {L : ℕ} (hc₁ : 0 < c₁) (hC : 0 < C)
    (hc₄ : 0 < c₄) (hC₅ : 0 ≤ C₅) (hε : 0 < ε) (hε1 : ε * (L + 3) < (D - 1) / 2)
    (hε2 : ε * L < (2 - D) / 2) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (Z : Type u) [MeasurableSpace Z] (ν : Measure Z)
      [IsProbabilityMeasure ν] {d i : ℕ} (T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (T₁ : Z → ℝ → Matrix (Fin d) (Fin d) ℝ) (T₂ : Z → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (_hfac : ∀ z b t, T z (b + Real.exp (-(2 * m)) * t) = T₂ z b t * T₁ z b)
      (M : Z → Matrix (Fin d) (Fin i) ℝ) (_hM : ∀ z, gramDet (M z) = 1)
      (v w : Z → Fin d → ℝ)
      (_hvw : ∀ z, Real.sqrt (gramDet (snocCol (M z) (v z))) +
        Real.sqrt (gramDet (snocCol (M z) (w z))) = 1)
      (_hpm : Measurable fun q : Z × ℝ =>
        Real.sqrt (gramDet (snocCol (M q.1) (v q.1 + q.2 • w q.1))))
      (_hB : MeasurableSet {q : Z × ℝ | Real.sqrt (gramDet (T q.1 q.2 *
        snocCol (M q.1) (v q.1 + q.2 • w q.1))) < Real.exp (Λ * (L * m) - D * m)})
      {e₁ e₃ e₄ : ℝ≥0∞}
      (_H1 : (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤ gramDet (T₁ p.2.1 p.2.2 * M p.2.1) ∧
          ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} ≤ e₁)
      (_H3 : (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
            gramDet (T₁ p.2.1 p.2.2 * snocCol (M p.2.1) (v p.2.1 + p.2.2 • w p.2.1)) ≤
          gramDet (T₂ p.2.1 p.2.2 p.1 *
            (T₁ p.2.1 p.2.2 * snocCol (M p.2.1) (v p.2.1 + p.2.2 • w p.2.1))))} ≤ e₃)
      (_H4 : (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 * snocCol (M p.2.1) (w p.2.1)))
          ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ e₄),
      (ν.prod unifShear) {q : Z × ℝ | Real.sqrt (gramDet (T q.1 q.2 *
        snocCol (M q.1) (v q.1 + q.2 • w q.1))) < Real.exp (Λ * (L * m) - D * m)} ≤
        2 * (e₁ + e₃ + e₄ + ENNReal.ofReal (4 * Real.exp (-(ε * m)))) := by
  obtain ⟨m₁, hm₁⟩ := rel_pencil_pointwise (Λ := Λ) (L := L) hc₁ hC hc₄ hC₅ hε.le hε1 hε2
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (Real.log 4 / ε)
  refine ⟨max m₁ m₂, fun m hm Z _ ν _ d i T T₁ T₂ hfac M hM v w hvw hpm hB e₁ e₃ e₄ H1 H3 H4 => ?_⟩
  have hm1 : m₁ ≤ m := (le_max_left _ _).trans hm
  have hm2 : (m₂ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  set η := Real.exp (-(2 * (m : ℝ))) with hη
  set r := Real.exp (-(ε * m)) with hr
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : |η| ≤ 1 := by
    rw [abs_of_pos hη0, hη, Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hr4 : r ≤ 1 / 4 := by
    have h1 : Real.log 4 < ε * m := by
      rw [div_lt_iff₀ hε] at hm₂
      have := mul_le_mul_of_nonneg_left hm2 hε.le
      linarith
    have h2 : r < Real.exp (-Real.log 4) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h2
    linarith
  -- randomisation
  have hrand := randomise' ν hB hη1
  refine hrand.trans (mul_le_mul_of_nonneg_left ?_ (zero_le))
  set ρ := unifShear.prod (ν.prod unifStep) with hρ
  set E1 := {p : ℝ × (Z × ℝ) |
    ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤ gramDet (T₁ p.2.1 p.2.2 * M p.2.1) ∧
      ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} with hE1
  set E3 := {p : ℝ × (Z × ℝ) |
    ¬ (c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
        gramDet (T₁ p.2.1 p.2.2 * snocCol (M p.2.1) (v p.2.1 + p.2.2 • w p.2.1)) ≤
      gramDet (T₂ p.2.1 p.2.2 p.1 *
        (T₁ p.2.1 p.2.2 * snocCol (M p.2.1) (v p.2.1 + p.2.2 • w p.2.1))))} with hE3
  set E4 := {p : ℝ × (Z × ℝ) |
    ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 * snocCol (M p.2.1) (w p.2.1)))
      ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} with hE4
  set S' := {q : Z × ℝ | Real.sqrt (gramDet (snocCol (M q.1) (v q.1 + q.2 • w q.1))) < r}
    with hS'
  have hS'm : MeasurableSet S' := measurableSet_lt hpm measurable_const
  -- the randomized exceptional set is covered by the exceptional events
  have hcov : {p : ℝ × (Z × ℝ) | (p.2.1, p.2.2 + η * p.1) ∈ {q : Z × ℝ |
      Real.sqrt (gramDet (T q.1 q.2 * snocCol (M q.1) (v q.1 + q.2 • w q.1))) <
        Real.exp (Λ * (L * m) - D * m)}} ⊆
      E1 ∪ E3 ∪ E4 ∪ (univ ×ˢ S') ∪ ((Icc (-1 : ℝ) 1)ᶜ ×ˢ univ) := by
    rintro ⟨t, z, b⟩ hp
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨h1, h3⟩, h4⟩, hs⟩, ht⟩ := hcon
    have h1' : c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤ gramDet (T₁ z b * M z) ∧
        ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ z b *ᵥ x) := by
      by_contra hc; exact h1 hc
    have h3' : c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
        gramDet (T₁ z b * snocCol (M z) (v z + b • w z)) ≤
        gramDet (T₂ z b t * (T₁ z b * snocCol (M z) (v z + b • w z))) := by
      by_contra hc; exact h3 hc
    have h4' : Real.sqrt (gramDet (T₂ z b t * T₁ z b * snocCol (M z) (w z))) ≤
        C₅ * Real.exp ((Λ + ε) * (L * m)) := by
      by_contra hc; exact h4 hc
    have hs' : r ≤ Real.sqrt (gramDet (snocCol (M z) (v z + b • w z))) := by
      by_contra hc
      exact hs ⟨mem_univ _, not_le.1 hc⟩
    have ht' : t ∈ Icc (-1 : ℝ) 1 := by
      by_contra hc
      exact ht ⟨hc, mem_univ _⟩
    have hrt : |η * t| ≤ Real.exp (-(2 * m)) := by
      rw [abs_mul, abs_of_pos hη0]
      calc η * |t| ≤ η * 1 := mul_le_mul_of_nonneg_left (abs_le.2 ht') hη0.le
        _ = Real.exp (-(2 * m)) := mul_one _
    have key := hm₁ m hm1 (T₁ z b) (T₂ z b t) (M z) (v z) (w z) b (η * t)
      (C * Real.exp ((1 + ε) * m)) (by rw [hM]; norm_num) (by rw [hM, mul_one]; exact h1'.1)
      h1'.2 (by positivity) le_rfl h3' hs' h4' hrt
    have hp' : Real.sqrt (gramDet (T z (b + η * t) *
        snocCol (M z) (v z + (b + η * t) • w z))) < Real.exp (Λ * (L * m) - D * m) := hp
    rw [hfac z b t] at hp'
    exact absurd key (not_le.2 hp')
  -- the masses of the events
  have hTb : ρ ((Icc (-1 : ℝ) 1)ᶜ ×ˢ (univ : Set (Z × ℝ))) = 0 := by
    rw [hρ, Measure.prod_prod]
    have : unifShear (Icc (-1 : ℝ) 1)ᶜ = 0 := by
      have h := ae_unifShear_mem'
      rw [ae_iff] at h
      exact h
    rw [this, zero_mul]
  have hSm : ρ (univ ×ˢ S') ≤ ENNReal.ofReal (4 * r) := by
    rw [hρ, Measure.prod_prod, measure_univ, one_mul, Measure.prod_apply hS'm]
    calc ∫⁻ z, unifStep (Prod.mk z ⁻¹' S') ∂ν ≤ ∫⁻ _z, ENNReal.ofReal (4 * r) ∂ν := by
          refine lintegral_mono fun z => ?_
          have hmz : MeasurableSet (Prod.mk z ⁻¹' S') := measurable_prodMk_left hS'm
          obtain ⟨b₀, hb₀⟩ := wedge_pencil_small_set (M z) (v z) (w z) (hvw z) hr4
          rw [unifStep, smul_apply, Measure.restrict_apply hmz, smul_eq_mul]
          have hsub : Prod.mk z ⁻¹' S' ∩ Icc (-2 : ℝ) 2 ⊆ Icc (b₀ - 8 * r) (b₀ + 8 * r) := by
            rintro b ⟨hb1, hb2⟩
            exact hb₀ ⟨hb2, (show _ < r from hb1).le⟩
          calc (4 : ℝ≥0∞)⁻¹ * volume (Prod.mk z ⁻¹' S' ∩ Icc (-2 : ℝ) 2)
              ≤ (4 : ℝ≥0∞)⁻¹ * volume (Icc (b₀ - 8 * r) (b₀ + 8 * r)) := by
                gcongr
            _ = ENNReal.ofReal (4 * r) := by
                rw [Real.volume_Icc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
                  ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
                congr 1
                ring
      _ = ENNReal.ofReal (4 * r) := by rw [lintegral_const, measure_univ, mul_one]
  calc ρ _ ≤ ρ (E1 ∪ E3 ∪ E4 ∪ (univ ×ˢ S') ∪ ((Icc (-1 : ℝ) 1)ᶜ ×ˢ univ)) := measure_mono hcov
    _ ≤ ρ E1 + ρ E3 + ρ E4 + ρ (univ ×ˢ S') + ρ ((Icc (-1 : ℝ) 1)ᶜ ×ˢ univ) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ e₁ + e₃ + e₄ + ENNReal.ofReal (4 * r) + 0 := by
        rw [hTb]
        gcongr
    _ = e₁ + e₃ + e₄ + ENNReal.ofReal (4 * Real.exp (-(ε * m))) := by rw [add_zero, hr]

/-! ### Lemma 11.5: simultaneously for all pencils and hyperplanes -/

/-! Lebesgue measure on `[-1, 1]` and the uniform law (copied from
`Sec06_TwoInterval/TwoIntervalFinal.lean`,
where these are private). -/

private lemma restrict_Icc_eq_smul_unifShear' :
    (volume.restrict (Set.Icc (-1 : ℝ) 1) : Measure ℝ) = (2 : ℝ≥0∞) • unifShear := by
  rw [unifShear, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

/-- the mass of a measurable set for `ν ⊗ Leb_{[-1, 1]}` is twice its mass for `ν ⊗ unifShear` -/
private lemma prod_restrict_Icc_real' {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {E : Set (Z × ℝ)} (hE : MeasurableSet E) :
    (ν.prod (volume.restrict (Set.Icc (-1 : ℝ) 1))).real E = 2 * (ν.prod unifShear).real E := by
  have h : (ν.prod (volume.restrict (Set.Icc (-1 : ℝ) 1))) E = 2 * (ν.prod unifShear) E := by
    rw [Measure.prod_apply hE, Measure.prod_apply hE,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
    refine lintegral_congr fun z => ?_
    rw [restrict_Icc_eq_smul_unifShear', smul_apply, smul_eq_mul]
  rw [Measure.real, h, ENNReal.toReal_mul]
  rfl

universe v

/-- **Lemma 11.5 (two intervals with a common subplane), simultaneous form.**  The parameters
`p ∈ S` (a hyperplane `K₀` of `K` and a normalized pencil `v, w`, in a separable metric space)
give at each earlier center `z` a unit frame `Mf z p` of `P₊ + K₀` and the pencil vectors
`vf z p`, `wf z p`.  If for every measurable choice of parameters the exceptional events of the
first interval, the second interval and the change of input have masses `≤ e₁, e₃, e₄` (as in
`rel_two_interval_tested`), then for `m ≥ m₀` and every `η' > 0`, outside a set of centers of mass
`≤ 4(e₁ + e₃ + e₄ + 4e^{-εm})/η'`, simultaneously for all parameters in `S`, the set of
`s ∈ [-1,1]` with `‖A(a_R u_s, z)(p₀ ∧ (v + s w))‖ < e^{Λ_n R - D_loss m}` has length `≤ η'`.
With `e_k ≤ C e^{-cm}` and `η' = e^{-c'm/2}` this is (11.5) `eq:Ntwo`: "Outside mass `Ce^{-cm}`
under `ρ_j`, simultaneously for all these pencils and hyperplanes, … `≤ Ce^{-cm}`".  Paper: "The
parameters form a compact family, locally trivialized … The finite-maximum and closedness
arguments of Proposition 6.1 now give (11.5)".  Proof: `rel_two_interval_tested` for every
measurable choice, then `simultaneous_of_tested_Icc`.

Hypotheses beyond those of `rel_two_interval_tested` (for each measurable choice `Θ`):
* `hcont` (G): "locally trivialized using orthonormal frames for `K` and `P₊` and projection to
  the complement of `P₊ + K₀`.  The latter has constant dimension when `P₊ ∩ K = 0` … including
  transfer at limits where this transversality holds": the transported norm is continuous in
  the parameter.
* `hmeas` (D): measurability in `(z, s)` for measurable choices. -/
theorem rel_two_interval_simultaneous {Λ ε D c₁ C c₄ C₅ : ℝ} {L : ℕ} (hc₁ : 0 < c₁)
    (hC : 0 < C) (hc₄ : 0 < c₄) (hC₅ : 0 ≤ C₅) (hε : 0 < ε) (hε1 : ε * (L + 3) < (D - 1) / 2)
    (hε2 : ε * L < (2 - D) / 2) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (Z : Type u) [MeasurableSpace Z] (ν : Measure Z)
      [IsProbabilityMeasure ν] {d i : ℕ} (T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (T₁ : Z → ℝ → Matrix (Fin d) (Fin d) ℝ) (T₂ : Z → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (_hfac : ∀ z b t, T z (b + Real.exp (-(2 * m)) * t) = T₂ z b t * T₁ z b)
      (P : Type v) [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
      [SecondCountableTopology P] (S : Set P) (_hS : S.Nonempty)
      (Mf : Z → P → Matrix (Fin d) (Fin i) ℝ) (vf wf : Z → P → Fin d → ℝ)
      (_hM : ∀ z, ∀ p ∈ S, gramDet (Mf z p) = 1)
      (_hvw : ∀ z, ∀ p ∈ S, Real.sqrt (gramDet (snocCol (Mf z p) (vf z p))) +
        Real.sqrt (gramDet (snocCol (Mf z p) (wf z p))) = 1)
      (_hcont : ∀ z s, Continuous fun p =>
        Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p))))
      (_hmeas : ∀ Θ : Z → P, Measurable Θ →
        Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (snocCol (Mf q.1 (Θ q.1))
          (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1))))) ∧
        Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (T q.1 q.2 * snocCol (Mf q.1 (Θ q.1))
          (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1))))))
      {e₁ e₃ e₄ : ℝ} (_he₁ : 0 ≤ e₁) (_he₃ : 0 ≤ e₃) (_he₄ : 0 ≤ e₄)
      (_H1 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
        (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤
            gramDet (T₁ p.2.1 p.2.2 * Mf p.2.1 (Θ p.2.1)) ∧
          ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} ≤
          ENNReal.ofReal e₁)
      (_H3 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
        (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (c₄ * Real.exp (2 * ((L - 1) * m * (Λ - ε))) *
            gramDet (T₁ p.2.1 p.2.2 * snocCol (Mf p.2.1 (Θ p.2.1))
              (vf p.2.1 (Θ p.2.1) + p.2.2 • wf p.2.1 (Θ p.2.1))) ≤
          gramDet (T₂ p.2.1 p.2.2 p.1 * (T₁ p.2.1 p.2.2 * snocCol (Mf p.2.1 (Θ p.2.1))
              (vf p.2.1 (Θ p.2.1) + p.2.2 • wf p.2.1 (Θ p.2.1)))))} ≤ ENNReal.ofReal e₃)
      (_H4 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
        (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 *
            snocCol (Mf p.2.1 (Θ p.2.1)) (wf p.2.1 (Θ p.2.1))))
          ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ ENNReal.ofReal e₄)
      {η' : ℝ} (_hη' : 0 < η'),
      ∃ B : Set Z, MeasurableSet B ∧
        ν.real B ≤ 4 * (e₁ + e₃ + e₄ + 4 * Real.exp (-(ε * m))) / η' ∧
        ∀ z, z ∉ B → ∀ p ∈ S, (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
          Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p))) <
            Real.exp (Λ * (L * m) - D * m)}).toReal ≤ η' := by
  obtain ⟨m₀, hm₀⟩ := rel_two_interval_tested (Λ := Λ) (L := L) hc₁ hC hc₄ hC₅ hε hε1 hε2
  refine ⟨m₀, fun m hm Z _ ν _ d i T T₁ T₂ hfac P _ _ _ _ S hS Mf vf wf hM hvw hcont hmeas e₁ e₃
    e₄ he₁ he₃ he₄ H1 H3 H4 η' hη' => ?_⟩
  set thr := Real.exp (Λ * (L * m) - D * m) with hthr
  set h : Z → ℝ → P → ℝ := fun z s p =>
    Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p))) with hh
  have hr0 : 0 ≤ 4 * Real.exp (-(ε * m)) := by positivity
  set δ := 4 * (e₁ + e₃ + e₄ + 4 * Real.exp (-(ε * m))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have htest : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
      (ν.prod (volume.restrict (Icc (-1 : ℝ) 1))).real {q : Z × ℝ | h q.1 q.2 (Θ q.1) < thr} ≤
        δ := by
    intro Θ hΘ hΘS
    obtain ⟨hpm, hhm⟩ := hmeas Θ hΘ
    have hE : MeasurableSet {q : Z × ℝ | h q.1 q.2 (Θ q.1) < thr} :=
      measurableSet_lt hhm measurable_const
    have key := hm₀ m hm Z ν T T₁ T₂ hfac (fun z => Mf z (Θ z)) (fun z => hM z _ (hΘS z))
      (fun z => vf z (Θ z)) (fun z => wf z (Θ z)) (fun z => hvw z _ (hΘS z)) hpm hE
      (H1 Θ hΘ hΘS) (H3 Θ hΘ hΘS) (H4 Θ hΘ hΘS)
    rw [prod_restrict_Icc_real' ν hE]
    have hsum : ENNReal.ofReal e₁ + ENNReal.ofReal e₃ + ENNReal.ofReal e₄ +
        ENNReal.ofReal (4 * Real.exp (-(ε * m))) =
        ENNReal.ofReal (e₁ + e₃ + e₄ + 4 * Real.exp (-(ε * m))) := by
      rw [ENNReal.ofReal_add (by positivity) hr0, ENNReal.ofReal_add (by positivity) he₄,
        ENNReal.ofReal_add he₁ he₃]
    rw [hsum] at key
    have key' : (ν.prod unifShear).real {q : Z × ℝ | h q.1 q.2 (Θ q.1) < thr} ≤
        2 * (e₁ + e₃ + e₄ + 4 * Real.exp (-(ε * m))) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact key
    rw [hδ]
    linarith
  have hmeasp : ∀ p : P, Measurable fun q : Z × ℝ => h q.1 q.2 p :=
    fun p => (hmeas (fun _ => p) measurable_const).2
  obtain ⟨B, hB, hνB, hBz⟩ := simultaneous_of_tested_Icc ν S hS h hmeasp
    (fun z s => hcont z s) thr hδ0 hη' htest
  refine ⟨B, hB, hνB, fun z hz p hp => ?_⟩
  by_contra hcon
  exact hz (hBz z ⟨p, hp, not_le.1 hcon⟩)

end RelForecastTests

end RationalBilliards
