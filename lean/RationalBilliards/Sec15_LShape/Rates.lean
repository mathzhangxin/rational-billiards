/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Asymptotics

/-!
# Rates of convergence (Section 15.4)

The real-analysis parts of Lemmas 15.13 and 15.14 of the paper, for the regular majorant
`r = majorant ρ` of Lemma 15.12.  A function `Φ` *converges at rate `r`* if `Φ = c + O(r)` at
infinity for some `c`.

* `isBigO_majorant_comp_div` — `r(R/λ) = O(r(R))`, and hence `f(R/λ) = O(r(R))` if `f = O(r)`;
* `convergesAtRate_scaling` — Lemma 15.13: if `Ψ(R) = λ⁻² Φ(R/λ)`, then `Ψ` converges at rate `r`
  if `Φ` does;
* `convergesAtRate_of_contraction` — Lemma 15.14, step "A contraction", in abstract form:
  if `A Φ(R) + B Φ(R/p)` converges at rate `r`, with `A > 0`, `B ≥ 0`, `B p < A`, and `Φ` is
  bounded on compact subsets of `(0, ∞)`, then `Φ` converges at rate `r`;
* `convergesAtRate_of_cyclic_average` — Lemma 15.14, "Consequently": the same for the average
  `𝔼_χ Φ_χ(R) = p β Φ(R) + ((1 - β)/p²) Φ(R/p)`, `β = (p^{2h-1} - 1)/(p^{2h} - 1)`, `h ≥ 2`.

The geometric part of Lemma 15.14 (lifting cylinders to cyclic covers, which gives the averaging
identity) is in the files `Sec15_LShape/*.lean`: `PolySystem.count_cyclicCover` and `lemma_15_14`,
`lemma_15_14_rate`.
-/

open Filter Topology Asymptotics Set

namespace RationalBilliards

/-- `Φ` converges at rate `r`: `Φ(R) = c + O(r(R))` as `R → ∞`, for some `c` (Section 15.4). -/
def ConvergesAtRate (Φ r : ℝ → ℝ) : Prop := ∃ c : ℝ, (fun R => Φ R - c) =O[atTop] r

section

variable {ρ : ℝ → ℝ} (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
include hρ

/-- `r(R/l) ≤ max(l, 1) r(R)` for `R ≥ 1`. -/
lemma majorant_comp_div_le {l : ℝ} (hl : 0 < l) {R : ℝ} (hR1 : 1 ≤ R) :
    majorant ρ (R / l) ≤ max l 1 * majorant ρ R := by
  have hR0 : 0 < R := by linarith
  have hpos := majorant_pos hρ R hR1
  rcases le_total 1 l with h | h
  · rw [max_eq_left h]
    exact majorant_div_le hρ R l hR0 h
  · rw [max_eq_right h, one_mul]
    exact majorant_anti hρ hR0 (by rw [le_div_iff₀ hl]; nlinarith)

lemma isBigO_majorant_comp_div {l : ℝ} (hl : 0 < l) :
    (fun R => majorant ρ (R / l)) =O[atTop] majorant ρ := by
  refine IsBigO.of_bound (max l 1) ?_
  filter_upwards [eventually_ge_atTop (max 1 l)] with R hR
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRl : l ≤ R := le_trans (le_max_right _ _) hR
  have h1 : 1 ≤ R / l := by rw [le_div_iff₀ hl]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (majorant_pos hρ _ h1),
    abs_of_pos (majorant_pos hρ _ hR1)]
  exact majorant_comp_div_le hρ hl hR1

/-- If `f = O(r)` then `f(R/l) = O(r(R))`. -/
lemma IsBigO.majorant_comp_div {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : f =O[atTop] majorant ρ) : (fun R => f (R / l)) =O[atTop] majorant ρ := by
  have ht : Tendsto (fun R : ℝ => R / l) atTop atTop := tendsto_id.atTop_div_const hl
  exact (hf.comp_tendsto ht).trans (isBigO_majorant_comp_div hρ hl)

/-- **Lemma 15.13 (scaling).** If `Ψ(R) = l⁻² Φ(R/l)` (as for `Ψ = Φ_{lZ}`, `Φ = Φ_Z`), and `Φ`
converges at rate `r`, then so does `Ψ`.  (Applied to `1/l` it gives the converse.) -/
theorem convergesAtRate_scaling {Φ Ψ : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hΨ : ∀ R, Ψ R = l⁻¹ ^ 2 * Φ (R / l)) (hΦ : ConvergesAtRate Φ (majorant ρ)) :
    ConvergesAtRate Ψ (majorant ρ) := by
  obtain ⟨c, hc⟩ := hΦ
  refine ⟨l⁻¹ ^ 2 * c, ?_⟩
  have h := (IsBigO.majorant_comp_div hρ hl hc).const_mul_left (l⁻¹ ^ 2)
  refine h.congr_left fun R => ?_
  rw [hΨ]
  ring

/-- **Lemma 15.14, step "A contraction"**, in abstract form.  Suppose
`Ψ(R) = A Φ(R) + B Φ(R/p)` with `p > 1`, `A > 0`, `B ≥ 0` and `B p < A`, that `Ψ = d + O(r)`,
and that `Φ` is bounded on compact subsets of `(0, ∞)`.  Then `Φ = d/(A + B) + O(r)`. -/
theorem convergesAtRate_of_contraction {Φ Ψ : ℝ → ℝ} {p A B d : ℝ} (hp : 1 < p) (hA : 0 < A)
    (hB : 0 ≤ B) (hBA : B * p < A) (hid : ∀ R, 0 < R → Ψ R = A * Φ R + B * Φ (R / p))
    (hΨ : (fun R => Ψ R - d) =O[atTop] majorant ρ)
    (hbdd : ∀ a b : ℝ, 0 < a → ∃ S, ∀ R ∈ Icc a b, |Φ R| ≤ S) :
    (fun R => Φ R - d / (A + B)) =O[atTop] majorant ρ := by
  obtain ⟨c, hc⟩ : ∃ c, c = d / (A + B) := ⟨_, rfl⟩
  rw [← hc]
  have hAB : 0 < A + B := by linarith
  have hd : d = A * c + B * c := by rw [hc]; field_simp
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK⟩ := hΨ.bound
  rw [eventually_atTop] at hK
  obtain ⟨R1, hR1⟩ := hK
  obtain ⟨R0, hR0def⟩ : ∃ R0, R0 = max (max R1 p) 1 := ⟨_, rfl⟩
  have hR0p : p ≤ R0 := hR0def ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hR0R1 : R1 ≤ R0 := hR0def ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hR0pos : 0 < R0 := by linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = B * p / A := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθdef]; positivity
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one hA]; exact hBA
  obtain ⟨K', hK'def⟩ : ∃ K', K' = max K 0 / A := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK'def]; positivity
  -- the recursion `|Φ(R) - c| ≤ K' r(R) + θ p⁻¹ ... `
  have hrec : ∀ R, R0 ≤ R → |Φ R - c| ≤ K' * majorant ρ R + B / A * |Φ (R / p) - c| := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hR1' : 1 ≤ R := by linarith
    have hr := majorant_pos hρ R hR1'
    have h1 := hR1 R (le_trans hR0R1 hR)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, hid R hRpos, hd] at h1
    have h2 : A * (Φ R - c) = (A * Φ R + B * Φ (R / p) - (A * c + B * c)) - B * (Φ (R / p) - c) := by
      ring
    have h3 : A * |Φ R - c| ≤ K * majorant ρ R + B * |Φ (R / p) - c| := by
      have := abs_sub (A * Φ R + B * Φ (R / p) - (A * c + B * c)) (B * (Φ (R / p) - c))
      rw [← h2, abs_mul, abs_mul, abs_of_pos hA, abs_of_nonneg hB] at this
      linarith
    have h4 : K * majorant ρ R ≤ max K 0 * majorant ρ R :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
    rw [hK'def]
    have h5 : max K 0 / A * majorant ρ R + B / A * |Φ (R / p) - c| =
        (max K 0 * majorant ρ R + B * |Φ (R / p) - c|) / A := by ring
    rw [h5, le_div_iff₀ hA]
    linarith
  -- bound on `[R0/p, R0]`
  obtain ⟨S, hS⟩ := hbdd (R0 / p) R0 (by positivity)
  have hrR0 := majorant_pos hρ R0 (by linarith)
  obtain ⟨S', hS'def⟩ : ∃ S', S' = (max S 0 + |c|) / majorant ρ R0 := ⟨_, rfl⟩
  have hS'0 : 0 ≤ S' := by rw [hS'def]; positivity
  have hR0p1 : 1 ≤ R0 / p := by rw [le_div_iff₀ hp0]; linarith
  have hbase : ∀ R ∈ Icc (R0 / p) R0, |Φ R - c| ≤ S' * majorant ρ R := by
    intro R hR
    have h1 := hS R hR
    have h2 : |Φ R - c| ≤ max S 0 + |c| :=
      (abs_sub _ _).trans (add_le_add (h1.trans (le_max_left _ _)) le_rfl)
    have h3 : majorant ρ R0 ≤ majorant ρ R :=
      majorant_anti hρ (by linarith [hR.1]) hR.2
    have h4 : max S 0 + |c| = S' * majorant ρ R0 := by
      rw [hS'def, div_mul_cancel₀ _ hrR0.ne']
    rw [h4] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hS'0)
  obtain ⟨M, hMdef⟩ : ∃ M, M = K' / (1 - θ) + S' := ⟨_, rfl⟩
  have h1θ : 0 < 1 - θ := by linarith
  have hMS : S' ≤ M := by rw [hMdef]; linarith [div_nonneg hK'0 h1θ.le]
  have hMK : K' + θ * M ≤ M := by
    have h1 : K' = K' / (1 - θ) * (1 - θ) := (div_mul_cancel₀ _ h1θ.ne').symm
    rw [hMdef]
    nlinarith
  have hM0 : 0 ≤ M := le_trans hS'0 hMS
  -- induction on the number of steps down to `[R0/p, R0]`
  have hind : ∀ n : ℕ, ∀ R ∈ Icc (R0 / p) (R0 * p ^ n), |Φ R - c| ≤ M * majorant ρ R := by
    intro n
    induction n with
    | zero =>
      intro R hR
      rw [pow_zero, mul_one] at hR
      have hr := majorant_pos hρ R (le_trans hR0p1 hR.1)
      exact (hbase R hR).trans (mul_le_mul_of_nonneg_right hMS hr.le)
    | succ n ih =>
      intro R hR
      have hR1' : 1 ≤ R := le_trans hR0p1 hR.1
      have hr := majorant_pos hρ R hR1'
      rcases le_total R R0 with h | h
      · exact (hbase R ⟨hR.1, h⟩).trans (mul_le_mul_of_nonneg_right hMS hr.le)
      · have h1 := hrec R h
        have hmem : R / p ∈ Icc (R0 / p) (R0 * p ^ n) := by
          refine ⟨div_le_div_of_nonneg_right h hp0.le, ?_⟩
          rw [div_le_iff₀ hp0, mul_assoc, ← pow_succ]
          exact hR.2
        have h2 := ih (R / p) hmem
        have h3 : majorant ρ (R / p) ≤ p * majorant ρ R :=
          majorant_div_le hρ R p (by linarith) hp.le
        have h4 : B / A * |Φ (R / p) - c| ≤ θ * M * majorant ρ R := by
          have h5 : B / A * |Φ (R / p) - c| ≤ B / A * (M * (p * majorant ρ R)) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hM0))
              (by positivity)
          rw [hθdef]
          have h6 : B / A * (M * (p * majorant ρ R)) = B * p / A * M * majorant ρ R := by ring
          linarith
        have h7 : K' * majorant ρ R + θ * M * majorant ρ R ≤ M * majorant ρ R := by
          have := mul_le_mul_of_nonneg_right hMK hr.le
          linarith
        linarith
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop R0] with R hR
  have hR1' : 1 ≤ R := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (majorant_pos hρ R hR1')]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / R0) hp
  refine hind n R ⟨?_, ?_⟩
  · have : R0 / p ≤ R0 := div_le_self hR0pos.le hp.le
    linarith
  · rw [div_lt_iff₀ hR0pos] at hn
    linarith

/-- **Lemma 15.14, "Consequently".** Let `p ≥ 2` and `h ≥ 2` be integers and
`β = (p^{2h-1} - 1)/(p^{2h} - 1)`.  If finitely many functions `Φ_χ` all converge at rate `r`,
their average satisfies `𝔼_χ Φ_χ(R) = p β Φ(R) + ((1 - β)/p²) Φ(R/p)` for `R > 0`, and `Φ` is
bounded on compact subsets of `(0, ∞)`, then `Φ` converges at rate `r`. -/
theorem convergesAtRate_of_cyclic_average {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : ℝ → ℝ} {Φχ : ι → ℝ → ℝ} {p h : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h)
    (hid : ∀ R, 0 < R → (∑ χ, Φχ χ R) / Fintype.card ι =
      p * (((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) * Φ R +
        (1 - ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) / (p : ℝ) ^ 2 * Φ (R / p))
    (hχ : ∀ χ, ConvergesAtRate (Φχ χ) (majorant ρ))
    (hbdd : ∀ a b : ℝ, 0 < a → ∃ S, ∀ R ∈ Icc a b, |Φ R| ≤ S) :
    ConvergesAtRate Φ (majorant ρ) := by
  classical
  choose cχ hcχ using hχ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1) :=
    ⟨_, rfl⟩
  rw [← hβdef] at hid
  -- `1/(p+1) < β < 1`
  have hpow : (p : ℝ) ^ (2 * h) = p * (p : ℝ) ^ (2 * h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hq : (p : ℝ) < (p : ℝ) ^ (2 * h - 1) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ < (p : ℝ) ^ (2 * h - 1) := pow_lt_pow_right₀ hp1 (by omega)
  have hden : 0 < (p : ℝ) ^ (2 * h) - 1 := by rw [hpow]; nlinarith
  have hβ1 : β < 1 := by
    rw [hβdef, div_lt_one hden, hpow]
    nlinarith
  have hβlow : 1 < (p + 1) * β := by
    rw [hβdef, mul_div_assoc', lt_div_iff₀ hden, hpow]
    nlinarith
  have hβ0 : 0 < β := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hΨ : (fun R => (∑ χ, Φχ χ R) / Fintype.card ι - (∑ χ, cχ χ) / Fintype.card ι)
      =O[atTop] majorant ρ := by
    have h1 : (fun R => ∑ χ, (Φχ χ R - cχ χ)) =O[atTop] majorant ρ :=
      (IsBigO.sum (s := Finset.univ) fun χ _ => hcχ χ).congr_left fun R => by
        simp [Finset.sum_apply]
    have h2 := h1.const_mul_left (1 / (Fintype.card ι : ℝ))
    refine h2.congr_left fun R => ?_
    rw [Finset.sum_sub_distrib]
    ring
  refine ⟨_, convergesAtRate_of_contraction hρ (Ψ := fun R => (∑ χ, Φχ χ R) / Fintype.card ι)
    (p := p) (A := p * β) (B := (1 - β) / (p : ℝ) ^ 2) hp1 (by positivity)
    (div_nonneg (by linarith) (by positivity)) ?_ hid hΨ hbdd⟩
  -- `B p < A`, i.e. `(1 - β)/p < p β`
  have h1 : (1 - β) / (p : ℝ) ^ 2 * p = (1 - β) / p := by
    field_simp
  rw [h1, div_lt_iff₀ hp0]
  nlinarith

end

end RationalBilliards
