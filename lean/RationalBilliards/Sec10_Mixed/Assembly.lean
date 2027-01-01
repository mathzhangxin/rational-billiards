/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteAssembly

/-!
# Proposition 10.3: assembling the counting data of the mixed case

Proposition 10.3 ("The mixed case is excluded") from an abstract matching experiment of Section 10,
as Proposition 9.8 in `Sec09_Counting/DiscreteAssembly.lean`. The count of next messages for one
matrix and next
row bin (Section 10.5, "Two simultaneous successor estimates"): the next sign and unit logarithmic
bin of `α` take `O(1 + h)` values, because `e^{-h} ≪ |α₁/α| ≪ e^h` and the current bin is fixed
(`card_bins`, `card_le_of_bins`).
-/

open MeasureTheory Matrix

namespace RationalBilliards

namespace MixedAssembly

open DiscreteAssembly

/-! ### Sign and logarithmic bins of the coefficient `α` -/

/-- the sign and unit logarithmic bin of a real number ("Record the sign and unit logarithmic bin
of `α`") -/
noncomputable def sgnBin (x : ℝ) : ℤ × Bool := (⌊Real.log |x|⌋, decide (0 < x))

/-- if `|x| ≤ C e^h |a|` and `|a| ≤ C e^h |x|` with `a ≠ 0`, the logarithmic bin of `x` is within
`⌈log C⌉ + h` of that of `a` -/
theorem floor_log_mem {a x Cα : ℝ} {h : ℕ} (hCα : 1 ≤ Cα) (ha : a ≠ 0)
    (h1 : |x| ≤ Cα * Real.exp h * |a|) (h2 : |a| ≤ Cα * Real.exp h * |x|) :
    ⌊Real.log |x|⌋ ∈ Finset.Icc (⌊Real.log |a|⌋ - (⌈Real.log Cα⌉₊ + h : ℕ))
      (⌊Real.log |a|⌋ + (⌈Real.log Cα⌉₊ + h : ℕ)) := by
  have hapos : 0 < |a| := abs_pos.2 ha
  have hCpos : 0 < Cα := by linarith
  have hxpos : 0 < |x| := by
    by_contra hx
    have : |x| = 0 := le_antisymm (not_lt.1 hx) (abs_nonneg x)
    rw [this, mul_zero] at h2
    linarith
  have hc : Real.log Cα ≤ (⌈Real.log Cα⌉₊ : ℝ) := Nat.le_ceil _
  have hl1 : Real.log |x| ≤ Real.log Cα + h + Real.log |a| := by
    have := Real.log_le_log hxpos h1
    rwa [Real.log_mul (by positivity) hapos.ne', Real.log_mul hCpos.ne' (Real.exp_pos _).ne',
      Real.log_exp] at this
  have hl2 : Real.log |a| ≤ Real.log Cα + h + Real.log |x| := by
    have := Real.log_le_log hapos h2
    rwa [Real.log_mul (by positivity) hxpos.ne', Real.log_mul hCpos.ne' (Real.exp_pos _).ne',
      Real.log_exp] at this
  have hfa1 := Int.floor_le (Real.log |a|)
  have hfa2 := Int.lt_floor_add_one (Real.log |a|)
  rw [Finset.mem_Icc]
  constructor
  · apply Int.le_floor.2
    push_cast
    linarith
  · have : Real.log |x| < ((⌊Real.log |a|⌋ + (⌈Real.log Cα⌉₊ + h : ℕ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.lt_add_one_iff.1 (Int.floor_lt.2 this)

/-- the number of signs and bins in a window of `2c + 1` bins -/
theorem card_bins (k c : ℤ) (hc : 0 ≤ c) :
    ((Finset.Icc (k - c) (k + c) ×ˢ (Finset.univ : Finset Bool)).card : ℝ) =
      2 * (2 * c + 1) := by
  rw [Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
  have : k + c + 1 - (k - c) = 2 * c + 1 := by ring
  rw [this]
  have h0 : (0 : ℤ) ≤ 2 * c + 1 := by omega
  have := Int.toNat_of_nonneg h0
  push_cast
  rw [show ((2 * c + 1).toNat : ℝ) = ((2 * c + 1 : ℤ) : ℝ) by exact_mod_cast this]
  push_cast
  ring

/-- **The count of next messages for one matrix** (Section 10.5, "Two simultaneous successor
estimates").  `a i` is the coefficient `α` at the current visit, `x i = α₁` at the next one,
`nb i` the sign and bin of `α₁` recorded in the next message.  All current coefficients are in
one bin `k₀` (the current message records it); `e^{-h} ≪ |α₁/α| ≪ e^h` ("we have
`A p̂ ≡ (α₁/α) p̂₁` … `e^{-h} ≪ |α₁/α| ≪ e^h`"); and in each bin there are at most `C_cell`
elements ("This gives boundedly many successor graph cells per patch and logarithmic bin").
Then there are at most `C_cell (4 ⌈log C_α⌉ + 4)(1 + h)` elements: "There are `O(1+h)` choices
of sign and logarithmic bin." -/
theorem card_le_of_bins {ι : Type*} [DecidableEq ι] (S : Finset ι) (a x : ι → ℝ)
    (nb : ι → ℤ × Bool) (k₀ : ℤ) {Cα Ccell : ℝ} {h : ℕ} (hCα : 1 ≤ Cα) (hCcell : 0 ≤ Ccell)
    (hnb : ∀ i ∈ S, nb i = sgnBin (x i)) (hk₀ : ∀ i ∈ S, ⌊Real.log |a i|⌋ = k₀)
    (hratio : ∀ i ∈ S, a i ≠ 0 ∧ |x i| ≤ Cα * Real.exp h * |a i| ∧
      |a i| ≤ Cα * Real.exp h * |x i|)
    (hcell : ∀ U ⊆ S, (∀ i ∈ U, ∀ i' ∈ U, nb i = nb i') → (U.card : ℝ) ≤ Ccell) :
    (S.card : ℝ) ≤ Ccell * (4 * ⌈Real.log Cα⌉₊ + 4) * (1 + h) := by
  classical
  set c : ℤ := ((⌈Real.log Cα⌉₊ + h : ℕ) : ℤ) with hc
  set Bins := Finset.Icc (k₀ - c) (k₀ + c) ×ˢ (Finset.univ : Finset Bool) with hBins
  have hY : ∀ U ⊆ S, Set.InjOn nb U → (U.card : ℝ) ≤ 2 * (2 * c + 1) := by
    intro U hU hinj
    rw [← Finset.card_image_of_injOn hinj, ← card_bins k₀ c (by positivity)]
    refine Nat.cast_le.2 (Finset.card_le_card fun b hb => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    have hiS := hU hi
    obtain ⟨ha, h1, h2⟩ := hratio i hiS
    have hm := floor_log_mem hCα ha h1 h2
    rw [hk₀ i hiS] at hm
    rw [hnb i hiS, Finset.mem_product]
    exact ⟨hm, Finset.mem_univ _⟩
  have h1 := card_le_of_fibers S nb hCcell hcell hY
  refine h1.trans ?_
  have hc' : (c : ℝ) = (⌈Real.log Cα⌉₊ : ℝ) + h := by rw [hc]; push_cast; ring
  rw [hc']
  have hn : (0 : ℝ) ≤ ⌈Real.log Cα⌉₊ := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have : 2 * (2 * ((⌈Real.log Cα⌉₊ : ℝ) + h) + 1) ≤ (4 * ⌈Real.log Cα⌉₊ + 4) * (1 + h) := by
    nlinarith
  calc Ccell * (2 * (2 * ((⌈Real.log Cα⌉₊ : ℝ) + h) + 1))
      ≤ Ccell * ((4 * ⌈Real.log Cα⌉₊ + 4) * (1 + h)) := mul_le_mul_of_nonneg_left this hCcell
    _ = Ccell * (4 * ⌈Real.log Cα⌉₊ + 4) * (1 + h) := by ring

/-! ### The ordinary step with second-row bins -/

/-- the second-row bin recorded in a message: the bin of side `ρ_b` when the messages carry
second-row bins, and `0` otherwise -/
noncomputable def rowBinOf {d : ℕ} (binned : Bool) (ρb : ℝ) (v : Fin d → ℝ) : Fin d → ℤ :=
  if binned then bin ρb v else 0

/-- **The matrix and row-bin count of Section 10.5** ("Thus the number of matrix and next-row
pairs is at most `C e^{(D_*-Λ_ℓ+ε)h}`"): as `DiscreteAssembly.pack_card_le`, for a list of
candidates with distinct pairs of matrix and next row bin `bin ρ_b (e^h A y)` (Lemma 9.4 counts
"distinct pairs consisting of `A_i` and the next row bin"), through `MixedCase.mixed_matrix_count`
and Remark 9.5 (`jac_ref_plane_le`). -/
theorem pack_pair_card_le {d m : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (y : ι → Fin d → ℝ) {ρb a₀ C C₀ K lamJ γ h : ℝ}
    (hρb : 0 < ρb) (ha₀ : 0 < a₀) (ha₀' : 2 * a₀ < 1) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hK : 0 < K)
    (hinj : Set.InjOn (fun i => (A i, bin ρb ((Real.exp h • A i) *ᵥ y i))) S)
    (hlate : C * C₀ * Real.exp (-(2 * h)) ≤ a₀ / 2)
    (hdata : ∃ (Q : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ), Q.transpose * Q = 1 ∧
      (∀ i ∈ S, PackRow ρb C C₀ K lamJ γ h Q b (A i) (y i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, PackCont ρb a₀ h Q b (A i) (A j) (y i) (y j)) :
    (S.card : ℝ) ≤ 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ m * (2 ^ m * K) *
      Real.exp (((m : ℝ) - lamJ + γ) * h) := by
  obtain ⟨Q, b, hQ, hrow, hcont⟩ := hdata
  refine MixedCase.mixed_matrix_count S A y Q hQ b (K := 2 ^ m * K) (Λ := lamJ) (ε := γ) hρb ha₀
    ha₀' hC hC₀ (by positivity) ?_ (fun i hi => (hrow i hi).1) (fun i hi => (hrow i hi).2.1)
    (fun i hi => ?_) ?_ (fun i hi j hj => hcont i hi j hj)
  · intro i hi j hj hij e
    apply hij
    apply hinj hi hj
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    have hA : A i = A j := by
      have := congrArg (fun M => (Real.exp h)⁻¹ • M) e1
      simpa [smul_smul, inv_mul_cancel₀ (Real.exp_pos h).ne'] using this
    exact Prod.ext hA e2
  · -- "`‖L_i(p_i - y_i)‖ ≤ C C₀ ρ_b e^{-2h} ≤ a₀ ρ_b / 2`"
    obtain ⟨w, hw⟩ := (hrow i hi).2.2.2.1
    refine ⟨w, ((hrow i hi).2.2.1 _).trans ?_⟩
    have h0 : 0 ≤ C * Real.exp (2 * h) := mul_nonneg hC (Real.exp_pos _).le
    have h1 : 0 ≤ C₀ * ρb * Real.exp (-(4 * h)) := by positivity
    have e : C * Real.exp (2 * h) * (C₀ * ρb * Real.exp (-(4 * h))) =
        C * C₀ * Real.exp (-(2 * h)) * ρb := by
      have : Real.exp (2 * h) * Real.exp (-(4 * h)) = Real.exp (-(2 * h)) := by
        rw [← Real.exp_add]; ring_nf
      calc C * Real.exp (2 * h) * (C₀ * ρb * Real.exp (-(4 * h)))
          = C * C₀ * (Real.exp (2 * h) * Real.exp (-(4 * h))) * ρb := by ring
        _ = C * C₀ * Real.exp (-(2 * h)) * ρb := by rw [this]
    calc (C * Real.exp (2 * h)) ^ 2 * ((b + Q *ᵥ w - y i) ⬝ᵥ (b + Q *ᵥ w - y i))
        ≤ (C * Real.exp (2 * h)) ^ 2 * (C₀ * ρb * Real.exp (-(4 * h))) ^ 2 :=
          mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = (C * C₀ * Real.exp (-(2 * h)) * ρb) ^ 2 := by rw [← mul_pow, e]
      _ ≤ (a₀ * ρb / 2) ^ 2 := by
          have h2 : 0 ≤ C * C₀ * Real.exp (-(2 * h)) * ρb := by
            rw [← e]; exact mul_nonneg h0 h1
          refine pow_le_pow_left₀ h2 ?_ 2
          calc C * C₀ * Real.exp (-(2 * h)) * ρb ≤ a₀ / 2 * ρb :=
                mul_le_mul_of_nonneg_right hlate hρb.le
            _ = a₀ * ρb / 2 := by ring
  · intro i hi
    obtain ⟨Pi, Ni, G, an, bn, η, hPi, hPN, han, hbn, hη, hA, hAinv, hN, habη, hgr, hJ⟩ :=
      (hrow i hi).2.2.2.2
    have := jac_ref_plane_le (A i) Q Pi Ni G hQ hPi hPN han hbn hη hA hAinv hN habη hgr hJ
    calc Real.sqrt (gramDet (A i * Q)) ≤ 2 ^ m * (K * Real.exp ((-lamJ + γ) * h)) := this
      _ = 2 ^ m * K * Real.exp ((-lamJ + γ) * h) := by ring

/-! ### The matching experiment of the mixed case -/

/-- **The constants of the mixed experiment, fixed before the block length `h`.**  As
`DiscreteConstants`, except that the bin scale `ρ_b` is chosen with the experiment (`ρ_b = ε_h`
for `ℓ > 0`: "For `ℓ > 0` take `ρ_b = ε_h`"; the constant of Lemma 9.4 is "uniform in `ρ_b`"),
and the count of next messages per matrix and row bin is split into `C_α` (the constant in
`e^{-h} ≪ |α₁/α| ≪ e^h`) and `C_cell` (successor cells per matrix, row bin and logarithmic
bin).
`d`: dimension of the second-row space; `m`: dimension of the packing plane (`D_* = 3 + ℓ + s`
for `ℓ > 0`, `s + 1` for `ℓ = 0`); `B`, `q`: dimensional gap/initialization rate and degree;
`a₀, C, C₀`: packing constants of Lemma 9.4; `KJ`: constant in the Jacobian bound; `Cinc`:
incidence constant of Lemma 9.2; `Cgap`: gap constant. -/
structure MixedConstants where
  d : ℕ
  m : ℕ
  B : ℝ
  q : ℕ
  a₀ : ℝ
  C : ℝ
  C₀ : ℝ
  KJ : ℝ
  Cα : ℝ
  Ccell : ℝ
  Cinc : ℝ
  Cgap : ℝ
  hB : 0 ≤ B
  ha₀ : 0 < a₀
  ha₀' : 2 * a₀ < 1
  hC : 0 ≤ C
  hC₀ : 0 ≤ C₀
  hKJ : 0 < KJ
  hCα : 1 ≤ Cα
  hCcell : 0 ≤ Ccell
  hCinc : 0 < Cinc

/-- the constant of the count of next messages per matrix: `C_cell (4 ⌈log C_α⌉ + 4)` -/
noncomputable def MixedConstants.Crest (K : MixedConstants) : ℝ :=
  K.Ccell * (4 * ⌈Real.log K.Cα⌉₊ + 4)

/-- the constant of the matrix and row-bin count (`pack_pair_card_le`) -/
noncomputable def MixedConstants.Kpack (K : MixedConstants) : ℝ :=
  2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.m * (2 ^ K.m * K.KJ)

/-- **The matching experiment of the mixed case at block length `h`** (Section 10, with the
counting objects of Section 9), with as fields only (D) definitions of the objects, conclusions of
earlier statements in the form of the Lean theorems that prove them, and (G) geometric inputs.
Parameters: the constants `K`, the incidence rate `I` (`D_* + Λ_ℓ`), the Jacobian rate `lamJ` on
the planes `D̃ᵢ` (`Λ_ℓ` for `ℓ > 0`, `0` for `ℓ = 0`), the slack `γ`, the mass `p₀` of the terminal
event and the loss budget `bud`.  The fields are those of `DiscreteExperiment`, except that the
ordinary outcomes are grouped by pairs of matrix and next row bin (as in Lemma 9.4), the count of
next messages per pair is replaced by its two sources (`hratio`, `hcell`), and the bin scale `ρb`
is chosen here. -/
structure MixedExperiment (K : MixedConstants) (I lamJ γ p₀ bud : ℝ) (h : ℕ) where
  /-- (D) the sources (terminal samples with their backward trajectories, Definition 9.1(a)) -/
  X : Type
  [mX : MeasurableSpace X]
  /-- (D) the original terminal probability measure `ρ` -/
  ρ : Measure X
  [fin : IsFiniteMeasure ρ]
  /-- (D) the exact ergodic labels and their law: "All original ergodic labels `η` are retained
  exactly" -/
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  P : Measure Ξ
  hP : P Set.univ ≤ 1
  /-- (D) the conditional source measures given the label, `ρ = ∫ ρc ζ dP` -/
  ρc : Ξ → Measure X
  hρc : AEMeasurable ρc P
  hρ : ρ = P.bind ρc
  /-- (D) the sources carrying the label `ζ` -/
  Lab : Ξ → Set X
  hLab : ∀ ζ, ∀ᵐ ω ∂(ρc ζ), ω ∈ Lab ζ
  /-- (D) the terminal event of positive mass `p₀` -/
  E : Set X
  hE : MeasurableSet E
  hpE : (ρ E).toReal = p₀
  /-- (D) the success indicators: retention probability times `q_j^suc` (at the parameter `N`) -/
  s : ℕ → ℕ → X → ℝ
  hs : ∀ N j, Measurable (s N j)
  hs01 : ∀ N j ω, s N j ω ∈ Set.Icc (0 : ℝ) 1
  /-- (D) the retained visits ("We work at late retained hits, where `|α|` is arbitrarily
  small") -/
  Ret : ℕ → ℕ → Set X
  hRet : ∀ N j, MeasurableSet (Ret N j)
  hsRet : ∀ N j ω, 0 < s N j ω → ω ∈ Ret N j
  /-- (D) messages ("The matching rule": sign and bin of `α`, the plane `D̄` at mesh `≍ c d |α|`,
  the `Q'` graph at mesh `c_r d`, for `ℓ > 0` a second-row bin of side `ε_h`), outcomes and the
  countable group of transport matrices -/
  Msg : Type
  O : Type
  [cO : Countable O]
  [mO : MeasurableSpace O]
  [sO : MeasurableSingletonClass O]
  𝒯 : Type
  [cT : Countable 𝒯]
  [mT : MeasurableSpace 𝒯]
  [sT : MeasurableSingletonClass 𝒯]
  [mulT : Mul 𝒯]
  msg : ℕ → ℕ → X → Msg
  out : ℕ → ℕ → ℕ → X → O
  init : ℕ → ℕ → X → O
  msgOf : O → Msg
  mat : O → 𝒯
  retMat : ℕ → X → 𝒯
  hout : ∀ N j j', Measurable (out N j j')
  hinit : ∀ N j, Measurable (init N j)
  hretm : ∀ j, Measurable (retMat j)
  /-- (D) the outcome records the next message -/
  hmsg_out : ∀ N j j', ∀ ω ∈ Ret N j ∩ Ret N j', msg N j' ω = msgOf (out N j j' ω)
  hmsg_init : ∀ N j, ∀ ω ∈ Ret N j, msg N j ω = msgOf (init N j ω)
  /-- (D) the initialization specifies the first return matrix -/
  hret_init : ∀ N j, ∀ ω ∈ Ret N j, retMat j ω = mat (init N j ω)
  /-- (G) matrix composition fixes the last return matrix -/
  hret_out : ∀ N j j', ∀ ω ∈ Ret N j ∩ Ret N j', retMat j' ω = retMat j ω * mat (out N j j' ω)
  /-- (D) the partner labels, the kernel of a message at a fixed label ("Resample from the
  unweighted outer labels in these cells.  The kernel depends on the labels only"; "a single
  kernel suffices at each index") and the success sets -/
  Pt : Type
  [mPt : MeasurableSpace Pt]
  κ : ℕ → Ξ → ℕ → Msg → Measure Pt
  [κfin : ∀ N ζ j m, IsFiniteMeasure (κ N ζ j m)]
  hκ : ∀ N ζ j m, κ N ζ j m Set.univ ≤ 1
  Suc : ℕ → ℕ → X → Set Pt
  hSuc : ∀ N j ω, MeasurableSet (Suc N j ω)
  /-- (D) `s ≤ q_j^suc` computed with the kernel of the candidate's message -/
  hs_le : ∀ N ζ j, ∀ ω ∈ Lab ζ, ENNReal.ofReal (s N j ω) ≤ κ N ζ j (msg N j ω) (Suc N j ω)
  /-- **Lemma 9.2** (`incidence_ae`) + (G) the frame determinant of Section 10.5: "On compact
  endpoint patches the volume of `T` on `D̃` is comparable to its volume on `Ê_ℓ` … Thus the
  incidence exponent is `D_* + Λ_ℓ`, by the first-row section Jacobian (9.x), with `Λ_0 = 0`." -/
  hinc : ∀ N, ∀ᵐ ζ ∂P, ∀ (T : 𝒯) (j : ℕ),
    ρc ζ (Ret N j ∩ retMat j ⁻¹' {T}) ≤ ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j)))
  /-- +(G) **gaps**: "use the gap estimate of Section 9.3" (Lemma 9.4 with `R = V` and the
  plane-cell counts of "Gaps and parameters") -/
  hgapc : ∀ N ζ j l m, h < l →
    {o | ∃ ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + l), msg N j ω = m ∧ out N j (j + l) ω = o}.encard ≤
      ENNReal.ofReal (K.Cgap * (1 + l) ^ K.q * Real.exp (K.B * l))
  /-- +(G) **initialization** ("The necessary late starting time affects only initialization and
  discarded visits"; "For initialization at index `l` the corresponding bound is
  `C_* (1+l)^q e^{Bl}`") -/
  Cinit : ℝ
  hinitc : ∀ N ζ l,
    {o | ∃ ω ∈ Lab ζ ∩ Ret N l, init N l ω = o}.encard ≤
      ENNReal.ofReal (Cinit * (1 + l) ^ K.q * Real.exp (K.B * l))
  /-- (D) the block matrix of an outcome and the second row at a visit -/
  A : O → Matrix (Fin K.d) (Fin K.d) ℝ
  y : ℕ → ℕ → X → Fin K.d → ℝ
  /-- (D) the coefficient `α` at a visit: "write the flat transport of `v̂_Y` as `α p̂` modulo
  `Ê_ℓ`" -/
  alpha : ℕ → X → ℝ
  /-- (D) the sign and logarithmic bin of `α` recorded in a message: "Record the sign and unit
  logarithmic bin of `α`" -/
  msgBin : Msg → ℤ × Bool
  hmsgBin : ∀ N j, ∀ ω ∈ Ret N j, msgBin (msg N j ω) = sgnBin (alpha j ω)
  /-- (G) "Since `A` fixes `z₀` and carries the actual mixed vector to its next representative
  modulo `Ê_{ℓ,1}`, we have `A p̂ ≡ (α₁/α) p̂₁`, `e^{-h} ≪ |α₁/α| ≪ e^h`.  For the
  inequalities, take the absolute quotient by `E_ℓ` at the two ends, and use bounded frames and
  both compact norm bounds."  (`α` is "finite and nonzero".) -/
  hratio : ∀ N j, ∀ ω ∈ Ret N j ∩ Ret N (j + h), alpha j ω ≠ 0 ∧
    |alpha (j + h) ω| ≤ K.Cα * Real.exp h * |alpha j ω| ∧
    |alpha j ω| ≤ K.Cα * Real.exp h * |alpha (j + h) ω|
  /-- (D) the bin scale of the row packing: "For `ℓ > 0` take `ρ_b = ε_h`"; "For `ℓ = 0` use
  `ρ_b = 1`" -/
  ρb : ℝ
  hρb : 0 < ρb
  /-- (D) whether the messages carry a second-row bin: "For `ℓ > 0` include a full second-row bin
  of side `ε_h` in the kernel and in the count.  For `ℓ = 0` use no such bin in the kernel." -/
  binned : Bool
  /-- (D) the second-row bin recorded in a message (`0` when there is none) -/
  rowBin : Msg → (Fin K.d → ℤ)
  /-- (D) the next message records the bin of side `ρ_b` of the next row `e^h A y` (the next row
  of a candidate is `L_i y_i`, `L_i = e^h A_i`, as in the proof of Lemma 9.4: "Their next rows lie
  in the ball of radius `a₀ ρ_b` about `e^h A z`") -/
  hrowBin : ∀ N j, ∀ ω ∈ Ret N j ∩ Ret N (j + h), rowBin (msgOf (out N j (j + h) ω)) =
    rowBinOf binned ρb ((Real.exp h • A (out N j (j + h) ω)) *ᵥ y N j ω)
  /-- (Lemma 9.6 through the two successor gap estimates `MixedCase.mixed_successor_gap_proj`,
  `MixedCase.mixed_successor_gap_full`) + (G: Lipschitz graph coordinates, mesh cells) **successor
  cells per matrix, next row bin and bin of `α`**: for a fixed partner, a fixed block matrix, a
  fixed next second-row bin and a fixed next sign and bin of `α`, boundedly many candidates with
  distinct outcomes: "The graph into `Q'` depends Lipschitz continuously on the full plane on these
  patches … Both partner images are fixed for this matrix, even though the projected inputs used to
  produce terminal partners may vary.  This gives boundedly many successor graph cells per patch
  and logarithmic bin." -/
  hcell : ∀ N ζ j m (S : Finset X),
    (∀ ω ∈ S, ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + h) ∧ msg N j ω = m) →
    Set.InjOn (out N j (j + h)) S →
    (∀ ω ∈ S, ∀ ω' ∈ S, (A (out N j (j + h) ω), rowBin (msgOf (out N j (j + h) ω))) =
      (A (out N j (j + h) ω'), rowBin (msgOf (out N j (j + h) ω')))) →
    (∀ ω ∈ S, ∀ ω' ∈ S,
      msgBin (msgOf (out N j (j + h) ω)) = msgBin (msgOf (out N j (j + h) ω'))) →
    ∀ᵐ a ∂(κ N ζ j m), (∀ ω ∈ S, a ∈ Suc N j ω) → (S.card : ℝ) ≤ K.Ccell
  /-- (G) + (Lemma 10.2, the mixed forecast, through success) **the row-packing inputs** for a
  finite list of candidates with distinct pairs of matrix and next row bin, all successful with one
  partner (Section 10.5, "Matrices and rows"; Lemma 9.4 counts "distinct pairs consisting of `A_i`
  and the next row bin"): for `ℓ > 0`, "take `ρ_b = ε_h` and one successful source as reference,
  with `b = y_0` and `R = D̃_0`.  The two meshes give a gap `O(r_j + t_j)` to `R` … restrict to
  visits with `r_j + t_j ≤ ε_h e^{-4h}`.  The distance and radius assumptions of Lemma 9.4 follow,
  since `y_i ∈ D̃_i` and all the rows are in one bin.  The same frame determinant … gives
  `Jac(A_i|_{D̃_i}) ≪ e^{(-Λ_ℓ+ε)h}` on good blocks … Changing the reference plane as in Remark 9.5
  costs a bounded factor"; for `ℓ = 0`, "use `ρ_b = 1`, `b = y'` and `R = S + ℝz₀` … Use the row
  prediction (10.5) at tolerance `e^{-12h}` and `J = 1`" -/
  hpack : ∀ N ζ j m (S : Finset X),
    (∀ ω ∈ S, ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + h) ∧ msg N j ω = m) →
    Set.InjOn (fun ω => (A (out N j (j + h) ω), rowBin (msgOf (out N j (j + h) ω)))) S →
    ∀ᵐ a ∂(κ N ζ j m), (∀ ω ∈ S, a ∈ Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (∀ ω ∈ S, PackRow ρb K.C K.C₀ K.KJ lamJ γ h Q b (A (out N j (j + h) ω))
          (y N j ω)) ∧
        ∀ ω ∈ S, ∀ ω' ∈ S, PackCont ρb K.a₀ h Q b (A (out N j (j + h) ω))
          (A (out N j (j + h) ω')) (y N j ω) (y N j ω')
  /-- (Lemmas 10.1, 10.2 and the Section 8 estimates) + (G: compact restrictions) **the averaged
  loss**: "For every `τ > 0` the tests (10.x), and for `ℓ = 0` also (10.x), hold outside
  arbitrarily small averaged loss" -/
  hbudget : ∃ᶠ N : ℕ in Filter.atTop, meanLossN ρ E s N < bud

attribute [instance] MixedExperiment.mX MixedExperiment.fin MixedExperiment.mΞ
  MixedExperiment.cO MixedExperiment.mO MixedExperiment.sO MixedExperiment.cT
  MixedExperiment.mT MixedExperiment.sT MixedExperiment.mulT MixedExperiment.mPt
  MixedExperiment.κfin

namespace MixedExperiment

open Classical

variable {K : MixedConstants} {I lamJ γ p₀ bud : ℝ} {h : ℕ}
  (Z : MixedExperiment K I lamJ γ p₀ bud h)

/-- the candidates at a visit `j` with message `m` at the label `ζ`, retained at `j` and `j + h` -/
def CandSet (N : ℕ) (ζ : Z.Ξ) (j : ℕ) (m : Z.Msg) : Set Z.X :=
  {ω | ω ∈ Z.Lab ζ ∩ Z.Ret N j ∩ Z.Ret N (j + h) ∧ Z.msg N j ω = m}

/-- the weight `d_o` of an ordinary edge: "let `d_o` be the supremum of `q_j^suc` over its
candidates" (at a fixed label and message) -/
noncomputable def dOrd (N : ℕ) (ζ : Z.Ξ) (j : ℕ) (m : Z.Msg) (o : Z.O) : ENNReal :=
  ⨆ c : {ω // ω ∈ Z.CandSet N ζ j m ∧ Z.out N j (j + h) ω = o}, Z.κ N ζ j m (Z.Suc N j c.1)

/-- the realized outcomes across a gap -/
def GapSet (N : ℕ) (ζ : Z.Ξ) (j l : ℕ) (m : Z.Msg) : Set Z.O :=
  {o | ∃ ω ∈ Z.Lab ζ ∩ Z.Ret N j ∩ Z.Ret N (j + l), Z.msg N j ω = m ∧ Z.out N j (j + l) ω = o}

/-- the realized initializations -/
def InitSet (N : ℕ) (ζ : Z.Ξ) (l : ℕ) : Set Z.O :=
  {o | ∃ ω ∈ Z.Lab ζ ∩ Z.Ret N l, Z.init N l ω = o}

/-- the pair (block matrix, next row bin) of an outcome -/
def pairOf (o : Z.O) : Matrix (Fin K.d) (Fin K.d) ℝ × (Fin K.d → ℤ) := (Z.A o, Z.rowBin (Z.msgOf o))

/-- **The count of next messages per pair of matrix and next row bin, derived** (Section 10.5):
for a fixed partner, a fixed block matrix and a fixed next row bin, at most
`C_cell (4 ⌈log C_α⌉ + 4)(1 + h)` candidates with distinct outcomes: "This gives boundedly many
successor graph cells per patch and logarithmic bin.  There are `O(1+h)` choices of sign and
logarithmic bin." -/
theorem rest_le (N : ℕ) (ζ : Z.Ξ) (j : ℕ) (m : Z.Msg) (S : Finset Z.X)
    (hS : ∀ ω ∈ S, ω ∈ Z.CandSet N ζ j m)
    (hinj : Set.InjOn (Z.out N j (j + h)) S)
    (hA : ∀ ω ∈ S, ∀ ω' ∈ S, Z.pairOf (Z.out N j (j + h) ω) = Z.pairOf (Z.out N j (j + h) ω')) :
    ∀ᵐ a ∂(Z.κ N ζ j m), (∀ ω ∈ S, a ∈ Z.Suc N j ω) →
      (S.card : ℝ) ≤ K.Crest * (1 + h) := by
  set nb : Z.X → ℤ × Bool := fun ω => Z.msgBin (Z.msgOf (Z.out N j (j + h) ω)) with hnb
  have hae : ∀ᵐ a ∂(Z.κ N ζ j m), ∀ U ∈ S.powerset,
      (∀ ω ∈ U, ∀ ω' ∈ U, nb ω = nb ω') → (∀ ω ∈ U, a ∈ Z.Suc N j ω) →
        (U.card : ℝ) ≤ K.Ccell := by
    rw [Filter.eventually_all_finset]
    intro U hU
    have hUS := Finset.mem_powerset.1 hU
    by_cases hc : ∀ ω ∈ U, ∀ ω' ∈ U, nb ω = nb ω'
    · exact (Z.hcell N ζ j m U (fun ω hω => hS ω (hUS hω)) (hinj.mono (by exact_mod_cast hUS))
        (fun ω hω ω' hω' => hA ω (hUS hω) ω' (hUS hω')) hc).mono fun a ha _ hs => ha hs
    · exact Filter.Eventually.of_forall fun a h' => absurd h' hc
  filter_upwards [hae] with a ha hsuc
  have hret : ∀ ω ∈ S, ω ∈ Z.Ret N j ∩ Z.Ret N (j + h) := fun ω hω =>
    ⟨(hS ω hω).1.1.2, (hS ω hω).1.2⟩
  refine card_le_of_bins S (Z.alpha j) (Z.alpha (j + h)) nb (Z.msgBin m).1 K.hCα K.hCcell
    (fun ω hω => ?_) (fun ω hω => ?_) (fun ω hω => Z.hratio N j ω (hret ω hω))
    (fun U hU hc => ha U (Finset.mem_powerset.2 hU) hc fun ω hω => hsuc ω (hU hω)) |>.trans ?_
  · simp only [hnb]
    rw [← Z.hmsg_out N j (j + h) ω (hret ω hω)]
    exact Z.hmsgBin N (j + h) ω (hret ω hω).2
  · rw [← (hS ω hω).2, Z.hmsgBin N j ω (hret ω hω).1]
    rfl
  · unfold MixedConstants.Crest
    exact le_rfl

/-- **the ordinary successor count** (Lemma 9.3, `ordinary_tsum_le`, with the outcomes grouped by
the pair of matrix and next row bin: the matrix and row-bin count `pack_pair_card_le` and the
derived count `rest_le` of next messages per pair): "Apply Lemma 9.3 to the common label
distribution" -/
theorem tsum_dOrd_le (hlate : K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2) (N : ℕ)
    (ζ : Z.Ξ) (j : ℕ) (m : Z.Msg) :
    ∑' o, Z.dOrd N ζ j m o ≤ ENNReal.ofReal (K.Crest * (1 + h) *
      (K.Kpack * Real.exp (((K.m : ℝ) - lamJ + γ) * h))) := by
  have hCrest : 0 ≤ K.Crest := by unfold MixedConstants.Crest; have := K.hCcell; positivity
  have hKpack : 0 ≤ K.Kpack := by
    have h1 : 0 ≤ 2 * (K.C₀ + K.C * K.a₀) / K.a₀ :=
      div_nonneg (mul_nonneg zero_le_two (add_nonneg K.hC₀ (mul_nonneg K.hC K.ha₀.le)))
        K.ha₀.le
    unfold MixedConstants.Kpack
    have := K.hKJ
    positivity
  refine ordinary_tsum_le (Z.κ N ζ j m) (Z.hκ N ζ j m) (Z.CandSet N ζ j m) (Z.out N j (j + h))
    (Z.Suc N j) (Z.hSuc N j) Z.pairOf (by positivity)
    (mul_nonneg hKpack (Real.exp_pos _).le) (fun S hS hinj hc => ?_) fun S hS hinj => ?_
  · exact Z.rest_le N ζ j m S hS hinj hc
  · filter_upwards [Z.hpack N ζ j m S hS hinj] with a ha hsuc
    have hinj' : Set.InjOn (fun ω => (Z.A (Z.out N j (j + h) ω),
        bin Z.ρb ((Real.exp h • Z.A (Z.out N j (j + h) ω)) *ᵥ Z.y N j ω))) S := by
      intro ω hω ω' hω' e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      refine hinj hω hω' ?_
      have hr : ∀ ω ∈ S, ω ∈ Z.Ret N j ∩ Z.Ret N (j + h) := fun ω hω =>
        ⟨(hS ω hω).1.1.2, (hS ω hω).1.2⟩
      simp only [pairOf, Z.hrowBin N j ω (hr ω hω), Z.hrowBin N j ω' (hr ω' hω'), rowBinOf]
      rw [e1] at e2 ⊢
      rw [e2]
    have := pack_pair_card_le (m := K.m) S (fun ω => Z.A (Z.out N j (j + h) ω)) (Z.y N j)
      (h := (h : ℝ)) Z.hρb K.ha₀ K.ha₀' K.hC K.hC₀ K.hKJ hinj' hlate (ha hsuc)
    unfold MixedConstants.Kpack
    exact this

/-- the histories of a pattern: at the `t`-th one, the outcome reaching it (the initialization
for `t = 0`) and the return matrix there ("Partition the positive integrand by the histories of
messages and intervening matrices at the ones, including the initial matrix") -/
noncomputable def hist (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ω : Z.X) (t : Fin (ones σ).card) :
    Z.O × Z.𝒯 :=
  (if (t : ℕ) = 0 then Z.init N (oneSite σ r h t) ω
    else Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω, Z.retMat (oneSite σ r h t) ω)

/-- the edge weights at the label `ζ`: the realized initializations (unit weights), the
weights `d_o` on ordinary edges, the realized outcomes across gaps (unit weights); a weight is
zero unless the matrix entry is the composition of the previous one with the outcome's matrix -/
noncomputable def Dw (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) (t : Fin (ones σ).card)
    (pre : Fin t → Z.O × Z.𝒯) (p : Z.O × Z.𝒯) : ENNReal :=
  if ht : (t : ℕ) = 0 then
    (if p.2 = Z.mat p.1 then (Z.InitSet N ζ (oneSite σ r h t)).indicator 1 p.1 else 0)
  else
    if p.2 = (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).2 * Z.mat p.1 then
      (if stepLen r h σ t = h then
        Z.dOrd N ζ (oneSite σ r h (prv t))
          (Z.msgOf (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).1) p.1
      else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
          (Z.msgOf (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).1)).indicator 1 p.1)
    else 0

private lemma tsum_fst {α β : Type*} (g : α → β) (v : α → ENNReal) :
    ∑' p : α × β, (if p.2 = g p.1 then v p.1 else 0) = ∑' a, v a := by
  rw [tsum_prod']
  exact tsum_congr fun a => tsum_ite_eq (g a) (fun _ => v a)

private lemma tsum_indicator_one {α : Type*} (S : Set α) :
    ∑' a, S.indicator (1 : α → ENNReal) a = S.encard := by
  rw [← tsum_subtype S (1 : α → ENNReal)]
  exact ENNReal.tsum_set_one S

/-- the gap and initialization rate `β = B + q + γ` -/
noncomputable def βr : ℝ := K.B + K.q + γ

/-- the step bounds of Lemma 9.7 (ii)–(iii) in the form of `stepBound` -/
noncomputable def Minit (Ci : ℝ) (l : ℕ) : ENNReal :=
  ENNReal.ofReal (max 1 Ci * Real.exp (βr (K := K) (γ := γ) * l))

noncomputable def Mgap (l : ℕ) : ENNReal := ENNReal.ofReal (Real.exp (βr (K := K) (γ := γ) * l))

noncomputable def Mord : ENNReal :=
  ENNReal.ofReal (K.Crest * (1 + h) * (K.Kpack * Real.exp (((K.m : ℝ) - lamJ + γ) * h)))

/-- **the outgoing weights at each node sum to at most the step bound**: "At each node, restricting
to the given prefix only removes candidates.  Outgoing weights sum to at most the ordinary bound,
or the gap bound with unit weights.  Initialization has the stated separate cost." -/
theorem tsum_Dw_le (hh : 0 < h) (hγ : 0 ≤ γ) (hgapC : K.Cgap ≤ Real.exp (γ * h))
    (hlate : K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2)
    (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) (t : Fin (ones σ).card)
    (pre : Fin t → Z.O × Z.𝒯) :
    ∑' p, Z.Dw N r σ ζ t pre p ≤
      stepBound r h σ (Minit (K := K) (γ := γ) Z.Cinit) (Mgap (K := K) (γ := γ))
        (Mord (K := K) (lamJ := lamJ) (γ := γ) (h := h)) t := by
  by_cases ht : (t : ℕ) = 0
  · have e : ∑' p, Z.Dw N r σ ζ t pre p =
        ∑' o, (Z.InitSet N ζ (oneSite σ r h t)).indicator (1 : Z.O → ENNReal) o := by
      unfold Dw
      simp only [ht, ↓reduceDIte]
      exact tsum_fst Z.mat _
    rw [e, tsum_indicator_one]
    simp only [stepBound, ht, ↓reduceIte, stepLen_zero σ ht]
    refine (Z.hinitc N ζ (oneSite σ r h t)).trans (ENNReal.ofReal_le_ofReal ?_)
    set l : ℝ := ((oneSite σ r h t : ℕ) : ℝ)
    have hl : 0 ≤ l := Nat.cast_nonneg _
    have h1 := count_rate_le (c := 1) (B := K.B) (γ := γ) K.q hl
      (by rw [Real.one_le_exp_iff]; positivity)
    have h2 : Z.Cinit * (1 + l) ^ K.q * Real.exp (K.B * l) ≤
        max 1 Z.Cinit * ((1 + l) ^ K.q * Real.exp (K.B * l)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _)))
    unfold βr
    simpa using h1
  · obtain ⟨q, hq⟩ : ∃ q, q = pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩ :=
      ⟨_, rfl⟩
    have e1 : ∀ p, Z.Dw N r σ ζ t pre p = if p.2 = q.2 * Z.mat p.1 then
        (if stepLen r h σ t = h then
          Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msgOf q.1) p.1
          else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
            (Z.msgOf q.1)).indicator 1 p.1) else 0 := by
      intro p
      rw [Dw]
      simp only [ht, ↓reduceDIte]
      rw [← hq]
    have e : ∑' p, Z.Dw N r σ ζ t pre p =
        ∑' o, (if stepLen r h σ t = h then
          Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msgOf q.1) o
          else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
            (Z.msgOf q.1)).indicator 1 o) := by
      rw [tsum_congr e1]
      exact tsum_fst (fun o => q.2 * Z.mat o) (fun o => if stepLen r h σ t = h then
          Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msgOf q.1) o
          else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
            (Z.msgOf q.1)).indicator 1 o)
    rw [e]
    by_cases hs : stepLen r h σ t = h
    · simp only [hs, ↓reduceIte, stepBound, ht]
      exact Z.tsum_dOrd_le hlate N ζ _ _
    · simp only [hs, ↓reduceIte, stepBound, ht]
      rw [tsum_indicator_one]
      have hlt := lt_stepLen σ hh ht hs
      refine (Z.hgapc N ζ _ _ _ hlt).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold βr
      refine count_rate_le K.q (Nat.cast_nonneg _) (hgapC.trans (Real.exp_le_exp.2 ?_))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hγ

/-- the set where all ones of the pattern are retained visits -/
def Gset (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) : Set Z.X :=
  ⋂ t : Fin (ones σ).card, Z.Ret N (oneSite σ r h t)

lemma measurableSet_Gset (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) :
    MeasurableSet (Z.Gset N r σ) :=
  MeasurableSet.iInter fun _ => Z.hRet N _

lemma measurable_hist (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) :
    Measurable (fun ω => Z.hist N r σ ω) := by
  refine measurable_pi_iff.2 fun t => ?_
  by_cases ht : (t : ℕ) = 0
  · simp only [hist, ht, ↓reduceIte]
    exact (Z.hinit N _).prodMk (Z.hretm _)
  · simp only [hist, ht, ↓reduceIte]
    exact (Z.hout N _ _).prodMk (Z.hretm _)

/-- the weight of the realized edge, for a step other than the initialization -/
lemma Dw_hist_succ (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) {ω : Z.X}
    (hG : ω ∈ Z.Gset N r σ) {t : Fin (ones σ).card} (ht : (t : ℕ) ≠ 0) :
    Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) =
      if stepLen r h σ t = h then
        Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msg N (oneSite σ r h (prv t)) ω)
          (Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω)
      else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
          (Z.msg N (oneSite σ r h (prv t)) ω)).indicator 1
          (Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω) := by
  have hG' : ∀ u, ω ∈ Z.Ret N (oneSite σ r h u) := Set.mem_iInter.1 hG
  obtain ⟨q, hq⟩ : ∃ q, q = Z.hist N r σ ω (prv t) := ⟨_, rfl⟩
  have hq2 : q.2 = Z.retMat (oneSite σ r h (prv t)) ω := by rw [hq]; rfl
  have hq1 : Z.msgOf q.1 = Z.msg N (oneSite σ r h (prv t)) ω := by
    rw [hq]
    by_cases h0 : ((prv t : Fin (ones σ).card) : ℕ) = 0
    · simp only [hist, h0, ↓reduceIte]
      exact (Z.hmsg_init N _ ω (hG' _)).symm
    · simp only [hist, h0, ↓reduceIte]
      exact (Z.hmsg_out N _ _ ω ⟨hG' _, hG' _⟩).symm
  have hcons : (Z.hist N r σ ω t).2 = q.2 * Z.mat (Z.hist N r σ ω t).1 := by
    rw [hq2]
    simp only [hist, ht, ↓reduceIte]
    exact Z.hret_out N _ _ ω ⟨hG' _, hG' _⟩
  have hpre : Z.hist N r σ ω ⟨(t : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ = q := by
    rw [hq]; rfl
  have hfst : (Z.hist N r σ ω t).1 = Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω := by
    simp only [hist, ht, ↓reduceIte]
  rw [Dw]
  simp only [ht, ↓reduceDIte]
  rw [hpre]
  simp only [hcons, ↓reduceIte]
  rw [hq1, hfst]

/-- the weight of the realized initialization -/
lemma Dw_hist_zero (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) {ω : Z.X}
    (hG : ω ∈ Z.Gset N r σ) {t : Fin (ones σ).card} (ht : (t : ℕ) = 0) :
    Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) =
      (Z.InitSet N ζ (oneSite σ r h t)).indicator 1 (Z.init N (oneSite σ r h t) ω) := by
  have hG' : ∀ u, ω ∈ Z.Ret N (oneSite σ r h u) := Set.mem_iInter.1 hG
  have hfst : (Z.hist N r σ ω t).1 = Z.init N (oneSite σ r h t) ω := by
    simp only [hist, ht, ↓reduceIte]
  have hcons : (Z.hist N r σ ω t).2 = Z.mat (Z.hist N r σ ω t).1 := by
    rw [hfst]
    exact Z.hret_init N _ ω (hG' t)
  rw [Dw]
  simp only [ht, ↓reduceDIte]
  simp only [hcons, ↓reduceIte]
  rw [hfst]

/-- **the integrand is dominated by the product of the edge weights along the history** ("For
every ordinary edge in such a history, bound the factor at its starting site by the
corresponding `d_o`.  All other factors are at most one.  Each site is used at most once.  The
product of edge weights therefore bounds the integrand along the history."), and it vanishes
off the set where all the ones are retained -/
theorem integrand_le_weights (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) :
    ∀ᵐ ω ∂(Z.ρc ζ), ω ∈ Z.E →
      ENNReal.ofReal (∏ i, (if σ i then Z.s N (r + i * h) ω else 1 - Z.s N (r + i * h) ω)) ≤
        (Z.Gset N r σ).indicator (fun ω => ∏ t, Z.Dw N r σ ζ t
          (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t)) ω := by
  filter_upwards [Z.hLab ζ] with ω hω _
  by_cases hG : ω ∈ Z.Gset N r σ
  · rw [Set.indicator_of_mem hG]
    have hG' : ∀ u, ω ∈ Z.Ret N (oneSite σ r h u) := Set.mem_iInter.1 hG
    set T := Finset.univ.filter fun t : Fin (ones σ).card => (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h
      with hT
    have h1 := integrand_le_prod_starts σ (fun i : Fin L => Z.s N (r + i * h) ω)
      (fun i => Z.hs01 N _ ω) T fun t ht => (Finset.mem_filter.1 ht).2.1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun t _ => (Z.hs01 N _ ω).1]
    -- the ordinary edges
    have hord : ∀ t ∈ T, ENNReal.ofReal (Z.s N (r + (onePos σ (prv t) : ℕ) * h) ω) ≤
        Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) := by
      intro t htT
      obtain ⟨ht0, hts⟩ := (Finset.mem_filter.1 htT).2
      rw [Z.Dw_hist_succ N r σ ζ hG ht0]
      simp only [hts, ↓reduceIte]
      have hsite := oneSite_eq_add σ (r := r) (h := h) ht0
      rw [hts] at hsite
      have hcand : ω ∈ Z.CandSet N ζ (oneSite σ r h (prv t))
          (Z.msg N (oneSite σ r h (prv t)) ω) ∧
          Z.out N (oneSite σ r h (prv t)) (oneSite σ r h (prv t) + h) ω =
            Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω := by
        refine ⟨⟨⟨⟨hω, hG' _⟩, ?_⟩, rfl⟩, by rw [hsite]⟩
        rw [← hsite]
        exact hG' t
      calc ENNReal.ofReal (Z.s N (r + (onePos σ (prv t) : ℕ) * h) ω)
          ≤ Z.κ N ζ (oneSite σ r h (prv t)) (Z.msg N (oneSite σ r h (prv t)) ω)
              (Z.Suc N (oneSite σ r h (prv t)) ω) := Z.hs_le N ζ _ ω hω
        _ ≤ _ := le_iSup (fun c : {ω' // ω' ∈ Z.CandSet N ζ (oneSite σ r h (prv t))
              (Z.msg N (oneSite σ r h (prv t)) ω) ∧ Z.out N (oneSite σ r h (prv t))
              (oneSite σ r h (prv t) + h) ω' = Z.out N (oneSite σ r h (prv t))
              (oneSite σ r h t) ω} =>
              Z.κ N ζ (oneSite σ r h (prv t)) (Z.msg N (oneSite σ r h (prv t)) ω)
                (Z.Suc N (oneSite σ r h (prv t)) c.1)) ⟨ω, hcand⟩
    -- the other edges have weight one
    have hone : ∀ t ∉ T, 1 ≤
        Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) := by
      intro t htT
      have hnot : ¬ ((t : ℕ) ≠ 0 ∧ stepLen r h σ t = h) := fun hc =>
        htT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      by_cases ht0 : (t : ℕ) = 0
      · rw [Z.Dw_hist_zero N r σ ζ hG ht0, Set.indicator_of_mem]
        · exact le_rfl
        · exact ⟨ω, ⟨hω, hG' t⟩, rfl⟩
      · have hts : stepLen r h σ t ≠ h := fun e => hnot ⟨ht0, e⟩
        have hsite := oneSite_eq_add σ (r := r) (h := h) ht0
        rw [Z.Dw_hist_succ N r σ ζ hG ht0]
        simp only [hts, ↓reduceIte]
        rw [Set.indicator_of_mem]
        · exact le_rfl
        · refine ⟨ω, ⟨⟨hω, hG' _⟩, ?_⟩, rfl, ?_⟩
          · rw [← hsite]; exact hG' t
          · rw [← hsite]
    calc ∏ t ∈ T, ENNReal.ofReal (Z.s N (r + (onePos σ (prv t) : ℕ) * h) ω)
        ≤ ∏ t ∈ T, Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩)
            (Z.hist N r σ ω t) := Finset.prod_le_prod hord
      _ ≤ ∏ t, Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩)
            (Z.hist N r σ ω t) :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ T)
            fun t _ htT => hone t htT
  · -- some one is not retained, so its success indicator vanishes
    obtain ⟨t, ht⟩ : ∃ t, ω ∉ Z.Ret N (oneSite σ r h t) := by
      by_contra hcon
      push Not at hcon
      exact hG (Set.mem_iInter.2 hcon)
    have hs0 : Z.s N (r + (onePos σ t : ℕ) * h) ω = 0 := by
      have h0 := (Z.hs01 N (r + (onePos σ t : ℕ) * h) ω).1
      by_contra hne
      exact ht (Z.hsRet N _ ω (lt_of_le_of_ne h0 (Ne.symm hne)))
    have hprod : ∏ i, (if σ i then Z.s N (r + i * h) ω else 1 - Z.s N (r + i * h) ω) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (onePos σ t)) (by rw [apply_onePos σ t]; simpa using hs0)
    rw [hprod, ENNReal.ofReal_zero]
    exact zero_le

/-- **the mass of a history** ("Matrix composition fixes the last return matrix, so incidence
bounds the conditional mass of that history by `C e^{-i₀ j}` in the original measure, even if
the pattern has later zeros.  We never normalize by the probability of a history."): Lemma 9.2 at
the last one -/
theorem history_mass_le (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (hne : (ones σ).Nonempty) :
    ∀ᵐ ζ ∂Z.P, ∀ η, Z.ρc ζ (Z.E ∩ Z.Gset N r σ ∩ (fun ω => Z.hist N r σ ω) ⁻¹' {η}) ≤
      ENNReal.ofReal (max K.Cinc p₀ * Real.exp (-((I - γ) * lastSite r h σ))) := by
  filter_upwards [Z.hinc N] with ζ hζ η
  set tl : Fin (ones σ).card := ⟨(ones σ).card - 1, Nat.sub_lt (Finset.card_pos.2 hne) one_pos⟩
  have hsub : Z.E ∩ Z.Gset N r σ ∩ (fun ω => Z.hist N r σ ω) ⁻¹' {η} ⊆
      Z.Ret N (lastSite r h σ) ∩ Z.retMat (lastSite r h σ) ⁻¹' {(η tl).2} := by
    rintro ω ⟨⟨_, hG⟩, hη⟩
    have hη' : Z.hist N r σ ω = η := hη
    rw [← oneSite_last σ hne]
    refine ⟨Set.mem_iInter.1 hG tl, ?_⟩
    show Z.retMat (oneSite σ r h tl) ω = (η tl).2
    rw [← hη']
    rfl
  refine (measure_mono hsub).trans ((hζ (η tl).2 (lastSite r h σ)).trans ?_)
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- **The assembly: the experiment gives the counting data of Lemma 9.7** at incidence rate `I`
and description rate `R₀ = m - λ_J`, once `h` is large: the polynomial overhead of the ordinary
count is absorbed (`hord`, from `MixedCase.poly_exp_absorb`), the gap constant is absorbed
(`hgapC`: "Take `h` so large that `C (1+l)^q ≤ e^{γ l}` for `l ≥ h`") and `log 2 / h < a / 2`
(`hlog`), and the loss budget is `p₀ a / (8 (a + b))` (`hbud`). -/
noncomputable def toLabelCounting (hh : 0 < h) (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hord : K.Crest * K.Kpack * (1 + h) * Real.exp (((K.m : ℝ) - lamJ + γ) * h) ≤
      Real.exp (((K.m : ℝ) - lamJ + 2 * γ) * h))
    (hgapC : K.Cgap ≤ Real.exp (γ * h))
    (hlate : K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2)
    (hlog : Real.log 2 / h < (I - ((K.m : ℝ) - lamJ) - 3 * γ) / 2)
    (hbud : bud = p₀ * (I - ((K.m : ℝ) - lamJ) - 3 * γ) /
      (8 * ((I - ((K.m : ℝ) - lamJ) - 3 * γ) + max 0 ((K.B + K.q + γ) - (I - γ))))) :
    LabelCounting I ((K.m : ℝ) - lamJ) γ where
  X := Z.X
  ρ := Z.ρ
  Ξ := Z.Ξ
  P := Z.P
  hP := Z.hP
  ρc := Z.ρc
  hρc := Z.hρc
  hρ := Z.hρ
  E := Z.E
  hE := Z.hE
  hp := by rw [Z.hpE]; exact hp₀
  h := h
  hh := hh
  s := Z.s
  hs := Z.hs
  hs01 := Z.hs01
  O := Z.O × Z.𝒯
  β := βr (K := K) (γ := γ)
  C₀ := max K.Cinc p₀
  C₁ := max 1 Z.Cinit
  hC₀ := lt_of_lt_of_le K.hCinc (le_max_left _ _)
  hC₁ := le_max_left _ _
  hβ := by unfold βr; have := K.hB; positivity
  hpC := by
    rw [Z.hpE]
    calc p₀ ≤ max K.Cinc p₀ := le_max_right _ _
      _ = max K.Cinc p₀ * 1 := (mul_one _).symm
      _ ≤ max K.Cinc p₀ * max 1 Z.Cinit :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (le_trans hp₀.le (le_max_right _ _))
  Minit := Minit (K := K) (γ := γ) Z.Cinit
  Mgap := Mgap (K := K) (γ := γ)
  Mord := Mord (K := K) (lamJ := lamJ) (γ := γ) (h := h)
  hMord := by
    unfold Mord
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hord)
    ring
  hMgap := fun l => le_rfl
  hMinit := fun l => le_rfl
  hyp := fun N r _ σ hne =>
    ⟨Z.Gset N r σ, fun ω => Z.hist N r σ ω, Z.Dw N r σ, Z.measurableSet_Gset N r σ,
      Z.measurable_hist N r σ, fun ζ t pre => Z.tsum_Dw_le hh hγ.le hgapC hlate N r σ ζ t pre,
      fun ζ => Z.integrand_le_weights N r σ ζ, Z.history_mass_le N r σ hne⟩
  hlog := hlog
  hbudget := by
    refine Z.hbudget.mono fun N hN => lt_of_lt_of_eq hN ?_
    rw [Z.hpE]
    exact hbud

end MixedExperiment

/-- **The order of choices** (Section 9.5, used for Proposition 10.3: "Apply Lemma 9.7"): if the
incidence rate `I` exceeds the description rate `m - λ_J`, the mixed experiments cannot exist for
all the choices (`p₀`; `γ`; `B, q`; the budget; the constants; `h`; the fine choices, including
`ρ_b = ε_h`, inside the experiment; `N`). -/
theorem no_mixed_experiments {I lamJ : ℝ} {m : ℕ} (hgap : (m : ℝ) - lamJ < I) {p₀ : ℝ}
    (hp₀ : 0 < p₀)
    (hexp : ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ K : MixedConstants,
      K.m = m ∧ K.B = B ∧ K.q = q ∧
      ∀ᶠ h : ℕ in Filter.atTop, Nonempty (MixedExperiment K I lamJ γ p₀ bud h)) :
    False := by
  set R : ℝ := (m : ℝ) - lamJ with hR
  set γ : ℝ := (I - R) / 6 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  obtain ⟨B, q, hBq⟩ := hexp γ hγ
  set a : ℝ := I - R - 3 * γ with ha
  have ha0 : 0 < a := by rw [ha, hγdef]; linarith
  set b : ℝ := max 0 ((B + q + γ) - (I - γ)) with hb
  have hb0 : 0 ≤ b := le_max_left _ _
  set bud : ℝ := p₀ * a / (8 * (a + b)) with hbud
  have hbud0 : 0 < bud := by rw [hbud]; positivity
  obtain ⟨K, hKm, hKB, hKq, hev⟩ := hBq bud hbud0
  have e1 : ∀ᶠ h : ℕ in Filter.atTop, 0 < h := Filter.eventually_gt_atTop 0
  have e2 := MixedCase.poly_exp_absorb (C := K.Crest * K.Kpack) (R := (K.m : ℝ) - lamJ) hγ
  have e3 : ∀ᶠ h : ℕ in Filter.atTop, K.Cgap ≤ Real.exp (γ * h) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (K.Cgap / γ)
    refine Filter.eventually_atTop.2 ⟨n, fun h hh => ?_⟩
    have h1 : K.Cgap ≤ γ * h := by
      have : K.Cgap / γ ≤ h := hn.trans (by exact_mod_cast hh)
      rwa [div_le_iff₀ hγ, mul_comm] at this
    linarith [Real.add_one_le_exp (γ * h)]
  have e4 : ∀ᶠ h : ℕ in Filter.atTop, Real.log 2 / h < a / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.log 2 / a)
    refine Filter.eventually_atTop.2 ⟨n + 1, fun h hh => ?_⟩
    have hh' : (n : ℝ) + 1 ≤ h := by exact_mod_cast hh
    have hpos : (0 : ℝ) < h := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_lt_iff₀ hpos]
    have : 2 * Real.log 2 / a < h := by linarith
    rw [div_lt_iff₀ ha0] at this
    linarith
  have e5 : ∀ᶠ h : ℕ in Filter.atTop, K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2 := by
    have ht : Filter.Tendsto (fun h : ℕ => K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))))
        Filter.atTop (nhds (K.C * K.C₀ * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      exact (tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by have := K.ha₀; linarith))
  obtain ⟨h, hh, hord, hgapC, hlate, hlog, ⟨Z⟩⟩ :=
    (e1.and (e2.and (e3.and (e5.and (e4.and hev))))).exists
  have hKR : (K.m : ℝ) - lamJ = R := by rw [hKm]
  have hbud' : bud = p₀ * (I - ((K.m : ℝ) - lamJ) - 3 * γ) /
      (8 * ((I - ((K.m : ℝ) - lamJ) - 3 * γ) + max 0 ((K.B + K.q + γ) - (I - γ)))) := by
    rw [hKR, hKB, hKq]
  have hord' : K.Crest * K.Kpack * (1 + h) * Real.exp (((K.m : ℝ) - lamJ + γ) * h) ≤
      Real.exp (((K.m : ℝ) - lamJ + 2 * γ) * h) := hord
  have hlog' : Real.log 2 / h < (I - ((K.m : ℝ) - lamJ) - 3 * γ) / 2 := by rw [hKR]; exact hlog
  have hgap' : 3 * γ < I - ((K.m : ℝ) - lamJ) := by rw [hKR, hγdef]; linarith
  exact (Z.toLabelCounting hh hγ hp₀ hord' hgapC hlate hlog' hbud').false hgap'

/-! ### Proposition 10.3 -/

/-- the packing dimension at the stage `ℓ`: `s + 1` for `ℓ = 0` ("`R = S + ℝz₀`"), `D_* =
3 + ℓ + s` for `ℓ > 0` ("`R = D̃_0`", "`D_* = dim D̃ = 3 + ℓ + s`") -/
def mixPackDim (s ℓ : ℕ) : ℕ := if ℓ = 0 then s + 1 else 3 + ℓ + s

/-- the Jacobian rate on the packing planes: `0` for `ℓ = 0` ("`J = 1`"), `Λ_ℓ` for `ℓ > 0`
("`Jac(A_i|_{D̃_i}) ≪ e^{(-Λ_ℓ+ε)h}` on good blocks") -/
noncomputable def mixJacRate (Λ : ℕ → ℝ) (ℓ : ℕ) : ℝ := if ℓ = 0 then 0 else Λ ℓ

/-- the description rate of the packing count is the description rate of Section 10.5:
"`C e^{(D_*-Λ_ℓ+ε)h}`" for `ℓ > 0`, "at most `C e^{(s+1)h}` matrices" for `ℓ = 0` -/
theorem mix_desc_eq (s : ℕ) (Λ : ℕ → ℝ) (ℓ : ℕ) :
    (mixPackDim s ℓ : ℝ) - mixJacRate Λ ℓ = MixedCase.mixedDescRate s Λ ℓ := by
  unfold mixPackDim mixJacRate MixedCase.mixedDescRate
  split_ifs <;> push_cast <;> ring

/-- "The strict differences between the incidence and description rates before losses are
`2Λ_ℓ` for `ℓ > 0`, and `2` for `ℓ = 0`." -/
theorem mix_rate_gap (s : ℕ) (Λ : ℕ → ℝ) (hΛ0 : Λ 0 = 0) (ℓ : ℕ) :
    MixedCase.mixedIncRate s Λ ℓ - ((mixPackDim s ℓ : ℝ) - mixJacRate Λ ℓ) =
      if ℓ = 0 then 2 else 2 * Λ ℓ := by
  rw [mix_desc_eq]
  exact MixedCase.mixed_rate_gap s Λ hΛ0 ℓ

end MixedAssembly

end RationalBilliards
