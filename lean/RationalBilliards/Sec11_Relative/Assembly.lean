/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteAssembly
import RationalBilliards.Sec11_Relative.Rates

/-!
# Proposition 11.1: assembling the counting data of the relative case

Proposition 11.1 ("Relative directions": `S = K` almost surely) from an abstract matching
experiment of Section 11, as Proposition 9.8 in `Sec09_Counting/DiscreteAssembly.lean`: the
experiment
(`RelExperiment`), the order of the choices (`no_rel_experiments`) and the conclusion
(`relative_directions_of_experiments`).
-/

open MeasureTheory Matrix

namespace RationalBilliards

namespace RelAssembly

open DiscreteAssembly RelDirections

/-- **The matching experiment of the relative case at block length `h`** (Section 11, with the
counting objects of Section 9), with as fields only (D) definitions of the objects, conclusions of
earlier statements in the form of the Lean theorems that prove them, and (G) geometric inputs.
Parameters: the constants `K` (fixed before `h`; `K.m = n + s` is the dimension of the radical `R`,
`K.ρb = 1` in the paper: "Use Lemma 9.4 with `b = y'`, `ρ_b = 1`"; `K.Crest` bounds the successor
cells per matrix), the incidence rate `I` (`2 + n + s + Λ_n`), the Jacobian rate `lamJ = Λ_n` on
the radicals `Rᵢ`, the slack `γ`, the mass `p₀` of the terminal event and the loss budget `bud`.
The fields are those of `DiscreteExperiment`, except that the count of next messages per matrix is
bounded (`hcell`), with no logarithmic factor: "with no random depth". -/
structure RelExperiment (K : DiscreteConstants) (I lamJ γ p₀ bud : ℝ) (h : ℕ) where
  /-- (D) the sources (terminal samples with their backward trajectories, Definition 9.1(a)) -/
  X : Type
  [mX : MeasurableSpace X]
  /-- (D) the original terminal probability measure `ρ` -/
  ρ : Measure X
  [fin : IsFiniteMeasure ρ]
  /-- (D) the exact ergodic labels and their law: "Work on an exceptional restriction with the
  exact ergodic label `η`" -/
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
  /-- (D) the retained visits ("take `cd ≤ e^{-6h}` at late visits"; "The necessary late starting
  time affects only initialization and discarded visits") -/
  Ret : ℕ → ℕ → Set X
  hRet : ∀ N j, MeasurableSet (Ret N j)
  hsRet : ∀ N j ω, 0 < s N j ω → ω ∈ Ret N j
  /-- (D) messages ("Only the original coarse patches and graph and row messages are counted":
  the cell of `D` of side `cd` and the row cells), outcomes and the countable group of transport
  matrices -/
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
  /-- (D) the partner labels, the kernel of a message at a fixed label ("resample from the outer
  plaque measure in the same cell of `D` … the label kernel preserves the outer measure") and the
  success sets -/
  Pt : Type
  [mPt : MeasurableSpace Pt]
  κ : ℕ → Ξ → ℕ → Msg → Measure Pt
  [κfin : ∀ N ζ j m, IsFiniteMeasure (κ N ζ j m)]
  hκ : ∀ N ζ j m, κ N ζ j m Set.univ ≤ 1
  Suc : ℕ → ℕ → X → Set Pt
  hSuc : ∀ N j ω, MeasurableSet (Suc N j ω)
  /-- (D) `s ≤ q_j^suc` computed with the kernel of the candidate's message -/
  hs_le : ∀ N ζ j, ∀ ω ∈ Lab ζ, ENNReal.ofReal (s N j ω) ≤ κ N ζ j (msg N j ω) (Suc N j ω)
  /-- **Lemma 9.2** (`incidence_ae`) + (G) the volume growth on `D` ("At a long return the two row
  scalings on `D` cancel, the kernel is fixed, and the lifted `n`-plane has volume growth at least
  `exp((Λ_n - ε) j)` up to bounded factors … Use (9.x) with `dim D = 2 + n + s` to get incidence
  rate at least `2 + n + s + Λ_n`") -/
  hinc : ∀ N, ∀ᵐ ζ ∂P, ∀ (T : 𝒯) (j : ℕ),
    ρc ζ (Ret N j ∩ retMat j ⁻¹' {T}) ≤ ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j)))
  /-- +(G) **gaps**: "using the usual gap and initialization rules of Section 9.3" -/
  hgapc : ∀ N ζ j l m, h < l →
    {o | ∃ ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + l), msg N j ω = m ∧ out N j (j + l) ω = o}.encard ≤
      ENNReal.ofReal (K.Cgap * (1 + l) ^ K.q * Real.exp (K.B * l))
  /-- +(G) **initialization** (same sentence) -/
  Cinit : ℝ
  hinitc : ∀ N ζ l,
    {o | ∃ ω ∈ Lab ζ ∩ Ret N l, init N l ω = o}.encard ≤
      ENNReal.ofReal (Cinit * (1 + l) ^ K.q * Real.exp (K.B * l))
  /-- (D) the block matrix of an outcome and the second row at a visit -/
  A : O → Matrix (Fin K.d) (Fin K.d) ℝ
  y : ℕ → ℕ → X → Fin K.d → ℝ
  /-- (Lemma 9.6, `dist_transport_le`, with the graph forecast of Lemma 11.6) + (G: smooth graph
  coordinates) **successor cells per matrix**: for a fixed partner and a fixed block matrix,
  boundedly many candidates with distinct outcomes: "For each such matrix apply Lemma 9.6 to `D`
  with width `cd`.  The prediction gives `w ∈ Q`, `‖w‖ ≪ cd`, up to relative operator error
  `O(e^{-10h})`.  Since `A_i` fixes `Q`, the gap is `O(cd e^{-h})` … There are boundedly many
  successor cells for this matrix." -/
  hcell : ∀ N ζ j m (S : Finset X),
    (∀ ω ∈ S, ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + h) ∧ msg N j ω = m) →
    Set.InjOn (out N j (j + h)) S →
    (∀ ω ∈ S, ∀ ω' ∈ S, A (out N j (j + h) ω) = A (out N j (j + h) ω')) →
    ∀ᵐ a ∂(κ N ζ j m), (∀ ω ∈ S, a ∈ Suc N j ω) → (S.card : ℝ) ≤ K.Crest
  /-- (G) + (Lemma 11.6, the relative forecast, through success) **the row-packing inputs at the
  reference radical** ("The cost"): "Let `R` be the radical of the form on one reference source
  plane `D_0` in the message.  It has dimension `m = n + s`.  For each successful source `i`, its
  corresponding radical `R_i = Ê_{n,i} + S` is within `O(cd)` of `R` … the row estimate gives
  `dist(y_i, y' + R) ≪ e^{-12h} + cd`.  For a good block the adapted frame on `R_i` gives
  `Jac(A_i|_{R_i}) ≪ e^{(-Λ_n+ε)h}` … This upper bound transfers to `R` … Use Lemma 9.4 with
  `b = y'`, `ρ_b = 1` and this reference `R`.  The radius bound follows from compactness, and the
  distance bound from `cd ≤ e^{-6h}`." -/
  hpack : ∀ N ζ j m (S : Finset X),
    (∀ ω ∈ S, ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + h) ∧ msg N j ω = m) →
    Set.InjOn (fun ω => A (out N j (j + h) ω)) S →
    ∀ᵐ a ∂(κ N ζ j m), (∀ ω ∈ S, a ∈ Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (∀ ω ∈ S, PackRow K.ρb K.C K.C₀ K.KJ lamJ γ h Q b (A (out N j (j + h) ω))
          (y N j ω)) ∧
        ∀ ω ∈ S, ∀ ω' ∈ S, PackCont K.ρb K.a₀ h Q b (A (out N j (j + h) ω))
          (A (out N j (j + h) ω')) (y N j ω) (y N j ω')
  /-- (Lemmas 11.5, 11.6 and the Section 8 estimates) + (G: compact restrictions) **the averaged
  loss**: "For every `τ > 0`, outside arbitrarily small averaged loss there is `w ∈ Q` … (11.x)";
  "Take the row and graph tolerances in (11.x) below `e^{-12h}` at block length `h`" -/
  hbudget : ∃ᶠ N : ℕ in Filter.atTop, meanLossN ρ E s N < bud

attribute [instance] RelExperiment.mX RelExperiment.fin RelExperiment.mΞ RelExperiment.cO
  RelExperiment.mO RelExperiment.sO RelExperiment.cT RelExperiment.mT RelExperiment.sT
  RelExperiment.mulT RelExperiment.mPt RelExperiment.κfin

namespace RelExperiment

variable {K : DiscreteConstants} {I lamJ γ p₀ bud : ℝ} {h : ℕ}
  (Z : RelExperiment K I lamJ γ p₀ bud h)

/-- **The relative experiment is a matching experiment in the sense of `DiscreteAssembly`**: the
bounded number of successor cells per matrix gives the count of next messages per matrix
(`C ≤ C (1 + h)`); hence the tree of histories of Lemma 9.7 (`DiscreteExperiment.hist`, `Dw`,
`tsum_Dw_le`, `integrand_le_weights`, `history_mass_le`) applies to it. -/
def toDiscrete : DiscreteExperiment K I lamJ γ p₀ bud h where
  X := Z.X
  ρ := Z.ρ
  Ξ := Z.Ξ
  P := Z.P
  hP := Z.hP
  ρc := Z.ρc
  hρc := Z.hρc
  hρ := Z.hρ
  Lab := Z.Lab
  hLab := Z.hLab
  E := Z.E
  hE := Z.hE
  hpE := Z.hpE
  s := Z.s
  hs := Z.hs
  hs01 := Z.hs01
  Ret := Z.Ret
  hRet := Z.hRet
  hsRet := Z.hsRet
  Msg := Z.Msg
  O := Z.O
  𝒯 := Z.𝒯
  msg := Z.msg
  out := Z.out
  init := Z.init
  msgOf := Z.msgOf
  mat := Z.mat
  retMat := Z.retMat
  hout := Z.hout
  hinit := Z.hinit
  hretm := Z.hretm
  hmsg_out := Z.hmsg_out
  hmsg_init := Z.hmsg_init
  hret_init := Z.hret_init
  hret_out := Z.hret_out
  Pt := Z.Pt
  κ := Z.κ
  hκ := Z.hκ
  Suc := Z.Suc
  hSuc := Z.hSuc
  hs_le := Z.hs_le
  hinc := Z.hinc
  hgapc := Z.hgapc
  Cinit := Z.Cinit
  hinitc := Z.hinitc
  A := Z.A
  y := Z.y
  hrest := fun N ζ j m S hS hinj hA => (Z.hcell N ζ j m S hS hinj hA).mono fun _ ha hs =>
    (ha hs).trans (le_mul_of_one_le_right K.hCrest (by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith))
  hpack := Z.hpack
  hbudget := Z.hbudget

end RelExperiment

/-- **The order of choices** for Proposition 11.1 ("First choose the compact bounds, then `m`,
then sufficiently late visits"; "Take the row and graph tolerances … below `e^{-12h}` at block
length `h`"; "Lemma 9.7 gives a contradiction"): if the incidence rate `I` exceeds the description
rate `m - λ_J`, the relative experiments cannot exist for all these choices.  This is
`no_discrete_experiments` through `RelExperiment.toDiscrete`. -/
theorem no_rel_experiments {I lamJ : ℝ} {m : ℕ} (hgap : (m : ℝ) - lamJ < I) {p₀ : ℝ}
    (hp₀ : 0 < p₀)
    (hexp : ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ K : DiscreteConstants,
      K.m = m ∧ K.B = B ∧ K.q = q ∧
      ∀ᶠ h : ℕ in Filter.atTop, Nonempty (RelExperiment K I lamJ γ p₀ bud h)) :
    False := by
  refine no_discrete_experiments hgap hp₀ fun γ hγ => ?_
  obtain ⟨B, q, hBq⟩ := hexp γ hγ
  refine ⟨B, q, fun bud hbud => ?_⟩
  obtain ⟨K, hm, hB, hq, hev⟩ := hBq bud hbud
  exact ⟨K, hm, hB, hq, hev.mono fun h ⟨Z⟩ => ⟨Z.toDiscrete⟩⟩

/-- the description rate of the packing count at the radical `R` (dimension `n + s`, Jacobian
rate `Λ_n`) is the description rate of Proposition 11.1: "there are at most
`C e^{(n+s-Λ_n+ε)h}` matrices" -/
theorem rel_desc_eq (n s : ℕ) (Λ : ℕ → ℝ) :
    ((n + s : ℕ) : ℝ) - Λ n = relDescRate n s Λ := by
  unfold relDescRate
  push_cast
  ring

/-- **Proposition 11.1 (relative directions)**, in the form of the hypothesis `hrel` of
`closing_induction`.  `P` is the law of the exact ergodic labels, `Sec n η` the section
hypothesis at the last positive stage, `SK η`: "`S = K`".

Hypotheses: `hΛ` (Theorem 1.11 via the exponents; `Λ_0 = 0`): `Λ_n ≥ 0`; `hdata` (Sections 11.1–11.4
with Sections 8–9): if `S ≠ K` (`Q ≠ 0`: "We assume `Q ≠ 0` and derive a contradiction") on a set
of labels of positive mass, then for one `s = dim S` and one terminal event of mass `p₀ > 0`, for
every slack `γ` there are dimensional `B, q` such that for every loss budget the constants (with
packing dimension `n + s`) can be fixed so that the relative matching experiment (`RelExperiment`,
incidence rate `2 + n + s + Λ_n`, Jacobian rate `Λ_n`) exists for all large block lengths `h`.
"The gap is `2 + 2Λ_n`, including for `n = 0` with `Λ_0 = 0`. Lemma 9.7 gives a contradiction." -/
theorem relative_directions_of_experiments {Lb : Type*} [MeasurableSpace Lb] (P : Measure Lb)
    (Sec : ℕ → Lb → Prop) (SK : Lb → Prop) (n : ℕ) (Λ : ℕ → ℝ) (hΛ : 0 ≤ Λ n)
    (hdata : P {η | Sec n η ∧ ¬ SK η} ≠ 0 → ∃ s : ℕ, ∃ p₀ > 0, ∀ γ > 0,
      ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ K : DiscreteConstants,
        K.m = n + s ∧ K.B = B ∧ K.q = q ∧
        ∀ᶠ h : ℕ in Filter.atTop,
          Nonempty (RelExperiment K (relIncRate n s Λ) (Λ n) γ p₀ bud h)) :
    ∀ᵐ η ∂P, Sec n η → SK η := by
  rw [ae_iff]
  by_contra hne
  have hset : {η | ¬(Sec n η → SK η)} = {η | Sec n η ∧ ¬ SK η} := by
    ext η
    simp
  rw [hset] at hne
  obtain ⟨s, p₀, hp₀, hexp⟩ := hdata hne
  have hgap : ((n + s : ℕ) : ℝ) - Λ n < relIncRate n s Λ := by
    rw [rel_desc_eq]
    linarith [rel_rate_gap_pos n s Λ hΛ]
  exact no_rel_experiments hgap hp₀ hexp

end RelAssembly

end RationalBilliards
