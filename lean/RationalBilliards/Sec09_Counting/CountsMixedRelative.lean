/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteLoss

/-!
# The counts of the mixed and relative experiments (Sections 10.5 and 11.4)

The counts of next messages from keys and two meshes (Section 10.2, "The matching rule";
`card_le_of_keys_bins₂`); the successor cells per matrix (Section 10.5, "Two simultaneous successor
estimates"; `mixed_cell_count`); the gaps (`gap_count_pairs`) and the row packing for `ℓ > 0`
(`mixed_packRow`), with the corresponding counts of Section 11.4.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace RationalBilliards

namespace MixedRelCounts

open DiscreteLoss DiscreteAssembly

/-! ### Cells of two meshes -/

/-- **the count of next messages from keys and two meshes**: a finite list on which the triple
(key, cell of side `r_a` of `z₁`, cell of side `t_a` of `z₂`) is injective, with at most `c`
keys and, for each key `a`, all `z₁` within `R r_a` and all `z₂` within `R t_a` of common points,
has at most `c (2R + 2)^{n₁} (2R + 2)^{n₂}` elements -/
theorem card_le_of_keys_bins₂ {ι α : Type*} [DecidableEq ι] [DecidableEq α] {n₁ n₂ : ℕ}
    (S : Finset ι) (key : ι → α) (z₁ : ι → Fin n₁ → ℝ) (z₂ : ι → Fin n₂ → ℝ) (r t : α → ℝ)
    (hr : ∀ a, 0 < r a) (ht : ∀ a, 0 < t a) {R c : ℝ} (hR : 0 ≤ R)
    (hinj : Set.InjOn (fun i => (key i, bin (r (key i)) (z₁ i), bin (t (key i)) (z₂ i))) S)
    (hkey : ((S.image key).card : ℝ) ≤ c)
    (hnear : ∀ a, ∃ (c₁ : Fin n₁ → ℝ) (c₂ : Fin n₂ → ℝ), ∀ i ∈ S, key i = a →
      (∀ k, |z₁ i k - c₁ k| ≤ R * r a) ∧ ∀ k, |z₂ i k - c₂ k| ≤ R * t a) :
    (S.card : ℝ) ≤ c * ((2 * R + 2) ^ n₁ * (2 * R + 2) ^ n₂) := by
  classical
  have h := card_le_of_fibers S key (X := (2 * R + 2) ^ n₁ * (2 * R + 2) ^ n₂) (Y := c)
    (by positivity) (fun U hU hconst => ?_) (fun U hU hinjU => ?_)
  · linarith [h, mul_comm ((2 * R + 2) ^ n₁ * (2 * R + 2) ^ n₂) c]
  · -- one key: the two cells are injective
    rcases U.eq_empty_or_nonempty with hU0 | ⟨i₀, hi₀⟩
    · subst hU0; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨c₁, c₂, hc⟩ := hnear (key i₀)
    have hkey' : ∀ i ∈ U, key i = key i₀ := fun i hi => hconst i hi i₀ hi₀
    set b₁ : ι → Fin n₁ → ℤ := fun i => bin (r (key i₀)) (z₁ i) with hb₁
    set b₂ : ι → Fin n₂ → ℤ := fun i => bin (t (key i₀)) (z₂ i) with hb₂
    have hinjU : Set.InjOn (fun i => (b₁ i, b₂ i)) U := by
      intro i hi j hj e
      refine hinj (hU hi) (hU hj) ?_
      simp only [Prod.mk.injEq, hb₁, hb₂] at e ⊢
      rw [hkey' i hi, hkey' j hj]
      exact ⟨rfl, e.1, e.2⟩
    have hsub : U.image (fun i => (b₁ i, b₂ i)) ⊆ (U.image b₁) ×ˢ (U.image b₂) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hi⟩
    have h1 : ((U.image b₁).card : ℝ) ≤ (2 * R + 2) ^ n₁ := by
      have e : U.image b₁ = (U.image z₁).image (bin (r (key i₀))) := by
        rw [Finset.image_image]; rfl
      rw [e]
      refine card_image_bin_le (hr _) hR _ c₁ fun w hw k => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
      exact (hc i (hU hi) (hkey' i hi)).1 k
    have h2 : ((U.image b₂).card : ℝ) ≤ (2 * R + 2) ^ n₂ := by
      have e : U.image b₂ = (U.image z₂).image (bin (t (key i₀))) := by
        rw [Finset.image_image]; rfl
      rw [e]
      refine card_image_bin_le (ht _) hR _ c₂ fun w hw k => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
      exact (hc i (hU hi) (hkey' i hi)).2 k
    calc (U.card : ℝ) = (U.image fun i => (b₁ i, b₂ i)).card := by
          rw [Finset.card_image_of_injOn hinjU]
      _ ≤ ((U.image b₁) ×ˢ (U.image b₂)).card := by exact_mod_cast Finset.card_le_card hsub
      _ = (U.image b₁).card * (U.image b₂).card := by rw [Finset.card_product]; push_cast; ring
      _ ≤ (2 * R + 2) ^ n₁ * (2 * R + 2) ^ n₂ :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  · -- injective keys
    rw [← Finset.card_image_of_injOn hinjU]
    exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hU)) hkey

/-! ### Successor cells -/

/-- **successor cells per matrix, next row bin and bin of `α`** (Section 10.5, "Two simultaneous
successor estimates"): the field `hcell` of `MixedExperiment` at one message, label and index.

Hypotheses:
* `hout`, `hmsg` (D, Definition 9.1(e) and "The matching rule" of Section 10.2: "Record the sign
  and unit logarithmic bin of `α`, the plane `D̄` at mesh comparable to `cd|α|` fixed by this bin,
  and the `Q'` graph at mesh `c_r d` … For `ℓ > 0` include a full second-row bin"): an outcome
  is the pair (matrix, next message); the next message is its key (coarse patches, sign and bin
  of `α`, second-row bin) together with the cell of side `r` (fixed by the key) of the
  coordinates `z₁` of `D̄` and the cell of side `t` of the coordinates `z₂` of the `Q'` graph;
* `hkey` (G): at a fixed matrix, next row bin and next sign and bin of `α`, the keys range over
  the coarse patches only, at most `C_p` of them ("Compactness gives a finite family");
* `hnear` (the two successor gap estimates `MixedCase.mixed_successor_gap_proj`,
  `MixedCase.mixed_successor_gap_full` (Lemma 9.6); G: smooth coordinates of `D̄`, "The graph into
  `Q'` depends Lipschitz continuously on the full plane on these patches"): for almost every
  partner, "Both partner images are fixed for this matrix", and the coordinates of the next planes
  are within `R` meshes of those of the images. The proof is the cell count `card_le_of_keys_bins₂`
  ("This gives boundedly many successor graph cells per patch and logarithmic bin"). -/
theorem mixed_cell_count {X O Msg Pt α : Type*} [MeasurableSpace Pt] [DecidableEq X]
    [DecidableEq α] {d n₁ n₂ : ℕ} (κ : Measure Pt) (Cand : X → Prop) (out : X → O)
    (Suc : X → Set Pt) (A : O → Matrix (Fin d) (Fin d) ℝ) (msgOf : O → Msg)
    (rowBin : Msg → Fin d → ℤ) (msgBin : Msg → ℤ × Bool) (key : Msg → α)
    (z₁ : Msg → Fin n₁ → ℝ) (z₂ : Msg → Fin n₂ → ℝ) (r t : α → ℝ) (hr : ∀ a, 0 < r a)
    (ht : ∀ a, 0 < t a) {R Cp : ℝ} (hR : 0 ≤ R)
    (hout : ∀ o o', A o = A o' → msgOf o = msgOf o' → o = o')
    (hmsg : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z₁ μ) = bin (r (key μ')) (z₁ μ') →
      bin (t (key μ)) (z₂ μ) = bin (t (key μ')) (z₂ μ') → μ = μ')
    (hkey : ∀ T : Finset X, (∀ ω ∈ T, Cand ω) →
      (∀ ω ∈ T, ∀ ω' ∈ T, (A (out ω), rowBin (msgOf (out ω))) =
        (A (out ω'), rowBin (msgOf (out ω')))) →
      (∀ ω ∈ T, ∀ ω' ∈ T, msgBin (msgOf (out ω)) = msgBin (msgOf (out ω'))) →
      ((T.image fun ω => key (msgOf (out ω))).card : ℝ) ≤ Cp)
    (hnear : ∀ᵐ a ∂κ, ∀ B : Matrix (Fin d) (Fin d) ℝ, ∀ k : α,
      ∃ (c₁ : Fin n₁ → ℝ) (c₂ : Fin n₂ → ℝ), ∀ ω, Cand ω → a ∈ Suc ω → A (out ω) = B →
        key (msgOf (out ω)) = k → (∀ i, |z₁ (msgOf (out ω)) i - c₁ i| ≤ R * r k) ∧
          ∀ i, |z₂ (msgOf (out ω)) i - c₂ i| ≤ R * t k) :
    ∀ S : Finset X, (∀ ω ∈ S, Cand ω) → Set.InjOn out S →
      (∀ ω ∈ S, ∀ ω' ∈ S, (A (out ω), rowBin (msgOf (out ω))) =
        (A (out ω'), rowBin (msgOf (out ω')))) →
      (∀ ω ∈ S, ∀ ω' ∈ S, msgBin (msgOf (out ω)) = msgBin (msgOf (out ω'))) →
      ∀ᵐ a ∂κ, (∀ ω ∈ S, a ∈ Suc ω) →
        (S.card : ℝ) ≤ Cp * ((2 * R + 2) ^ n₁ * (2 * R + 2) ^ n₂) := by
  intro S hS hinj hA hbin
  filter_upwards [hnear] with a ha hsuc
  have hA' : ∀ ω ∈ S, ∀ ω' ∈ S, A (out ω) = A (out ω') := fun ω hω ω' hω' =>
    congrArg Prod.fst (hA ω hω ω' hω')
  have hinj' : Set.InjOn (fun ω => (key (msgOf (out ω)),
      bin (r (key (msgOf (out ω)))) (z₁ (msgOf (out ω))),
      bin (t (key (msgOf (out ω)))) (z₂ (msgOf (out ω))))) S := by
    intro ω hω ω' hω' e
    simp only [Prod.mk.injEq] at e
    exact hinj hω hω' (hout _ _ (hA' ω hω ω' hω') (hmsg _ _ e.1 e.2.1 e.2.2))
  have hnear' : ∀ k, ∃ (c₁ : Fin n₁ → ℝ) (c₂ : Fin n₂ → ℝ), ∀ ω ∈ S,
      key (msgOf (out ω)) = k → (∀ i, |z₁ (msgOf (out ω)) i - c₁ i| ≤ R * r k) ∧
        ∀ i, |z₂ (msgOf (out ω)) i - c₂ i| ≤ R * t k := by
    intro k
    rcases S.eq_empty_or_nonempty with h0 | ⟨ω₀, hω₀⟩
    · exact ⟨0, 0, fun ω hω => by simp [h0] at hω⟩
    obtain ⟨c₁, c₂, hc⟩ := ha (A (out ω₀)) k
    exact ⟨c₁, c₂, fun ω hω hk => hc ω (hS ω hω) (hsuc ω hω) (hA' ω hω ω₀ hω₀) hk⟩
  exact card_le_of_keys_bins₂ S (fun ω => key (msgOf (out ω))) (fun ω => z₁ (msgOf (out ω)))
    (fun ω => z₂ (msgOf (out ω))) r t hr ht hR hinj' (hkey S hS hA hbin) hnear'

/-- **successor cells per matrix in the relative case** (proof of Proposition 11.1, "The cost"):
the field `hcell` of `RelExperiment` at one message, label and index.  For a fixed partner and a
fixed block matrix, the successful candidates with distinct outcomes number at most
`C_p (2R + 2)^n`.

Hypotheses:
* `hout`, `hmsg` (D): outcome = (matrix, next message); next message = (key, cell of side
  `r(key)` of the coordinates `z` of the next plane `D` and rows): "Only the original coarse
  patches and graph and row messages are counted";
* `hkey` (G): for one matrix at most `C_p` keys, the coarse patches ("with no random depth": no
  scale index);
* `hnear` (Lemma 9.6 `dist_transport_le`, with the graph forecast of Lemma 11.6; G: smooth
  coordinates): "For each such matrix apply Lemma 9.6 to `D` with width `cd` … the graph error in
  units of the successor mesh is at most a constant times
  `e^{2h} e^{-10h} cd/(cde^{-h}) = e^{-7h}`": for almost every partner, the coordinates are within
  `R` meshes of a common point. The proof is the cell count `card_le_of_keys_bins` ("There are
  boundedly many successor cells for this matrix"). -/
theorem rel_cell_count {X O Msg Pt α : Type*} [MeasurableSpace Pt] [DecidableEq X]
    [DecidableEq α] {d n : ℕ} (κ : Measure Pt) (Cand : X → Prop) (out : X → O)
    (Suc : X → Set Pt) (A : O → Matrix (Fin d) (Fin d) ℝ) (msgOf : O → Msg) (key : Msg → α)
    (z : Msg → Fin n → ℝ) (r : α → ℝ) (hr : ∀ a, 0 < r a) {R Cp : ℝ} (hR : 0 ≤ R)
    (hout : ∀ o o', A o = A o' → msgOf o = msgOf o' → o = o')
    (hmsg : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z μ) = bin (r (key μ')) (z μ') → μ = μ')
    (hkey : ∀ T : Finset X, (∀ ω ∈ T, Cand ω) → (∀ ω ∈ T, ∀ ω' ∈ T, A (out ω) = A (out ω')) →
      ((T.image fun ω => key (msgOf (out ω))).card : ℝ) ≤ Cp)
    (hnear : ∀ᵐ a ∂κ, ∀ B : Matrix (Fin d) (Fin d) ℝ, ∀ k : α, ∃ ctr : Fin n → ℝ, ∀ ω, Cand ω →
      a ∈ Suc ω → A (out ω) = B → key (msgOf (out ω)) = k →
        ∀ i, |z (msgOf (out ω)) i - ctr i| ≤ R * r k) :
    ∀ S : Finset X, (∀ ω ∈ S, Cand ω) → Set.InjOn out S →
      (∀ ω ∈ S, ∀ ω' ∈ S, A (out ω) = A (out ω')) →
      ∀ᵐ a ∂κ, (∀ ω ∈ S, a ∈ Suc ω) → (S.card : ℝ) ≤ Cp * (2 * R + 2) ^ n := by
  intro S hS hinj hA
  filter_upwards [hnear] with a ha hsuc
  have hinj' : Set.InjOn (fun ω => (key (msgOf (out ω)),
      bin (r (key (msgOf (out ω)))) (z (msgOf (out ω))))) S := by
    intro ω hω ω' hω' e
    simp only [Prod.mk.injEq] at e
    exact hinj hω hω' (hout _ _ (hA ω hω ω' hω') (hmsg _ _ e.1 e.2))
  have hnear' : ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ S, key (msgOf (out ω)) = k →
      ∀ i, |z (msgOf (out ω)) i - ctr i| ≤ R * r k := by
    intro k
    rcases S.eq_empty_or_nonempty with h0 | ⟨ω₀, hω₀⟩
    · exact ⟨0, fun ω hω => by simp [h0] at hω⟩
    obtain ⟨ctr, hctr⟩ := ha (A (out ω₀)) k
    exact ⟨ctr, fun ω hω hk => hctr ω (hS ω hω) (hsuc ω hω) (hA ω hω ω₀ hω₀) hk⟩
  exact card_le_of_keys_bins S (fun ω => key (msgOf (out ω))) (fun ω => z (msgOf (out ω))) r hr
    hR hinj' (hkey S hS hA) hnear'

/-! ### Gaps with second-row bins -/

/-- **gaps in the mixed case** (Section 10.5: "use the gap estimate of Section 9.3"): the field
`hgapc` of `MixedExperiment` at one label, index, gap length `l` and current message `m₀`.  As
`DiscreteLoss.gap_count` ("Lemma 9.4, with `l` in place of `h` and `J ≤ (Ce^l)^{dim V}`, bounds
the number of matrix and next-row pairs by `O(e^{2l dim V})`"), except that the keys and the
cells of the next planes are bounded **per pair of matrix and next row bin** of side `ρ_b`:
for `ℓ > 0` the messages carry the second-row bin ("For `ℓ > 0` include a full second-row bin of
side `ε_h` in the kernel and in the count"), so for one matrix alone the keys are not `O(1 + l)`.
The hypotheses `hkey`, `hnear` are therefore weaker than those of `gap_count`; the proof is the
same (the fibers of `card_le_of_fibers` are exactly the pairs counted by `row_packing`).

Hypotheses (for every finite list of witnesses):
* `hout`, `hmsg` (D): outcome = (block matrix, next message), next message = (key, cell); the
  key contains the patches, the sign and bin of `α` and the second-row bin;
* `hkey` (G): at most `C_kl (1 + l)` keys for one pair (matrix, next row bin): "There are
  `O(1+h)` choices of sign and logarithmic bin", with `l` in place of `h`;
* `hnear` (G): for one pair and one key, the coordinates of the next planes lie within
  `R_g e^{4l}` meshes of a common point ("the projected planes have diameter at most `O(e^{4l})`
  in units of their new mesh", Section 9.3);
* `hpack` (G): the inputs of Lemma 9.4 with `R = V`, as in `gap_count`. -/
theorem gap_count_pairs {X O Msg Msg' α : Type*} [DecidableEq X] [DecidableEq α] {d n q : ℕ}
    (W : Set X) (msgX : X → Msg') (m₀ : Msg') (out : X → O) (A : O → Matrix (Fin d) (Fin d) ℝ)
    (y : X → Fin d → ℝ) (msgOf : O → Msg) (key : Msg → α) (z : Msg → Fin n → ℝ) (r : α → ℝ)
    (hr : ∀ a, 0 < r a) (l : ℕ) {ρb a₀ C C₀ Cj Ckl Rg B : ℝ} (hρb : 0 < ρb) (ha₀ : 0 < a₀)
    (ha₀' : 2 * a₀ < 1) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hCj : 0 < Cj) (hRg : 0 ≤ Rg)
    (hB : 4 * n + 2 * d ≤ B) (hq : 1 ≤ q)
    (hout : ∀ o o', A o = A o' → msgOf o = msgOf o' → o = o')
    (hmsg : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z μ) = bin (r (key μ')) (z μ') → μ = μ')
    (hkey : ∀ T : Finset X, (∀ ω ∈ T, ω ∈ W ∧ msgX ω = m₀) →
      (∀ ω ∈ T, ∀ ω' ∈ T, A (out ω) = A (out ω') ∧
        bin ρb ((Real.exp l • A (out ω)) *ᵥ y ω) = bin ρb ((Real.exp l • A (out ω')) *ᵥ y ω')) →
      ((T.image fun ω => key (msgOf (out ω))).card : ℝ) ≤ Ckl * (1 + l))
    (hnear : ∀ T : Finset X, (∀ ω ∈ T, ω ∈ W ∧ msgX ω = m₀) →
      (∀ ω ∈ T, ∀ ω' ∈ T, A (out ω) = A (out ω') ∧
        bin ρb ((Real.exp l • A (out ω)) *ᵥ y ω) = bin ρb ((Real.exp l • A (out ω')) *ᵥ y ω')) →
      ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ T,
        key (msgOf (out ω)) = k → ∀ i, |z (msgOf (out ω)) i - ctr i| ≤ Rg * Real.exp (4 * l) * r k)
    (hpack : ∀ T : Finset X, (∀ ω ∈ T, ω ∈ W ∧ msgX ω = m₀) → ∃ b : Fin d → ℝ,
      (∀ ω ∈ T, ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤
        C ^ 2 * (((Real.exp l • A (out ω)) *ᵥ v) ⬝ᵥ ((Real.exp l • A (out ω)) *ᵥ v))) ∧
      (∀ ω ∈ T, (y ω - b) ⬝ᵥ (y ω - b) ≤ (C₀ * ρb) ^ 2) ∧
      (∀ ω ∈ T, Real.sqrt (gramDet (Real.exp l • A (out ω))) ≤ (Cj * Real.exp (2 * l)) ^ d) ∧
      (∀ ω ∈ T, ∀ ω' ∈ T, ∀ w : Fin d → ℝ,
        ((Real.exp l • A (out ω)) *ᵥ (b + w - y ω)) ⬝ᵥ
          ((Real.exp l • A (out ω)) *ᵥ (b + w - y ω)) ≤ (a₀ * ρb) ^ 2 →
        ((Real.exp l • A (out ω')) *ᵥ (b + w - y ω')) ⬝ᵥ
          ((Real.exp l • A (out ω')) *ᵥ (b + w - y ω')) ≤ (a₀ * ρb) ^ 2 →
        Real.exp l • A (out ω) = Real.exp l • A (out ω'))) :
    {o | ∃ ω ∈ W, msgX ω = m₀ ∧ out ω = o}.encard ≤
      ENNReal.ofReal (Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) *
        (1 + l) ^ q * Real.exp (B * l)) := by
  classical
  set W' : Set X := {ω | ω ∈ W ∧ msgX ω = m₀} with hW'
  have hset : {o | ∃ ω ∈ W, msgX ω = m₀ ∧ out ω = o} = out '' W' := by
    ext o
    simp only [mem_ofPred_eq, mem_image, hW']
    constructor
    · rintro ⟨ω, hω, hm, rfl⟩; exact ⟨ω, ⟨hω, hm⟩, rfl⟩
    · rintro ⟨ω, ⟨hω, hm⟩, rfl⟩; exact ⟨ω, hω, hm, rfl⟩
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hel : 0 < Real.exp l := Real.exp_pos _
  have hCkl : 0 ≤ Ckl := by
    have := hkey ∅ (by simp) (by simp)
    simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero] at this
    by_contra hneg
    push Not at hneg
    have : Ckl * (1 + l) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  set L : X → Matrix (Fin d) (Fin d) ℝ := fun ω => Real.exp l • A (out ω) with hL
  set Xb : ℝ := Ckl * (1 + l) * (2 * (Rg * Real.exp (4 * l)) + 2) ^ n with hXb
  set Yb : ℝ := 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * (Cj * Real.exp (2 * l)) ^ d with hYb
  have hcount : ∀ S : Finset X, (∀ ω ∈ S, ω ∈ W') → Set.InjOn out S → (S.card : ℝ) ≤ Xb * Yb := by
    intro S hS hinj
    refine DiscreteAssembly.card_le_of_fibers S (fun ω => (L ω, bin ρb (L ω *ᵥ y ω)))
      (by positivity) (fun U hU hc => ?_) (fun U hU hinjU => ?_)
    · -- one matrix and row bin: the next messages
      have hUW : ∀ ω ∈ U, ω ∈ W ∧ msgX ω = m₀ := fun ω hω => hS ω (hU hω)
      have hA : ∀ ω ∈ U, ∀ ω' ∈ U, A (out ω) = A (out ω') := by
        intro ω hω ω' hω'
        have e := congrArg Prod.fst (hc ω hω ω' hω')
        simp only [hL] at e
        have := congrArg (fun M => (Real.exp l)⁻¹ • M) e
        simpa [smul_smul, inv_mul_cancel₀ hel.ne'] using this
      have hP : ∀ ω ∈ U, ∀ ω' ∈ U, A (out ω) = A (out ω') ∧
          bin ρb ((Real.exp l • A (out ω)) *ᵥ y ω) =
            bin ρb ((Real.exp l • A (out ω')) *ᵥ y ω') :=
        fun ω hω ω' hω' => ⟨hA ω hω ω' hω', congrArg Prod.snd (hc ω hω ω' hω')⟩
      refine card_le_of_keys_bins U (fun ω => key (msgOf (out ω))) (fun ω => z (msgOf (out ω)))
        r hr (by positivity) (fun ω hω ω' hω' e => ?_) (hkey U hUW hP) ?_
      · simp only [Prod.mk.injEq] at e
        exact hinj (hU hω) (hU hω') (hout _ _ (hA ω hω ω' hω') (hmsg _ _ e.1 e.2))
      · intro k
        obtain ⟨ctr, hctr⟩ := hnear U hUW hP k
        exact ⟨ctr, fun ω hω hk i => hctr ω hω hk i⟩
    · -- distinct pairs of matrix and row bin: Lemma 9.4 with `R = V`
      obtain ⟨b, hinv, hyb, hJac, hcont⟩ := hpack U fun ω hω => hS ω (hU hω)
      refine row_packing U L y (1 : Matrix (Fin d) (Fin d) ℝ) (by simp) b hρb ha₀ ha₀' hC hC₀
        (by positivity) (fun i hi j hj hij e => hij (hinjU hi hj e)) hinv hyb
        (fun i _ => ⟨y i - b, ?_⟩) (fun i hi => by rw [mul_one]; exact hJac i hi)
        (fun i hi j hj w h1 h2 => ?_)
      · simp only [Matrix.one_mulVec, add_sub_cancel, sub_self, Matrix.mulVec_zero,
          dotProduct_zero]
        positivity
      · rw [Matrix.one_mulVec] at h1 h2
        exact hcont i hi j hj w h1 h2
  have h1 := encard_image_le W' out hcount
  rw [hset]
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the arithmetic
  have he4 : 1 ≤ Real.exp (4 * l) := Real.one_le_exp (by positivity)
  have hX : Xb ≤ Ckl * (2 * Rg + 2) ^ n * ((1 + l) * Real.exp (4 * n * l)) := by
    rw [hXb]
    have : 2 * (Rg * Real.exp (4 * l)) + 2 ≤ (2 * Rg + 2) * Real.exp (4 * l) := by nlinarith
    calc Ckl * (1 + l) * (2 * (Rg * Real.exp (4 * l)) + 2) ^ n
        ≤ Ckl * (1 + l) * ((2 * Rg + 2) * Real.exp (4 * l)) ^ n := by gcongr
      _ = Ckl * (2 * Rg + 2) ^ n * ((1 + l) * Real.exp (4 * n * l)) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  have hY : Yb = 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d * Real.exp (2 * d * l) := by
    rw [hYb, mul_pow, ← Real.exp_natCast_mul]; ring_nf
  have hq' : 1 + (l : ℝ) ≤ (1 + l) ^ q := by
    calc 1 + (l : ℝ) = (1 + l) ^ 1 := (pow_one _).symm
      _ ≤ (1 + l) ^ q := pow_le_pow_right₀ (by linarith) hq
  have hexp : Real.exp (4 * n * l) * Real.exp (2 * d * l) ≤ Real.exp (B * l) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hY0 : 0 ≤ Yb := by rw [hYb]; positivity
  calc Xb * Yb ≤ Ckl * (2 * Rg + 2) ^ n * ((1 + l) * Real.exp (4 * n * l)) * Yb :=
        mul_le_mul_of_nonneg_right hX hY0
    _ = Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) *
          (1 + l) * (Real.exp (4 * n * l) * Real.exp (2 * d * l)) := by rw [hY]; ring
    _ ≤ Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) *
          (1 + l) ^ q * Real.exp (B * l) := by
        have h0 : 0 ≤ Ckl * (2 * Rg + 2) ^ n * (2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ d * Cj ^ d) := by
          have : 0 ≤ (2 * (C₀ + C * a₀) / a₀) := by positivity
          positivity
        gcongr

/-! ### The radius and distance inputs of Lemma 9.4 in the mixed case -/

section Pack

variable {d m : ℕ}

/-- rows in one bin of side `ρ` are within `√d ρ` of each other -/
theorem sq_le_of_bin_eq {ρ : ℝ} (hρ : 0 < ρ) {y b : Fin d → ℝ} (h : bin ρ y = bin ρ b) :
    (y - b) ⬝ᵥ (y - b) ≤ d * ρ ^ 2 := by
  have hk : ∀ k, (y k - b k) * (y k - b k) ≤ ρ ^ 2 := by
    intro k
    have e : ⌊y k / ρ⌋ = ⌊b k / ρ⌋ := congrFun h k
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e
    rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ] at h1
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
  calc (y - b) ⬝ᵥ (y - b) = ∑ k, (y k - b k) * (y k - b k) := by
        simp [dotProduct, Pi.sub_apply]
    _ ≤ ∑ _k : Fin d, ρ ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = d * ρ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **the distance input of Lemma 9.4 in the mixed case** ("For `ℓ > 0` take `ρ_b = ε_h` and one
successful source as reference, with `b = y_0` and `R = D̃_0`.  The two meshes give a gap
`O(r_j + t_j)` to `R` … restrict to visits with `r_j + t_j ≤ ε_h e^{-4h}`.  The distance …
assumption of Lemma 9.4 follows, since `y_i ∈ D̃_i`").

Hypotheses: `hb` (D): `b = y₀ ∈ D̃₀ = R = range Q`; `hy` (D): `y_i ∈ D̃_i`; `hgap` (G): "The two
meshes give a gap `O(r_j + t_j)` to `R`", `dist(v, R) ≤ g |v|` on `D̃_i`, `g ≤ C_g (r + t)`;
`hyC` (G): the rows are bounded on the compact patches; `hrt0`, `hrt` (D): the meshes and the
restriction
`r_j + t_j ≤ ρ_b e^{-4h}`.  Conclusion: the distance field of `PackRow`, for `C_g C_y < C₀`. -/
theorem pack_dist_of_gap (Q : Matrix (Fin d) (Fin m) ℝ) {b y : Fin d → ℝ}
    (Dt : Submodule ℝ (Fin d → ℝ)) {g Cg Cy C₀ ρb r t : ℝ} {h : ℝ} (hρb : 0 < ρb)
    (hCg : 0 ≤ Cg) (hCy : 0 ≤ Cy) (hC₀ : Cg * Cy < C₀)
    (hb : b ∈ LinearMap.range Q.mulVecLin) (hy : y ∈ Dt)
    (hgap : ∀ v ∈ Dt, distTo (LinearMap.range Q.mulVecLin) v ≤ g * eucl v)
    (hg : g ≤ Cg * (r + t)) (hyC : eucl y ≤ Cy) (hrt0 : 0 ≤ r + t)
    (hrt : r + t ≤ ρb * Real.exp (-(4 * h))) :
    ∃ w : Fin m → ℝ,
      (b + Q *ᵥ w - y) ⬝ᵥ (b + Q *ᵥ w - y) ≤ (C₀ * ρb * Real.exp (-(4 * h))) ^ 2 := by
  set R := LinearMap.range Q.mulVecLin with hR
  set δ : ℝ := ρb * Real.exp (-(4 * h)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hd : distTo R y ≤ Cg * Cy * δ := by
    calc distTo R y ≤ g * eucl y := hgap y hy
      _ ≤ (Cg * (r + t)) * eucl y := mul_le_mul_of_nonneg_right hg (eucl_nonneg _)
      _ ≤ (Cg * (r + t)) * Cy := mul_le_mul_of_nonneg_left hyC (mul_nonneg hCg hrt0)
      _ ≤ (Cg * δ) * Cy := by gcongr
      _ = Cg * Cy * δ := by ring
  obtain ⟨e, he, hlt⟩ := exists_eucl_sub_lt R y (ε := (C₀ - Cg * Cy) * δ)
    (mul_pos (by linarith) hδ0)
  obtain ⟨we, rfl⟩ := he
  obtain ⟨wb, rfl⟩ := hb
  refine ⟨we - wb, ?_⟩
  have e1 : Q.mulVecLin wb + Q *ᵥ (we - wb) - y = -(y - Q.mulVecLin we) := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sub]
    abel
  have hle : eucl (y - Q.mulVecLin we) ≤ C₀ * ρb * Real.exp (-(4 * h)) := by
    have : eucl (y - Q.mulVecLin we) < Cg * Cy * δ + (C₀ - Cg * Cy) * δ := by linarith
    rw [hδ] at this
    linarith
  rw [e1, neg_dotProduct, dotProduct_neg, neg_neg]
  exact (eucl_le_iff _ (le_trans (eucl_nonneg _) hle)).1 hle

/-- **the row-packing inputs at one candidate in the mixed case, `ℓ > 0`** (Section 10.5,
"Matrices and rows"): the radius and distance fields of `PackRow` are derived ("The distance and
radius assumptions of Lemma 9.4 follow, since `y_i ∈ D̃_i` and all the rows are in one bin"),
the others are geometric inputs.

Hypotheses:
* `hbin` (D): the current rows of the candidates with one message are in one bin of side
  `ρ_b = ε_h` ("For `ℓ > 0` include a full second-row bin of side `ε_h` in the kernel and in the
  count"), and `b = y₀` is the row of one of them ("one successful source as reference, with
  `b = y_0`"); `hd`: `C₀ ≥ √d`;
* `hb`, `hy`, `hgap`, `hg`, `hyC`, `hrt0`, `hrt`: those of `pack_dist_of_gap`;
* `hinv`, `hop` (G): "On the compact patches `‖e^{-h}A_i‖ + ‖L_i^{-1}‖ ≤ C`" and `‖L_i‖ ≤ C e^{2h}`;
* `hjac` (G + E Remark 9.5): "The same frame determinant as above at a backward block, now with
  both ends in earlier patches, gives `Jac(A_i|_{D̃_i}) ≪ e^{(-Λ_ℓ+ε)h}` on good blocks …
  Changing the reference plane as in Remark 9.5 costs a bounded factor": the data of
  Remark 9.5 (`jac_ref_plane_le`) at the plane `D̃_i`. -/
theorem mixed_packRow (Q : Matrix (Fin d) (Fin m) ℝ) {b y : Fin d → ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (Dt : Submodule ℝ (Fin d → ℝ))
    {ρb C C₀ K lamJ γ h g Cg Cy r t : ℝ} (hρb : 0 < ρb) (hCg : 0 ≤ Cg) (hCy : 0 ≤ Cy)
    (hC₀ : Cg * Cy < C₀) (hd : (d : ℝ) ≤ C₀ ^ 2) (hbin : bin ρb y = bin ρb b)
    (hb : b ∈ LinearMap.range Q.mulVecLin) (hy : y ∈ Dt)
    (hgap : ∀ v ∈ Dt, distTo (LinearMap.range Q.mulVecLin) v ≤ g * eucl v)
    (hg : g ≤ Cg * (r + t)) (hyC : eucl y ≤ Cy) (hrt0 : 0 ≤ r + t)
    (hrt : r + t ≤ ρb * Real.exp (-(4 * h)))
    (hinv : ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ C ^ 2 * (((Real.exp h • A) *ᵥ v) ⬝ᵥ ((Real.exp h • A) *ᵥ v)))
    (hop : ∀ v : Fin d → ℝ, ((Real.exp h • A) *ᵥ v) ⬝ᵥ ((Real.exp h • A) *ᵥ v) ≤
      (C * Real.exp (2 * h)) ^ 2 * (v ⬝ᵥ v))
    (hjac : ∃ (Pi Ni : Matrix (Fin d) (Fin m) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (an bn η : ℝ),
      Pi.transpose * Pi = 1 ∧ Pi.transpose * Ni = 0 ∧ 0 ≤ an ∧ 0 ≤ bn ∧ 0 ≤ η ∧
      (∀ v : Fin d → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ an ^ 2 * (v ⬝ᵥ v)) ∧
      (∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ bn ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))) ∧
      (∀ w : Fin m → ℝ, (Ni *ᵥ w) ⬝ᵥ (Ni *ᵥ w) ≤ η ^ 2 * (w ⬝ᵥ w)) ∧
      an * bn * η ≤ 1 ∧ Pi + Ni = Q * G ∧
      Real.sqrt (gramDet (A * Pi)) ≤ K * Real.exp ((-lamJ + γ) * h)) :
    PackRow ρb C C₀ K lamJ γ h Q b A y := by
  refine ⟨hinv, ?_, hop, pack_dist_of_gap Q Dt hρb hCg hCy hC₀ hb hy hgap hg hyC hrt0 hrt, hjac⟩
  calc (y - b) ⬝ᵥ (y - b) ≤ d * ρb ^ 2 := sq_le_of_bin_eq hρb hbin
    _ ≤ C₀ ^ 2 * ρb ^ 2 := by gcongr
    _ = (C₀ * ρb) ^ 2 := by ring

end Pack

end MixedRelCounts

end RationalBilliards
