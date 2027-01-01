/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.InvarianceInfo
import RationalBilliards.Sec03_Simplicity.InvarianceRescale
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The invariance lemma (Lemma 3.2): rescaling and the chain rule for the information quantities

Notation of `Sec03_Simplicity/InvarianceDefs.lean` and `Sec03_Simplicity/InvarianceInfo.lean`.  This
file proves the two facts on
the conditional mutual informations `S.info0`, `S.infoD`, `S.infoW` that drive the proof of
Lemma 3.2:

* `InvarianceSetup.integral_infoD` (rescaling): `∫ I(J_j ; 𝒟(v_j) | p) dμ` does not depend on
  `j`; it equals `∫ I(⌊2^b s⌋ ; 𝒟(v)) dμ`.  Conditionally on the first `j` digits `q` of `s`, the
  map `(s, v) ↦ (2^j s - q, v_j)` carries the law of `(s, v)` given `X = x` to that given
  `X = x' = d_{t_j} h_{q/2^j} x` (`InvarianceSetup.rescale`), it carries the block `J_j` of digits
  to the first block, and `x ↦ x'` preserves `μ`.
* `InvarianceSetup.sum_infoW_le` (chain rule): `∑_{i < M} I(J_{ib} ; W(v) | p_{ib}) ≤ log L`.
  Since `(J_j, p_j)` is a relabelling of `p_{j+b}`, the `j`-th term is
  `H(W | p_j) - H(W | p_{j+b})` and the sum telescopes.

It also contains the measurability and the trivial bounds `0 ≤ I ≤ log n` of the three
quantities, and the invariance of `ent` and `cmi` under almost everywhere equality of the maps
(`ent_congr_ae`, `cmi_congr_ae`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace RationalBilliards

/-! ### Almost everywhere equal maps -/

section Congr

variable {T : Type*} [MeasurableSpace T]

/-- The entropy only depends on the almost everywhere class of the map. -/
theorem ent_congr_ae {α : Type*} [Fintype α] {κ : Measure T} {A A' : T → α}
    (h : A =ᵐ[κ] A') : ent κ A = ent κ A' := by
  unfold ent
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [measureReal_def, measureReal_def, measure_congr (h.preimage {a})]

/-- The conditional mutual information only depends on the almost everywhere classes of the
maps. -/
theorem cmi_congr_ae {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {κ : Measure T}
    {A A' : T → α} {B B' : T → β} {C C' : T → γ}
    (hA : A =ᵐ[κ] A') (hB : B =ᵐ[κ] B') (hC : C =ᵐ[κ] C') :
    cmi κ A B C = cmi κ A' B' C' := by
  unfold cmi
  rw [ent_congr_ae (hA.prodMk hC), ent_congr_ae (hB.prodMk hC),
    ent_congr_ae (hA.prodMk (hB.prodMk hC)), ent_congr_ae hC]

end Congr

/-! ### Splitting off a block of binary digits -/

/-- Splitting `m < 2^(j+b)` into its last `b` binary digits and the remaining `j` digits. -/
private def splitFin (b j : ℕ) (m : Fin (2 ^ (j + b))) : Fin (2 ^ b) × Fin (2 ^ j) :=
  (⟨m % 2 ^ b, Nat.mod_lt _ (by positivity)⟩,
    ⟨m / 2 ^ b, Nat.div_lt_of_lt_mul (m.2.trans_eq (by rw [pow_add, mul_comm]))⟩)

private lemma splitFin_injective (b j : ℕ) : Function.Injective (splitFin b j) := by
  intro m m' h
  simp only [splitFin, Prod.mk.injEq, Fin.mk.injEq] at h
  apply Fin.ext
  rw [← Nat.div_add_mod (m : ℕ) (2 ^ b), ← Nat.div_add_mod (m' : ℕ) (2 ^ b), h.1, h.2]

/-- The next block of digits together with the first `j` digits is a relabelling of the first
`j + b` digits. -/
private lemma splitFin_pref (b j : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (dig b j s, pref j s) = splitFin b j (pref (j + b) s) := by
  have h := dig_eq b j hs
  have hd : (dig b j s : ℕ) < 2 ^ b := (dig b j s).2
  simp only [splitFin, Prod.mk.injEq]
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · simp only [h]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  · simp only [h]
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hd, add_zero]

namespace InvarianceSetup

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
  (S : InvarianceSetup Ω Y)

/-- Under `S.kap x`, the coordinate `s` lies in `[0, 1)` almost surely. -/
lemma ae_kap_fst_mem (x : Ω) : ∀ᵐ p ∂S.kap x, p.1 ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_iff]
  have h := S.kap_fst x (measurableSet_Ico (a := (0 : ℝ)) (b := 1)).compl
  have h2 : lam (Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [lam, Measure.restrict_apply measurableSet_Ico.compl]
    simp
  rw [h2] at h
  exact h

private lemma measurable_vj_pair (j : ℕ) (x : Ω) :
    Measurable fun p : ℝ × Y => S.vj j x p.1 p.2 :=
  (S.measurable_rescale_map j 0 x).snd

/-! ### Measurability and bounds -/

lemma measurable_info0 (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) :
    Measurable (S.info0 b 𝒟) := by
  have hA : Measurable fun p : Ω × ℝ × Y => dig b 0 p.2.1 :=
    (measurable_dig b 0).comp measurable_snd.fst
  have hB : Measurable fun p : Ω × ℝ × Y => 𝒟 p.2.2 := h𝒟.comp measurable_snd.snd
  have hC : Measurable fun _ : Ω × ℝ × Y => () := measurable_const
  have h := measurable_cmi_kernel S.kap hA hB hC
  exact h

lemma info0_nonneg (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (x : Ω) :
    0 ≤ S.info0 b 𝒟 x :=
  cmi_nonneg ((measurable_dig b 0).comp measurable_fst) (h𝒟.comp measurable_snd)
    measurable_const

lemma info0_le (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (x : Ω) :
    S.info0 b 𝒟 x ≤ Real.log n := by
  have h := cmi_le_log_card (κ := S.kap x) ((measurable_dig b 0).comp measurable_fst)
    (h𝒟.comp measurable_snd) (measurable_const (a := ()))
  rw [Fintype.card_fin] at h
  exact h

lemma measurable_infoD (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (j : ℕ) :
    Measurable (S.infoD b 𝒟 j) := by
  have hA : Measurable fun p : Ω × ℝ × Y => dig b j p.2.1 :=
    (measurable_dig b j).comp measurable_snd.fst
  have hB : Measurable fun p : Ω × ℝ × Y => 𝒟 (S.vj j p.1 p.2.1 p.2.2) :=
    h𝒟.comp (S.measurable_vj j)
  have hC : Measurable fun p : Ω × ℝ × Y => pref j p.2.1 :=
    (measurable_pref j).comp measurable_snd.fst
  have h := measurable_cmi_kernel S.kap hA hB hC
  exact h

lemma infoD_nonneg (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (j : ℕ) (x : Ω) :
    0 ≤ S.infoD b 𝒟 j x :=
  cmi_nonneg ((measurable_dig b j).comp measurable_fst) (h𝒟.comp (S.measurable_vj_pair j x))
    ((measurable_pref j).comp measurable_fst)

lemma infoD_le (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (j : ℕ) (x : Ω) :
    S.infoD b 𝒟 j x ≤ Real.log n := by
  have h := cmi_le_log_card (κ := S.kap x) ((measurable_dig b j).comp measurable_fst)
    (h𝒟.comp (S.measurable_vj_pair j x)) ((measurable_pref j).comp measurable_fst)
  rw [Fintype.card_fin] at h
  exact h

lemma measurable_infoW (b : ℕ) {L : ℕ} {W : Y → Fin L} (hW : Measurable W) (j : ℕ) :
    Measurable (S.infoW b W j) := by
  have hA : Measurable fun p : Ω × ℝ × Y => dig b j p.2.1 :=
    (measurable_dig b j).comp measurable_snd.fst
  have hB : Measurable fun p : Ω × ℝ × Y => W p.2.2 := hW.comp measurable_snd.snd
  have hC : Measurable fun p : Ω × ℝ × Y => pref j p.2.1 :=
    (measurable_pref j).comp measurable_snd.fst
  have h := measurable_cmi_kernel S.kap hA hB hC
  exact h

lemma infoW_nonneg (b : ℕ) {L : ℕ} {W : Y → Fin L} (hW : Measurable W) (j : ℕ) (x : Ω) :
    0 ≤ S.infoW b W j x :=
  cmi_nonneg ((measurable_dig b j).comp measurable_fst) (hW.comp measurable_snd)
    ((measurable_pref j).comp measurable_fst)

lemma infoW_le (b : ℕ) {L : ℕ} {W : Y → Fin L} (hW : Measurable W) (j : ℕ) (x : Ω) :
    S.infoW b W j x ≤ Real.log L := by
  have h := cmi_le_log_card (κ := S.kap x) ((measurable_dig b j).comp measurable_fst)
    (hW.comp measurable_snd) ((measurable_pref j).comp measurable_fst)
  rw [Fintype.card_fin] at h
  exact h

/-! ### Rescaling -/

/-- Pointwise form of the rescaling: for almost every `x`, `I(J_j ; 𝒟(v_j) | p)` at `x` is the
average over the `2^j` prefixes `q` of `I(⌊2^b s⌋ ; 𝒟(v))` at `d_{t_j} h_{q/2^j} x`. -/
private lemma infoD_eq_sum (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (j : ℕ) :
    ∀ᵐ x ∂S.μ, S.infoD b 𝒟 j x = ∑ q : Fin (2 ^ j),
      ((2 : ℝ) ^ j)⁻¹ * S.info0 b 𝒟 (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) := by
  filter_upwards [ae_all_iff.2 (S.rescale j)] with x hx
  unfold infoD
  have hP : Measurable fun p : ℝ × Y => pref j p.1 := (measurable_pref j).comp measurable_fst
  rw [cmi_eq_sum_restrict (C := fun p : ℝ × Y => pref j p.1) hP]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hset : (fun p : ℝ × Y => pref j p.1) ⁻¹' {q} = {p : ℝ × Y | pref j p.1 = q} := rfl
  rw [hset]
  have hae : ∀ᵐ p ∂(S.kap x).restrict {p : ℝ × Y | pref j p.1 = q},
      dig b j p.1 = dig b 0 ((2 : ℝ) ^ j * p.1 - (q : ℕ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_pref_fst j q),
      ae_restrict_of_ae (S.ae_kap_fst_mem x)] with p hp1 hp2
    exact dig_rescale b j hp2 hp1
  have h1 : cmi ((S.kap x).restrict {p : ℝ × Y | pref j p.1 = q}) (fun p => dig b j p.1)
      (fun p => 𝒟 (S.vj j x p.1 p.2)) (fun _ => ()) =
      cmi ((S.kap x).restrict {p : ℝ × Y | pref j p.1 = q})
        (fun p => dig b 0 ((2 : ℝ) ^ j * p.1 - (q : ℕ)))
        (fun p => 𝒟 (S.vj j x p.1 p.2)) (fun _ => ()) :=
    cmi_congr_ae hae (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  have hA : Measurable fun p : ℝ × Y => dig b 0 p.1 := (measurable_dig b 0).comp measurable_fst
  have hB : Measurable fun p : ℝ × Y => 𝒟 p.2 := h𝒟.comp measurable_snd
  have hC : Measurable fun _ : ℝ × Y => () := measurable_const
  have h2 := cmi_map (κ := (S.kap x).restrict {p : ℝ × Y | pref j p.1 = q})
    (S.measurable_rescale_map j q x) hA hB hC
  rw [h1, ← h2, hx q, cmi_smul hA hB hC, ENNReal.toReal_inv, ENNReal.toReal_pow]
  rfl

/-- **Rescaling.** The conditional mutual information between the next block of digits and the
cell of `v_j`, given the first `j` digits and `X`, does not depend on `j`. -/
theorem integral_infoD (b : ℕ) {n : ℕ} {𝒟 : Y → Fin n} (h𝒟 : Measurable 𝒟) (j : ℕ) :
    ∫ x, S.infoD b 𝒟 j x ∂S.μ = ∫ x, S.info0 b 𝒟 x ∂S.μ := by
  have hmp : ∀ q : Fin (2 ^ j),
      MeasurePreserving (fun x => S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) S.μ S.μ :=
    fun q => (S.d_pres _).comp (S.h_pres _)
  have hint : ∀ q : Fin (2 ^ j), Integrable
      (fun x => ((2 : ℝ) ^ j)⁻¹ * S.info0 b 𝒟 (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x))) S.μ := by
    intro q
    refine Integrable.const_mul ?_ _
    exact Integrable.of_mem_Icc 0 (Real.log n)
      ((S.measurable_info0 b h𝒟).comp (hmp q).measurable).aemeasurable
      (Eventually.of_forall fun x => ⟨S.info0_nonneg b h𝒟 _, S.info0_le b h𝒟 _⟩)
  have hq : ∀ q : Fin (2 ^ j),
      ∫ x, ((2 : ℝ) ^ j)⁻¹ * S.info0 b 𝒟 (S.d (tj j) (S.h ((q : ℕ) / 2 ^ j) x)) ∂S.μ =
        ((2 : ℝ) ^ j)⁻¹ * ∫ x, S.info0 b 𝒟 x ∂S.μ := by
    intro q
    have h := integral_map_of_stronglyMeasurable (μ := S.μ) (hmp q).measurable
      (S.measurable_info0 b h𝒟).stronglyMeasurable
    rw [(hmp q).map_eq] at h
    rw [integral_const_mul, h]
  rw [integral_congr_ae (S.infoD_eq_sum b h𝒟 j), integral_finsetSum _ fun q _ => hint q]
  simp only [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-! ### The chain rule along the digits -/

/-- `I(J_j ; W(v) | p_j) = H(W(v) | p_j) - H(W(v) | p_{j+b})`. -/
private lemma infoW_eq_sub (b : ℕ) {L : ℕ} (W : Y → Fin L) (j : ℕ) (x : Ω) :
    S.infoW b W j x =
      (ent (S.kap x) (fun p : ℝ × Y => (W p.2, pref j p.1))
        - ent (S.kap x) (fun p : ℝ × Y => pref j p.1))
      - (ent (S.kap x) (fun p : ℝ × Y => (W p.2, pref (j + b) p.1))
        - ent (S.kap x) (fun p : ℝ × Y => pref (j + b) p.1)) := by
  have hae : (fun p : ℝ × Y => (dig b j p.1, pref j p.1)) =ᵐ[S.kap x]
      fun p : ℝ × Y => splitFin b j (pref (j + b) p.1) := by
    filter_upwards [S.ae_kap_fst_mem x] with p hp
    exact splitFin_pref b j hp
  have h1 : ent (S.kap x) (fun p : ℝ × Y => (dig b j p.1, pref j p.1)) =
      ent (S.kap x) (fun p : ℝ × Y => pref (j + b) p.1) := by
    rw [ent_congr_ae hae]
    exact ent_comp_injective (splitFin_injective b j)
  have h2 : ent (S.kap x) (fun p : ℝ × Y => (W p.2, (dig b j p.1, pref j p.1))) =
      ent (S.kap x) (fun p : ℝ × Y => (W p.2, pref (j + b) p.1)) := by
    rw [ent_congr_ae ((EventuallyEq.refl _ (fun p : ℝ × Y => W p.2)).prodMk hae)]
    exact ent_eq_of_comp (Prod.map id (splitFin b j))
      (Function.injective_id.prodMap (splitFin_injective b j)) fun _ => rfl
  rw [infoW, cmi_eq_condEnt_sub, h1, h2]

/-- **Chain rule along the digits.** The blocks of digits `J_0, J_b, J_{2b}, …` together carry
at most `log L` nats of information about the cell `W(v)`. -/
theorem sum_infoW_le (b : ℕ) {L : ℕ} {W : Y → Fin L} (hW : Measurable W) (M : ℕ) (x : Ω) :
    ∑ i ∈ Finset.range M, S.infoW b W (i * b) x ≤ Real.log L := by
  have hWf : Measurable fun p : ℝ × Y => W p.2 := hW.comp measurable_snd
  have hP : ∀ j, Measurable fun p : ℝ × Y => pref j p.1 :=
    fun j => (measurable_pref j).comp measurable_fst
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℕ → ℝ, ∀ j, Hc j =
      ent (S.kap x) (fun p : ℝ × Y => (W p.2, pref j p.1))
        - ent (S.kap x) (fun p : ℝ × Y => pref j p.1) := ⟨_, fun _ => rfl⟩
  have hsum : ∑ i ∈ Finset.range M, S.infoW b W (i * b) x =
      ∑ i ∈ Finset.range M, (Hc (i * b) - Hc ((i + 1) * b)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.infoW_eq_sub b W (i * b) x, hHc, hHc, Nat.succ_mul]
  rw [hsum, Finset.sum_range_sub' (fun i => Hc (i * b)), Nat.zero_mul]
  have h0 : 0 ≤ Hc (M * b) := by
    rw [hHc]
    exact sub_nonneg.2 (ent_le_ent_pair hWf (hP _))
  have h1 : Hc 0 ≤ ent (S.kap x) (fun p : ℝ × Y => W p.2) := by
    rw [hHc]
    exact condEnt_le_ent hWf (hP 0)
  have h2 := ent_le_log_card (κ := S.kap x) hWf
  rw [Fintype.card_fin] at h2
  linarith

end InvarianceSetup

end RationalBilliards
