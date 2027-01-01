/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.ContractingSpace

/-!
# Lemma 11.5 for degenerate pencils

`PencilApprox.two_interval_all`: (11.5) for all normalized pencils follows from (11.5) for the
pencils that vanish nowhere, by approximation: a degenerate pencil is a limit of normalized pencils
without zeros. Paper: tex 4699, 4688–4689.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace RationalBilliards
namespace PencilApprox

open MixedCase StageRelV6

variable {d i : ℕ}

/-- the wedge norm of a vector orthogonal to a unit frame is its Euclidean norm -/
lemma sqrt_gram_snoc_of_orth {M : Matrix (Fin d) (Fin i) ℝ} (hM : gramDet M = 1)
    {x : Fin d → ℝ} (hx : M.transpose *ᵥ x = 0) :
    Real.sqrt (gramDet (snocCol M x)) = eucl x := by
  rw [gramDet_snocCol_of_orth M x hx, hM, one_mul]
  rfl

lemma eucl_smul (a : ℝ) (x : Fin d → ℝ) : eucl (a • x) = |a| * eucl x := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma continuous_eucl : Continuous (eucl : (Fin d → ℝ) → ℝ) :=
  (continuous_id.dotProduct continuous_id).sqrt

/-- the volume of `T [M | x]` is continuous in `x` -/
lemma continuous_sqrt_gram (M : Matrix (Fin d) (Fin i) ℝ) (T : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun x : Fin d → ℝ => Real.sqrt (gramDet (T * snocCol M x)) := by
  have hs : Continuous fun x : Fin d → ℝ => snocCol M x := by
    refine continuous_pi fun a => continuous_pi fun k => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [snocCol_last]
      exact continuous_apply a
    · simp only [snocCol_castSucc]
      exact continuous_const
  have hm : Continuous fun x : Fin d → ℝ => T * snocCol M x := continuous_const.matrix_mul hs
  exact ((hm.matrix_transpose.matrix_mul hm).matrix_det).sqrt

/-- a direction orthogonal to a frame and off a given line, when the complement has
dimension at least two -/
lemma exists_perp_off_line {M : Matrix (Fin d) (Fin i) ℝ} (hM : gramDet M = 1)
    (hdim : i + 2 ≤ d) (w : Fin d → ℝ) :
    ∃ f : Fin d → ℝ, M.transpose *ᵥ f = 0 ∧ ∀ c : ℝ, f ≠ c • w := by
  have hfr := finrank_colPerp M (by rw [hM]; exact one_pos)
  have hnle : ¬ ((colPerp M : Set (En d)) ⊆ Submodule.span ℝ {WithLp.toLp 2 w}) := by
    intro hle
    have h1 := Submodule.finrank_mono (SetLike.coe_subset_coe.1 hle)
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({WithLp.toLp 2 w} : Set (En d))) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({WithLp.toLp 2 w} : Set (En d))
      simpa using this
    omega
  obtain ⟨y, hyW, hyL⟩ := Set.not_subset.1 hnle
  refine ⟨WithLp.ofLp y, (mem_colPerp).1 hyW, fun c hc => hyL ?_⟩
  have : y = c • WithLp.toLp 2 w := by
    rw [← WithLp.toLp_smul, ← hc]
  rw [this]
  exact Submodule.smul_mem _ c (Submodule.subset_span rfl)

/-- **Lemma 11.5 for degenerate pencils by approximation.**  At a unit frame `M` whose
orthogonal complement has dimension at least two, if the two-interval estimate holds for all
normalized pencils `v + s w ⊥ M` that never vanish (`v + b w ≠ 0` for every `b`, the pencils
on which the wedge at the intermediate point is nondegenerate, `Exc115InB.hW`), then it holds
for all normalized pencils `⊥ M`.  Proof: a degenerate pencil `v = -b₀ w` is the limit of the
normalized non-vanishing pencils `c_t⁻¹ (v + t f, w)` (`f ⊥ M` off the line of `w`); for
fixed `s` the volume is continuous in the pencil, so every `s` of the limit set lies in all
but finitely many of the approximating sets, and continuity from below of the (outer)
Lebesgue measure bounds its measure by `δ`. -/
theorem two_interval_all {M : Matrix (Fin d) (Fin i) ℝ} (hM : gramDet M = 1) (hdim : i + 2 ≤ d)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) {thr δ : ℝ}
    (h : ∀ v w : Fin d → ℝ, M.transpose *ᵥ v = 0 → M.transpose *ᵥ w = 0 →
      Real.sqrt (gramDet (snocCol M v)) + Real.sqrt (gramDet (snocCol M w)) = 1 →
      (∀ b : ℝ, v + b • w ≠ 0) →
      (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
        Real.sqrt (gramDet (T s * snocCol M (v + s • w))) < thr}).toReal ≤ δ)
    (v w : Fin d → ℝ) (hv : M.transpose *ᵥ v = 0) (hw : M.transpose *ᵥ w = 0)
    (hn : Real.sqrt (gramDet (snocCol M v)) + Real.sqrt (gramDet (snocCol M w)) = 1) :
    (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
        Real.sqrt (gramDet (T s * snocCol M (v + s • w))) < thr}).toReal ≤ δ := by
  by_cases hnd : ∀ b : ℝ, v + b • w ≠ 0
  · exact h v w hv hw hn hnd
  push Not at hnd
  obtain ⟨b₀, hb₀⟩ := hnd
  rw [sqrt_gram_snoc_of_orth hM hv, sqrt_gram_snoc_of_orth hM hw] at hn
  have hvb : v = -(b₀ • w) := eq_neg_of_add_eq_zero_left hb₀
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [smul_zero, neg_zero] at hvb
    subst hvb
    have : eucl (0 : Fin d → ℝ) = 0 := by simp [eucl]
    rw [this] at hn
    norm_num at hn
  have hwpos : 0 < eucl w := by
    rw [eucl_eq_norm]
    exact norm_pos_iff.2 (by simpa using hw0)
  obtain ⟨f, hfM, hfw⟩ := exists_perp_off_line hM hdim w
  -- the approximating pencils
  set c : ℝ → ℝ := fun t => eucl (v + t • f) + eucl w with hc
  have hcpos : ∀ t, 0 < c t := fun t => add_pos_of_nonneg_of_pos (eucl_nonneg _) hwpos
  have hc0 : c 0 = 1 := by simp only [hc, zero_smul, add_zero]; exact hn
  set p : ℝ → Fin d → ℝ := fun t => (c t)⁻¹ • (v + t • f) with hp
  set q : ℝ → Fin d → ℝ := fun t => (c t)⁻¹ • w with hq
  have hpM : ∀ t, M.transpose *ᵥ p t = 0 := fun t => by
    simp only [hp, Matrix.mulVec_smul, Matrix.mulVec_add, hv, hfM, add_zero, smul_zero]
  have hqM : ∀ t, M.transpose *ᵥ q t = 0 := fun t => by
    simp only [hq, Matrix.mulVec_smul, hw, smul_zero]
  have hpq : ∀ t, Real.sqrt (gramDet (snocCol M (p t))) +
      Real.sqrt (gramDet (snocCol M (q t))) = 1 := fun t => by
    rw [sqrt_gram_snoc_of_orth hM (hpM t), sqrt_gram_snoc_of_orth hM (hqM t)]
    simp only [hp, hq, eucl_smul, abs_inv, abs_of_pos (hcpos t)]
    rw [← mul_add]
    exact inv_mul_cancel₀ (hcpos t).ne'
  have hnz : ∀ t, t ≠ 0 → ∀ b : ℝ, p t + b • q t ≠ 0 := fun t ht b hzero => by
    have h1 : (c t)⁻¹ • (v + t • f + b • w) = 0 := by
      rw [smul_add, ← hzero]; simp only [hp, hq, smul_add]
      rw [smul_comm b]
    rw [smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (inv_ne_zero (hcpos t).ne') h1
    · apply hfw (t⁻¹ * (b₀ - b))
      rw [hvb] at h1
      have h2 : t • f = (b₀ - b) • w := by
        rw [sub_smul]
        linear_combination (exp := 1) h1
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ ht, one_smul]
  -- continuity of the pencils in `t`
  have hcc : Continuous c := (continuous_eucl.comp (continuous_const.add
    (continuous_id.smul continuous_const))).add continuous_const
  have hpc : Continuous p := (hcc.inv₀ fun t => (hcpos t).ne').smul
    (continuous_const.add (continuous_id.smul continuous_const))
  have hqc : Continuous q := (hcc.inv₀ fun t => (hcpos t).ne').smul continuous_const
  have hp0 : p 0 = v := by simp only [hp, hc0, inv_one, one_smul, zero_smul, add_zero]
  have hq0 : q 0 = w := by simp only [hq, hc0, inv_one, one_smul]
  -- the approximating sets
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht
  have ht0 : ∀ n, t n ≠ 0 := fun n => by simp only [ht]; positivity
  have htt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set An : ℕ → Set ℝ := fun n => {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
    Real.sqrt (gramDet (T s * snocCol M (p (t n) + s • q (t n)))) < thr} with hAn
  have hAnr : ∀ n, (volume (An n)).toReal ≤ δ := fun n =>
    h (p (t n)) (q (t n)) (hpM _) (hqM _) (hpq _) (hnz _ (ht0 n))
  have hfin : ∀ S : Set ℝ, S ⊆ Icc (-1 : ℝ) 1 → volume S ≠ ⊤ := fun S hS =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hS)
  have hAnle : ∀ n, volume (An n) ≤ ENNReal.ofReal δ := fun n => by
    rw [← ENNReal.ofReal_toReal (hfin (An n) fun s hs => hs.1)]
    exact ENNReal.ofReal_le_ofReal (hAnr n)
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg.trans (hAnr 0)
  -- the limit set is contained in the lim inf of the approximating sets
  set A : Set ℝ := {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
    Real.sqrt (gramDet (T s * snocCol M (v + s • w))) < thr} with hA
  set B : ℕ → Set ℝ := fun N => ⋂ n, ⋂ (_ : N ≤ n), An n with hB
  have hBm : Monotone B := fun N N' hNN' s hs => by
    simp only [hB, mem_iInter] at hs ⊢
    exact fun n hn => hs n (hNN'.trans hn)
  have hsub : A ⊆ ⋃ N, B N := by
    intro s hs
    have hcont : Continuous fun τ : ℝ =>
        Real.sqrt (gramDet (T s * snocCol M (p τ + s • q τ))) :=
      (continuous_sqrt_gram M (T s)).comp (hpc.add (hqc.const_smul s))
    have htend : Tendsto (fun n => Real.sqrt (gramDet (T s * snocCol M
        (p (t n) + s • q (t n))))) atTop
        (𝓝 (Real.sqrt (gramDet (T s * snocCol M (v + s • w))))) := by
      have := (hcont.tendsto 0).comp htt
      simp only [hp0, hq0] at this
      exact this
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually_lt_const hs.2)
    refine mem_iUnion.2 ⟨N, ?_⟩
    simp only [hB, mem_iInter]
    exact fun n hn => ⟨hs.1, hN n hn⟩
  have hvol : volume A ≤ ENNReal.ofReal δ := by
    refine (measure_mono hsub).trans ?_
    rw [hBm.measure_iUnion]
    refine iSup_le fun N => (measure_mono fun s hs => ?_).trans (hAnle N)
    simp only [hB, mem_iInter] at hs
    exact hs N le_rfl
  exact ENNReal.toReal_le_of_le_ofReal hδ hvol

end PencilApprox
end RationalBilliards

namespace RationalBilliards
namespace StageRelV7

open MixedCase

open Classical in
/-- **The exceptional set of Lemma 11.5 with the degenerate pencils adjoined.** Same centers, law,
transports, exceptional set `B` and bound as `E`; the parameters are those of `E` together with
tagged quadruples `(z₀, M, v, w)`: such a parameter is admissible when, if `z₀ ∉ B`, the
two-interval estimate (11.5) holds at the center `z₀` for the pencil `v + s w` on the frame `M`; at
any other center it is read as the default admissible parameter `q₀ ∈ E.S`. `hoff` holds by
construction (`E.hoff` for the parameters of `E` and the default, the admissibility condition at
`z₀`). This only repackages, at each center, statements already proved there
(`PencilApprox.two_interval_all`): nothing is assumed. -/
noncomputable def Exc115.ext {Λ D η' : ℝ} {L m d i : ℕ} (E : Exc115 Λ D η' L m d i)
    (hS : E.S.Nonempty) : Exc115 Λ D η' L m d i where
  Z := E.Z
  mZ := E.mZ
  ν := E.ν
  T := E.T
  P := E.P ⊕ (E.Z × Matrix (Fin d) (Fin i) ℝ × (Fin d → ℝ) × (Fin d → ℝ))
  S := Sum.inl '' E.S ∪ {p | ∃ (z₀ : E.Z) (M : Matrix (Fin d) (Fin i) ℝ) (v w : Fin d → ℝ),
    p = Sum.inr (z₀, M, v, w) ∧ (z₀ ∉ E.B → (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
      Real.sqrt (gramDet (E.T z₀ s * snocCol M (v + s • w))) <
        Real.exp (Λ * (L * m) - D * m)}).toReal ≤ η')}
  Mf z p := Sum.elim (E.Mf z) (fun r => if z = r.1 then r.2.1 else E.Mf z hS.some) p
  vf z p := Sum.elim (E.vf z) (fun r => if z = r.1 then r.2.2.1 else E.vf z hS.some) p
  wf z p := Sum.elim (E.wf z) (fun r => if z = r.1 then r.2.2.2 else E.wf z hS.some) p
  B := E.B
  hBm := E.hBm
  bound := E.bound
  hνB := E.hνB
  hoff z hz p hp := by
    rcases hp with ⟨q, hq, rfl⟩ | ⟨z₀, M, v, w, rfl, hok⟩
    · exact E.hoff z hz q hq
    · by_cases h : z = z₀
      · subst h
        simp only [Sum.elim_inr, ite_true]
        exact hok hz
      · simp only [Sum.elim_inr, h, ite_false]
        exact E.hoff z hz _ hS.some_mem

lemma Exc115.ext_inr_mem {Λ D η' : ℝ} {L m d i : ℕ} (E : Exc115 Λ D η' L m d i)
    (hS : E.S.Nonempty) (z₀ : E.Z) (M : Matrix (Fin d) (Fin i) ℝ) (v w : Fin d → ℝ)
    (hok : z₀ ∉ E.B → (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
      Real.sqrt (gramDet (E.T z₀ s * snocCol M (v + s • w))) <
        Real.exp (Λ * (L * m) - D * m)}).toReal ≤ η') :
    (Sum.inr (z₀, M, v, w) : (E.ext hS).P) ∈ (E.ext hS).S :=
  Or.inr ⟨z₀, M, v, w, rfl, hok⟩

lemma Exc115.ext_frames {Λ D η' : ℝ} {L m d i : ℕ} (E : Exc115 Λ D η' L m d i)
    (hS : E.S.Nonempty) (z₀ : E.Z) (M : Matrix (Fin d) (Fin i) ℝ) (v w : Fin d → ℝ) :
    (E.ext hS).Mf z₀ (Sum.inr (z₀, M, v, w)) = M ∧ (E.ext hS).vf z₀ (Sum.inr (z₀, M, v, w)) = v ∧
      (E.ext hS).wf z₀ (Sum.inr (z₀, M, v, w)) = w := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;> simp [Exc115.ext]

end StageRelV7
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

open MeasureTheory Set
open scoped ENNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported
