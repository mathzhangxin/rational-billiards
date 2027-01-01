/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.StageGoodBlocks
import RationalBilliards.Sec08_Matching.JointTests

/-!
# The plane data of a discrete stage from its frames

"`J ≤ (C e^l)^{dim V}`" (tex 3924–3925) from the norm bound of the return matrix
(`sqrt_gramDet_le_of_nsq`), and the plane data of the packing step of Section 9 from the frames of
the planes at good candidates (`planeData_of_framesIn`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace GridAtStage

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageLossV4 StageGoodBlocks

section Algebra

variable {d : ℕ}

lemma nsq_smul' (c : ℝ) (v : Fin d → ℝ) : nsq (c • v) = c ^ 2 * nsq v := by
  unfold nsq; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- **`J ≤ (C e^l)^{dim V}` from the norm bound** (tex 3924–3925): if `|M v| ≤ c |v|` for all
`v`, then `√ gramDet M = |det M| ≤ c^d`. -/
theorem sqrt_gramDet_le_of_nsq (M : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ v : Fin d → ℝ, nsq (M *ᵥ v) ≤ c ^ 2 * nsq v) :
    Real.sqrt (gramDet M) ≤ c ^ d := by
  have h1 : gramDet (M * 1) ≤ (c ^ 2) ^ d :=
    gramDet_mul_le_pow_of_orth (A := M) (c := c ^ 2) (fun v => hM v)
      (by rw [Matrix.transpose_one, Matrix.one_mul])
  rw [Matrix.mul_one, ← pow_mul, mul_comm, pow_mul] at h1
  calc Real.sqrt (gramDet M) ≤ Real.sqrt ((c ^ d) ^ 2) := Real.sqrt_le_sqrt h1
    _ = c ^ d := Real.sqrt_sq (pow_nonneg hc d)

end Algebra

section Grid

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- the forward block norm `|A v| ≤ C e^h |v|` at a retained visit pair, from `hup` -/
lemma nsq_A_le {S : Skeleton K p₀} {h : ℕ} (Gp : ChartGridPin S h) {N j : ℕ} {ω : S.X}
    (hω : ω ∈ S.Ret N j ∩ S.Ret N (j + h)) (v : Fin K.d → ℝ) :
    nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (K.C * Real.exp h) ^ 2 * nsq v := by
  have h1 := Gp.hup N j ω hω v
  rw [Matrix.smul_mulVec, nsq_smul'] at h1
  have e : (K.C * Real.exp (2 * (h : ℝ))) ^ 2 =
      Real.exp (h : ℝ) ^ 2 * (K.C * Real.exp (h : ℝ)) ^ 2 := by
    rw [show (2 : ℝ) * h = h + h by ring, Real.exp_add]; ring
  rw [e, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (pow_pos (Real.exp_pos _) 2)

/-- the inverse block norm `|v| ≤ C e^h |A v|` at a retained visit pair, from `hinv` -/
lemma nsq_le_A {S : Skeleton K p₀} {h : ℕ} (Gp : ChartGridPin S h) {N j : ℕ} {ω : S.X}
    (hω : ω ∈ S.Ret N j ∩ S.Ret N (j + h)) (v : Fin K.d → ℝ) :
    nsq v ≤ (K.C * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v) := by
  have h1 := Gp.hinv N j h ω le_rfl hω v
  rw [Matrix.smul_mulVec, nsq_smul'] at h1
  calc nsq v ≤ K.C ^ 2 * (Real.exp (h : ℝ) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)) := h1
    _ = (K.C * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v) := by ring

end Grid

section Frames

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The good candidates with a retained next visit**: `Good` at the visit `j`, and the source
retained at `j` and at `j + h`.  This is the domain of the packing estimates in the paper:
"Fix an ordered pair of patches for a backward block of length `h` … candidates in the current
patch" (tex 3716–3718). -/
def retGood (S : Skeleton K p₀) (h : ℕ) (Good : ℕ → ℕ → S.X → Prop) : ℕ → ℕ → S.X → Prop :=
  fun N j ω => Good N j ω ∧ ω ∈ S.Ret N j ∧ ω ∈ S.Ret N (j + h)

/-- the consumer hypothesis `hgood` of `planeData_of_frames` holds for `retGood` as soon as it
holds for `Good` -/
lemma retGood_of_good {S : Skeleton K p₀} {h : ℕ} {Good : ℕ → ℕ → S.X → Prop}
    (hgood : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → Good N j ω) :
    ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → retGood S h Good N j ω :=
  fun N j ω h1 h2 => ⟨hgood N j ω h1 h2, h1, h2⟩

/-- **`PlaneFramesR` without the block norms** (fields `Cn, hCn, hA, hAi` removed; `hh2` with the
grid constant `C`).  All other fields, classification and quotes as in
`StageGoodBlocks.PlaneFramesR` (tex 3792–3800). -/
structure PlaneFramesIn (S : Skeleton K p₀) (h : ℕ) (Good : ℕ → ℕ → S.X → Prop)
    (Dpl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) where
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  Pf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ
  hPf : ∀ N j ω, Good N j ω → (Pf N j ω).transpose * Pf N j ω = 1
  hPfD : ∀ N j ω, Good N j ω → Dpl N j ω ≤ LinearMap.range (Pf N j ω).mulVecLin
  hyD : ∀ N j ω, Good N j ω → S.y N j ω ∈ LinearMap.range (Pf N j ω).mulVecLin
  Crad : ℝ
  hrad : ∀ N j ω, Good N j ω → eucl (S.y N j ω) ≤ Crad
  gm : ℕ → ℕ → S.Msg → ℝ
  hgm0 : ∀ N j m, 0 ≤ gm N j m
  hgap : ∀ N j ω ω', Good N j ω → Good N j ω' → S.msg N j ω = S.msg N j ω' →
    ∀ v ∈ LinearMap.range (Pf N j ω).mulVecLin,
      distTo (LinearMap.range (Pf N j ω').mulVecLin) v ≤ gm N j (S.msg N j ω) * eucl v
  cl : ℝ
  hlate : ∀ N j ω, Good N j ω → gm N j (S.msg N j ω) ≤ cl * K.ρb * Real.exp (-(4 * h))
  hcl : cl * Crad < K.C₀
  hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2
  hh2 : 2 * K.C ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1

/-- **`PlaneFramesR` on the good candidates with a retained next visit**, with the block norms
`hA, hAi` derived from the chart grid (`Cn = C`, `nsq_A_le`, `nsq_le_A`). -/
def PlaneFramesIn.toR {S : Skeleton K p₀} {h : ℕ} {Good : ℕ → ℕ → S.X → Prop}
    {Dpl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} (Gp : ChartGridPin S h)
    (Fr : PlaneFramesIn S h (retGood S h Good) Dpl) :
    PlaneFramesR S h (retGood S h Good) Dpl where
  Q₀ := Fr.Q₀
  hQ₀ := Fr.hQ₀
  Pf := Fr.Pf
  hPf := Fr.hPf
  hPfD := Fr.hPfD
  hyD := Fr.hyD
  Crad := Fr.Crad
  hrad := Fr.hrad
  gm := Fr.gm
  hgm0 := Fr.hgm0
  hgap := Fr.hgap
  cl := Fr.cl
  hlate := Fr.hlate
  Cn := K.C
  hCn := K.hC
  hA := fun _ _ _ hg v => nsq_A_le Gp ⟨hg.2.1, hg.2.2⟩ v
  hAi := fun _ _ _ hg v => nsq_le_A Gp ⟨hg.2.1, hg.2.2⟩ v
  hcl := Fr.hcl
  hh1 := Fr.hh1
  hh2 := Fr.hh2

/-- **The plane data of the packing step from the frames**: `PlaneData` (the input of
`planeInput_of_planeData`) from the chart grid, `PlaneFramesIn` on `retGood`, and the Jacobian
bound at good candidates (`hjac`, as in `PlaneFramesR.toPlaneFrames`).  So the consumer needs the
block norms only at retained visit pairs. -/
theorem planeData_of_framesIn {S : Skeleton K p₀} {h : ℕ} {lamJ γ : ℝ}
    {Good : ℕ → ℕ → S.X → Prop} {Dpl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)}
    (Gp : ChartGridPin S h) (Fr : PlaneFramesIn S h (retGood S h Good) Dpl)
    (hjac : ∀ N j ω, retGood S h Good N j ω →
      Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Fr.Pf N j ω)) ≤
        K.KJ * Real.exp ((-lamJ + γ) * h))
    (hgood : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → Good N j ω) :
    PlaneData S h lamJ γ :=
  ((Fr.toR Gp).toPlaneFrames hjac).planeData (retGood_of_good hgood)

end Frames

end GridAtStage
end RationalBilliards
