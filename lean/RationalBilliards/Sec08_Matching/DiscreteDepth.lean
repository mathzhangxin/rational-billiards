/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.DepthAlongPlaque
import RationalBilliards.Sec08_Matching.EarlierLabels
import RationalBilliards.Sec08_Matching.CommonDepth

/-!
# The depth of the discrete stage

`exists_depth_stage`: for the plaque atlas of a stage and a compact restriction one depth `W` that
is the exact flat depth at both ends of a hit (for the scales, tex 3383–3396), satisfies the
difference formula of tex 2994–3002 at all complete visits, and is bounded by `c j + C` at the hits
of every patch ("`|W_J| ≤ 2N + O(1)`", tex 3043–3044). The norms are compared on compact sets (tex
1949–1952).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Depth

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle PatchCharts

section Bound

variable {d r : ℕ}

/-- the quotient length at time `j` against the terminal one, from two-sided bounds of the
transport -/
lemma abs_log_Dq_le {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin r) ℝ}
    {w : Fin d → ℝ} (hw : P.transpose *ᵥ w = 0) (hP : 0 < gramDet P) {j : ℕ}
    (hj : 0 < gramDet (A j * P)) {R : ℝ} (hR : 0 ≤ R)
    (h1 : ∀ x, eucl (A j *ᵥ x) ≤ Real.exp R * eucl x)
    (h2 : ∀ x, eucl x ≤ Real.exp R * eucl (A j *ᵥ x)) :
    |Real.log (eucl w / Dq A P w j)| ≤ R := by
  rcases (eucl_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, zero_div, Real.log_zero, abs_zero]
    exact hR
  have hup : Dq A P w j ≤ Real.exp R * eucl w := (Dq_le_eucl A P w hj).trans (h1 w)
  have hlow : eucl w ≤ Real.exp R * Dq A P w j := by
    have e : Dq A P w j = eucl (A j *ᵥ (w - P *ᵥ kap A P w j)) := by rw [mulVec_sub_kap, Dq]
    have h3 := eucl_res_le hP w (kap A P w j)
    rw [res_of_orth hw] at h3
    rw [e]
    exact h3.trans (h2 _)
  have hD : 0 < Dq A P w j := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos R).le (not_lt.1 hn)
    linarith
  rw [Real.log_div h0.ne' hD.ne', abs_le]
  have l1 := Real.log_le_log hD hup
  have l2 := Real.log_le_log h0 hlow
  rw [Real.log_mul (Real.exp_pos R).ne' h0.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos R).ne' hD.ne', Real.log_exp] at l2
  constructor <;> linarith

end Bound

section Stage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- a rate of the Hodge distortion over one unit of time (crude) -/
noncomputable def hodgeRate (I : StratumInputs 𝔐 μ) : ℝ :=
  1 + ((I.G.V.N - 2 : ℕ) : ℝ) * Real.log 81

lemma hodgeRate_nonneg (I : StratumInputs 𝔐 μ) : 0 ≤ hodgeRate I := by
  have : 0 ≤ Real.log 81 := Real.log_nonneg (by norm_num)
  unfold hodgeRate
  positivity

/-- **Hodge distortion for the depth** (tex 3043–3044): `|W_j| ≤ c j` for the Hodge depth, at every
point and every `j` -/
theorem abs_stageDepthP_le (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1)) (j : ℕ)
    (x : unitAreaLocus A) :
    |Disc38Mesh.stageDepthP I FI Fg (I.wCan FI Fg Fk) j x| ≤ hodgeRate I * j := by
  set ω := τB FI x
  set c : ℝ := ((I.G.V.N - 2 : ℕ) : ℝ) * Real.log 81 with hc
  have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hw : (frS FI r (Fg ω).1).transpose *ᵥ (I.wCan FI Fg Fk ω) = 0 :=
    termRep_orth (frS_pos FI r (Fg ω)) _
  have hK : ((81 : ℝ) ^ (I.G.V.N - 2)) ^ j ≤ Real.exp (c * j) ^ 2 := by
    have e : ((81 : ℝ) ^ (I.G.V.N - 2)) ^ j = Real.exp (c * j) := by
      rw [hc, ← Real.exp_log (show (0 : ℝ) < 81 by norm_num), ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul, Real.log_exp]
      ring_nf
    rw [e]
    have h1 : 1 ≤ Real.exp (c * j) := Real.one_le_exp (mul_nonneg hc0 (Nat.cast_nonneg _))
    nlinarith
  have hsq : ∀ v : Fin (I.G.V.N - 2) → ℝ, 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg'
  have h1 : ∀ v, eucl (Abw FI j ω *ᵥ v) ≤ Real.exp (c * j) * eucl v := fun v => by
    refine eucl_le_of_sq (Real.exp_pos _).le ?_
    have h := Abw_bwd FI ω 0 j v
    rw [Abw_zero, one_mulVec, Nat.zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right hK (hsq _))
  have h2 : ∀ v, eucl v ≤ Real.exp (c * j) * eucl (Abw FI j ω *ᵥ v) := fun v => by
    refine eucl_le_of_sq (Real.exp_pos _).le ?_
    have h := Abw_fwd FI ω 0 j v
    rw [Abw_zero, one_mulVec, Nat.zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right hK (hsq _))
  have h3 := abs_log_Dq_le (A := fun n => Abw FI n ω) hw (frS_pos FI r (Fg ω)) (j := j)
    (gramDet_Abw_pos FI j ω (Fg ω)) (mul_nonneg hc0 (Nat.cast_nonneg j)) h1 h2
  have e : Disc38Mesh.stageDepthP I FI Fg (I.wCan FI Fg Fk) j x = (j : ℝ) -
      Real.log (eucl (I.wCan FI Fg Fk ω) /
        Dq (fun n => Abw FI n ω) (frS FI r (Fg ω).1) (I.wCan FI Fg Fk ω) j) := rfl
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg j), hodgeRate, add_mul, one_mul]
  linarith

variable {p n : ℕ}

/-- **The depth of the discrete stage** (tex 1940–1960, 2862, 2994–3004, 3043–3044), constructed.

Inputs, all (G)/(D): the flat line data `L`, with `L.lbl j` the timed plaque label (`hlbl`); at the
visits in `L.H` the quotient lines are not degenerate (`hpos`: `G_Y ⊊ F_Y`, almost everywhere); a
measurable terminal flat norm `tF` comparable to the Hodge norm `|w|` on `Kt`; flat and Hodge norms
comparable at the visits in `Kr` ("on compact boxes").

`(5)` gives the bound of the record at the hits of every family of visits on which the flat and
Hodge
norms are comparable: the cubes of a patch have compact closure (tex 2948–2955). -/
theorem exists_depth_stage (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} (P : PlaqueAtlas I.G Wf p)
    (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (L : FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) n)
    (hpos : ∀ j, ∀ x ∈ L.H j, 0 < eucl (I.wCan FI Fg Fk (τB FI x)) ∧
      0 < DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x))
    {tF : unitAreaLocus A → ℝ} (htF : Measurable tF) {Kt : Set (unitAreaLocus A)}
    (hKt : MeasurableSet Kt) {Ct : ℝ}
    (hCt : ∀ x ∈ Kt, |tF x - Real.log (eucl (I.wCan FI Fg Fk (τB FI x)))| ≤ Ct) {Ce : ℝ}
    (hCe : ∀ j, ∀ x ∈ L.H j, PlaqueAtlasT.earlyPt P j x ∈ Kr → |L.flatLog j x - Real.log
      (DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x))| ≤ Ce) :
    ∃ W : ℕ → unitAreaLocus A → ℝ, (∀ j, Measurable (W j)) ∧ (∀ x, W 0 x = 0) ∧
      Sat6Depth.DepthCmp P Kr W (Disc38Mesh.stageDepthP I FI Fg (I.wCan FI Fg Fk)) ∧
      (∀ j, 1 ≤ j → ∀ x ∈ L.H j ∩ Kt, W j x = (j : ℝ) - tF x + L.flatLog j x) ∧
      (∀ J j, 1 ≤ j → j ≤ J → ∀ x ∈ L.H j, x ∈ L.H J → W j x - W J x =
        (j : ℝ) - J + L.ratLog (L.lbl j x) (L.lbl J x) (L.Tm J j x)) ∧
      (∀ (Hs : ℕ → Set (unitAreaLocus A)) (C : ℝ), (∀ j, Hs j ⊆ L.H j) →
        (∀ j, ∀ x ∈ Hs j, |L.flatLog j x - Real.log (DqΩ (Abw FI)
          (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x))| ≤ C) →
        ∀ j, ∀ x ∈ Hs j, |W j x| ≤ hodgeRate I * j + (|C| + |Ct|)) := by
  have hw : Measurable (I.wCan FI Fg Fk) := I.measurable_wCan FI hFg hFk
  obtain ⟨W, h1, h2, ⟨C, h3⟩, h4, h5, h6⟩ := exists_depth L
    (W₀ := Disc38Mesh.stageDepthP I FI Fg (I.wCan FI Fg Fk))
    (Disc38Mesh.measurable_stageDepthP I FI hFg hw) (Sat6Labels.stageDepthP_zero I FI Fg Fk)
    (tH := fun x => Real.log (eucl (I.wCan FI Fg Fk (τB FI x)))) (tF := tF)
    ((measurable_eucl' hw).comp (measurable_τB FI)).log htF
    (eH := fun j x => Real.log (DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1)
      (I.wCan FI Fg Fk) j (τB FI x)))
    (fun j x hx => by
      obtain ⟨a, b⟩ := hpos j x hx
      rw [Disc38Mesh.stageDepthP, Disc38Mesh.paperDepth, Real.log_div a.ne' b.ne']
      ring)
    hKt hCt (Kv := fun j => PlaqueAtlasT.earlyPt P j ⁻¹' Kr) (Ce := Ce)
    (fun j x hx => hCe j x hx.2 hx.1)
  refine ⟨W, h1, h2, ⟨C, h3⟩, h4, h5, fun Hs C' hH hC j x hx => ?_⟩
  have h := h6 Hs C' (hodgeRate I) 0 hH hC (fun j x _ => by
    rw [add_zero]
    exact abs_stageDepthP_le I FI Fg Fk j x) j x hx
  rwa [abs_zero, zero_add] at h

end Stage

end Sat8Depth
end RationalBilliards
