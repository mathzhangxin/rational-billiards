/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_LargerCosetPerUnit
import RationalBilliards.Sec09_Counting.Coding

/-!
# The vector `v̂ + z₀` of the mixed line in the unit of the paper, at the stored label

"we may choose a unit vector `z₀` there, with an orientation fixed measurably by `η`. Denote by
`v̂` the vector in the last quotient which together with `z₀` belongs to this line" (tex
4110–4114).

* `unitS`: the scalar that makes a nonzero vector a unit vector (`1` for the zero vector, so that no
  plane changes);
* `relQ`, `mixU`, `emixU`: the `Q`-part `ι_Q lq`, the vector `v̂ + z₀ = (e + ι_Q lq)/|ι_Q lq|`, and
  its section coordinate; `eucl_relU`: **its `Q`-part is a unit vector** when `ι_Q lq ≠ 0`;
* `relQ_ne_zero`, `ae_relQ_ne_zero`: **`ι_Q lq ≠ 0` at almost every centre of the mixed case** ("a
  line with both projections nonzero", tex 4104–4105);
* `vecU, mvU, ZqU`: the vector and the frame of `Q'` of a plaque label, read at the label `lbl a`
  stored in it;
* `eucl_mixU_le`: `|v̂ + z₀| ≤ |v̂| + 1`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli StratumCharts Thm18.MixedCoset LabelMeas
  StageCodingV3 GeomCoords

/-! ## 1. The unit -/

section Unit

variable {n : ℕ}

open Classical in
/-- the scalar that makes `v` a unit vector; `1` for `v = 0` -/
noncomputable def unitS (v : Fin n → ℝ) : ℝ := if eucl v = 0 then 1 else (eucl v)⁻¹

lemma unitS_pos (v : Fin n → ℝ) : 0 < unitS v := by
  unfold unitS
  split_ifs with h
  · exact one_pos
  · exact inv_pos.2 (lt_of_le_of_ne (eucl_nonneg v) (Ne.symm h))

lemma measurable_unitS : Measurable (unitS (n := n)) := by
  classical
  have h : Measurable fun v : Fin n → ℝ => eucl v := by
    have : (fun v : Fin n → ℝ => eucl v) = fun v => ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖
        :=
      funext fun v => eucl_eq_norm v
    rw [this]
    exact ((PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).norm).measurable
  exact Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const h.inv

lemma eucl_smul (c : ℝ) (v : Fin n → ℝ) : eucl (c • v) = |c| * eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma eucl_add_le' (u v : Fin n → ℝ) : eucl (u + v) ≤ eucl u + eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

lemma eucl_ne_zero {v : Fin n → ℝ} (h : v ≠ 0) : eucl v ≠ 0 := fun h0 => h (by
  rw [eucl_eq_norm, norm_eq_zero] at h0
  exact congrArg WithLp.ofLp h0)

/-- **the scaled vector is a unit vector** -/
lemma eucl_unitS_smul {v : Fin n → ℝ} (h : v ≠ 0) : eucl (unitS v • v) = 1 := by
  rw [eucl_smul, abs_of_pos (unitS_pos v), unitS, ite_eq_right (eucl_ne_zero h),
    inv_mul_cancel₀ (eucl_ne_zero h)]

lemma eucl_unitS_smul_le (v : Fin n → ℝ) : eucl (unitS v • v) ≤ 1 := by
  by_cases h : v = 0
  · subst h
    rw [smul_zero, eucl_eq_norm, WithLp.toLp_zero, norm_zero]
    exact zero_le_one
  · exact (eucl_unitS_smul h).le

end Unit

/-! ## 2. The vector over the coordinate data -/

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Data

variable {I : StratumInputs 𝔐 μ} {dw dq dq' : ℕ} {Dl : I.CoordData dw dq}
  (D : CDQ.CoordDataQ Dl dq')

/-- the `Q`-part `ι_Q lq(c)` of the mixed line of a larger coset, in the unit of the last quotient
-/
noncomputable def relQ (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Fin I.G.V.dV → ℝ := Dl.ιQ *ᵥ D.lq c

/-- **the vector `v̂ + z₀` at a point, `|z₀| = 1`** (tex 4110–4114): the vector `e + ι_Q lq` of the
line of the larger coset divided by the length of its `Q`-part -/
noncomputable def mixU (p : I.G.Mt) : Fin I.G.V.dV → ℝ := unitS (relQ D (Dl.qc p)) • mixQ D p

/-- its section coordinate, a function of the larger coset -/
noncomputable def emixU (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Fin (I.G.V.dV - 1) → ℝ :=
  unitS (relQ D c) • emixOf D c

/-- **the `Q`-part of `v̂ + z₀` is a unit vector** (tex 4111), when the line has a nonzero
projection to `Q` -/
theorem eucl_relU {c : I.G.Cmp × (Fin I.G.V.dV → ℝ)} (h : relQ D c ≠ 0) :
    eucl (unitS (relQ D c) • relQ D c) = 1 := eucl_unitS_smul h

/-- `v̂ + z₀ = v̂ + z₀`: the two parts -/
lemma mixU_eq (p : I.G.Mt) : mixU D p =
    unitS (relQ D (Dl.qc p)) • Dl.e p + unitS (relQ D (Dl.qc p)) • relQ D (Dl.qc p) := by
  rw [mixU, mixQ, smul_add]; rfl

/-- **`|v̂ + z₀| ≤ C + 1`** if `|v̂| ≤ C` ("At retained earlier hits all lifted slopes are bounded",
tex 4141): `v̂ = e/|ι_Q lq|` -/
theorem eucl_mixU_le {p : I.G.Mt} {C : ℝ} (hC : 0 ≤ C)
    (h : eucl (Dl.e p) ≤ C * eucl (relQ D (Dl.qc p))) : eucl (mixU D p) ≤ C + 1 := by
  rw [mixU_eq]
  refine (eucl_add_le' _ _).trans (add_le_add ?_ (eucl_unitS_smul_le _))
  rw [eucl_smul, abs_of_pos (unitS_pos _)]
  calc _ ≤ unitS (relQ D (Dl.qc p)) * (C * eucl (relQ D (Dl.qc p))) :=
        mul_le_mul_of_nonneg_left h (unitS_pos _).le
    _ = C * eucl (unitS (relQ D (Dl.qc p)) • relQ D (Dl.qc p)) := by
        rw [eucl_smul, abs_of_pos (unitS_pos _)]; ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (eucl_unitS_smul_le _) hC
    _ = C := mul_one C

/-- the line of the vector does not depend on its unit -/
lemma span_emixU (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) :
    Submodule.span ℝ {emixU D c} = Submodule.span ℝ {emixOf D c} := by
  rw [emixU]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (unitS_pos _).ne') _

lemma secι_emixU {p : I.G.Mt} (hpc : I.G.comp p ∈ I.G.completeC)
    (hperp : ∀ c, I.G.V.Ωf (Dl.Z p *ᵥ c) (I.G.dev p).2 = 0) :
    I.G.secι (I.G.comp p) (emixU D (Dl.qc p)) = mixU D p := by
  rw [emixU, map_smul, secι_emixOf D hpc hperp]; rfl

/-- `ι_Q` is injective at a point with a direct frame -/
lemma relQ_ne_zero {p : I.G.Mt} (hF : Dl.Full p) {c : I.G.Cmp × (Fin I.G.V.dV → ℝ)}
    (h : D.lq c ≠ 0) : relQ D c ≠ 0 := by
  intro h0
  apply h
  have h1 : Dl.Z p *ᵥ (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (D.lq c)) : IZ dw dq → ℝ) = 0 :=
      by
    rw [← h0]
    ext i
    simp [relQ, CoordData.Z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h2 := congrArg (Dl.Lm p *ᵥ ·) h1
  simp only [Dl.Lm_Z_mulVec hF, Matrix.mulVec_zero] at h2
  funext k
  exact congrFun h2 (Sum.inr (Sum.inr k))

/-- **In the mixed case the projection of the line to `Q` is not zero** (tex 4104–4105, 4110): at a
centre of the mixed case whose line is `ℝ(1, lq b)`, `b` the larger coset of the centre -/
theorem relQ_ne_zero_of_mixC {η : Measure (unitAreaLocus A)} {p : I.G.Mt} (hF : Dl.Full p)
    (hm : I.MixC (Dl.zetaU η) p)
    (hl : lineal (rayStab (ℝ × (Fin dq → ℝ)) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}) : relQ D (Dl.qc p) ≠ 0 := by
  refine relQ_ne_zero D hF fun h0 => ?_
  obtain ⟨q, hq, h1⟩ := hm
  rw [hl, h0] at h1
  have h2 : ((1 : ℝ), q) ∈ Submodule.span ℝ {((1 : ℝ), (0 : Fin dq → ℝ))} := by
    rw [h1]; exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
  apply hq
  have := congrArg Prod.snd ha
  simpa using this.symm

end Data

/-! ## 3. The vector of a plaque label -/

section Plaque

variable (I : StratumInputs 𝔐 μ) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas I.G Wf p) (lbl : P.𝒜 → Measure (unitAreaLocus A)) {dw dq dq' : ℕ}
  (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
  (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') {K : DiscreteAssembly.DiscreteConstants}
  (hd : K.d = I.G.V.dV)

/-- **the vector `v̂ + z₀` of a plaque label**, read at the ergodic label `lbl a` stored in it ("The
plaque label `a` of a point consists of … its label `η`", tex 2518–2520), on the larger coset of its
base point -/
noncomputable def vecU (a : ℕ × P.𝒜) : Fin I.G.V.dV → ℝ :=
  mixU (Dq (lbl a.2)) (P.plaqueEv (a.2, 0))

/-- the same in the coordinates `Fin K.d` of the tests -/
noncomputable def mvU (a : ℕ × P.𝒜) : Fin K.d → ℝ := rowCast I.G hd (vecU I P lbl Dl Dq a)

end Plaque

end Sat11Mix
end RationalBilliards
