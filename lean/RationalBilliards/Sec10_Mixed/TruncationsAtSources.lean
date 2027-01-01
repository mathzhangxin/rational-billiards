/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SectionVolume
import RationalBilliards.Sec10_Mixed.VectorSlopes
import RationalBilliards.Sec10_Mixed.TerminalTruncations
import RationalBilliards.Sec10_Mixed.TerminalAngleTruncations

/-!
# The terminal truncations of the mixed case at the retained sources

"At terminal hits truncate `v̂_Y` above, and its absolute quotient norm away from zero. These
bounds lose arbitrarily little mass" (tex 4137–4142). At a retained source of the mixed case the
lifted slope on the transported plane `T span(W, v̂)` is bounded and `T v̂` stays away from
`T W + K`, with one constant for all visits, off a set of small mass (`exists_srcTerm_mass`; tex
4192–4200).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Com

open MixedCase

/-! ## 1. Two closed conditions on a matrix -/

section Lin

variable {a d k : ℕ}

lemma continuous_eucl' {n : ℕ} : Continuous fun v : Fin n → ℝ => eucl v :=
  Sat12Mix.continuous_eucl

lemma norm_le_eucl' {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ≤ eucl v := by
  refine (pi_norm_le_iff_of_nonneg (eucl_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs, eucl, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma eucl_le_norm' {n : ℕ} (v : Fin n → ℝ) : eucl v ≤ ((n : ℝ) + 1) * ‖v‖ := by
  have hn := norm_nonneg v
  refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [eucl_sq]
  have h1 : v ⬝ᵥ v ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
      _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_mul_abs_self (v i), abs_nonneg (v i)]
      _ = _ := by simp
  refine h1.trans ?_
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg ‖v‖, mul_nonneg h2 (sq_nonneg ‖v‖), mul_nonneg (mul_nonneg h2 h2)
    (sq_nonneg ‖v‖)]

/-- the singular values of `M` that are not zero are at least `1/n` -/
def KerBd (n : ℝ) (M : Matrix (Fin a) (Fin k) ℝ) : Prop :=
  ∀ v, eucl (M *ᵥ v) ≤ n * eucl (M.transpose *ᵥ (M *ᵥ v))

/-- the norm of `A` is at most `n` -/
def OpBd (n : ℝ) (A : Matrix (Fin d) (Fin k) ℝ) : Prop := ∀ v, eucl (A *ᵥ v) ≤ n * eucl v

lemma isClosed_kerBd (n : ℝ) : IsClosed {M : Matrix (Fin a) (Fin k) ℝ | KerBd n M} := by
  have h : {M : Matrix (Fin a) (Fin k) ℝ | KerBd n M} =
      ⋂ v, {M | eucl (M *ᵥ v) ≤ n * eucl (M.transpose *ᵥ (M *ᵥ v))} := by
    ext M; simp [KerBd]
  rw [h]
  refine isClosed_iInter fun v => isClosed_le ?_ ?_
  · exact continuous_eucl'.comp (continuous_id.matrix_mulVec continuous_const)
  · exact continuous_const.mul (continuous_eucl'.comp
      (continuous_id.matrix_transpose.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)))

lemma isClosed_opBd (n : ℝ) : IsClosed {M : Matrix (Fin d) (Fin k) ℝ | OpBd n M} := by
  have h : {M : Matrix (Fin d) (Fin k) ℝ | OpBd n M} =
      ⋂ v, {M | eucl (M *ᵥ v) ≤ n * eucl v} := by
    ext M; simp [OpBd]
  rw [h]
  exact isClosed_iInter fun v => isClosed_le
    (continuous_eucl'.comp (continuous_id.matrix_mulVec continuous_const)) continuous_const

lemma KerBd.mono {n n' : ℝ} (h : n ≤ n') {M : Matrix (Fin a) (Fin k) ℝ} (H : KerBd n M) :
    KerBd n' M := fun v => (H v).trans (mul_le_mul_of_nonneg_right h (eucl_nonneg _))

lemma OpBd.mono {n n' : ℝ} (h : n ≤ n') {M : Matrix (Fin d) (Fin k) ℝ} (H : OpBd n M) :
    OpBd n' M := fun v => (H v).trans (mul_le_mul_of_nonneg_right h (eucl_nonneg _))

lemma exists_opBd (L : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, eucl (L v) ≤ C * eucl v := by
  refine ⟨((d : ℝ) + 1) * ‖LinearMap.toContinuousLinearMap L‖, by positivity, fun v => ?_⟩
  calc eucl (L v) ≤ ((d : ℝ) + 1) * ‖L v‖ := eucl_le_norm' _
    _ ≤ ((d : ℝ) + 1) * (‖LinearMap.toContinuousLinearMap L‖ * eucl v) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((LinearMap.toContinuousLinearMap L).le_opNorm v).trans
          (mul_le_mul_of_nonneg_left (norm_le_eucl' v) (norm_nonneg _))
    _ = _ := by ring

/-- `Mᵀ M v = 0` only if `M v = 0` -/
lemma gram_ker {M : Matrix (Fin a) (Fin k) ℝ} {v : Fin k → ℝ}
    (h : M.transpose *ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  refine dotProduct_self_eq_zero.1 ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, zero_dotProduct]

/-- every matrix satisfies `KerBd` with some constant -/
lemma exists_kerBd (M : Matrix (Fin a) (Fin k) ℝ) : ∃ C : ℝ, 0 ≤ C ∧ KerBd C M := by
  set G := (M.transpose * M).mulVecLin with hG
  have hGv : ∀ v, G v = M.transpose *ᵥ (M *ᵥ v) := fun v => by
    rw [hG, mulVecLin_apply, mulVec_mulVec]
  obtain ⟨R, hR⟩ := (G.rangeRestrict).exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict G)
  obtain ⟨E, hE⟩ := LinearMap.exists_extend (M.mulVecLin ∘ₗ R)
  obtain ⟨C, hC, h⟩ := exists_opBd E
  refine ⟨C, hC, fun v => ?_⟩
  have h1 : E (G v) = M *ᵥ v := by
    set w : LinearMap.range G := ⟨G v, ⟨v, rfl⟩⟩ with hw
    have h2 : E (G v) = M *ᵥ (R w) := LinearMap.congr_fun hE w
    have h3 : G (R w) = G v := by
      have h5 : G.rangeRestrict (R w) = w := LinearMap.congr_fun hR w
      exact congrArg (fun z : LinearMap.range G => (z : Fin k → ℝ)) h5
    rw [h2]
    have h4 : M *ᵥ (R w - v) = 0 := gram_ker (by
      rw [← hGv, map_sub, h3, sub_self])
    rw [mulVec_sub] at h4
    exact sub_eq_zero.1 h4
  have h6 := h (G v)
  rwa [h1, hGv] at h6

/-- the image of `Mᵀ M` is a complement of the kernel of `M` -/
lemma exists_split (M : Matrix (Fin a) (Fin k) ℝ) (v : Fin k → ℝ) :
    ∃ b e, M *ᵥ b = 0 ∧ v = b + M.transpose *ᵥ (M *ᵥ e) := by
  set G := (M.transpose * M).mulVecLin with hG
  have hGv : ∀ v, G v = M.transpose *ᵥ (M *ᵥ v) := fun v => by
    rw [hG, mulVecLin_apply, mulVec_mulVec]
  have hdis : Disjoint (LinearMap.range G) (LinearMap.ker G) := by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨u, rfl⟩ h
    have h1 : M *ᵥ (G u) = 0 := gram_ker (by rw [← hGv]; exact h)
    refine dotProduct_self_eq_zero.1 ?_
    conv_lhs => rw [hGv u, ← hGv u]
    calc G u ⬝ᵥ G u = G u ⬝ᵥ (M.transpose *ᵥ (M *ᵥ u)) := by rw [hGv]
      _ = (M *ᵥ G u) ⬝ᵥ (M *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := by rw [h1, zero_dotProduct]
  have htop : LinearMap.range G ⊔ LinearMap.ker G = ⊤ :=
    Submodule.eq_top_of_disjoint _ _ (by rw [G.finrank_range_add_finrank_ker]) hdis
  have hv : v ∈ LinearMap.range G ⊔ LinearMap.ker G := by rw [htop]; trivial
  obtain ⟨_, ⟨e, rfl⟩, b, hb, h⟩ := Submodule.mem_sup.1 hv
  refine ⟨b, e, gram_ker (by rw [← hGv]; exact hb), ?_⟩
  rw [← hGv, ← h, add_comm]

/-- **a bounded lift modulo the kernel** -/
lemma KerBd.split {n : ℝ} (hn : 0 ≤ n) {M : Matrix (Fin a) (Fin k) ℝ} (H : KerBd n M)
    (v : Fin k → ℝ) : ∃ b, M *ᵥ b = 0 ∧ eucl (v - b) ≤ n * eucl (M *ᵥ v) := by
  obtain ⟨b, e, hb, hv⟩ := exists_split M v
  refine ⟨b, hb, ?_⟩
  set f := M.transpose *ᵥ (M *ᵥ e) with hf
  have hvb : v - b = f := by rw [hv]; abel
  have hMv : M *ᵥ v = M *ᵥ f := by rw [hv, mulVec_add, hb, zero_add]
  rw [hvb, hMv]
  have h1 : eucl f ^ 2 ≤ eucl f * (n * eucl (M *ᵥ f)) := by
    calc eucl f ^ 2 = (M *ᵥ e) ⬝ᵥ (M *ᵥ f) := by
          rw [eucl_sq]
          have h2 : f ⬝ᵥ f = f ⬝ᵥ (M.transpose *ᵥ (M *ᵥ e)) := congrArg (f ⬝ᵥ ·) hf
          rw [h2, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      _ ≤ eucl (M *ᵥ e) * eucl (M *ᵥ f) := (le_abs_self _).trans (Sat7Rel.abs_dot_le_eucl _ _)
      _ ≤ (n * eucl f) * eucl (M *ᵥ f) := mul_le_mul_of_nonneg_right (H e) (eucl_nonneg _)
      _ = _ := by ring
  rcases (eucl_nonneg f).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hn (eucl_nonneg _)
  · rw [sq] at h1; exact le_of_mul_le_mul_left h1 h0

end Lin

open StageChartsV2 LabelMeas Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Mix StageIncV3
  Sat11Com CaseQFree CaseMeas Sat8Rel Sat12Rel Sat12Mix Sat14Com Sat13Com Sat16Com Centered Units2
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ## 2. The truncations at the terminal point -/

section Term

variable {dw dq dq' : ℕ}

/-- **the terminal truncations** (C; tex 4141–4142) at a marked point `q` (the section point over
the terminal point `Y`): `W_Y` the plane of the label, `v̂_Y` the mixed vector.  `lift`: a vector of
`span(W_Y, v̂_Y)` is, modulo `S = W_Y ∩ K`, bounded by any vector with the same absolute part;
`far`: the absolute quotient of `v̂_Y` modulo `W_Y` is bounded away from zero -/
structure TermAt (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (κt : ℝ) (q : I.G.Mt) : Prop where
  lift : ∀ w ∈ LinearMap.range (planeAt lab Dl q).mulVecLin, ∀ c : ℝ,
    ∃ s ∈ LinearMap.range (planeAt lab Dl q).mulVecLin, s ∈ I.G.V.K ∧ ∀ z ∈ I.G.V.K,
      eucl (w + c • hatV lab Dl Dq q - s) ≤ κt * eucl (w + c • hatV lab Dl Dq q + z)
  far : ∀ w ∈ LinearMap.range (planeAt lab Dl q).mulVecLin, ∀ c : ℝ, ∀ z ∈ I.G.V.K,
    |c| ≤ κt * eucl (w + c • hatV lab Dl Dq q + z)

/-- the frame of `span(W, v̂)` at a marked point -/
noncomputable def frM (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin (dw + 1 + 1)) ℝ :=
  snocCol (planeAt lab Dl q) (hatV lab Dl Dq q)

/-- the absolute part of the frame -/
noncomputable def abM (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt) :
    Matrix (Fin I.G.V.N) (Fin (dw + 1 + 1)) ℝ :=
  LinearMap.toMatrix' I.G.V.absP * frM lab Dl Dq q

lemma frM_mulVec (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt)
    (v : Fin (dw + 1 + 1) → ℝ) : frM lab Dl Dq q *ᵥ v =
      (planeAt lab Dl q *ᵥ fun j => v j.castSucc) + v (Fin.last _) • hatV lab Dl Dq q :=
  CD2.snocCol_mulVec _ _ _

lemma abM_mulVec (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt)
    (v : Fin (dw + 1 + 1) → ℝ) :
    abM lab Dl Dq q *ᵥ v = I.G.V.absP (frM lab Dl Dq q *ᵥ v) := by
  rw [abM, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]

/-- **the truncations from the two closed conditions** on the frame and its absolute part, when
`v̂_Y` is not in `W_Y + K` (`hv`); `C_A` bounds the absolute part map -/
theorem termAt_of_bd {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {q : I.G.Mt} {n CA : ℝ}
    (hn : 0 ≤ n) (hCA : ∀ v, eucl (I.G.V.absP v) ≤ CA * eucl v) (hCA0 : 0 ≤ CA)
    (h1 : OpBd n (frM lab Dl Dq q)) (h2 : KerBd n (abM lab Dl Dq q))
    (hv : ∀ b, abM lab Dl Dq q *ᵥ b = 0 → b (Fin.last _) = 0) :
    TermAt lab Dl Dq (n * (n * CA) + n * CA) q := by
  -- one vector and its lift
  have key : ∀ (u : Fin (dw + 1) → ℝ) (c : ℝ), ∃ b : Fin (dw + 1 + 1) → ℝ,
      abM lab Dl Dq q *ᵥ b = 0 ∧ ∀ z ∈ I.G.V.K,
        eucl (Fin.snoc (α := fun _ => ℝ) u c - b) ≤
          n * CA * eucl (planeAt lab Dl q *ᵥ u + c • hatV lab Dl Dq q + z) := fun u c => by
    obtain ⟨b, hb, h⟩ := h2.split hn (Fin.snoc (α := fun _ => ℝ) u c)
    refine ⟨b, hb, fun z hz => h.trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn
    have h3 : abM lab Dl Dq q *ᵥ (Fin.snoc (α := fun _ => ℝ) u c) =
        I.G.V.absP (planeAt lab Dl q *ᵥ u + c • hatV lab Dl Dq q + z) := by
      have hz0 : I.G.V.absP z = 0 := hz
      rw [abM_mulVec, frM_mulVec, map_add _ _ z, hz0, add_zero]
      simp
    rw [h3]; exact hCA _
  constructor
  · rintro _ ⟨u, rfl⟩ c
    obtain ⟨b, hb, h⟩ := key u c
    have hb0 := hv b hb
    have hbs : frM lab Dl Dq q *ᵥ b = planeAt lab Dl q *ᵥ fun j => b j.castSucc := by
      rw [frM_mulVec, hb0, zero_smul, add_zero]
    refine ⟨frM lab Dl Dq q *ᵥ b, by rw [hbs]; exact ⟨_, rfl⟩, ?_, fun z hz => ?_⟩
    · show I.G.V.absP _ = 0
      rw [← abM_mulVec, hb]
    · have e : planeAt lab Dl q *ᵥ u + c • hatV lab Dl Dq q - frM lab Dl Dq q *ᵥ b =
          frM lab Dl Dq q *ᵥ (Fin.snoc (α := fun _ => ℝ) u c - b) := by
        rw [mulVec_sub, frM_mulVec lab Dl Dq q (Fin.snoc (α := fun _ => ℝ) u c)]
        simp
      rw [mulVecLin_apply, e]
      calc _ ≤ n * (n * CA * eucl (planeAt lab Dl q *ᵥ u + c • hatV lab Dl Dq q + z)) :=
            (h1 _).trans (mul_le_mul_of_nonneg_left (h z hz) hn)
        _ = n * (n * CA) * eucl (planeAt lab Dl q *ᵥ u + c • hatV lab Dl Dq q + z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (eucl_nonneg _)
  · rintro _ ⟨u, rfl⟩ c z hz
    obtain ⟨b, hb, h⟩ := key u c
    have hb0 := hv b hb
    have e : (Fin.snoc (α := fun _ => ℝ) u c - b : Fin (dw + 1 + 1) → ℝ) (Fin.last _) = c := by
      simp [hb0]
    calc |c| = |(Fin.snoc (α := fun _ => ℝ) u c - b : Fin (dw + 1 + 1) → ℝ) (Fin.last _)| := by
          rw [e]
      _ ≤ _ := by
          refine le_trans ?_ (norm_le_eucl' _)
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _
      _ ≤ _ := h z hz
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (eucl_nonneg _)

/-- the conditions fail for large `n` nowhere: at every point they hold with some natural number -/
lemma exists_nat_bd (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt) :
    ∃ n : ℕ, OpBd n (frM lab Dl Dq q) ∧ KerBd n (abM lab Dl Dq q) := by
  obtain ⟨C₁, -, h1⟩ := exists_opBd (frM lab Dl Dq q).mulVecLin
  obtain ⟨C₂, -, h2⟩ := exists_kerBd (abM lab Dl Dq q)
  obtain ⟨n, hn⟩ := exists_nat_ge (max C₁ C₂)
  exact ⟨n, OpBd.mono ((le_max_left _ _).trans hn) h1, h2.mono ((le_max_right _ _).trans hn)⟩

end Term

/-! ## 3. The transport to a visit -/

section Visit

variable {dw dq : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {top : Prop} {j : ℕ} {ω : unitAreaLocus A}

/-- the plane `W` and the vector `v̂` of the plaque label of a good source are those of its earlier
marked point -/
lemma wS_vS_eq (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) :
    wS D Wf Pc j ω = LinearMap.range (planeAt lab Pc.D (secAtJ I.G j ω)).mulVecLin ∧
      vS D Wf Pc hlq Bq j ω = hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) := by
  set a := (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  have e : a = (j, D.codeOf (secAtJ I.G j ω)) := early_eq (D := D) (Wf := Wf) hG.1
  have hl : D.lbl a.2 = lab (I.G.pr (secAtJ I.G j ω)) := by rw [e]; exact D.lbl_codeOf hG.1.2
  have hq : (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (lbase D Wf a) =
      (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω) := by
    rw [e]; exact qc_codeOf hG.2.2.2.1 hp j
  have h6 : Mw (Pc.D (D.lbl a.2)) (lbase D Wf a) = planeAt lab Pc.D (secAtJ I.G j ω) := by
    show _ = Mw (Pc.D (lab _)) _
    rw [hl]; exact Mw_congr _ (congrArg Prod.fst hq)
  have h5 : vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) a =
      mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) := by
    show mixU (DmL Pc.D lq hlq Bq (D.lbl _)) (lbase D Wf _) = mixU (DmL Pc.D lq hlq Bq (lab _)) _
    rw [hl]; exact mixU_congr _ hq
  constructor
  · show LinearMap.range (Mw (Pc.D (D.lbl a.2)) (lbase D Wf a)).mulVecLin = _
    rw [h6]
  · show vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) a -
      zU (DmL Pc.D lq hlq Bq (D.lbl a.2)) ((Pc.D (D.lbl a.2)).qc (lbase D Wf a)) = _
    rw [h5, hl, hq]
    show mixU _ _ - unitS _ • relQ _ _ = _
    rw [mixU_eq]
    show _ = unitS _ • (Pc.D _).e _
    abel

/-- **the truncations at a visit from those at the terminal point** (tex 4137–4142): the transport
`T` maps the plane `W` of the visit onto `W_Y` and `v̂` to `± v̂_Y` modulo `W_Y`, and is the
identity on `K`.  One constant for all visits -/
theorem srcTerm_of_termAt {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {k : ℕ}
    (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1)
    (hL : LiftRel lab FI Fl Pc.D (DmL Pc.D lq hlq Bq) k j ω) {κt : ℝ}
    (H : TermAt lab Pc.D (DmL Pc.D lq hlq Bq) κt (I.G.sec ω)) :
    SrcTerm D Wf Pc hlq Bq κt j ω := by
  have hgy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hG.2.1
  have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgy.2
  have hγ : γret I.G j ω = Sat13Rel.trMat I.G j (secAtJ I.G j ω) := by
    have h1 := Sat15Com.γint_eq_trMat (I := I) (p := secAtJ I.G j ω) (by rw [hpr]; exact hgy)
      (by rw [hpr]; rfl) j
    rw [hpr, aSL_cancel] at h1
    rw [γret_eq_γint, h1]
  obtain ⟨hw, hv⟩ := wS_vS_eq (D := D) (Wf := Wf) hG hp
  set γ := Sat13Rel.trMat I.G j (secAtJ I.G j ω) with hγd
  obtain ⟨r, hr, hvec⟩ := hL.vec
  have hpl := hL.plane
  rw [hγ] at hvec hpl
  set P := planeAt lab Pc.D (secAtJ I.G j ω) with hP
  set P₀ := planeAt lab Pc.D (I.G.sec ω) with hP₀
  set v₀ := hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) with hv₀
  set v := hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) with hvd
  have hinj : Function.Injective (I.G.ρ γ⁻¹).toLinearMap := (I.G.ρ γ⁻¹).injective
  have hon : (LinearMap.range P.mulVecLin).map (I.G.ρ γ⁻¹).toLinearMap =
      LinearMap.range P₀.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hpl u
    · rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
        LinearMap.finrank_range_of_inj (f := P.mulVecLin) ((gramDet_pos_iff _).1 hL.inj),
        LinearMap.finrank_range_of_inj (f := P₀.mulVecLin) ((gramDet_pos_iff _).1 hL.inj₀)]
  -- a vector of `span(W, v̂)` at the terminal point
  have key : ∀ w ∈ wS D Wf Pc j ω, ∀ c : ℝ, ∃ w₀ ∈ LinearMap.range P₀.mulVecLin,
      I.G.ρ γ⁻¹ (w + c • vS D Wf Pc hlq Bq j ω) = w₀ + (c * r) • v₀ := by
    intro w hwW c
    rw [hw] at hwW
    refine ⟨I.G.ρ γ⁻¹ w + c • (I.G.ρ γ⁻¹ v - r • v₀), Submodule.add_mem _
      (hon ▸ ⟨w, hwW, rfl⟩) (Submodule.smul_mem _ _ hvec), ?_⟩
    rw [hv, map_add, map_smul]
    module
  constructor
  · intro w hwW c
    obtain ⟨w₀, hw₀, e⟩ := key w hwW c
    obtain ⟨s, hs, hsK, h⟩ := H.lift w₀ hw₀ (c * r)
    have hsW : s ∈ wS D Wf Pc j ω := by
      rw [hw]
      rw [← hon] at hs
      obtain ⟨s', hs', e'⟩ := hs
      have e2 : I.G.ρ γ⁻¹ s' = I.G.ρ γ⁻¹ s := by
        rw [I.G.ρ_K γ⁻¹ s hsK]; exact e'
      rwa [← (I.G.ρ γ⁻¹).injective e2]
    refine ⟨s, hsW, hsK, fun z hz => ?_⟩
    rw [e]; exact h z hz
  · intro w hwW c z hz
    obtain ⟨w₀, hw₀, e⟩ := key w hwW c
    have h := H.far w₀ hw₀ (c * r) z hz
    rw [abs_mul, hr, mul_one] at h
    rw [e]; exact h

end Visit

/-! ## 4. The mass -/

section Mass

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **the terminal truncations lose arbitrarily little mass** (tex 4140–4142), for the one law `ν`:
no visit enters.  Hypotheses as in `Sat13Mix.ae_pair_stage` -/
theorem exists_termAt_mass {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (hℓn : ℓ < (I.G.V.N - 2) / 2)
    (hFl : ∀ k hk, Measurable (Fl k hk)) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) (hL : StratumDisc2.LabelData ν lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.r - s) → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hS : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hQν : ∀ᵐ ω ∂ν, lab ω ∈ S → QFrame I (lab ω) (Pc.D (lab ω)).ιQ)
    (hF : ∀ᵐ ω ∂ν, Sat13Mix.FlagT I FI Fl hl ω)
    (hc : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ κt : ℝ, 0 ≤ κt ∧ ν {ω | lab ω ∈ S ∧
      ¬ TermAt lab Pc.D (DmL Pc.D lq hlq Bq) κt (I.G.sec ω)} ≤ ε := by
  set Dq := DmL Pc.D lq hlq Bq with hDq
  have hae := Sat13Mix.ae_pair_stage I FI Fl Kc Γm Γp hl hℓ hℓn hFl ν hlab hL Pc hPc lq hlq Bq hSm
    hS hF hc
  -- the frames are measurable functions of the terminal point
  have hP : Measurable fun ω => planeAt lab Pc.D (I.G.sec ω) :=
    (measurable_planeAt (I := I) Pc hL.meas).comp I.G.sec_meas
  have hV : Measurable fun ω => hatV lab Pc.D Dq (I.G.sec ω) :=
    (measurable_hatV Pc lq hlq Bq hL.meas).comp I.G.sec_meas
  have hA : Measurable fun ω => frM lab Pc.D Dq (I.G.sec ω) := by
    refine Measurable.of_eval_matrix _ fun i a => ?_
    refine Fin.lastCases ?_ (fun a => ?_) a
    · have h1 : Measurable fun ω => hatV lab Pc.D Dq (I.G.sec ω) i :=
        (measurable_pi_apply i).comp hV
      simpa [frM, snocCol] using h1
    · simpa [frM, snocCol] using hP.eval_matrix (i := i) (j := a)
  have hB : Measurable fun ω => abM lab Pc.D Dq (I.G.sec ω) := by
    have h1 : Continuous fun M : Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 1 + 1)) ℝ =>
        LinearMap.toMatrix' I.G.V.absP * M := continuous_const.matrix_mul continuous_id
    exact h1.measurable.comp hA
  set Bd : ℕ → Set (unitAreaLocus A) := fun n => {ω | ¬ (OpBd n (frM lab Pc.D Dq (I.G.sec ω)) ∧
    KerBd n (abM lab Pc.D Dq (I.G.sec ω)))} with hBd
  have hBm : ∀ n, MeasurableSet (Bd n) := fun n =>
    ((hA (isClosed_opBd _).measurableSet).inter (hB (isClosed_kerBd _).measurableSet)).compl
  have hanti : Antitone Bd := fun a b hab ω hω h =>
    hω ⟨h.1.mono (Nat.cast_le.2 hab), h.2.mono (Nat.cast_le.2 hab)⟩
  have h0 : ⋂ n : ℕ, Bd n = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_bd lab Pc.D Dq (I.G.sec ω)
    exact mem_iInter.1 hω n hn
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hBm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0, measure_empty] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  obtain ⟨CA, hCA0, hCA⟩ := exists_opBd I.G.V.absP
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨n * (n * CA) + n * CA, by positivity, (measure_mono_ae ?_).trans hn.le⟩
  filter_upwards [hae, hQν, hF] with ω h1 h2 h3 hω
  obtain ⟨hωS, hcut⟩ := hω
  obtain ⟨h4, h5⟩ := h1 hωS
  by_contra hle
  obtain ⟨h6, h7⟩ := not_not.1 hle
  refine hcut (termAt_of_bd hn0 hCA hCA0 h6 h7 fun b hb => ?_)
  -- `v̂_Y` is not in `W_Y + K`: pair with the terminal representative of `F/G`
  have hω' : lab (I.G.pr (I.G.sec ω)) = lab ω := by rw [I.G.pr_sec ω h3.good.2]
  have hK : relQ (Dq (lab (I.G.pr (I.G.sec ω)))) ((Pc.D (lab (I.G.pr (I.G.sec ω)))).qc
      (I.G.sec ω)) ∈ I.G.V.K := by
    rw [hω']; exact (h2 hωS).1 _
  have e1 : Sat13Mix.pairT I FI Fl hl ω (hatV lab Pc.D Dq (I.G.sec ω)) =
      Sat13Mix.pairT I FI Fl hl ω (mixAt lab Pc.D Dq (I.G.sec ω)) := by
    have e2 : mixAt lab Pc.D Dq (I.G.sec ω) = hatV lab Pc.D Dq (I.G.sec ω) +
        unitS (relQ (Dq (lab (I.G.pr (I.G.sec ω)))) ((Pc.D (lab (I.G.pr (I.G.sec ω)))).qc
          (I.G.sec ω))) • relQ (Dq (lab (I.G.pr (I.G.sec ω))))
            ((Pc.D (lab (I.G.pr (I.G.sec ω)))).qc (I.G.sec ω)) := mixU_eq _ _
    rw [e2, Sat13Mix.pairT_add, Sat13Mix.pairT_K I FI Fl hl ω (I.G.V.K.smul_mem _ hK), add_zero]
  have e3 : Sat13Mix.pairT I FI Fl hl ω (frM lab Pc.D Dq (I.G.sec ω) *ᵥ b) = 0 :=
    Sat13Mix.pairT_K I FI Fl hl ω (by
      show I.G.V.absP _ = 0
      rw [← abM_mulVec, hb])
  rw [frM_mulVec, Sat13Mix.pairT_add, h4, zero_add, Sat13Mix.pairT_smul, e1] at e3
  exact (mul_eq_zero.1 e3).resolve_right h5

/-- **`SrcTerm` at the retained sources, with small loss** (tex 4137–4142; the premise `hT` of
`Sat16Com.srcHit_mk`).  One constant `κt` and one set of sources, of mass at most `ε`, for the
conditional law of the stage: outside it `SrcTerm κt j` holds at **every** visit `j` with a good
source, for every atlas `D`.  Hypotheses: those of `Sat13Com.ae_liftRel` (the labels at the visits),
the flag facts (`Sat13Mix.ae_flagT`) and `dim S(η) = s` on the stage set -/
theorem exists_srcTerm_mass {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (hℓn : ℓ < (I.G.V.N - 2) / 2)
    (hFl : ∀ k hk, Measurable (Fl k hk)) (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hL : StratumDisc2.LabelData ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (hO : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η))
    (hE : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthE I η (Pc.D η))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hS : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hst : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))))
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good) (hF : ∀ᵐ ω ∂ν, Sat13Mix.FlagT I FI Fl hl ω)
    (hc : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ κt : ℝ, 0 ≤ κt ∧ stageMeas ν lab S {ω | ¬ ∀ (j : ℕ) {top : Prop} {p : ℕ}
      {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
      (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)),
      p = s + ℓ + 1 →
      ω ∈ SrcGood Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) top Wst lab j →
        SrcTerm D Wf Pc (measurable_lineJ Pc I7 GD) Bq κt j ω} ≤ ε := by
  have h0 : ν (lab ⁻¹' S) ≠ 0 := Fact.out
  have hPc0 : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D :=
    Sat10Mix.posStageData_zero FI Fl Kc Γm Γp hlab.1 hPc
  have hs1 : ν (lab ⁻¹' S) * ε ≠ 0 := mul_ne_zero h0 hε
  obtain ⟨κt, hκ, hm⟩ := exists_termAt_mass FI Fl Kc Γm Γp hl hℓ hℓn hFl ν hlab hL Pc hPc0
    (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq hSm hS
    ((ae_of_ae_map hlab.1.aemeasurable hPc0).mono fun ω h hω => (h (hS _ hω)).1) hF hc
    (pos_iff_ne_zero.2 hs1)
  have hLR := ae_liftRel I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hFl hℓn ν hlab hL hlabE Pc hPc hO hE
    Bq hSm hst hRν hcν hgν
  refine ⟨κt, hκ, (measure_mono_ae ?_).trans (Sat14Com.stage_share h0 _ hm)⟩
  filter_upwards [ae_stageMeas_of_ae ν hLR, ae_stageMeas_lab_mem ν hL.meas hSm] with ω h1 h2 hω
  refine ⟨h2, fun H => hω ?_⟩
  intro j top p Wst D Wf hp hG
  exact srcTerm_of_termAt hG hp (h1 h2 j) H

end Mass

end Sat17Com
end RationalBilliards
