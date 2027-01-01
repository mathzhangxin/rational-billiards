/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PlaqueLabelGeometry
import RationalBilliards.Sec09_Counting.AbsoluteLiftsBounded

/-!
# One compactness argument for the three splittings of a mixed stage

Paper, tex 4100-4142, 4153-4168, 4418-4430.

"At retained earlier hits all lifted slopes are bounded" (tex 4140), "The inverse stays bounded at
the earlier hits" (tex 4157-4158), "All these frames are uniformly transverse on our restrictions"
(tex 4412-4416).  All three follow from one statement on the plane
`D₁ = span(x, S, y, Ê_{ℓ+1})`: a vector of `D₁` is within a vector of `S` of a vector bounded by
its absolute part.

* `LowAt`: the condition on the earlier marked point: bounded rows, bounded harmonic frame, and
  slope at most `C` of the canonical lift `Ê_{ℓ+1}`;
* `LowAt.lift`: the statement on `D₁`, with the constant `lowK`;
* `VisFlag` (E, proved at almost every source and every visit in
  `Sec10_Mixed/EarlierPointRestrictions.lean`): `W` and `e`
  lie in `S + span(y, Ê_{ℓ+1})` and `e ⟂ W`;
* `low_pin`: `p̂` is bounded and away from `W + K`; `low_far`: `v̂ + z₀` is away from `D`;
  `low_split`: the sum `D̃ + Q'` is direct with one bound.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3 Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered MixedCoset StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix
  DiscreteAssembly StageMixedV6 StageMixRelV9 MixedForecast StageMixedV7 StageMixedV8 Sat14Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} (I : StratumInputs 𝔐 μ)
  (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- **The compact restriction of an earlier marked point** (classes: `good` (C), `rowx` (C), `rowy`
(C), `lo` (C), `up` (C), `slope` (C); tex 4140, 1743-1752): the rows and the harmonic frame are
bounded by `C`, and the lift `Ê_k` of the canonical flag plane has slope at most `C`.  It holds off
arbitrarily small mass at every visit -/
structure LowAt (k : ℕ) (C : ℝ) (q : I.G.Mt) : Prop where
  good : I.G.pr q ∈ I.G.good
  rowx : eucl (I.G.dev q).1 ≤ C
  rowy : eucl (I.G.dev q).2 ≤ C
  lo : ∀ u, eucl u ≤ C * eucl (Sat10Rel.frV I.G q u)
  up : ∀ u, eucl (Sat10Rel.frV I.G q u) ≤ C * eucl u
  slope : I.G.pr q ∈ Sat11Com.LiftBd I.G (I.canonFrames FI Fl k) C

/-- the bound of the intersection form in the Euclidean norms -/
noncomputable def pairB : ℝ := (Sat15Disc.exists_pair_bd I.G.V).choose

lemma pairB_nonneg : 0 ≤ pairB I := (Sat15Disc.exists_pair_bd I.G.V).choose_spec.1

lemma pairB_le (u v : Fin I.G.V.dV → ℝ) : |I.G.V.Ωf u v| ≤ pairB I * eucl u * eucl v :=
  (Sat15Disc.exists_pair_bd I.G.V).choose_spec.2 u v

lemma exists_abs_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Fin I.G.V.dV → ℝ,
    eucl (I.G.V.incl (I.G.V.absP v)) ≤ B * eucl v := by
  set L : (Fin I.G.V.dV → ℝ) →L[ℝ] (Fin I.G.V.dV → ℝ) :=
    LinearMap.toContinuousLinearMap (I.G.V.incl ∘ₗ I.G.V.absP)
  refine ⟨(Real.sqrt I.G.V.dV + 1) * ‖L‖, by positivity, fun v => ?_⟩
  have h1 : ‖L v‖ ≤ ‖L‖ * eucl v := (L.le_opNorm v).trans
    (mul_le_mul_of_nonneg_left (StageTestsV4.norm_le_eucl v) (norm_nonneg _))
  refine (eucl_le_norm' (L v)).trans ?_
  have h2 := norm_nonneg (L v)
  have h3 := Real.sqrt_nonneg (I.G.V.dV : ℝ)
  rw [mul_assoc]
  nlinarith

/-- the bound of the projection of a vector to its absolute part -/
noncomputable def absB : ℝ := (exists_abs_bd I).choose

lemma absB_nonneg : 0 ≤ absB I := (exists_abs_bd I).choose_spec.1

lemma absB_le (v : Fin I.G.V.dV → ℝ) : eucl (I.G.V.incl (I.G.V.absP v)) ≤ absB I * eucl v :=
  (exists_abs_bd I).choose_spec.2 v

/-- **the constant of the three splittings** -/
noncomputable def lowK (C : ℝ) : ℝ :=
  1 + |(2 * (pairB I * C * C) + C * (1 + C) * (C * (1 + 2 * (pairB I * C * C)))) * absB I|

lemma one_le_lowK (C : ℝ) : 1 ≤ lowK I C := le_add_of_nonneg_right (abs_nonneg _)

variable {I FI Fl}

lemma LowAt.nonneg {k : ℕ} {C : ℝ} {q : I.G.Mt} (H : LowAt I FI Fl k C q) : 0 ≤ C :=
  (eucl_nonneg _).trans H.rowx

/-- **"All lifted slopes are bounded"** (tex 4140, 4157-4158): every vector of
`span(x, S, y, Ê_k)` is, modulo a vector of `S`, bounded by any vector with the same absolute part
-/
theorem LowAt.lift {k : ℕ} {C : ℝ} {q : I.G.Mt} (H : LowAt I FI Fl k C q)
    {T : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hT : T ≤ I.G.V.K) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ Submodule.span ℝ {(I.G.dev q).1} ⊔
      (T ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin)) :
    ∃ s ∈ T, ∀ z ∈ I.G.V.K, eucl (v - s) ≤ lowK I C * eucl (v + z) := by
  have hq := H.good
  have hC := H.nonneg
  have hB := pairB_nonneg I
  set B := pairB I with hBd
  obtain ⟨x1, hx1, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨s, hs1, r, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hx1
  set x := (I.G.dev q).1 with hxd
  set y := (I.G.dev q).2 with hyd
  set u : Fin k → ℝ := fun j => c j.castSucc with hu
  set β := c (Fin.last _) with hβ
  have hr : (I.relPl FI Fl k q).mulVecLin c = I.ptLift FI Fl k q *ᵥ u + β • y := by
    rw [Matrix.mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec]
  set e := I.ptLift FI Fl k q *ᵥ u with he
  set v' := α • x + (e + β • y) with hv'
  have hsK : I.G.V.absP s = 0 := LinearMap.mem_ker.1 (hT hs1)
  have hvs : α • x + (s + (I.relPl FI Fl k q).mulVecLin c) - s = v' := by rw [hr, hv']; abel
  have hab : I.G.V.absP v' = I.G.V.absP (α • x + (s + (I.relPl FI Fl k q).mulVecLin c)) := by
    rw [← hvs, map_sub, hsK, sub_zero]
  refine ⟨s, hs1, fun z hz => ?_⟩
  rw [hvs]
  set t := I.G.V.incl (I.G.V.absP v') with ht
  have hk : v' - t ∈ I.G.V.K := LinearMap.mem_ker.2 (by
    show I.G.V.absP _ = 0
    rw [map_sub, ht, I.G.V.absP_incl, sub_self])
  have hK1 : ∀ w, I.G.V.Ωf v' w = I.G.V.Ωf t w := fun w => by
    have h := (I.G.V.mem_K_iff _).1 hk w
    rw [map_sub, LinearMap.sub_apply] at h; linarith
  have hanti : ∀ u w, I.G.V.Ωf u w = -I.G.V.Ωf w u := StratumInputs.Ωf_anti I
  have hself : ∀ u, I.G.V.Ωf u u = 0 := fun u => by have := hanti u u; linarith
  have hxy : I.G.V.Ωf x y = 1 := I.G.dev_area q
  have hev := Sat15Disc.ptLift_eq_frV (FI := FI) (Fl := Fl) k hq u
  have hp := Sat10Rel.frV_perp hq (Fin.append (I.canonFrames FI Fl k (I.G.pr q) *ᵥ u)
      (I.G.relCocycle.lift (I.G.pr q) (I.canonFrames FI Fl k (I.G.pr q)) *ᵥ u))
  rw [← hev] at hp
  have hα : α = I.G.V.Ωf t y := by
    rw [← hK1, hv']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hself,
      hxy]
    rw [hanti e y, show I.G.V.Ωf y e = 0 from hp.2]; ring
  have hβ' : β = -I.G.V.Ωf t x := by
    rw [← hK1, hv']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hself]
    rw [hanti e x, show I.G.V.Ωf x e = 0 from hp.1, hanti y x, hxy]; ring
  have ht0 := eucl_nonneg t
  have a1 : |α| ≤ B * C * eucl t := by
    rw [hα]
    calc _ ≤ B * eucl t * eucl y := pairB_le I _ _
      _ ≤ B * eucl t * C := mul_le_mul_of_nonneg_left H.rowy (by positivity)
      _ = _ := by ring
  have a2 : |β| ≤ B * C * eucl t := by
    rw [hβ', abs_neg]
    calc _ ≤ B * eucl t * eucl x := pairB_le I _ _
      _ ≤ B * eucl t * C := mul_le_mul_of_nonneg_left H.rowx (by positivity)
      _ = _ := by ring
  have b1 : eucl (α • x) ≤ B * C * C * eucl t := by
    rw [Sat11Mix.eucl_smul]
    calc _ ≤ B * C * eucl t * C := mul_le_mul a1 H.rowx (eucl_nonneg _) (by positivity)
      _ = _ := by ring
  have b2 : eucl (β • y) ≤ B * C * C * eucl t := by
    rw [Sat11Mix.eucl_smul]
    calc _ ≤ B * C * eucl t * C := mul_le_mul a2 H.rowy (eucl_nonneg _) (by positivity)
      _ = _ := by ring
  -- the absolute part of `ê`
  have hk' : -(v' - t) ∈ I.G.V.K := neg_mem hk
  rw [← Sat10Rel.frV_K hq] at hk'
  obtain ⟨w, hw0, hw1⟩ := hk'
  set P := I.canonFrames FI Fl k (I.G.pr q) *ᵥ u with hP
  set Q := I.G.relCocycle.lift (I.G.pr q) (I.canonFrames FI Fl k (I.G.pr q)) *ᵥ u with hQ
  have c1 : Sat10Rel.frV I.G q (Fin.append P Q + w) = t - α • x - β • y := by
    rw [map_add, ← hev, hw1, hv']; abel
  have c2 : eucl P ≤ eucl (Fin.append P Q + w) := by
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
    have hw2 : Fin.append P Q + w = Fin.append P (fun i => Q i + w (Fin.natAdd _ i)) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · simp [(Pencils115.mem_Kspace_iff w).1 hw0 a]
      · simp
    rw [hw2, Sat15Disc.eucl_append_sq']
    nlinarith [sq_nonneg (eucl fun i => Q i + w (Fin.natAdd _ i))]
  have c3 : eucl P ≤ C * ((1 + 2 * (B * C * C)) * eucl t) := by
    refine c2.trans ((H.lo _).trans (mul_le_mul_of_nonneg_left ?_ hC))
    rw [c1]
    refine (Sat15Disc.eucl_sub_le' _ _).trans ?_
    have := Sat15Disc.eucl_sub_le' t (α • x)
    linarith
  have c4 : eucl e ≤ C * (1 + C) * eucl P := by
    rw [he, hev]
    refine (H.up _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hPn := eucl_nonneg P
    have hQn := eucl_nonneg Q
    have h1 : eucl Q ≤ C * eucl P := H.slope u
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [Sat15Disc.eucl_append_sq']
    nlinarith [mul_nonneg hC hPn, mul_le_mul h1 h1 hQn (mul_nonneg hC hPn)]
  have c5 : eucl e ≤ C * (1 + C) * (C * ((1 + 2 * (B * C * C)) * eucl t)) :=
    c4.trans (mul_le_mul_of_nonneg_left c3 (by positivity))
  have d1 : eucl v' ≤ (2 * (B * C * C) + C * (1 + C) * (C * (1 + 2 * (B * C * C)))) * eucl t :=
    calc eucl v' ≤ eucl (α • x) + (eucl e + eucl (β • y)) :=
          (eucl_add_le _ _).trans (add_le_add le_rfl (eucl_add_le _ _))
      _ ≤ B * C * C * eucl t + (C * (1 + C) * (C * ((1 + 2 * (B * C * C)) * eucl t)) +
          B * C * C * eucl t) := by linarith
      _ = _ := by ring
  set W := α • x + (s + (I.relPl FI Fl k q).mulVecLin c) with hW
  have d2 : eucl t ≤ absB I * eucl (W + z) := by
    have e1 : t = I.G.V.incl (I.G.V.absP (W + z)) := by
      rw [ht, hab, map_add I.G.V.absP W z, show I.G.V.absP z = 0 from hz, add_zero]
    rw [e1]; exact absB_le I _
  have hw := eucl_nonneg (W + z)
  calc eucl v' ≤ _ := d1
    _ ≤ (2 * (B * C * C) + C * (1 + C) * (C * (1 + 2 * (B * C * C)))) *
        (absB I * eucl (W + z)) := mul_le_mul_of_nonneg_left d2 (by positivity)
    _ = (2 * (B * C * C) + C * (1 + C) * (C * (1 + 2 * (B * C * C)))) * absB I * eucl (W + z) := by
        ring
    _ ≤ lowK I C * eucl (W + z) := by
        refine mul_le_mul_of_nonneg_right ?_ hw
        exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

/-! ## The splitting of a vector with a part in `K` orthogonal to `S` -/

/-- the two summands of an orthogonal sum are bounded by the sum -/
lemma eucl_le_of_perp {n : ℕ} {a b : Fin n → ℝ} (h : a ⬝ᵥ b = 0) :
    eucl a ≤ eucl (a + b) ∧ eucl b ≤ eucl (a + b) := by
  have e : eucl (a + b) ^ 2 = eucl a ^ 2 + eucl b ^ 2 := by
    rw [MixedCase.eucl_sq, MixedCase.eucl_sq, MixedCase.eucl_sq, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm b a, h]; ring
  constructor
  · refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
    rw [e]; nlinarith [sq_nonneg (eucl b)]
  · refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
    rw [e]; nlinarith [sq_nonneg (eucl a)]

/-- **the part in `K ⊖ S` is bounded by the sum**: `v ∈ span(x, S, y, Ê_k)`, `z ∈ K`, `z ⟂ S` -/
theorem LowAt.kpart {k : ℕ} {C : ℝ} {q : I.G.Mt} (H : LowAt I FI Fl k C q)
    {T : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hT : T ≤ I.G.V.K) {v z : Fin I.G.V.dV → ℝ}
    (hv : v ∈ Submodule.span ℝ {(I.G.dev q).1} ⊔
      (T ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin)) (hz : z ∈ I.G.V.K)
    (hzT : ∀ s ∈ T, z ⬝ᵥ s = 0) : eucl z ≤ (1 + lowK I C) * eucl (v + z) := by
  obtain ⟨s, hs, h⟩ := H.lift hT hv
  have h1 := h z hz
  have h2 : eucl z ≤ eucl (s + z) :=
    (eucl_le_of_perp (by rw [dotProduct_comm]; exact hzT s hs)).2
  have h3 : s + z = (v + z) - (v - s) := by abel
  rw [h3] at h2
  have := Sat15Disc.eucl_sub_le' (v + z) (v - s)
  linarith

/-! ## The facts of a visit -/

/-- **`W` and `e` lie in `S + span(y, Ê_k)`, `e ⟂ W`** (E, `k = ℓ + 1`; tex 2457-2482, 4100-4119;
proved at almost every source and every visit: `Sat16Mix.ae_visFlag`) at the marked point `q` with
the label `lab (pr q)` -/
structure VisFlag (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) (k : ℕ)
    {dw dq : ℕ} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (q : I.G.Mt) : Prop where
  le : LinearMap.range (Mw (Dl (lab (I.G.pr q))) q).mulVecLin ⊔
      Submodule.span ℝ {(Dl (lab (I.G.pr q))).e q} ≤
    I.relStab (lab (I.G.pr q)) ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin
  orth : ∀ u, (Dl (lab (I.G.pr q))).e q ⬝ᵥ (Mw (Dl (lab (I.G.pr q))) q *ᵥ u) = 0

variable {dw dq : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {k : ℕ} {C : ℝ} {q : I.G.Mt}

/-- a vector of `span(x, W, e)` lies in `span(x, S, y, Ê_k)` -/
lemma VisFlag.mem (V : VisFlag I FI Fl k lab Dl q) (t : ℝ) (u : Fin (dw + 1) → ℝ) (c : ℝ) :
    t • (I.G.dev q).1 + Mw (Dl (lab (I.G.pr q))) q *ᵥ u + c • (Dl (lab (I.G.pr q))).e q ∈
      Submodule.span ℝ {(I.G.dev q).1} ⊔ (I.relStab (lab (I.G.pr q)) ⊔
        LinearMap.range (I.relPl FI Fl k q).mulVecLin) := by
  rw [add_assoc]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (V.le (Submodule.add_mem_sup ⟨u, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))

/-- `e ≠ 0` -/
lemma e_ne (H : PtGeo Dl Dq top Wst lab q) : (Dl (lab (I.G.pr q))).e q ≠ 0 := by
  intro h0
  have h4 : (Dl (lab (I.G.pr q))).Z q *ᵥ cz 1 0 0 = (Dl (lab (I.G.pr q))).Z q *ᵥ cz 0 0 0 := by
    rw [Z_cz, Z_cz, h0]; simp
  have h5 := congrArg (fun v => (Dl (lab (I.G.pr q))).Lm q *ᵥ v) h4
  have h6 := ((Dl (lab (I.G.pr q))).Lm_Z_mulVec H.fr.1 _).symm.trans
    (h5.trans ((Dl (lab (I.G.pr q))).Lm_Z_mulVec H.fr.1 _))
  exact one_ne_zero (cz_injective h6).1

lemma z_mem (H : PtGeo Dl Dq top Wst lab q) : zAt lab Dl Dq q ∈ I.G.V.K := MixGeo.zU_mem H _

lemma z_perp (H : PtGeo Dl Dq top Wst lab q) {s : Fin I.G.V.dV → ℝ}
    (hs : s ∈ I.relStab (lab (I.G.pr q))) : zAt lab Dl Dq q ⬝ᵥ s = 0 := MixGeo.zU_perp H _ hs

lemma z_unit (H : PtGeo Dl Dq top Wst lab q) : eucl (zAt lab Dl Dq q) = 1 := MixGeo.eucl_zU H

/-- **`p̂` is away from `W + K`** (tex 4137-4140: "with `p = π p̂` bounded away from `E_ℓ`") -/
theorem low_pin (H : PtGeo Dl Dq top Wst lab q) (V : VisFlag I FI Fl k lab Dl q)
    (L : LowAt I FI Fl k C q) {z : Fin I.G.V.dV → ℝ} (hz : z ∈ I.G.V.K)
    (u : Fin (dw + 1) → ℝ) : 1 ≤ lowK I C *
      eucl ((eucl ((Dl (lab (I.G.pr q))).e q))⁻¹ • (Dl (lab (I.G.pr q))).e q +
        (z + Mw (Dl (lab (I.G.pr q))) q *ᵥ u)) := by
  set η := lab (I.G.pr q) with hη
  set c := (eucl ((Dl η).e q))⁻¹ with hc
  have he0 : eucl ((Dl η).e q) ≠ 0 := Sat11Mix.eucl_ne_zero (e_ne H)
  have he : eucl (c • (Dl η).e q) = 1 := by
    rw [Sat11Mix.eucl_smul, hc, abs_of_nonneg (inv_nonneg.2 (eucl_nonneg _)), inv_mul_cancel₀ he0]
  have hv := V.mem 0 u c
  rw [zero_smul, zero_add] at hv
  obtain ⟨s, hs, h⟩ := L.lift (I.relStab_le_K _) hv
  obtain ⟨u', hu'⟩ := H.stab hs
  have h1 : eucl (c • (Dl η).e q) ≤
      eucl (Mw (Dl η) q *ᵥ u + c • (Dl η).e q - s) := by
    have e : Mw (Dl η) q *ᵥ u + c • (Dl η).e q - s = c • (Dl η).e q + Mw (Dl η) q *ᵥ (u - u') := by
      rw [Matrix.mulVec_sub, show Mw (Dl η) q *ᵥ u' = s from hu']; abel
    rw [e]
    exact (eucl_le_of_perp (by rw [smul_dotProduct, V.orth, smul_zero])).1
  have h2 := h z hz
  rw [he] at h1
  refine h1.trans (h2.trans (le_of_eq ?_))
  congr 2
  abel

/-- **`v̂ + z₀` is away from the plane `D = span(x, W)`** (tex 4412-4416, 4427-4429) -/
theorem low_far (H : PtGeo Dl Dq top Wst lab q) (V : VisFlag I FI Fl k lab Dl q)
    (L : LowAt I FI Fl k C q) (t c : ℝ) (u : Fin (dw + 1) → ℝ) :
    |c| ≤ (1 + lowK I C) * eucl (t • (I.G.dev q).1 + Mw (Dl (lab (I.G.pr q))) q *ᵥ u +
      c • mixU (Dq (lab (I.G.pr q))) q) := by
  have h := L.kpart (I.relStab_le_K _) (V.mem t u
    (c * unitS (relQ (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q))))
    (I.G.V.K.smul_mem c (z_mem H))
    (fun s hs => by rw [smul_dotProduct, z_perp H hs, smul_zero])
  rw [Sat11Mix.eucl_smul, z_unit H, mul_one] at h
  refine h.trans (le_of_eq ?_)
  rw [MixGeo.mixU_split, smul_add, smul_smul]
  show _ * eucl (_ + c • zU (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q)) = _
  congr 2
  abel

/-- **the sum `D̃ + Q'` is direct with one bound** (tex 4155-4158: "This projection is injective,
since `D̃ ∩ K = S`. The inverse stays bounded at the earlier hits"): `w ∈ Q'` -/
theorem low_split (H : PtGeo Dl Dq top Wst lab q) (V : VisFlag I FI Fl k lab Dl q)
    (L : LowAt I FI Fl k C q) (t c : ℝ) (u : Fin (dw + 1) → ℝ) {w : Fin I.G.V.dV → ℝ}
    (hw : w ∈ I.G.V.K) (hwS : ∀ s ∈ I.relStab (lab (I.G.pr q)), w ⬝ᵥ s = 0)
    (hwz : zAt lab Dl Dq q ⬝ᵥ w = 0) :
    eucl w ≤ (1 + lowK I C) * eucl (t • (I.G.dev q).1 + Mw (Dl (lab (I.G.pr q))) q *ᵥ u +
      c • mixU (Dq (lab (I.G.pr q))) q + w) := by
  have h := L.kpart (I.relStab_le_K _) (V.mem t u
    (c * unitS (relQ (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q))))
    (z := c • zAt lab Dl Dq q + w) (I.G.V.K.add_mem (I.G.V.K.smul_mem c (z_mem H)) hw)
    (fun s hs => by rw [add_dotProduct, smul_dotProduct, z_perp H hs, hwS s hs]; simp)
  refine ((eucl_le_of_perp (by rw [smul_dotProduct, hwz, smul_zero])).2.trans h).trans
    (le_of_eq ?_)
  rw [MixGeo.mixU_split, smul_add, smul_smul]
  show _ * eucl (_ + (c • zU (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q) + w)) = _
  congr 2
  abel

end Sat16Mix
end RationalBilliards
