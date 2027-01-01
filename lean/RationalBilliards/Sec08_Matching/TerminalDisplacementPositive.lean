/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.DisplacementCoordinates
import RationalBilliards.Sec08_Matching.GraphOperator
import RationalBilliards.Sec08_Matching.LiftedLine

/-!
# The coordinates of the terminal displacement, positive stages

Paper, tex 2466–2482, 3078–3100, 3398–3436.  At the terminal marked lift `q = sec Y` the frame
`Z = (y, A | e, ι_Q)` of `W⁺ = W ⊕ ℝe ⊕ Q` is given (`CoordProps`, `QFrame`).

* `FrAt`: the frame facts at one point;
* `range_Mw_eq`, `exists_split_e`: `W = S + ℝy + Ê_ℓ` and `W + ℝe = S + ℝy + Ê_{ℓ+1}`;
* `omega_fN`: `W` pairs to zero with the terminal representative `f_Y`;
* `PY_mod`: `P_Y v = v` modulo `W`, for `v ⟂ y_Y`;
* `exists_linv`: the vectors of `Q' = K ⊖ S` in the frame `ι_Q` (coordinates `linv`);
* `coords_exact`: `s P_Y ê_Y + d = (s / Ω(e, f_Y)) e + ι_Q z + W`-part, `z` the coordinates of `d`;
* `coords_near`: with `Sat17Com.displ_of_line`, the displacement `e^j T v₀` is within
  `C e^{-ε₁ j} + C ‖v₀‖` of the vector of `W⁺` with the coordinates read at the source.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

section Alg

/-- a frame of full rank in a plane with the same number of generators spans it -/
lemma range_eq_of_le {d n : ℕ} {M F : Matrix (Fin d) (Fin n) ℝ} (hM : Function.Injective M.mulVec)
    (h : LinearMap.range M.mulVecLin ≤ LinearMap.range F.mulVecLin) :
    LinearMap.range M.mulVecLin = LinearMap.range F.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le h ?_
  rw [LinearMap.finrank_range_of_inj (f := M.mulVecLin) hM]
  exact LinearMap.finrank_range_le _

/-- one more generator -/
lemma split_next {d n : ℕ} {M : Matrix (Fin d) (Fin n) ℝ} (hM : Function.Injective M.mulVec)
    {e : Fin d → ℝ} (he : e ∉ LinearMap.range M.mulVecLin) {F : Matrix (Fin d) (Fin (n + 1)) ℝ}
    (hMF : LinearMap.range M.mulVecLin ≤ LinearMap.range F.mulVecLin)
    (heF : e ∈ LinearMap.range F.mulVecLin) {v : Fin d → ℝ}
    (hv : v ∈ LinearMap.range F.mulVecLin) : ∃ (t : ℝ) (u : Fin n → ℝ), v = t • e + M *ᵥ u := by
  set φ : (Fin n → ℝ) × ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    M.mulVecLin.coprod (LinearMap.toSpanSingleton ℝ _ e) with hφ
  have hφa : ∀ x, φ x = M *ᵥ x.1 + x.2 • e := fun x => by
    rw [hφ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]; rfl
  have hinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
    rw [hφa] at hx
    have h2 : x.2 = 0 := by
      by_contra h0
      refine he ⟨-(x.2⁻¹ • x.1), ?_⟩
      rw [mulVecLin_apply, mulVec_neg, mulVec_smul, eq_neg_of_add_eq_zero_left hx, smul_neg,
        neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [h2, zero_smul, add_zero] at hx
    exact Prod.ext (hM (show M *ᵥ x.1 = M *ᵥ 0 by rw [hx, mulVec_zero])) h2
  have hle : LinearMap.range φ ≤ LinearMap.range F.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [hφa]
    exact add_mem (hMF ⟨_, rfl⟩) (Submodule.smul_mem _ _ heF)
  have heq : LinearMap.range φ = LinearMap.range F.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.finrank_range_of_inj hinj]
    refine (LinearMap.finrank_range_le _).trans ?_
    simp
  rw [← heq] at hv
  obtain ⟨x, rfl⟩ := hv
  exact ⟨x.2, x.1, by rw [hφa, add_comm]⟩

end Alg

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat10Geom Sat10Rel Sat14Com Sat15Com
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords Thm18.CaseQFree

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- **the frame (7.3) of the positive stage at one point `q`** (D; tex 2457–2482): the first part of
`StratumInputs.CoordProps` at `q`, the frame `ι_Q` of a complement of `S(η)` in `K`, `dim S(η) = s`,
and the rank of the frame.  Almost every `q` has it for almost every label
(`CanonPlanes.posDataQ_DposC`, `CaseQFree.ae_full_posQ`) -/
structure FrAt (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (η : Measure (unitAreaLocus A))
    (s ℓ : ℕ) (D : I.CoordData (s + ℓ) (I.G.V.r - s)) (q : I.G.Mt) : Prop where
  dimS : Module.finrank ℝ (I.relStab η) = s
  memA : ∀ v, D.A q *ᵥ v ∈ LinearMap.range (I.WposF FI Fl η s ℓ q).mulVecLin
  memE : D.e q ∈ LinearMap.range
    (I.WposF FI Fl η s (ℓ + 1) q : Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 2)) ℝ).mulVecLin
  notE : D.e q ∉ LinearMap.range (I.WposF FI Fl η s ℓ q).mulVecLin
  frQ : QFrame I η D.ιQ
  full : D.Full q

section Frame

variable {η : Measure (unitAreaLocus A)} {s ℓ : ℕ} {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
  {q : I.G.Mt}

/-- the second row lies in the plane `ℝy + Ê_k` -/
lemma snd_mem_relPl (k : ℕ) (q : I.G.Mt) :
    (I.G.dev q).2 ∈ LinearMap.range (I.relPl FI Fl k q).mulVecLin := by
  rw [StratumInputs.relPl, CD2.range_snocCol]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- **`W = S + ℝy + Ê_ℓ` in the frame `(y, A)`** (tex 2457–2470) -/
theorem range_Mw_eq (H : FrAt FI Fl η s ℓ D q) : LinearMap.range (Mw D q).mulVecLin =
    I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin := by
  rw [← I.range_WposF FI Fl H.dimS ℓ q]
  refine range_eq_of_le (Mw_injective D H.full) ?_
  rintro _ ⟨u, rfl⟩
  rw [mulVecLin_apply, Mw_mulVec]
  refine add_mem (Submodule.smul_mem _ _ ?_) (H.memA _)
  rw [I.range_WposF FI Fl H.dimS]
  exact Submodule.mem_sup_right (snd_mem_relPl ℓ q)

/-- **`W + ℝe ⊃ Ê_{ℓ+1}`** (tex 2470–2477): a vector of the next lifted plane in the frame -/
theorem exists_split_e (H : FrAt FI Fl η s ℓ D q)
    (hle : LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin ≤
      LinearMap.range (I.relPl FI Fl (ℓ + 1) q).mulVecLin) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ LinearMap.range (I.relPl FI Fl (ℓ + 1) q).mulVecLin) :
    ∃ (t : ℝ) (u : Fin (s + ℓ + 1) → ℝ), v = t • D.e q + Mw D q *ᵥ u := by
  have h1 := I.range_WposF FI Fl H.dimS (ℓ + 1) q
  have h0 := I.range_WposF FI Fl H.dimS ℓ q
  have hM := range_Mw_eq H
  refine split_next (F := (I.WposF FI Fl η s (ℓ + 1) q : Matrix (Fin I.G.V.dV)
    (Fin (s + ℓ + 2)) ℝ)) (Mw_injective D H.full) ?_ ?_ H.memE ?_
  · rw [hM, ← h0]; exact H.notE
  · rw [hM]
    refine le_trans ?_ h1.ge
    exact sup_le_sup_left hle _
  · exact h1.ge (Submodule.mem_sup_right hv)

/-- the plane `S + ℝy + Ê_k` is orthogonal to the second row -/
lemma perp_snd {S : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hSK : S ≤ I.G.V.K) {k : ℕ}
    (hk : k ≤ I.G.V.N - 2) (hq : I.G.pr q ∈ I.G.good) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ S ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin) :
    I.G.V.Ωf v (I.G.dev q).2 = 0 := by
  have hle : S ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin ≤
      LinearMap.ker (I.G.V.Ωf.flip (I.G.dev q).2) := by
    refine sup_le (fun w hw => (I.G.V.mem_K_iff w).1 (hSK hw) _) ?_
    rw [StratumInputs.relPl, CD2.range_snocCol]
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, rfl⟩
      have hR := isUnit_onR (FI := FI) (Fl := Fl) hk (I.G.pr q)
      have e2 : I.ptLift FI Fl k q *ᵥ w =
          liftFr I FI Fl k q *ᵥ ((onR I FI Fl k (I.G.pr q))⁻¹ *ᵥ w) := by
        rw [liftFr, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
      show I.G.V.Ωf (I.ptLift FI Fl k q *ᵥ w) (I.G.dev q).2 = 0
      rw [e2, liftFr_eq _ hq, StratumInputs.Ωf_anti I, (frV_perp hq _).2, neg_zero]
    · rintro _ rfl
      show I.G.V.Ωf (I.G.dev q).2 (I.G.dev q).2 = 0
      have := StratumInputs.Ωf_anti I (I.G.dev q).2 (I.G.dev q).2
      linarith
  exact hle hv

/-- **`W` pairs to zero with the terminal representative `f_Y`** (tex 1946–1956, 3112–3114) -/
theorem omega_fN {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {S : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hSK : S ≤ I.G.V.K) (hℓ : ℓ ≤ I.G.V.N - 2) {Y : unitAreaLocus A} (hY : Y ∈ I.G.good)
    (hw : TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y)) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ S ⊔ LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin) :
    I.G.V.Ωf v (fN I FI Fl hr1 Y) = 0 := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  have hle : S ⊔ LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin ≤
      LinearMap.ker (I.G.V.Ωf.flip (fN I FI Fl hr1 Y)) := by
    refine sup_le (fun w hw => (I.G.V.mem_K_iff w).1 (hSK hw) _) ?_
    rw [StratumInputs.relPl, CD2.range_snocCol]
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, rfl⟩
      have hR := isUnit_onR (FI := FI) (Fl := Fl) hℓ Y
      have e2 : I.ptLift FI Fl ℓ (I.G.sec Y) *ᵥ w =
          liftFr I FI Fl ℓ (I.G.sec Y) *ᵥ ((onR I FI Fl ℓ Y)⁻¹ *ᵥ w) := by
        rw [liftFr, hprY, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR,
          Matrix.mul_one]
      show I.G.V.Ωf (I.ptLift FI Fl ℓ (I.G.sec Y) *ᵥ w) (fN I FI Fl hr1 Y) = 0
      rw [e2, liftFr_eq _ hzg, frV_sec' hY, fN, pair_frS, onFrame, ← mulVec_mulVec, hprY]
      exact hw.perp _
    · rintro _ rfl
      show I.G.V.Ωf (I.G.dev (I.G.sec Y)).2 (fN I FI Fl hr1 Y) = 0
      rw [fN, ← frV_sec' hY]
      exact (frV_perp hzg _).2
  exact hle hv

/-- a vector of `T D` orthogonal to the terminal second row lies in `W` (tex 3084–3091) -/
lemma mem_W_of_plane {S : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hSK : S ≤ I.G.V.K)
    (hℓ : ℓ ≤ I.G.V.N - 2) {p : I.G.Mt} (hpg : I.G.pr p ∈ I.G.good) (j : ℕ) {Y : unitAreaLocus A}
    (hYp : Y = SL2.aSL (j : ℝ) • I.G.pr p)
    (hrel : LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin =
      (LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin).map
        (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap) {u : Fin I.G.V.dV → ℝ}
    (hu : I.G.ρ (Sat13Rel.trMat I.G j p) u ∈ Submodule.span ℝ {(I.G.dev p).1} ⊔
      (S ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin))
    (hu0 : I.G.V.Ωf u (I.G.dev (I.G.sec Y)).2 = 0) :
    u ∈ S ⊔ LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin := by
  have hY : Y ∈ I.G.good := by rw [hYp]; exact (I.G.smul_mem_good_iff _ _).2 hpg
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 (plane_term hpg j hYp hrel hSK hu)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu₁
  have h2 := perp_snd (FI := FI) (Fl := Fl) hSK hℓ (q := I.G.sec Y) (by rw [hprY]; exact hY) hu₂
  have h3 : I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 (I.G.dev (I.G.sec Y)).2 = 1 := I.G.dev_area _
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h3, h2, add_zero, smul_eq_mul,
    mul_one] at hu0
  rw [hu0, zero_smul, zero_add]
  exact hu₂

end Frame

section Pair

variable {η : Measure (unitAreaLocus A)} {s ℓ : ℕ} {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {pd : ℕ} {P : PlaqueAtlas I.G Wf pd}
  {a a' : ℕ × P.𝒜} {N Q : Submodule ℝ (Fin I.G.V.dV → ℝ)}
  {PY h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {j : ℕ} {x : Fin pd → ℝ}
  {Y : unitAreaLocus A}

/-- **one visit of a positive stage** (tex 3084–3100): the source `p = plaqueEv (a, x)` is the
section point over `a_{-j} Y`; the plane of its label is `D = ℝx + S(η) + ℝy + Ê_ℓ` (tex 2838–2842)
and `ℝy + Ê_ℓ` moves with the visits.  All are conditions at the objects of the paper, as in
`Sat15Com.exists_partner_pos_B` -/
structure VisAt (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (η : Measure (unitAreaLocus A))
    (ℓ : ℕ) (P : PlaqueAtlas I.G Wf pd) (a : ℕ × P.𝒜) (x : Fin pd → ℝ) (j : ℕ)
    (Y : unitAreaLocus A) : Prop where
  cmpl : P.cmp a.2 ∈ I.G.completeC
  good : I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good
  term : Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))
  plane : LinearMap.range (labFrame I.G P a).mulVecLin =
    Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔
      (I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ (P.plaqueEv (a.2, x))).mulVecLin)
  move : LinearMap.range (I.relPl FI Fl ℓ (P.plaqueEv (a.2, x))).mulVecLin =
    (LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin).map
      (I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))).toLinearMap

lemma VisAt.goodY (V : VisAt FI Fl η ℓ P a x j Y) : Y ∈ I.G.good := by
  rw [V.term]; exact (I.G.smul_mem_good_iff _ _).2 V.good

/-- `T D ∩ y_Y^⊥ = W` in the frame of the terminal point -/
lemma VisAt.mem_Mw (V : VisAt FI Fl η ℓ P a x j Y) (hSK : I.relStab η ≤ I.G.V.K)
    (hℓ : ℓ ≤ I.G.V.N - 2) (H : FrAt FI Fl η s ℓ D (I.G.sec Y)) {u : Fin I.G.V.dV → ℝ}
    (hu : I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) u ∈
      LinearMap.range (labFrame I.G P a).mulVecLin)
    (hu0 : I.G.V.Ωf u (I.G.dev (I.G.sec Y)).2 = 0) : ∃ c, Mw D (I.G.sec Y) *ᵥ c = u := by
  rw [V.plane] at hu
  have h1 := mem_W_of_plane (FI := FI) (Fl := Fl) hSK hℓ V.good j V.term V.move hu hu0
  rw [← range_Mw_eq H] at h1
  exact h1

/-- **`P_Y v = v` modulo `W`** for `v` orthogonal to the terminal second row (tex 3084–3091:
`P_Y` has kernel `T D` and image in `y_Y^⊥`) -/
theorem PY_mod (V : VisAt FI Fl η ℓ P a x j Y) (hSK : I.relStab η ≤ I.G.V.K)
    (hℓ : ℓ ≤ I.G.V.N - 2) (H : FrAt FI Fl η s ℓ D (I.G.sec Y))
    (C : CorrOps P a.2 a'.2 N Q (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) PY h)
    {v : Fin I.G.V.dV → ℝ} (hv : I.G.V.Ωf v (I.G.dev (I.G.sec Y)).2 = 0) :
    ∃ c, PY v = v + Mw D (I.G.sec Y) *ᵥ c := by
  have h1 : PY (PY v - v) = 0 := by rw [map_sub, C.proj, sub_self]
  have h2 := (C.ker _).1 h1
  rw [planeX_eq_labFrame P V.cmpl] at h2
  have h3 : I.G.V.Ωf (PY v) (I.G.dev (I.G.sec Y)).2 = 0 := by
    have h4 := C.im v
    rw [show (I.G.dev (P.plaqueEv (a.2, 0))).2 = (I.G.dev (P.plaqueEv (a.2, x))).2 from
      snd_const V.cmpl 0 x, (rows_term V.good j).2, ← V.term, map_smul, smul_eq_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_left (Real.exp_pos _).ne'
  obtain ⟨c, hc⟩ := V.mem_Mw hSK hℓ H h2 (by rw [map_sub, LinearMap.sub_apply, h3, hv, sub_zero])
  exact ⟨c, by rw [hc]; abel⟩

/-- the correction of `ι_Q z` to `K ⊖ S` is a vector of `D ∩ K` -/
lemma qEmb_sub (V : VModel) {n dq : ℕ} (F : Matrix (Fin V.dV) (Fin n) ℝ)
    (ι : Matrix (Fin V.dV) (Fin dq) ℝ) {z : Fin dq → ℝ} (hz : ι *ᵥ z ∈ V.K) :
    ∃ c, V.absP (F *ᵥ c) = 0 ∧ ι *ᵥ z = qEmb V F ι z + F *ᵥ c := by
  have h1 : (kerS V F).starProjection (WithLp.toLp 2 (relP V (ι *ᵥ z))) ∈ kerS V F :=
    Submodule.starProjection_apply_mem _ _
  obtain ⟨_, ⟨c, hc, rfl⟩, h2⟩ := h1
  have h3 : relP V (F *ᵥ c) = prS V F (relP V (ι *ᵥ z)) := by
    rw [prS, ← h2]; rfl
  refine ⟨c, hc, ?_⟩
  have h4 := Sat11Disc.qEmb_perp V F ι z
  refine sub_eq_zero.1 (eq_zero_of_parts V ?_ ?_)
  · have h5 : V.absP (F *ᵥ c) = 0 := hc
    have h6 : V.absP (ι *ᵥ z) = 0 := hz
    rw [map_sub, map_add, h5, h6, h4.1]; simp
  · have h7 : relP V (qEmb V F ι z) = relP V (ι *ᵥ z) - prS V F (relP V (ι *ᵥ z)) := by
      rw [qEmb_apply]
      show (V.adapt (V.adapt.symm _)).2 = _
      rw [LinearEquiv.apply_symm_apply]
    rw [map_sub, map_add, h7, h3]; simp

/-- the left inverse of an injective map -/
lemma linv_apply {n dq : ℕ} (L : (Fin dq → ℝ) →L[ℝ] (Fin n → ℝ)) (hL : Function.Injective L)
    (z : Fin dq → ℝ) : (((LinearMap.toMatrix' L.toLinearMap).transpose *
      LinearMap.toMatrix' L.toLinearMap)⁻¹ * (LinearMap.toMatrix' L.toLinearMap).transpose) *ᵥ
        L z = z := by
  set M := LinearMap.toMatrix' L.toLinearMap with hM
  have h1 : L z = M *ᵥ z := by rw [hM, LinearMap.toMatrix'_mulVec]; rfl
  have h2 : Function.Injective M.mulVec := fun u v h => hL (by
    have h3 : ∀ w, L w = M *ᵥ w := fun w => by rw [hM, LinearMap.toMatrix'_mulVec]; rfl
    rw [h3, h3]; exact h)
  have h4 : IsUnit (M.transpose * M).det :=
    isUnit_iff_ne_zero.2 ((gramDet_pos_iff M).2 h2).ne'
  rw [h1, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h4, one_mulVec]

/-- the left inverse of `Sat17Disc.linv` (tex 3398–3401), in the same words: coordinates of a
relative displacement in the frame `ι_Q` -/
noncomputable def zCo (V : VModel) {n dq : ℕ} (F : Matrix (Fin V.dV) (Fin n) ℝ)
    (ι : Matrix (Fin V.dV) (Fin dq) ℝ) (d : Fin V.dV → ℝ) : Fin dq → ℝ :=
  (((LinearMap.toMatrix' (qEmb V F ι).toLinearMap).transpose *
      LinearMap.toMatrix' (qEmb V F ι).toLinearMap)⁻¹ *
    (LinearMap.toMatrix' (qEmb V F ι).toLinearMap).transpose) *ᵥ d

/-- **the relative displacement in the frame of `Q`** (tex 2466–2470, 3078–3080, 3398–3401): a
vector `d` of `K ⊖ S` is `ι_Q z` modulo `W`, `z` its coordinates `zCo` -/
theorem exists_linv (V : VisAt FI Fl η ℓ P a x j Y) (hSK : I.relStab η ≤ I.G.V.K)
    (hℓ : ℓ ≤ I.G.V.N - 2) (H : FrAt FI Fl η s ℓ D (I.G.sec Y)) {d : Fin I.G.V.dV → ℝ}
    (hd : d ∈ relQ I.G.V (labFrame I.G P a)) :
    ∃ c, d = D.ιQ *ᵥ zCo I.G.V (labFrame I.G P a) D.ιQ d + Mw D (I.G.sec Y) *ᵥ c := by
  set F := labFrame I.G P a with hF
  -- vectors of `D ∩ K` lie in `W`
  have hW : ∀ c, I.G.V.absP (F *ᵥ c) = 0 → ∃ u, Mw D (I.G.sec Y) *ᵥ u = F *ᵥ c := fun c hc => by
    have hK : F *ᵥ c ∈ I.G.V.K := hc
    refine V.mem_Mw hSK hℓ H ?_ ((I.G.V.mem_K_iff _).1 hK _)
    rw [I.G.ρ_K _ _ hK]; exact ⟨c, rfl⟩
  have hinj : Function.Injective (qEmb I.G.V F D.ιQ) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨c, hc, e⟩ := qEmb_sub I.G.V F D.ιQ (H.frQ.1 z)
    obtain ⟨u, hu⟩ := hW c hc
    have h1 : D.Z (I.G.sec Y) *ᵥ cz 0 z (-u) = D.Z (I.G.sec Y) *ᵥ cz 0 0 0 := by
      rw [Z_cz, Z_cz, e, hz, mulVec_neg, hu]; simp
    exact (cz_injective ((MixedLine714.full_iff_injective D _).1 H.full h1)).2.1
  obtain ⟨z, hz⟩ := Sat11Disc.exists_qEmb I.G.V F D.ιQ (fun w hw => by
    obtain ⟨u, hu, q, rfl⟩ := exists_decomp_K H.dimS H.frQ (x := w) hw
    have h2 : u ∈ LinearMap.range F.mulVecLin := by
      rw [hF, V.plane]; exact Submodule.mem_sup_right (Submodule.mem_sup_left hu)
    obtain ⟨c, rfl⟩ := h2
    exact ⟨c, q, hSK hu, rfl⟩) hd.1 hd.2
  have h3 : zCo I.G.V F D.ιQ d = z := by rw [← hz]; exact linv_apply _ hinj z
  obtain ⟨c, hc, e⟩ := qEmb_sub I.G.V F D.ιQ (H.frQ.1 z)
  obtain ⟨u, hu⟩ := hW c hc
  exact ⟨-u, by rw [h3, e, hz, mulVec_neg, hu]; abel⟩

/-- **the coordinates of the displacement in the frame of `W⁺`** (tex 3143–3146, 3425–3436):
`s P_Y ê_Y + d` has scalar coordinate `s / Ω(e, f_Y)` and relative coordinates those of `d`.  The
scalar direction pairs nontrivially with `f_Y` -/
theorem coords_exact {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} (V : VisAt FI Fl η ℓ P a x j Y)
    (hSK : I.relStab η ≤ I.G.V.K) (hℓ : ℓ + 1 ≤ I.G.V.N - 2)
    (H : FrAt FI Fl η s ℓ D (I.G.sec Y))
    (C : CorrOps P a.2 a'.2 N Q (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) PY h)
    (hw : TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y))
    (hle : LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin ≤
      LinearMap.range (I.relPl FI Fl (ℓ + 1) (I.G.sec Y)).mulVecLin)
    (h1 : I.G.V.Ωf (eH I FI Fl hr1 ℓ Y) (fN I FI Fl hr1 Y) = 1) (t : ℝ)
    {d : Fin I.G.V.dV → ℝ} (hd : d ∈ relQ I.G.V (labFrame I.G P a)) :
    I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y) ≠ 0 ∧
    ∃ u, t • PY (eH I FI Fl hr1 ℓ Y) + d = D.Z (I.G.sec Y) *ᵥ
      cz (t / I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y))
        (zCo I.G.V (labFrame I.G P a) D.ιQ d) u := by
  have hY := V.goodY
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  have hmem : eH I FI Fl hr1 ℓ Y ∈
      LinearMap.range (I.relPl FI Fl (ℓ + 1) (I.G.sec Y)).mulVecLin := by
    rw [StratumInputs.relPl, CD2.range_snocCol]
    exact Submodule.mem_sup_left ⟨_, rfl⟩
  obtain ⟨t₀, u₀, e₀⟩ := exists_split_e H hle hmem
  have hMw : ∀ u, I.G.V.Ωf (Mw D (I.G.sec Y) *ᵥ u) (fN I FI Fl hr1 Y) = 0 := fun u =>
    omega_fN (S := I.relStab η) hSK (by omega) hY hw (by rw [← range_Mw_eq H]; exact ⟨u, rfl⟩)
  have h2 : t₀ * I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y) = 1 := by
    rw [e₀, map_add, LinearMap.add_apply, hMw, add_zero, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h1
    exact h1
  have hne : I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y) ≠ 0 := right_ne_zero_of_mul_eq_one h2
  refine ⟨hne, ?_⟩
  obtain ⟨c₁, e₁⟩ := PY_mod V hSK (by omega) H C (v := eH I FI Fl hr1 ℓ Y)
    (perp_snd (S := ⊥) bot_le hℓ hzg (Submodule.mem_sup_right hmem))
  obtain ⟨c₂, e₂⟩ := exists_linv V hSK (by omega) H hd
  refine ⟨t • (u₀ + c₁) + c₂, ?_⟩
  have h3 : t₀ = (I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y))⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [Z_cz, e₁]
  nth_rewrite 1 [e₀]
  nth_rewrite 1 [e₂]
  rw [mulVec_add, mulVec_smul, mulVec_add, h3, div_eq_mul_inv]
  module

/-- **the displacement is near the vector of `W⁺` with the coordinates read at the source** (tex
3143–3146, 3425–3436).  `w = e^j T v₀ = e^j P_Y T h (x + v₀)` (`IsCorr`); `key` is the conclusion of
`exists_line` at this visit; `H`, `Δ` the two parts of `h`; `‖v₀‖` is small at late visits -/
theorem coords_near {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} (V : VisAt FI Fl η ℓ P a x j Y)
    (hSK : I.relStab η ≤ I.G.V.K) (hℓ : ℓ + 1 ≤ I.G.V.N - 2)
    (H : FrAt FI Fl η s ℓ D (I.G.sec Y))
    (C : CorrOps P a.2 a'.2 N Q (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) PY h)
    (hw : TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y))
    (hle : LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin ≤
      LinearMap.range (I.relPl FI Fl (ℓ + 1) (I.G.sec Y)).mulVecLin)
    (h1 : I.G.V.Ωf (eH I FI Fl hr1 ℓ Y) (fN I FI Fl hr1 Y) = 1)
    {Hm Δ : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} {CP C₉ ε₁ c₁ c₂ : ℝ} (hCP : 0 ≤ CP)
    (hC₉ : 0 ≤ C₉) (hc₁ : 0 ≤ c₁) (hP : ∀ v, ‖PY v‖ ≤ CP * ‖v‖)
    (hb : 0 < bT I FI Fl hr1 j Y) (hh : ∀ v, h v = Hm v + Δ v)
    (hΔ : ∀ v, Δ v ∈ relQ I.G.V (labFrame I.G P a)) (hΔP : ∀ v, PY (Δ v) = Δ v)
    (hH : ∀ v, ‖Hm v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖)
    (hΔn : ∀ v, ‖Δ v‖ ≤ c₂ * Real.exp (-(j : ℝ)) * ‖v‖) (heH : ‖eH I FI Fl hr1 ℓ Y‖ ≤ C₉)
    (key : ∀ v, |bT I FI Fl hr1 j Y * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ v) (fN I FI Fl hr1 Y)| ≤ C₉ * ‖v‖ ∧
      ∃ u ∈ coreD I FI Fl ℓ (P.plaqueEv (a.2, x)), ‖bT I FI Fl hr1 j Y • I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ v - (bT I FI Fl hr1 j Y * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ v) (fN I FI Fl hr1 Y)) • eH I FI Fl hr1 ℓ Y -
        I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))⁻¹ u‖ ≤
          C₉ * Real.exp (-(ε₁ * j)) * ‖v‖) (v v₀ : Fin I.G.V.dV → ℝ) :
    ∃ u, ‖Real.exp j • PY (I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))⁻¹ (h (v + v₀))) -
      D.Z (I.G.sec Y) *ᵥ cz (Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ (Hm v)) (fN I FI Fl hr1 Y) /
            I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y))
        (zCo I.G.V (labFrame I.G P a) D.ιQ (Real.exp j • Δ v)) u‖ ≤
      CP * C₉ * c₁ * Real.exp (-(ε₁ * j)) * ‖v + v₀‖ + (C₉ * c₁ * (CP * C₉) + c₂) * ‖v₀‖ := by
  set γ := Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)) with hγ
  set b := bT I FI Fl hr1 j Y with hbd
  set f := fN I FI Fl hr1 Y with hf
  set E := eH I FI Fl hr1 ℓ Y with hE
  have hEj : Real.exp j * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcore : ∀ u ∈ coreD I FI Fl ℓ (P.plaqueEv (a.2, x)), PY (I.G.ρ γ⁻¹ u) = 0 := by
    intro u hu
    refine (C.ker _).2 ?_
    rw [rho_cancel, planeX_eq_labFrame P V.cmpl, V.plane]
    refine (sup_le (Submodule.span_le.2 ?_) ?_ : coreD I FI Fl ℓ (P.plaqueEv (a.2, x)) ≤ _) hu
    · rintro _ (rfl | rfl)
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right (Submodule.mem_sup_right (snd_mem_relPl _ _))
    · refine le_trans ?_ (le_sup_of_le_right le_sup_right)
      rw [StratumInputs.relPl, CD2.range_snocCol]
      exact le_sup_left
  have h2 := displ_of_line (I := I) (FI := FI) (Fl := Fl) (ℓ := ℓ) (hr1 := hr1) (j := j) (Y := Y)
    (p := P.plaqueEv (a.2, x)) (γ := γ) (PY := PY) (h := h) (H := Hm)
    (Δ := Δ) hCP hC₉ hP hcore hb hh
    (fun v => (hΔ v).1) hΔP hH (fun v => (key v).2) (v + v₀)
  obtain ⟨-, u, hu⟩ := coords_exact V hSK hℓ H C hw hle h1
    (Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v)) f)
    ((relQ I.G.V (labFrame I.G P a)).smul_mem (Real.exp j) (hΔ v))
  refine ⟨u, ?_⟩
  rw [← hu]
  -- the coefficient of `v₀`
  have h3 : |Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v₀)) f| ≤ C₉ * c₁ * ‖v₀‖ := by
    have h4 := (key (Hm v₀)).1
    rw [abs_mul, abs_of_pos hb] at h4
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h5 : |I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v₀)) f| ≤ C₉ * c₁ * Real.exp (-(j : ℝ)) * ‖v₀‖ := by
      refine le_of_mul_le_mul_left ?_ hb
      calc _ ≤ _ := h4
        _ ≤ C₉ * (c₁ * (Real.exp (-(j : ℝ)) * b) * ‖v₀‖) := mul_le_mul_of_nonneg_left (hH v₀) hC₉
        _ = _ := by ring
    calc _ ≤ Real.exp j * (C₉ * c₁ * Real.exp (-(j : ℝ)) * ‖v₀‖) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = C₉ * c₁ * ‖v₀‖ * (Real.exp j * Real.exp (-(j : ℝ))) := by ring
      _ = _ := by rw [hEj, mul_one]
  have h6 : ‖Real.exp j • Δ v₀‖ ≤ c₂ * ‖v₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp j * (c₂ * Real.exp (-(j : ℝ)) * ‖v₀‖) :=
          mul_le_mul_of_nonneg_left (hΔn v₀) (Real.exp_pos _).le
      _ = c₂ * ‖v₀‖ * (Real.exp j * Real.exp (-(j : ℝ))) := by ring
      _ = _ := by rw [hEj, mul_one]
  have h7 : ‖(Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v₀)) f) • PY E‖ ≤
      C₉ * c₁ * (CP * C₉) * ‖v₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ C₉ * c₁ * ‖v₀‖ * (CP * C₉) := mul_le_mul h3
          ((hP _).trans (mul_le_mul_of_nonneg_left heH hCP)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h8 : Real.exp j • PY (I.G.ρ γ⁻¹ (h (v + v₀))) -
      ((Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v)) f) • PY E + Real.exp j • Δ v) =
      (Real.exp j • PY (I.G.ρ γ⁻¹ (h (v + v₀))) -
        (Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm (v + v₀))) f) • PY E - Real.exp j • Δ (v + v₀)) +
      ((Real.exp j * I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v₀)) f) • PY E + Real.exp j • Δ v₀) := by
    have h9 : I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm (v + v₀))) f =
        I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v)) f + I.G.V.Ωf (I.G.ρ γ⁻¹ (Hm v₀)) f := by
      rw [map_add, map_add, map_add, LinearMap.add_apply]
    rw [h9, map_add Δ]; module
  rw [h8]
  refine (norm_add_le _ _).trans ((add_le_add h2 ((norm_add_le _ _).trans
    (add_le_add h7 h6))).trans_eq (by ring))

end Pair

end Sat17Com
end RationalBilliards
