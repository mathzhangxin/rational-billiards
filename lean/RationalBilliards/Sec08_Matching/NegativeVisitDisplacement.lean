/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.NegativeQuotientBound
import RationalBilliards.Sec08_Matching.TerminalDisplacementPositive

/-!
# The displacement at one visit of a negative stage

Paper, tex 2492–2499, 3093–3104, 3425–3436: at a stage with `S = K` the plane is
`W = (ℝy + Ê_k)^⊥` and `W⁺ = (ℝy + Ê_{k-1})^⊥`; a vector of `y^⊥` is read modulo `W` by pairing
with `F_Y`, and by eq:FYGY the pairings with `G_Y` are small.

* `FrNeg`: the frame (7.3) of a negative stage at one point;
* `mem_perp_iff`: `(ℝy + Ê_k)^⊥` at the section point through the harmonic frame;
* `near_line_neg`: a vector `v ∈ y^⊥` with pairings at most `m` with `G_Y` and within `m` of `t`
  with `f_Y` is within `2 a m` of the vector of `W⁺` with scalar coordinate `t / Ω(e, f_Y)`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Cor59Alg Sat14Com RelPrefix58 Sat15Com
open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc Sat10Rel Sat13Rel
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- **the frame (7.3) of the negative stage `k` at one point `q`** (D; tex 2492–2499): the first
part of `StratumInputs.CoordProps` at `q` and the rank of the frame (`Top38D.negStageData_DnegC`)
-/
structure FrNeg (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (k : ℕ)
    (D : I.CoordData (I.dwn k) 0) (q : I.G.Mt) : Prop where
  memA : ∀ v, D.A q *ᵥ v ∈ LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin
  memE : D.e q ∈ LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin
  notE : D.e q ∉ LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin
  full : D.Full q

/-- a vector of the lifted plane at the section point over `Y`, up to the kernel part -/
lemma pair_ptLift {k : ℕ} (hk : k ≤ I.G.V.N - 2) {Y : unitAreaLocus A} (hY : Y ∈ I.G.good)
    (v : Fin I.G.V.dV → ℝ) (u : Fin k → ℝ) :
    I.G.V.Ωf v (I.ptLift FI Fl k (I.G.sec Y) *ᵥ u) =
      I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append (I.canonFrames FI Fl k Y *ᵥ u) 0)) := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  have hR := isUnit_onR (FI := FI) (Fl := Fl) hk Y
  have e2 : I.ptLift FI Fl k (I.G.sec Y) *ᵥ u =
      liftFr I FI Fl k (I.G.sec Y) *ᵥ ((onR I FI Fl k Y)⁻¹ *ᵥ u) := by
    rw [liftFr, hprY, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
  rw [e2, liftFr_eq _ hzg, frV_sec' hY, pair_ker Y _ _ _ 0, onFrame, hprY, mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]

/-- **`(ℝy + Ê_k)^⊥` at the section point**, through the harmonic frame -/
lemma mem_perp_iff {k : ℕ} (hk : k ≤ I.G.V.N - 2) {Y : unitAreaLocus A} (hY : Y ∈ I.G.good)
    (v : Fin I.G.V.dV → ℝ) :
    v ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl k (I.G.sec Y)).mulVecLin) ↔
      I.G.V.Ωf v (I.G.dev (I.G.sec Y)).2 = 0 ∧ ∀ u,
        I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append (I.canonFrames FI Fl k Y *ᵥ u) 0)) = 0 := by
  constructor
  · intro h
    refine ⟨h _ (snd_mem_relPl k _), fun u => ?_⟩
    rw [← pair_ptLift hk hY]
    refine h _ ?_
    rw [StratumInputs.relPl, CD2.range_snocCol]
    exact Submodule.mem_sup_left ⟨u, rfl⟩
  · rintro ⟨h1, h2⟩ f hf
    have h3 : LinearMap.range (I.relPl FI Fl k (I.G.sec Y)).mulVecLin ≤
        LinearMap.ker (I.G.V.Ωf v) := by
      rw [StratumInputs.relPl, CD2.range_snocCol]
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨u, rfl⟩
        show I.G.V.Ωf v (I.ptLift FI Fl k (I.G.sec Y) *ᵥ u) = 0
        rw [pair_ptLift hk hY]; exact h2 u
      · rintro _ rfl; exact h1
    exact h3 hf

/-- the pairing is linear in the absolute coordinates -/
lemma pair_abs_add (Y : unitAreaLocus A) (v : Fin I.G.V.dV → ℝ) (α β : Fin (I.G.V.N - 2) → ℝ)
    (s : ℝ) : I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append (α + s • β) 0)) =
      I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append α 0)) +
        s * I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append β 0)) := by
  rw [← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 2
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

variable {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {D : I.CoordData (I.dwn (r + 1)) 0}

/-- **a vector of `y^⊥` modulo `W` at a negative stage** (tex 3101–3104, 3425–3436) -/
theorem near_line_neg (hrn : r + 1 ≤ (I.G.V.N - 2) / 2) {Y : unitAreaLocus A} (hY : Y ∈ I.G.good)
    (R : RepN I FI Fl hr1 Y) (H : FrNeg FI Fl (r + 1) D (I.G.sec Y)) {a b : ℝ} (ha : 0 ≤ a)
    (hFY : FrBd I.G a b (I.G.sec Y)) {v : Fin I.G.V.dV → ℝ}
    (hvy : I.G.V.Ωf v (I.G.dev (I.G.sec Y)).2 = 0) {t m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (h1 : ∀ u, |I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append (I.canonFrames FI Fl r Y *ᵥ u) 0))| ≤
      m₀ * eucl (I.canonFrames FI Fl r Y *ᵥ u))
    (h2 : |I.G.V.Ωf v (fN I FI Fl hr1 Y) - t| ≤ m₀) :
    I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y) ≠ 0 ∧ ∃ u, ∀ z : Fin 0 → ℝ,
      eucl (v - D.Z (I.G.sec Y) *ᵥ cz (t / I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y)) z u) ≤
        a * (2 * m₀) := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  have hzg : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [hprY]; exact hY
  set q := I.G.sec Y with hq
  set f := fN I FI Fl hr1 Y with hf
  set w := wN I FI Fl hr1 Y with hw
  obtain ⟨⟨hW, -⟩, hWp, -⟩ := Thm18.Sat6L717.wneg_spec (I := I) FI Fl (k := r + 1) (by omega) hrn
      hzg
  have hr' : r + 1 - 1 = r := by omega
  -- `W` in the frame
  have hMw : ∀ v, v ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl (r + 1) q).mulVecLin) →
      ∃ u, Mw D q *ᵥ u = v := by
    intro v hv
    have h3 : LinearMap.range (Mw D q).mulVecLin =
        LinearMap.range (I.WnegF FI Fl (I.dwn (r + 1) + 1) (r + 1) q).mulVecLin := by
      refine range_eq_of_le (Mw_injective D H.full) ?_
      rintro _ ⟨u, rfl⟩
      rw [mulVecLin_apply, Mw_mulVec]
      refine add_mem (Submodule.smul_mem _ _ ?_) (H.memA _)
      rw [hW]
      exact I.dev_snd_mem_omegaPerp FI Fl (r + 1) hzg
    rw [← hW, ← h3] at hv
    exact hv
  -- a vector of `y^⊥` orthogonal to `G_Y` and `f_Y` lies in `W`
  have hWmem : ∀ v, I.G.V.Ωf v (I.G.dev q).2 = 0 →
      (∀ u, I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append (I.canonFrames FI Fl r Y *ᵥ u) 0)) = 0) →
      I.G.V.Ωf v f = 0 → ∃ u, Mw D q *ᵥ u = v := by
    intro v a1 a2 a3
    refine hMw v ((mem_perp_iff hr1 hY v).2 ⟨a1, fun u => ?_⟩)
    obtain ⟨c, s, e⟩ := R.split u
    rw [e, pair_abs_add, a2, zero_add]
    exact mul_eq_zero_of_right _ a3
  -- the direction `e`
  have heP := H.memE
  rw [hWp, hr'] at heP
  obtain ⟨e1, e2⟩ := (mem_perp_iff (by omega) hY _).1 heP
  set s₀ := I.G.V.Ωf (D.e q) f with hs₀
  have hne : s₀ ≠ 0 := fun h0 => by
    obtain ⟨u, hu⟩ := hWmem _ e1 e2 h0
    refine H.notE ?_
    rw [hW, mem_perp_iff hr1 hY]
    refine ⟨e1, fun u' => ?_⟩
    obtain ⟨c, s, e⟩ := R.split u'
    rw [e, pair_abs_add, e2, zero_add]
    exact mul_eq_zero_of_right _ h0
  refine ⟨hne, ?_⟩
  -- the difference `v' = v - (t / s₀) e` and its dual vector
  set v' := v - (t / s₀) • D.e q with hv'
  have b1 : I.G.V.Ωf v' (I.G.dev q).2 = 0 := by
    rw [hv', map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, e1, hvy]; simp
  have b2 : ∀ u, I.G.V.Ωf v' (Sat10Rel.frS I.G Y
      (Fin.append (I.canonFrames FI Fl r Y *ᵥ u) 0)) = I.G.V.Ωf v (Sat10Rel.frS I.G Y
        (Fin.append (I.canonFrames FI Fl r Y *ᵥ u) 0)) := fun u => by
    rw [hv', map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, e2]; simp
  have b3 : I.G.V.Ωf v' f = I.G.V.Ωf v f - t := by
    rw [hv', map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hs₀,
      div_mul_cancel₀ _ hne]
  set P := onFrame I FI Fl (r + 1) Y with hP
  let φ : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => I.G.V.Ωf v' (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c) 0))
      map_add' := fun c c' => by
        rw [← map_add, ← map_add]; congr 2
        funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [mulVec_add]
      map_smul' := fun t c => by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]; congr 2
        funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [mulVec_smul] }
  set c₀ : Fin (r + 1) → ℝ := fun i => φ (Pi.single i 1) with hc₀
  have hφ : ∀ c, φ c = c₀ ⬝ᵥ c := fun c => by
    have h : c = ∑ i, c i • (Pi.single i (1 : ℝ) : Fin (r + 1) → ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, hc₀]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hPo : ∀ c, eucl (P *ᵥ c) = eucl c := fun c => eucl_onFrame hr1 Y c
  set u' := Sat10Rel.frS I.G Y (Fin.append (I.G.V.Jb *ᵥ (P *ᵥ c₀)) 0) with hu'
  have hdiff : ∀ c, I.G.V.Ωf (v' - u') (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c) 0)) = 0 :=
    fun c => by
    have h1 : I.G.V.Ωf u' (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c) 0)) = c₀ ⬝ᵥ c := by
      rw [hu', pair_frS, dot_mulVec_l, mulVec_mulVec, I.G.V.Jb_orth, one_mulVec, dot_mulVec_l,
        mulVec_mulVec, hP, onFrame_orth hr1, one_mulVec]
    rw [map_sub, LinearMap.sub_apply, h1, ← hφ]
    exact sub_self _
  -- the difference lies in `W`
  have hR := isUnit_onR (FI := FI) (Fl := Fl) hr1 Y
  obtain ⟨u₁, hu₁⟩ := hMw (v' - u') ((mem_perp_iff hr1 hY _).2 ⟨by
    have h3 : I.G.V.Ωf u' (I.G.dev q).2 = 0 := by
      rw [hu', ← frV_sec' hY, StratumInputs.Ωf_anti I, (frV_perp hzg _).2, neg_zero]
    rw [map_sub, LinearMap.sub_apply, b1, h3, sub_zero], fun u => by
    have h3 := hdiff ((onR I FI Fl (r + 1) Y)⁻¹ *ᵥ u)
    rwa [hP, onFrame, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR,
      Matrix.mul_one] at h3⟩)
  -- the size of the dual vector
  have h4 : eucl u' ≤ a * eucl c₀ := by
    have h5 := (hFY (Fin.append (I.G.V.Jb *ᵥ (P *ᵥ c₀)) 0)).2
    rw [frV_sec' hY] at h5
    have h6 := eucl_append_sq (I.G.V.Jb *ᵥ (P *ᵥ c₀)) (0 : Fin I.G.V.r → ℝ)
    rw [RelPrefix58.eucl_orth_mulVec I.G.V.Jb_orth, hPo, eucl_sq (0 : Fin I.G.V.r → ℝ)] at h6
    have h7 : eucl (Fin.append (I.G.V.Jb *ᵥ (P *ᵥ c₀)) (0 : Fin I.G.V.r → ℝ)) = eucl c₀ :=
      (pow_left_inj₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 (by rw [h6]; simp)
    rwa [h7] at h5
  have h5 : eucl c₀ ≤ 2 * m₀ := by
    have hc := eucl_nonneg c₀
    obtain ⟨c, s, e⟩ := R.split (onR I FI Fl (r + 1) Y *ᵥ c₀)
    have e' : P *ᵥ c₀ = I.canonFrames FI Fl r Y *ᵥ c + s • w := by
      rw [← e, hP, onFrame, ← mulVec_mulVec]
    set G := I.canonFrames FI Fl r Y *ᵥ c with hG
    have p1 : eucl c₀ ^ 2 = eucl G ^ 2 + s ^ 2 := by
      have hu := R.unit
      have h8 : w ⬝ᵥ w = 1 := by rw [← eucl_sq]; rw [hu]; norm_num
      have h9 : w ⬝ᵥ G = 0 := R.perp c
      rw [← hPo c₀, e', eucl_sq, eucl_sq, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h8, dotProduct_comm G w,
        h9]
      simp only [smul_eq_mul]; ring
    have p2 : eucl G ≤ eucl c₀ :=
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg s]) hc |>.2
    have p3 : |s| ≤ eucl c₀ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (eucl G)]) hc
    have p4 : eucl c₀ ^ 2 = I.G.V.Ωf v (Sat10Rel.frS I.G Y (Fin.append G 0)) +
        s * (I.G.V.Ωf v f - t) := by
      have h10 : eucl c₀ ^ 2 = I.G.V.Ωf v' (Sat10Rel.frS I.G Y (Fin.append (P *ᵥ c₀) 0)) := by
        rw [eucl_sq, ← hφ]; rfl
      rw [h10, e', pair_abs_add, b2, ← b3]; rfl
    have p5 : eucl c₀ ^ 2 ≤ 2 * m₀ * eucl c₀ := by
      rw [p4]
      refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
      rw [abs_mul]
      calc _ ≤ m₀ * eucl c₀ + eucl c₀ * m₀ := add_le_add
            ((h1 c).trans (mul_le_mul_of_nonneg_left p2 hm₀))
            (mul_le_mul p3 h2 (abs_nonneg _) hc)
        _ = _ := by ring
    rcases hc.eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact p5) h
  refine ⟨u₁, fun z => ?_⟩
  have e3 : v - D.Z q *ᵥ cz (t / s₀) z u₁ = u' := by
    have h6 : D.ιQ *ᵥ z = 0 := by ext i; simp [mulVec, dotProduct]
    rw [Z_cz, h6, hu₁, hv']; abel
  rw [e3]
  exact h4.trans (mul_le_mul_of_nonneg_left h5 ha)

end Sat17Com
end RationalBilliards
