/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.Transversality
import RationalBilliards.Sec09_Counting.FineCells

/-!
# The planes `D̃` and `D̃ + Q'` of the mixed case, their transport, and the gap bound

Paper, tex 4100–4117, 4155–4177, 4408–4414, 4450–4484, 3929–3937.

The messages of the mixed case record "the plane `D̄` at mesh comparable to `cd|α|` … and the `Q'`
graph at mesh `c_r d`" (tex 4172–4175).  `D̄ ⊂ V/Q'` depends on the ergodic label through `Q'`, so
sources with different labels cannot be compared there.  The plane `D̃ + Q'` of `V` is the same
datum, and its transport is by the matrix alone: `A(D̃ + Q') = A D̃ + Q'`, since `A` fixes `K ⊇ Q'`.

* `dtAt`: `D̃ = span(x, y, S, Ê_ℓ, v̂ + z₀)` at a point of the cover (tex 4117); `dbAt`: `D̃ + Q'`,
  written `D̃ + (K ∩ z₀^⊥)`, which is the same since `K ∩ z₀^⊥ = S ⊕ Q'` and `S ⊂ D̃`;
* `finrank_dtAt`: the dimension of `D̃`;
* `map_dtAt`, `map_dbAt`: **both are transported by the flat matrix between two visits**, from the
  transport to the terminal point (`Sat12Mix.TermVec`, proved almost surely);
* `distTo_le_of_projCoord`: planes with close projector entries are close;
* `gap_cells`: **the gap bound** ("Pulling back a unit vector gives gap expansion at most
  `C² e^{2l}`", tex 3931): two planes in one cell of side `s` have their images by a matrix with
  `‖A‖, ‖A⁻¹‖ ≤ C e^l` in boundedly many cells of side `M`, `s ≤ e^{τ} M`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Mix

/-! ## 1. Cells of a plane by the entries of its projector -/

section Cells

open MixedCase StageIncV3 RelPrefix58

variable {d : ℕ}

/-- **planes with close projector entries are close** -/
theorem distTo_le_of_projCoord {E E₀ : Submodule ℝ (Fin d → ℝ)} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i : Fin (d * d), |projCoord rfl E i - projCoord rfl E₀ i| ≤ s) {v : Fin d → ℝ}
    (hv : v ∈ E₀) : distTo E v ≤ d * s * eucl v := by
  set P := (E.map (toE d).toLinearMap).starProjection with hP
  set P₀ := (E₀.map (toE d).toLinearMap).starProjection with hP₀
  set w : EuclideanSpace ℝ (Fin d) := toE d v with hw
  have hw0 : P₀ w = w := Submodule.starProjection_eq_self_iff.2 ⟨v, hv, rfl⟩
  have hc : ∀ r c, |(P (EuclideanSpace.single c 1)) r - (P₀ (EuclideanSpace.single c 1)) r| ≤
      s := by
    intro r c
    have h1 := h (finProdFinEquiv (r, c))
    simpa [projCoord] using h1
  have hex : ∀ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), ∀ r,
      (L w) r = ∑ c, w c * (L (EuclideanSpace.single c 1)) r := by
    intro L r
    have e : w = ∑ c, w c • EuclideanSpace.single c (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e, map_sum]
    simp
  obtain ⟨e, he, hee⟩ : P w ∈ E.map (toE d).toLinearMap := Submodule.starProjection_apply_mem _ _
  refine (distTo_le E v he).trans ?_
  have hve : ∀ r, |(v - e) r| ≤ s * ∑ c, |v c| := by
    intro r
    have e1 : (v - e) r = ∑ c, w c * ((P₀ (EuclideanSpace.single c 1)) r -
        (P (EuclideanSpace.single c 1)) r) := by
      have h1 : (v - e) r = (P₀ w) r - (P w) r := by rw [hw0, ← hee]; rfl
      rw [h1, hex P₀ r, hex P r, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e1, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul, mul_comm s]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_sub_comm]; exact hc r c
  have hsum : ∑ c, |v c| ≤ Real.sqrt d * eucl v := by
    have h1 := Sat7Rel.abs_dot_le_eucl (fun _ : Fin d => (1 : ℝ)) (fun c => |v c|)
    have e1 : (fun _ : Fin d => (1 : ℝ)) ⬝ᵥ (fun c => |v c|) = ∑ c, |v c| := by
      simp [dotProduct]
    have e2 : eucl (fun _ : Fin d => (1 : ℝ)) = Real.sqrt d := by simp [eucl, dotProduct]
    have e3 : eucl (fun c => |v c|) = eucl v := by simp [eucl, dotProduct]
    rw [e1, e2, e3] at h1
    exact (le_abs_self _).trans h1
  have hb : 0 ≤ s * (Real.sqrt d * eucl v) :=
    mul_nonneg hs (mul_nonneg (Real.sqrt_nonneg _) (eucl_nonneg _))
  have h2 : eucl (v - e) ≤ Real.sqrt (d * (s * (Real.sqrt d * eucl v)) ^ 2) := by
    rw [eucl]
    refine Real.sqrt_le_sqrt ?_
    rw [dotProduct]
    calc ∑ r, (v - e) r * (v - e) r ≤ ∑ _r : Fin d, (s * (Real.sqrt d * eucl v)) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((hve r).trans (mul_le_mul_of_nonneg_left hsum hs)) 2
      _ = _ := by simp
  refine h2.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hb]
  calc Real.sqrt d * (s * (Real.sqrt d * eucl v)) = (Real.sqrt d * Real.sqrt d) * s * eucl v := by
        ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- **The gap bound** (tex 3929–3937): two planes of one dimension whose projector entries are
within `s` of the same recorded point, moved by a matrix with `‖B‖, ‖B⁻¹‖ ≤ C e^l`, have recorded
points of side `M` within `2 + 8 d C² e^{2l + τ}`, if `s ≤ e^τ M` -/
theorem gap_cells {E E₀ : Submodule ℝ (Fin d → ℝ)} {B : Matrix (Fin d) (Fin d) ℝ}
    {C l τ s M : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hM : 0 < M)
    (hup : ∀ v, eucl (B *ᵥ v) ≤ C * Real.exp l * eucl v)
    (hlow : ∀ v, eucl v ≤ C * Real.exp l * eucl (B *ᵥ v))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E₀) {z : Fin (d * d) → ℝ}
    (hz : ∀ i, |z i - projCoord rfl E i| ≤ s) (hz₀ : ∀ i, |z i - projCoord rfl E₀ i| ≤ s)
    (hsM : s ≤ Real.exp τ * M) {i : Fin (d * d)} {x y : ℝ}
    (hx : |x - projCoord rfl (E.map B.mulVecLin) i| ≤ M)
    (hy : |y - projCoord rfl (E₀.map B.mulVecLin) i| ≤ M) :
    |x / M - y / M| ≤ 2 + 8 * d * C ^ 2 * Real.exp (2 * l + τ) := by
  have h1 : ∀ i, |projCoord rfl E i - projCoord rfl E₀ i| ≤ 2 * s := fun i => by
    have e : projCoord rfl E i - projCoord rfl E₀ i =
        (z i - projCoord rfl E₀ i) - (z i - projCoord rfl E i) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [hz i, hz₀ i])
  refine Sat12Disc.cells_near (E := E) (E₀ := E₀) (B := B) (b := C * Real.exp l)
    (δ := d * (2 * s)) (M := M) (i := i) (by positivity) (by positivity) hM hup hlow hdim
    (fun v hv => distTo_le_of_projCoord (by positivity) h1 hv) ?_ ?_ ?_
  · rwa [div_mul_cancel₀ _ hM.ne']
  · rwa [div_mul_cancel₀ _ hM.ne']
  · have he : Real.exp l ^ 2 * Real.exp τ = Real.exp (2 * l + τ) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    calc 4 * ((C * Real.exp l) ^ 2 * (d * (2 * s)))
        = 8 * d * C ^ 2 * Real.exp l ^ 2 * s := by ring
      _ ≤ 8 * d * C ^ 2 * Real.exp l ^ 2 * (Real.exp τ * M) := by gcongr
      _ = 8 * d * C ^ 2 * (Real.exp l ^ 2 * Real.exp τ) * M := by ring
      _ = _ := by rw [he]

end Cells

/-! ## 2. The planes of a point and their transport -/

section Planes

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- the vectors of a subspace orthogonal to `z` -/
def perpIn {n : ℕ} (K : Submodule ℝ (Fin n → ℝ)) (z : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | v ∈ K ∧ z ⬝ᵥ v = 0}
  add_mem' := fun ha hb => ⟨K.add_mem ha.1 hb.1, by rw [dotProduct_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨K.zero_mem, dotProduct_zero _⟩
  smul_mem' := fun c _ ha => ⟨K.smul_mem c ha.1, by rw [dotProduct_smul, ha.2, smul_zero]⟩

/-- it depends on the line of `z` only -/
lemma perpIn_smul {n : ℕ} (K : Submodule ℝ (Fin n → ℝ)) (z : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) :
    perpIn K (r • z) = perpIn K z := by
  ext v
  change (v ∈ K ∧ (r • z) ⬝ᵥ v = 0) ↔ (v ∈ K ∧ z ⬝ᵥ v = 0)
  rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hr]

variable (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (Dl : Lbl I → I.CoordData dw dq)
  {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')

/-- **the plane `D̃ = span(x, y, S, Ê_ℓ, v̂ + z₀)`** at a point of the cover (tex 4117: `D̃ = D + ℝ
(v̂ + z₀)`), read at the label of the point -/
noncomputable def dtAt (q : I.G.Mt) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  Submodule.span ℝ {(I.G.dev q).1} ⊔ LinearMap.range (planeAt lab Dl q).mulVecLin ⊔
    Submodule.span ℝ {mixAt lab Dl Dq q}

/-- **the plane `D̃ + Q'`** (tex 4155–4161: `Q' = Q ⊖ ℝz₀`, `D̄ ⊂ V/Q'`): the preimage of `D̄` in
`V`.  Written with `K ∩ z₀^⊥ = S ⊕ Q'`; `S ⊂ D̃` -/
noncomputable def dbAt (q : I.G.Mt) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  dtAt lab Dl Dq q ⊔ perpIn I.G.V.K (zAt lab Dl Dq q)

variable {lab Dl Dq}

/-- the transport to the terminal point carries `D̃` to `D̃` (tex 4408–4412) -/
theorem map_dtAt_ret {j : ℕ} {ω : unitAreaLocus A} (ht : TermVec lab Dl Dq j ω)
    (hg : ω ∈ I.G.good) (hi : Function.Injective (planeAt lab Dl (secAtJ I.G j ω)).mulVec) :
    (dtAt lab Dl Dq (secAtJ I.G j ω)).map (I.G.ρ (γret I.G j ω)⁻¹).toLinearMap =
      dtAt lab Dl Dq (I.G.sec ω) := by
  set R := I.G.ρ (γret I.G j ω)⁻¹ with hR
  set Y := LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin with hY
  have hon : (LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin).map R.toLinearMap =
      Y := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ht.plane u
    · refine ((LinearMap.finrank_range_le _).trans (by simp) :
        Module.finrank ℝ Y ≤ dw + 1).trans (le_of_eq ?_)
      rw [LinearEquiv.finrank_map_eq R, LinearMap.finrank_range_of_inj
        (f := (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin) hi, Module.finrank_fin_fun]
  have hx : R (I.G.dev (secAtJ I.G j ω)).1 =
      Real.exp (-((j : ℝ) - ((0 : ℕ) : ℝ))) • (I.G.dev (I.G.sec ω)).1 := by
    have h1 := (rows_transport I.G 0 j hg).2
    rw [StageCodingV3.γint_zero, rows_zero] at h1
    have h2 : (I.G.dev (secAtJ I.G j ω)).1 = (rows I.G j ω).1 := rfl
    rw [h2, h1, map_smul, hR, map_inv]
    congr 1
    exact (I.G.ρ (γret I.G j ω)).symm_apply_apply _
  obtain ⟨r, hr, hv⟩ := ht.vec
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  rw [dtAt, Submodule.map_sup, Submodule.map_sup, hon, Submodule.map_span, Submodule.map_span,
    image_singleton, image_singleton]
  change Submodule.span ℝ {R (I.G.dev (secAtJ I.G j ω)).1} ⊔ Y ⊔
    Submodule.span ℝ {R (mixAt lab Dl Dq (secAtJ I.G j ω))} = _
  rw [hx, Submodule.span_singleton_smul_eq (Real.exp_pos _).ne'.isUnit, dtAt]
  set X₀ := Submodule.span ℝ {(I.G.dev (I.G.sec ω)).1} ⊔ Y with hX₀
  set M := mixAt lab Dl Dq (I.G.sec ω) with hM
  set M' := R (mixAt lab Dl Dq (secAtJ I.G j ω)) with hM'
  have hvX : M' - r • M ∈ X₀ := Submodule.mem_sup_right hv
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [Submodule.span_singleton_le_iff_mem]
    have := Submodule.add_mem _ (Submodule.mem_sup_left (T := Submodule.span ℝ {M}) hvX)
      (Submodule.mem_sup_right (S := X₀)
        (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self M)))
    rwa [sub_add_cancel] at this
  · rw [Submodule.span_singleton_le_iff_mem]
    have h1 : r⁻¹ • (M' - (M' - r • M)) ∈ X₀ ⊔ Submodule.span ℝ {M'} :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self M')) (Submodule.mem_sup_left hvX))
    rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hr0, one_smul] at h1

/-- **`D̃` is transported by the flat matrix between two visits** (tex 4452: "`A` … carries the
actual mixed vector to its next representative modulo `Ê_{ℓ,1}`") -/
theorem map_dtAt {j j' : ℕ} {ω : unitAreaLocus A} (ht : TermVec lab Dl Dq j ω)
    (ht' : TermVec lab Dl Dq j' ω) (hg : ω ∈ I.G.good)
    (hi : Function.Injective (planeAt lab Dl (secAtJ I.G j ω)).mulVec)
    (hi' : Function.Injective (planeAt lab Dl (secAtJ I.G j' ω)).mulVec) :
    dtAt lab Dl Dq (secAtJ I.G j' ω) =
      (dtAt lab Dl Dq (secAtJ I.G j ω)).map (I.G.ρ (γint I.G j j' ω)).toLinearMap := by
  have hco : (I.G.ρ (γret I.G j ω)⁻¹).toLinearMap =
      (I.G.ρ (γret I.G j' ω)⁻¹).toLinearMap ∘ₗ (I.G.ρ (γint I.G j j' ω)).toLinearMap := by
    have h1 := γret_cocycle I.G j j' ω
    have h2 : (γret I.G j ω)⁻¹ = (γret I.G j' ω)⁻¹ * γint I.G j j' ω := by
      rw [h1, _root_.mul_inv_rev, inv_mul_cancel_right]
    rw [h2, map_mul]; rfl
  have h := (map_dtAt_ret ht hg hi).trans (map_dtAt_ret ht' hg hi').symm
  rw [hco, Submodule.map_comp] at h
  exact (Submodule.map_injective_of_injective (I.G.ρ (γret I.G j' ω)⁻¹).injective h).symm

/-- **`D̃ + Q'` is transported by the same matrix** (tex 4452: "`A` fixes `z₀`"; `A` fixes `K`) -/
theorem map_dbAt {j j' : ℕ} {ω : unitAreaLocus A} (ht : TermVec lab Dl Dq j ω)
    (ht' : TermVec lab Dl Dq j' ω) (hg : ω ∈ I.G.good)
    (hi : Function.Injective (planeAt lab Dl (secAtJ I.G j ω)).mulVec)
    (hi' : Function.Injective (planeAt lab Dl (secAtJ I.G j' ω)).mulVec) :
    dbAt lab Dl Dq (secAtJ I.G j' ω) =
      (dbAt lab Dl Dq (secAtJ I.G j ω)).map (I.G.ρ (γint I.G j j' ω)).toLinearMap := by
  have hz : ∀ {i : ℕ}, TermVec lab Dl Dq i ω → perpIn I.G.V.K (zAt lab Dl Dq (secAtJ I.G i ω)) =
      perpIn I.G.V.K (zAt lab Dl Dq (I.G.sec ω)) := fun {i} h => by
    obtain ⟨r, hr, e⟩ := h.rel
    rw [e, perpIn_smul _ _ (by rintro rfl; simp at hr)]
  have hfix : ∀ z, (perpIn I.G.V.K z).map (I.G.ρ (γint I.G j j' ω)).toLinearMap =
      perpIn I.G.V.K z := fun z => by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : I.G.ρ (γint I.G j j' ω) w = w := I.G.ρ_K _ w hw.1
      change I.G.ρ (γint I.G j j' ω) w ∈ _
      rw [this]; exact hw
    · intro hv
      exact ⟨v, hv, I.G.ρ_K _ v hv.1⟩
  rw [dbAt, dbAt, Submodule.map_sup, hfix, ← map_dtAt ht ht' hg hi hi', hz ht, hz ht']

/-- **the dimension of `D̃` is `ℓ + s + 3`** (tex 4117), at a point where the frame (7.3) is direct -/
theorem finrank_dtAt {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (hF : (Dl (lab (I.G.pr q))).Full q)
    (hy : ∀ c, I.G.V.Ωf ((Dl (lab (I.G.pr q))).Z q *ᵥ c) (I.G.dev q).2 = 0)
    (hi : Function.Injective (planeAt lab Dl q).mulVec) :
    Module.finrank ℝ (dtAt lab Dl Dq q) = dw + 3 := by
  set x := (I.G.dev q).1 with hx
  set M := mixAt lab Dl Dq q with hM
  set f := ((LinearMap.toSpanSingleton ℝ _ x).coprod (planeAt lab Dl q).mulVecLin).coprod
    (LinearMap.toSpanSingleton ℝ _ M) with hf
  have hr : LinearMap.range f = dtAt lab Dl Dq q := by
    rw [hf, LinearMap.range_coprod, LinearMap.range_coprod, LinearMap.range_toSpanSingleton,
      LinearMap.range_toSpanSingleton, dtAt]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨t, u⟩, s⟩ h
    have h1 : t • x + planeAt lab Dl q *ᵥ u + s • M = 0 := h
    have hs : s = 0 := by
      by_contra hs
      refine mixU_notMem (Dq (lab (I.G.pr q))) hq hF hy (-(s⁻¹ * t)) (-(s⁻¹ • u)) ?_
      have h2 : s • M = -(t • x + planeAt lab Dl q *ᵥ u) := (neg_eq_of_add_eq_zero_right h1).symm
      calc M = s⁻¹ • s • M := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
        _ = _ := by
          rw [h2, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_smul, smul_neg, smul_add, smul_smul,
            neg_add]
          rfl
    rw [hs, zero_smul, add_zero] at h1
    have ht : t = 0 := by
      have h3 := congrArg (fun v => I.G.V.Ωf v (I.G.dev q).2) h1
      have h4 : I.G.V.Ωf (planeAt lab Dl q *ᵥ u) (I.G.dev q).2 = 0 := by
        have e := hy (cz 0 0 u)
        rwa [Z_cz, Matrix.mulVec_zero, zero_smul, zero_add, zero_add] at e
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h4, hx,
        area_one hq, smul_eq_mul, mul_one, add_zero, map_zero, LinearMap.zero_apply] at h3
      exact h3
    rw [ht, zero_smul, zero_add] at h1
    have hu : u = 0 := hi (h1.trans (Matrix.mulVec_zero _).symm)
    rw [ht, hu, hs]; rfl
  rw [← hr, LinearMap.finrank_range_of_inj hinj]
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  omega

variable (lab Dl Dq)

/-- the plane `D̃` of the earlier point of the visit `j`, in the coordinates of the matrices -/
noncomputable def dtS {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = I.G.V.dV) (j : ℕ)
    (ω : unitAreaLocus A) : Submodule ℝ (Fin K.d → ℝ) :=
  (dtAt lab Dl Dq (secAtJ I.G j ω)).map (StageIncV3.rowCastL I.G hd).toLinearMap

/-- the plane `D̃ + Q'` of the earlier point of the visit `j`, in the coordinates of the matrices -/
noncomputable def dbS {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = I.G.V.dV) (j : ℕ)
    (ω : unitAreaLocus A) : Submodule ℝ (Fin K.d → ℝ) :=
  (dbAt lab Dl Dq (secAtJ I.G j ω)).map (StageIncV3.rowCastL I.G hd).toLinearMap

end Planes

end Sat13Mix
end RationalBilliards
