/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GridRegularPoints
import RationalBilliards.Sec10_Mixed.EnlargedPlanes
import RationalBilliards.Sec10_Mixed.SuccessorMeshCells

/-!
# The chart grid of the mixed case from the coding of the messages

Paper, tex 4137–4140, 4408–4412, 4452–4475, 3929.

Proved here:

* `RatioAll`: `e^{-l} ≪ |α₁/α| ≪ e^l` at **every** gap (`hratio`), by `AlphaPin.ratio` (tex
  4452–4459: "Since `A` fixes `z₀` and carries the actual mixed vector to its next representative
  modulo `Ê_{ℓ,1}`, we have `A p̂ ≡ (α₁/α) p̂₁` … take the absolute quotient by `E_ℓ` at the two
  ends, and use bounded frames and both compact norm bounds") from the transport of the mixed vector
  to the terminal one at both visits (`Sat12Mix.TermVec`, proved almost surely), the definition of
  `α p̂` (`AlphaPin`) and the chart norms;
* `card_key_cell`, `card_key_gap`: the counts of the next keys (`hkey_cell, hkey_gap`): "There are
  `O(1+h)` choices of sign and logarithmic bin" (tex 4474);
* `near_gap`: the bound `R e^{4l}` of the cells across a gap (`hnear_gap`, tex 3929–3937), for the
  cells of `D̃ + Q'` and `D̃` (`Sat13MixPlane`);
* `card_init`: the number of initial cells (`hkeyI`, tex 3943–3947), from `InitAll`;
* `init_code`: the first matrix by continuation from the terminal row (`hinit_code`), from
  `InitRows`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Mix

/-! ## 1. The ratio of the coefficients `α` -/

section Alg

open MixedCase

variable {n : ℕ}

/-- **`e^{-l} ≪ |α₁/α| ≪ e^l`** (tex 4452–4459), linear algebra: `T` the transport, `U, U₁` the
planes `W + K` at the two ends, `T U = U₁`; `T(α p) ≡ r α₁ p₁` modulo `U₁`, `|r| = 1`; `p, p₁` are
bounded, and bounded away from `U, U₁`; `T, T⁻¹` are bounded by `b` -/
theorem ratio_le {T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {U U₁ : Submodule ℝ (Fin n → ℝ)}
    {p p₁ : Fin n → ℝ} {α α₁ r b C : ℝ} (hr : |r| = 1) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hU : ∀ v, T v ∈ U₁ ↔ v ∈ U) (hsurj : Function.Surjective T)
    (hT : T (α • p) - (r * α₁) • p₁ ∈ U₁) (hup : ∀ v, eucl (T v) ≤ b * eucl v)
    (hlow : ∀ v, eucl v ≤ b * eucl (T v)) (hp : eucl p ≤ C) (hp₁ : eucl p₁ ≤ C)
    (hq : ∀ u ∈ U, 1 ≤ C * eucl (p + u)) (hq₁ : ∀ u ∈ U₁, 1 ≤ C * eucl (p₁ + u)) :
    |α₁| ≤ C ^ 2 * b * |α| ∧ |α| ≤ C ^ 2 * b * |α₁| := by
  have key : ∀ {V : Submodule ℝ (Fin n → ℝ)} {q : Fin n → ℝ} {a : ℝ},
      (∀ u ∈ V, 1 ≤ C * eucl (q + u)) → ∀ u ∈ V, |a| ≤ C * eucl (a • q + u) := by
    intro V q a hV u hu
    by_cases ha : a = 0
    · rw [ha, abs_zero]; exact mul_nonneg hC (eucl_nonneg _)
    · have h1 := hV (a⁻¹ • u) (V.smul_mem _ hu)
      have e : a • q + u = a • (q + a⁻¹ • u) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
      rw [e, Sat11Mix.eucl_smul]
      calc |a| = |a| * 1 := (mul_one _).symm
        _ ≤ |a| * (C * eucl (q + a⁻¹ • u)) := by gcongr
        _ = _ := by ring
  constructor
  · have h1 := key hq₁ _ hT (a := r * α₁)
    rw [add_sub_cancel, abs_mul, hr, one_mul] at h1
    refine h1.trans ?_
    calc C * eucl (T (α • p)) ≤ C * (b * (|α| * C)) := by
          refine mul_le_mul_of_nonneg_left ((hup _).trans ?_) hC
          rw [Sat11Mix.eucl_smul]
          gcongr
      _ = _ := by ring
  · obtain ⟨u, hu⟩ := hsurj ((r * α₁) • p₁ - T (α • p))
    have huU : u ∈ U := (hU u).1 (by rw [hu, ← neg_sub]; exact U₁.neg_mem hT)
    have h1 := key hq u huU (a := α)
    refine h1.trans ?_
    have e : T (α • p + u) = (r * α₁) • p₁ := by rw [map_add, hu]; abel
    calc C * eucl (α • p + u) ≤ C * (b * (|α₁| * C)) := by
          refine mul_le_mul_of_nonneg_left ((hlow _).trans ?_) hC
          rw [e, Sat11Mix.eucl_smul, abs_mul, hr, one_mul]
          gcongr
      _ = _ := by ring

end Alg

section Pin

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **The definition of `α` and `p̂` at one retained visit** (tex 4137–4140): "In the earlier chart
write the flat transport of `v̂_Y` as `α p̂` modulo `Ê_ℓ`, using bounded smooth flat sections in
flag patches, with `p = π p̂` bounded away from `E_ℓ`".  `q` the earlier marked point, `p, α` the
values at its label.  Fields:
* `hα0` (D, tex 4113–4115: "It is finite and nonzero");
* `hmix` (D, tex 4137): `α p̂` plus a vector of `K` (it is `z₀`) is the vector `v̂ + z₀` of the
  label at `q`, modulo `W = span(y, S, Ê_ℓ)`;
* `up` (C, "bounded smooth flat sections in flag patches");
* `low` (C, "`p = π p̂` bounded away from `E_ℓ`"): the distance of `p̂` from `W + K`, i.e. of `p`
  from `span(π y, E_ℓ)`; `p ∈ B` is orthogonal to `π y`. -/
structure AlphaPin (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt)
    (p : Fin I.G.V.dV → ℝ) (α C : ℝ) : Prop where
  hα0 : α ≠ 0
  hmix : ∃ k ∈ I.G.V.K, ∃ u, α • p + k = mixAt lab Dl Dq q + planeAt lab Dl q *ᵥ u
  up : eucl p ≤ C
  low : ∀ k ∈ I.G.V.K, ∀ u, 1 ≤ C * eucl (p + (k + planeAt lab Dl q *ᵥ u))

/-- **The ratio of `α` at two visits** (tex 4452–4459), from the transport of the mixed vector to
the terminal one at both visits -/
theorem AlphaPin.ratio {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {j j' : ℕ}
    {ω : unitAreaLocus A} {p p' : Fin I.G.V.dV → ℝ} {α α' C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (H : AlphaPin lab Dl Dq (secAtJ I.G j ω) p α C)
    (H' : AlphaPin lab Dl Dq (secAtJ I.G j' ω) p' α' C)
    (ht : TermVec lab Dl Dq j ω) (ht' : TermVec lab Dl Dq j' ω)
    (hi : Function.Injective (planeAt lab Dl (secAtJ I.G j ω)).mulVec)
    (hi' : Function.Injective (planeAt lab Dl (secAtJ I.G j' ω)).mulVec)
    (hup : ∀ v, eucl (I.G.ρ (γint I.G j j' ω) v) ≤ b * eucl v)
    (hlow : ∀ v, eucl v ≤ b * eucl (I.G.ρ (γint I.G j j' ω) v)) :
    |α'| ≤ C ^ 2 * b * |α| ∧ |α| ≤ C ^ 2 * b * |α'| := by
  set T := I.G.ρ (γint I.G j j' ω) with hT
  set R := I.G.ρ (γret I.G j ω)⁻¹ with hR
  set R' := I.G.ρ (γret I.G j' ω)⁻¹ with hR'
  have hco : ∀ v, R v = R' (T v) := fun v => by
    have h1 := γret_cocycle I.G j j' ω
    have h2 : (γret I.G j ω)⁻¹ = (γret I.G j' ω)⁻¹ * γint I.G j j' ω := by
      rw [h1, _root_.mul_inv_rev, inv_mul_cancel_right]
    rw [hR, h2, map_mul]; rfl
  -- the planes `W` have the same dimension, so they are carried onto each other
  set Wj := LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin with hWj
  set Wj' := LinearMap.range (planeAt lab Dl (secAtJ I.G j' ω)).mulVecLin with hWj'
  set Y := LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin with hY
  have hYd : Module.finrank ℝ Y ≤ dw + 1 :=
    (LinearMap.finrank_range_le _).trans (by simp)
  have hon : ∀ {i : ℕ} (ht : TermVec lab Dl Dq i ω)
      (_ : Function.Injective (planeAt lab Dl (secAtJ I.G i ω)).mulVec),
      (LinearMap.range (planeAt lab Dl (secAtJ I.G i ω)).mulVecLin).map
        (I.G.ρ (γret I.G i ω)⁻¹).toLinearMap = Y := fun {i} ht hi => by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ht.plane u
    · refine hYd.trans (le_of_eq ?_)
      rw [LinearEquiv.finrank_map_eq (I.G.ρ (γret I.G i ω)⁻¹), LinearMap.finrank_range_of_inj
        (f := (planeAt lab Dl (secAtJ I.G i ω)).mulVecLin) hi, Module.finrank_fin_fun]
  have hW : ∀ v, T v ∈ Wj' ↔ v ∈ Wj := by
    have h1 := hon ht hi
    have h2 := hon ht' hi'
    intro v
    constructor
    · intro hv
      have h3 : R v ∈ Y := by rw [hco, ← h2]; exact ⟨_, hv, rfl⟩
      rw [← h1] at h3
      obtain ⟨w, hw, hwv⟩ := h3
      have h4 : w = v := R.injective hwv
      rw [← h4]; exact hw
    · intro hv
      have h3 : R' (T v) ∈ Y := by rw [← hco, ← h1]; exact ⟨_, hv, rfl⟩
      rw [← h2] at h3
      obtain ⟨w, hw, hwv⟩ := h3
      have h4 : w = T v := R'.injective hwv
      rw [← h4]; exact hw
  have hK : ∀ k ∈ I.G.V.K, T k = k := fun k hk => I.G.ρ_K _ k hk
  have hU : ∀ v, T v ∈ I.G.V.K ⊔ Wj' ↔ v ∈ I.G.V.K ⊔ Wj := by
    intro v
    constructor
    · intro hv
      obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.1 hv
      have h1 : T (v - k) = w := by rw [map_sub, hK k hk, ← hkw]; abel
      have h2 : v - k ∈ Wj := (hW _).1 (by rw [h1]; exact hw)
      have := Submodule.add_mem_sup hk h2
      rwa [add_sub_cancel] at this
    · intro hv
      obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add, hK k hk]
      exact Submodule.add_mem_sup hk ((hW _).2 hw)
  obtain ⟨k, hk, u, hu⟩ := H.hmix
  obtain ⟨k', hk', u', hu'⟩ := H'.hmix
  obtain ⟨r, hr, hv⟩ := ht.vec
  obtain ⟨r', hr', hv'⟩ := ht'.vec
  have hrr : r' * r' = 1 := by rw [← abs_mul_abs_self, hr', one_mul]
  -- the mixed vector of the visit `j` goes to `± ` that of the visit `j'`, modulo `W`
  have hmm : T (mixAt lab Dl Dq (secAtJ I.G j ω)) -
      (r * r') • mixAt lab Dl Dq (secAtJ I.G j' ω) ∈ Wj' := by
    have h2 := hon ht' hi'
    have h3 : R' (T (mixAt lab Dl Dq (secAtJ I.G j ω)) -
        (r * r') • mixAt lab Dl Dq (secAtJ I.G j' ω)) ∈ Y := by
      have e : R' (T (mixAt lab Dl Dq (secAtJ I.G j ω)) -
          (r * r') • mixAt lab Dl Dq (secAtJ I.G j' ω)) =
          (R (mixAt lab Dl Dq (secAtJ I.G j ω)) - r • mixAt lab Dl Dq (I.G.sec ω)) -
          (r * r') • (R' (mixAt lab Dl Dq (secAtJ I.G j' ω)) -
            r' • mixAt lab Dl Dq (I.G.sec ω)) := by
        rw [map_sub, map_smul, hco, smul_sub, smul_smul, mul_assoc, hrr, mul_one]; abel
      rw [e]
      exact Y.sub_mem hv (Y.smul_mem _ hv')
    rw [← h2] at h3
    obtain ⟨w, hw, hwv⟩ := h3
    have h4 := R'.injective hwv
    rw [← h4]; exact hw
  refine ratio_le (T := T.toLinearMap) (U := I.G.V.K ⊔ Wj) (U₁ := I.G.V.K ⊔ Wj') (p := p)
    (p₁ := p') (r := r * r') (by rw [abs_mul, hr, hr', one_mul]) hC hb hU T.surjective ?_ hup hlow
    H.up H'.up ?_ ?_
  · have e1 : α • p = mixAt lab Dl Dq (secAtJ I.G j ω) +
        (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u - k) := by rw [← add_sub_assoc, ← hu]; abel
    have e2 : α' • p' = mixAt lab Dl Dq (secAtJ I.G j' ω) +
        (planeAt lab Dl (secAtJ I.G j' ω) *ᵥ u' - k') := by rw [← add_sub_assoc, ← hu']; abel
    have e : T.toLinearMap (α • p) - (r * r' * α') • p' =
        (T (mixAt lab Dl Dq (secAtJ I.G j ω)) - (r * r') • mixAt lab Dl Dq (secAtJ I.G j' ω)) +
        (T (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) -
          (r * r') • planeAt lab Dl (secAtJ I.G j' ω) *ᵥ u') + ((r * r') • k' - k) := by
      change T (α • p) - _ = _
      rw [mul_smul, e1, e2, map_add, map_sub, hK k hk, smul_add, smul_sub]; abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.add_mem _ hmm
      (Submodule.sub_mem _ ((hW _).2 ⟨u, rfl⟩) (Submodule.smul_mem _ _ ⟨u', rfl⟩))))
      (Submodule.mem_sup_left (Submodule.sub_mem _ (Submodule.smul_mem _ _ hk') hk))
  · intro v hv
    obtain ⟨k, hk, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    exact H.low k hk u
  · intro v hv
    obtain ⟨k, hk, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    exact H'.low k hk u

end Pin

/-! ## 2. The keys of the messages -/

section Keys

open ExperimentCore DiscreteAssembly DiscreteLoss MixedAssembly MixedRelCounts StratumMixed Sat11Com
  Sat12Mix MixedCase StageIncV3

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}

/-- **The ratio `e^{-l} ≪ |α₁/α| ≪ e^l` at every gap** (tex 4452–4459; proved for the stage:
`MixRel22.StageMixV25L.ratioAll`) -/
def RatioAll (Mo : MixedObjects S h) : Prop :=
  ∀ N j l, ∀ ω ∈ S.Ret N j ∩ S.Ret N (j + l), Mo.alpha j ω ≠ 0 ∧
    |Mo.alpha (j + l) ω| ≤ K.Cα * Real.exp l * |Mo.alpha j ω| ∧
    |Mo.alpha j ω| ≤ K.Cα * Real.exp l * |Mo.alpha (j + l) ω|

/-- the norms of a matrix from those of `e^l` times the matrix (tex 3721–3723) -/
lemma norm_pair {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} {l : ℕ} (hc : 0 ≤ c)
    {v : Fin d → ℝ} (h : nsq v ≤ c ^ 2 * nsq ((Real.exp l • B) *ᵥ v) ∧
      nsq ((Real.exp l • B) *ᵥ v) ≤ (c * Real.exp (2 * l)) ^ 2 * nsq v) :
    eucl (B *ᵥ v) ≤ c * Real.exp l * eucl v ∧ eucl v ≤ c * Real.exp l * eucl (B *ᵥ v) := by
  have hsq : ∀ {a : ℝ} {u v : Fin d → ℝ}, 0 ≤ a → nsq u ≤ a ^ 2 * nsq v →
      eucl u ≤ a * eucl v := fun {a u v} ha h => by
    have e : ∀ w : Fin d → ℝ, nsq w = eucl w ^ 2 := fun w => (MixedCase.eucl_sq w).symm
    rw [e, e, ← mul_pow] at h
    exact le_of_sq_le_sq h (mul_nonneg ha (eucl_nonneg _))
  have hes : eucl ((Real.exp l • B) *ᵥ v) = Real.exp l * eucl (B *ᵥ v) := by
    rw [Matrix.smul_mulVec, Sat11Mix.eucl_smul, abs_of_pos (Real.exp_pos _)]
  constructor
  · have h2 := hsq (by positivity) h.2
    rw [hes, two_mul, Real.exp_add] at h2
    have h3 : Real.exp l * eucl (B *ᵥ v) ≤ Real.exp l * (c * Real.exp l * eucl v) :=
      h2.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left h3 (Real.exp_pos _)
  · have h2 := hsq hc h.1
    rw [hes] at h2
    exact h2.trans (le_of_eq (by ring))

/-- **the bounds behind the number of initial cells** (tex 3946–3947; proved for the stage:
`MixRel22.StageMixV25L.initAll`): `e^{-j} ≪ |α_j| ≪ e^j` and the second rows are bounded -/
def InitAll (Mo : MixedObjects S h) (Ca Ry : ℝ) : Prop :=
  1 ≤ Ca ∧ (∀ N j, ∀ ω ∈ S.Ret N j, |Mo.alpha j ω| ≤ Ca * Real.exp j ∧
      1 ≤ Ca * Real.exp j * |Mo.alpha j ω|) ∧
    ∀ N j, ∀ ω ∈ S.Ret N j, eucl (S.y N j ω) ≤ Ry

/-- **"subdivide the two terminal rows at scale `O(e^{-2l})` to specify the first matrix by
continuation"** (tex 3943–3945; proved for the stage: `MixRel22.StageMixV25L.initRows`): the
retained sources have one of `n` patches `tp` and a bounded terminal second row `ty`, and at a visit
`l` the message, the patch and the row up to `cr e^{-2l}` determine the initial outcome -/
def InitRows (S : Skeleton K.dc p₀) (n : ℕ) (tp : S.X → ℕ) (ty : S.X → Fin K.d → ℝ)
    (cr R : ℝ) : Prop :=
  0 < cr ∧ (∀ N l, ∀ ω ∈ S.Ret N l, tp ω < n ∧ ∀ i, |ty ω i| ≤ R) ∧
    ∀ N N' l ω ω', ω ∈ S.Ret N l → ω' ∈ S.Ret N' l → S.msg N l ω = S.msg N' l ω' →
      tp ω = tp ω' → (∀ i, |ty ω i - ty ω' i| ≤ cr * Real.exp (-(2 * l))) →
        S.init N l ω = S.init N' l ω'

/-- the planes are transported by the matrices of the skeleton (at the stage: `map_dtAt`,
`map_dbAt`) -/
def PlaneTr (S : Skeleton K.dc p₀) (D : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) : Prop :=
  ∀ N j l, ∀ ω ∈ S.Ret N j ∩ S.Ret N (j + l),
    D (j + l) ω = (D j ω).map (S.A (S.out N j (j + l) ω)).mulVecLin

/-- the key of a message: the index of its coarse patches and coarse first-row cell, the visit, the
sign and bin of `α`, the second-row bin (tex 4171–4177: "Record the sign and unit logarithmic bin of
`α` … Use only coarse patches … For `ℓ > 0` include a full second-row bin … in the kernel").  The
visit fixes `d = e^{-j}` in the meshes `cd|α|`, `c_r d`; without it no mesh could be a function of
the key. -/
abbrev KeyM (d : ℕ) : Type := ℕ × ℕ × (ℤ × Bool) × (Fin d → ℤ)

/-- the mesh "comparable to `cd|α|` fixed by this bin" (tex 4173), `c` in units of the coordinates
-/
noncomputable def meshR {d : ℕ} (c : ℝ) (k : KeyM d) : ℝ :=
  c * Real.exp (-(k.2.1 : ℝ)) * Real.exp (k.2.2.1.1 : ℝ)

/-- the mesh `c_r d` of the `Q'` graph (tex 4174) -/
noncomputable def meshT {d : ℕ} (c : ℝ) (k : KeyM d) : ℝ := c * Real.exp (-(k.2.1 : ℝ))

lemma meshR_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (k : KeyM d) : 0 < meshR c k := by
  unfold meshR; positivity

lemma meshT_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (k : KeyM d) : 0 < meshT c k := by
  unfold meshT; positivity

/-- the number of coordinates of the second group: none if `Q' = 0` ("The second comparison is
needed only for `Q' ≠ 0`", tex 4470) -/
abbrev dimT (q : Bool) (d : ℕ) : ℕ := if q then d * d else 0

lemma dimT_le (q : Bool) (d : ℕ) : dimT q d ≤ d * d := by unfold dimT; split_ifs <;> simp

/-- **The coding and the counts of Section 10.5 that are left**: `Sat12Mix.MixedGridC` with the key
of the paper, the meshes `cd|α|`, `c_r d` of the paper, and the cells of the planes `Db = D̃ + Q'`
(the preimage of `D̄ ⊂ V/Q'`) and `Dt = D̃` of the sources (at the stage `Sat13Mix.dbAt`, `dtAt`).
Gone, and proved: `hratio` (`RatioAll`), `hkey_cell`, `hkey_gap` with their constants
(`card_key_cell, card_key_gap`), `hnear_gap` with its coding and constant (`near_gap`), the number
of initial keys `hkeyI` with its constants (`card_init`), and the coding of the first matrix by the
terminal row, `hinit_code`, with its data (`init_code`).  Other fields as in `MixedGridC`, classes
and tex lines there. -/
structure MixedGridL (Mo : MixedObjects S h) (Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) where
  /-- (C) the number of coarse patches and coarse first-row cells ("Compactness gives a finite
  family", tex 4168; 2952–2957, 3600–3602) -/
  Np : ℕ
  /-- (D) their index, read from the message -/
  kp : S.Msg → ℕ
  /-- (C) the messages of retained visits have one of these (the retained points are over a compact
  set) -/
  hkp : ∀ N j, ∀ ω ∈ S.Ret N j, kp (S.msg N j ω) < Np
  /-- (D) the visit of a message: the plaque label of the earlier point contains it (tex 3600) -/
  jv : S.Msg → ℕ
  /-- (D) the same -/
  hjv : ∀ N j, ∀ ω ∈ S.Ret N j, jv (S.msg N j ω) = j
  /-- (D) whether `Q' ≠ 0` -/
  q : Bool
  /-- (C) the constants of the two meshes, in the units of the coordinates (tex 4173–4174) -/
  cz : ℝ
  /-- (C) a number -/
  hcz : 0 < cz
  ct : ℝ
  /-- (C) a number -/
  hct : 0 < ct
  /-- (D) the recorded points of the two cells, in the entries of the projectors -/
  zb : S.Msg → Fin (K.d * K.d) → ℝ
  zt' : S.Msg → Fin (K.d * K.d) → ℝ
  /-- (D) a message is its key and the two cells of its coordinates -/
  hmsg_code : ∀ μ μ', (kp μ, jv μ, Mo.msgBin μ, if Mo.binned then Mo.rowBin μ else 0) =
      (kp μ', jv μ', Mo.msgBin μ', if Mo.binned then Mo.rowBin μ' else 0) →
    bin (meshR cz (kp μ, jv μ, Mo.msgBin μ, if Mo.binned then Mo.rowBin μ else 0)) (zb μ) =
      bin (meshR cz (kp μ', jv μ', Mo.msgBin μ', if Mo.binned then Mo.rowBin μ' else 0)) (zb μ') →
    (q = true → bin (meshT ct (kp μ, jv μ, Mo.msgBin μ, if Mo.binned then Mo.rowBin μ else 0))
        (zt' μ) =
      bin (meshT ct (kp μ', jv μ', Mo.msgBin μ', if Mo.binned then Mo.rowBin μ' else 0))
        (zt' μ')) → μ = μ'
  /-- (D) "Record … the plane `D̄` at mesh comparable to `cd|α|` fixed by this bin" (tex 4172–4173):
  the recorded point is within one mesh of the plane of the source -/
  hzb : ∀ N j, ∀ ω ∈ S.Ret N j, ∀ i, |zb (S.msg N j ω) i - projCoord rfl (Db j ω) i| ≤
    meshR cz (kp (S.msg N j ω), jv (S.msg N j ω), Mo.msgBin (S.msg N j ω),
      if Mo.binned then Mo.rowBin (S.msg N j ω) else 0)
  /-- (D) "and the `Q'` graph at mesh `c_r d`" (tex 4174) -/
  hzt : q = true → ∀ N j, ∀ ω ∈ S.Ret N j, ∀ i,
    |zt' (S.msg N j ω) i - projCoord rfl (Dt j ω) i| ≤
      meshT ct (kp (S.msg N j ω), jv (S.msg N j ω), Mo.msgBin (S.msg N j ω),
        if Mo.binned then Mo.rowBin (S.msg N j ω) else 0)

namespace MixedGridL

variable {Mo : MixedObjects S h} {Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)}

/-- the key of a message -/
def key (G : MixedGridL Mo Db Dt) (μ : S.Msg) : KeyM K.d :=
  (G.kp μ, G.jv μ, Mo.msgBin μ, if Mo.binned then Mo.rowBin μ else 0)

/-- **"Compactness gives a finite family"** (tex 4168, 4474): with one next sign and bin of `α` and
one next row bin, the next keys are those of the coarse patches -/
theorem card_key_cell (G : MixedGridL Mo Db Dt) (N j l : ℕ) (T : Finset S.X)
    (hT : ∀ ω ∈ T, ω ∈ S.Ret N (j + l))
    (h1 : ∀ ω ∈ T, ∀ ω' ∈ T, Mo.rowBin (S.msg N (j + l) ω) = Mo.rowBin (S.msg N (j + l) ω'))
    (h2 : ∀ ω ∈ T, ∀ ω' ∈ T, Mo.msgBin (S.msg N (j + l) ω) = Mo.msgBin (S.msg N (j + l) ω')) :
    ((T.image fun ω => G.key (S.msg N (j + l) ω)).card : ℝ) ≤ G.Np := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, h₀⟩
  · simp
  have hsub : (T.image fun ω => G.key (S.msg N (j + l) ω)) ⊆ (Finset.range G.Np).image fun i =>
      (i, j + l, Mo.msgBin (S.msg N (j + l) ω₀),
        if Mo.binned then Mo.rowBin (S.msg N (j + l) ω₀) else 0) := by
    intro y hy
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_image.2 ⟨_, Finset.mem_range.2 (G.hkp N _ ω (hT ω hω)), ?_⟩
    rw [key, G.hjv N _ ω (hT ω hω), h1 ω hω ω₀ h₀, h2 ω hω ω₀ h₀]
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- **"There are `O(1+h)` choices of sign and logarithmic bin"** (tex 4474; "For each matrix and
next patch there are `O(1+l)` scale indices", tex 3929), for one current message and one next row
bin: the current message has the bin of `α`, and `|α₁/α|` is between `e^{∓l}` (`RatioAll`) -/
theorem card_key_gap (G : MixedGridL Mo Db Dt) (hr : RatioAll Mo) (N j l : ℕ) (T : Finset S.X)
    (hT : ∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l))
    (hm : ∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω')
    (h1 : Mo.binned = true → ∀ ω ∈ T, ∀ ω' ∈ T,
      Mo.rowBin (S.msg N (j + l) ω) = Mo.rowBin (S.msg N (j + l) ω')) :
    ((T.image fun ω => G.key (S.msg N (j + l) ω)).card : ℝ) ≤
      G.Np * (4 * ⌈Real.log K.Cα⌉₊ + 4) * (1 + l) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, h₀⟩
  · simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero]; positivity
  set c : ℕ := ⌈Real.log K.Cα⌉₊ + l with hc
  set k₀ : ℤ := (Mo.msgBin (S.msg N j ω₀)).1 with hk₀
  have hsub : (T.image fun ω => G.key (S.msg N (j + l) ω)) ⊆ (Finset.range G.Np ×ˢ
      (Finset.Icc (k₀ - c) (k₀ + c) ×ˢ (Finset.univ : Finset Bool))).image fun i =>
      (i.1, j + l, i.2, if Mo.binned then Mo.rowBin (S.msg N (j + l) ω₀) else 0) := by
    intro y hy
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, h2, h3⟩ := hr N j l ω (hT ω hω)
    have h4 := floor_log_mem K.hCα ha h2 h3
    have h5 : ⌊Real.log |Mo.alpha j ω|⌋ = k₀ := by
      rw [hk₀, ← hm ω hω ω₀ h₀, Mo.hmsgBin N j ω (hT ω hω).1]; rfl
    rw [h5] at h4
    refine Finset.mem_image.2 ⟨(G.kp (S.msg N (j + l) ω), Mo.msgBin (S.msg N (j + l) ω)),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (G.hkp N _ ω (hT ω hω).2),
        Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩⟩, ?_⟩
    · rw [Mo.hmsgBin N (j + l) ω (hT ω hω).2]
      exact h4
    · rw [key, G.hjv N _ ω (hT ω hω).2]
      by_cases hb : Mo.binned = true
      · rw [h1 hb ω₀ h₀ ω hω]
      · simp [hb]
  have h6 : ((T.image fun ω => G.key (S.msg N (j + l) ω)).card : ℝ) ≤
      ((Finset.range G.Np ×ˢ
        (Finset.Icc (k₀ - c) (k₀ + c) ×ˢ (Finset.univ : Finset Bool))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range, Nat.cast_mul, card_bins k₀ c (Int.natCast_nonneg _)]
    at h6
  refine h6.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h7 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h8 : (0 : ℝ) ≤ (⌈Real.log K.Cα⌉₊ : ℝ) := Nat.cast_nonneg _
  rw [hc]
  push_cast
  nlinarith

/-- the radius of the occupied cells across a gap, in units `e^{4l}` -/
noncomputable def Rg (_ : MixedGridL Mo Db Dt) : ℝ :=
  2 + 8 * K.d * K.C ^ 2 * Real.exp (Real.log K.Cα + 1)

lemma Rg_nonneg (G : MixedGridL Mo Db Dt) : 0 ≤ G.Rg := by unfold Rg; positivity

/-- the coordinates of both cells in the units of their meshes -/
noncomputable def zG (G : MixedGridL Mo Db Dt) (μ : S.Msg) : Fin (K.d * K.d + dimT G.q K.d) → ℝ :=
  Fin.append (fun i => G.zb μ i / meshR G.cz (G.key μ))
    fun i => G.zt' μ (Fin.castLE (dimT_le _ _) i) / meshT G.ct (G.key μ)

/-- the bin of `α` changes by `l + O(1)` at most (tex 4456–4458) -/
lemma bin_sub_le (hr : RatioAll Mo) {N j l : ℕ} {ω : S.X} (hω : ω ∈ S.Ret N j ∩ S.Ret N (j + l)) :
    ((Mo.msgBin (S.msg N j ω)).1 : ℝ) ≤
      (Mo.msgBin (S.msg N (j + l) ω)).1 + (l + (Real.log K.Cα + 1)) := by
  obtain ⟨ha, h2, h3⟩ := hr N j l ω hω
  have ha0 : 0 < |Mo.alpha j ω| := abs_pos.2 ha
  have hC : 0 < K.Cα := by
    by_contra h
    have h4 : K.Cα * Real.exp l * |Mo.alpha (j + l) ω| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h)
        (Real.exp_pos _).le) (abs_nonneg _)
    linarith
  have ha1 : 0 < |Mo.alpha (j + l) ω| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h => ?_
    rw [← h, mul_zero] at h3
    linarith
  rw [Mo.hmsgBin N j ω hω.1, Mo.hmsgBin N (j + l) ω hω.2]
  have h5 : Real.log |Mo.alpha j ω| ≤ Real.log K.Cα + l + Real.log |Mo.alpha (j + l) ω| := by
    have := Real.log_le_log ha0 h3
    rwa [Real.log_mul (mul_pos hC (Real.exp_pos _)).ne' ha1.ne',
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have h6 : ((⌊Real.log |Mo.alpha j ω|⌋ : ℤ) : ℝ) ≤ Real.log |Mo.alpha j ω| := Int.floor_le _
  have h7 := Int.lt_floor_add_one (Real.log |Mo.alpha (j + l) ω|)
  change ((⌊Real.log |Mo.alpha j ω|⌋ : ℤ) : ℝ) ≤ ((⌊Real.log |Mo.alpha (j + l) ω|⌋ : ℤ) : ℝ) + _
  linarith

/-- **"Thus the projected planes have diameter at most `O(e^{4l})` in units of their new mesh"**
(tex 3929–3937, 4452–4475): the next cells of the sources with one current message, one matrix and
one next key.  The label of the sources is free. -/
theorem near_gap (G : MixedGridL Mo Db Dt) (hr : RatioAll Mo) (hn : GridNorm S K.C)
    (hTb : PlaneTr S Db) (hTt : PlaneTr S Dt) {kt : ℕ}
    (hkt : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Dt j ω) = kt)
    {kb : ℕ} (hkb : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Db j ω) = kb) {N j l : ℕ} {ω ω' : S.X}
    (hω : ω ∈ S.Ret N j ∩ S.Ret N (j + l)) (hω' : ω' ∈ S.Ret N j ∩ S.Ret N (j + l))
    (hm : S.msg N j ω = S.msg N j ω')
    (hA : S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω'))
    (hk : G.key (S.msg N (j + l) ω) = G.key (S.msg N (j + l) ω')) (i) :
    |G.zG (S.msg N (j + l) ω) i - G.zG (S.msg N (j + l) ω') i| ≤ G.Rg * Real.exp (4 * l) := by
  have hC := K.hC
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set B := S.A (S.out N j (j + l) ω) with hB
  -- the norms of the matrix
  have hup : ∀ v, eucl (B *ᵥ v) ≤ K.C * Real.exp l * eucl v := fun v =>
    (norm_pair hC (hn N j l ω hω.1 hω.2 v)).1
  have hlow : ∀ v, eucl v ≤ K.C * Real.exp l * eucl (B *ᵥ v) := fun v =>
    (norm_pair hC (hn N j l ω hω.1 hω.2 v)).2
  have fin : ∀ {x τ : ℝ}, τ ≤ 2 * l + (Real.log K.Cα + 1) → 0 ≤ Real.log K.Cα + 1 →
      |x| ≤ 2 + 8 * K.d * K.C ^ 2 * Real.exp (2 * l + τ) → |x| ≤ G.Rg * Real.exp (4 * l) := by
    intro x τ hτ _ hx
    refine hx.trans ?_
    have e : Real.exp (2 * l + (2 * l + (Real.log K.Cα + 1))) =
        Real.exp (Real.log K.Cα + 1) * Real.exp (4 * l) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (2 * l + τ) ≤ Real.exp (Real.log K.Cα + 1) * Real.exp (4 * l) := by
      rw [← e]; exact Real.exp_le_exp.2 (by linarith)
    calc 2 + 8 * K.d * K.C ^ 2 * Real.exp (2 * l + τ)
        ≤ 2 * Real.exp (4 * l) + 8 * K.d * K.C ^ 2 *
            (Real.exp (Real.log K.Cα + 1) * Real.exp (4 * l)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
          have := Real.one_le_exp (x := 4 * (l : ℝ)) (by positivity)
          linarith
      _ = _ := by unfold Rg; ring
  have hlog : 0 ≤ Real.log K.Cα + 1 := by
    have := Real.log_nonneg K.hCα; linarith
  have hkj : ∀ {w : S.X} {i : ℕ}, w ∈ S.Ret N i → (G.key (S.msg N i w)).2.1 = i := fun h =>
    G.hjv N _ _ h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [zG, Fin.append_left, ← hk]
    refine fin (τ := 2 * l + (Real.log K.Cα + 1)) le_rfl hlog
      (gap_cells (E := Db j ω) (E₀ := Db j ω') (B := B) (z := G.zb (S.msg N j ω))
        (s := meshR G.cz (G.key (S.msg N j ω))) (i := i) hC (meshR_pos G.hcz _).le
        (meshR_pos G.hcz _) hup hlow
        ((hkb N j ω hω.1).trans (hkb N j ω' hω'.1).symm) (G.hzb N j ω hω.1) ?_ ?_ ?_ ?_)
    · rw [hm]; exact G.hzb N j ω' hω'.1
    · have h1 := bin_sub_le hr hω
      unfold meshR
      rw [hkj hω.1, hkj hω.2]
      calc G.cz * Real.exp (-(j : ℝ)) * Real.exp ((G.key (S.msg N j ω)).2.2.1.1 : ℝ)
          ≤ G.cz * Real.exp (-(j : ℝ)) * Real.exp ((G.key (S.msg N (j + l) ω)).2.2.1.1 +
              (l + (Real.log K.Cα + 1))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1)
              (mul_nonneg G.hcz.le (Real.exp_pos _).le)
        _ = _ := by
            rw [mul_assoc, ← Real.exp_add, mul_left_comm, mul_assoc G.cz, ← Real.exp_add,
              ← Real.exp_add]
            congr 2; push_cast; ring
    · rw [← hTb N j l ω hω]; exact G.hzb N (j + l) ω hω.2 i
    · rw [hA, ← hTb N j l ω' hω']
      have := G.hzb N (j + l) ω' hω'.2 i
      rw [hk]; exact this
  · have hq : G.q = true := by
      by_contra h
      have hi := i.2
      simp only [dimT, h] at hi
      exact absurd hi (Nat.not_lt_zero _)
    simp only [zG, Fin.append_right, ← hk]
    refine fin (τ := l) (by linarith) hlog
      (gap_cells (E := Dt j ω) (E₀ := Dt j ω') (B := B) (z := G.zt' (S.msg N j ω))
        (s := meshT G.ct (G.key (S.msg N j ω))) (i := Fin.castLE (dimT_le _ _) i) hC
        (meshT_pos G.hct _).le (meshT_pos G.hct _) hup hlow
        ((hkt N j ω hω.1).trans (hkt N j ω' hω'.1).symm) (G.hzt hq N j ω hω.1) ?_ ?_ ?_ ?_)
    · rw [hm]; exact G.hzt hq N j ω' hω'.1
    · unfold meshT
      rw [hkj hω.1, hkj hω.2]
      refine le_of_eq ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; push_cast; ring
    · rw [← hTt N j l ω hω]; exact G.hzt hq N (j + l) ω hω.2 _
    · rw [hA, ← hTt N j l ω' hω']
      have := G.hzt hq N (j + l) ω' hω'.2 (Fin.castLE (dimT_le _ _) i)
      rw [hk]; exact this

/-- a message is its key and the unit cells of `zG` -/
theorem msg_code (G : MixedGridL Mo Db Dt) {μ μ' : S.Msg} (h1 : G.key μ = G.key μ')
    (h2 : bin 1 (G.zG μ) = bin 1 (G.zG μ')) : μ = μ' := by
  have h4 : ∀ i, ⌊G.zG μ i / 1⌋ = ⌊G.zG μ' i / 1⌋ := fun i => congrFun h2 i
  refine G.hmsg_code μ μ' h1 (funext fun i => ?_) fun hq => funext fun i => ?_
  · have := h4 (Fin.castAdd _ i)
    simp only [zG, Fin.append_left, div_one] at this
    exact this
  · have hd : dimT G.q K.d = K.d * K.d := by simp [dimT, hq]
    have := h4 (Fin.natAdd _ (Fin.cast hd.symm i))
    simp only [zG, Fin.append_right, div_one] at this
    exact this

/-- the constant of the number of initial messages -/
noncomputable def Cst (G : MixedGridL Mo Db Dt) (Ca Ry : ℝ) : ℝ :=
  G.Np * (4 * ⌈Real.log Ca⌉₊ + 4) * (2 * (⌈Ry / Mo.ρb⌉₊ + 1) + 1) ^ K.d *
    (2 * (1 + Real.exp 1 * Ca / G.cz + 1 / G.ct) + 2) ^ (K.d * K.d + dimT G.q K.d)

/-- the exponent of the number of initial messages: a function of the dimension -/
def Bk (G : MixedGridL Mo Db Dt) : ℝ := 2 * ((K.d * K.d + dimT G.q K.d : ℕ) : ℝ)

/-- **The number of initial cells** (tex 3943–3947: "At a first visit of index `l`, send the initial
cells outright … This costs the same linear rate, plus a fixed parameter cost once. The plane depths
are `O(l+1)` on the compact bounds, including in the mixed case"): from `e^{-l} ≪ |α_l| ≪ e^l`
and the bound of the second rows (`InitAll`) -/
theorem card_init (G : MixedGridL Mo Db Dt) {Ca Ry : ℝ} (hI : InitAll Mo Ca Ry) (N l : ℕ)
    (T : Finset S.X)
    (hT : ∀ ω ∈ T, ω ∈ S.Ret N l) :
    haveI := Classical.decEq S.Msg
    ((T.image fun ω => S.msg N l ω).card : ℝ) ≤
      G.Cst Ca Ry * (1 + l) * Real.exp (G.Bk * l) := by
  classical
  obtain ⟨hCa, hα, hy⟩ := hI
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hcz := G.hcz
  have hct := G.hct
  have hCa0 : 0 < Ca := one_pos.trans_le hCa
  set R₀ : ℝ := 1 + Real.exp 1 * Ca / G.cz + 1 / G.ct with hR₀
  have hR₀0 : 0 ≤ R₀ := by positivity
  set k : ℕ := ⌈Ry / Mo.ρb⌉₊ + 1 with hk
  set c : ℕ := ⌈Real.log Ca⌉₊ + l with hc
  set Fk : Finset (KeyM K.d) := (Finset.range G.Np ×ˢ
    ((Finset.Icc ((0 : ℤ) - c) (0 + c) ×ˢ (Finset.univ : Finset Bool)) ×ˢ
      Fintype.piFinset fun _ : Fin K.d => Finset.Icc (-(k : ℤ)) k)).image
        fun i => (i.1, l, i.2.1, i.2.2) with hFk
  -- the keys
  have hkm : ∀ ω ∈ T, G.key (S.msg N l ω) ∈ Fk := fun ω hω => by
    have hR := hT ω hω
    refine Finset.mem_image.2 ⟨(G.kp (S.msg N l ω), Mo.msgBin (S.msg N l ω),
      if Mo.binned then Mo.rowBin (S.msg N l ω) else 0), Finset.mem_product.2
        ⟨Finset.mem_range.2 (G.hkp N l ω hR), Finset.mem_product.2 ⟨Finset.mem_product.2
          ⟨?_, Finset.mem_univ _⟩, ?_⟩⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := hα N l ω hR
      have h3 := floor_log_mem (a := 1) (x := Mo.alpha l ω) (h := l) hCa one_ne_zero
        (by rw [abs_one, mul_one]; exact h1) (by rw [abs_one]; exact h2)
      rw [abs_one, Real.log_one, Int.floor_zero] at h3
      rw [Mo.hmsgBin N l ω hR]
      exact h3
    · refine Fintype.mem_piFinset.2 fun i => ?_
      by_cases hb : Mo.binned = true
      · rw [ite_eq_left hb, Mo.hcurBin hb N l ω hR]
        have h1 : |S.y N l ω i| ≤ Ry := by
          refine le_trans ?_ (hy N l ω hR)
          rw [eucl_eq_norm, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (WithLp.toLp 2 (S.y N l ω)) i
        have h2 : |S.y N l ω i / Mo.ρb| ≤ (⌈Ry / Mo.ρb⌉₊ : ℝ) := by
          rw [abs_div, abs_of_pos Mo.hρb]
          exact (div_le_div_of_nonneg_right h1 Mo.hρb.le).trans (Nat.le_ceil _)
        obtain ⟨h3, h4⟩ := abs_le.1 h2
        have h5 := Int.lt_floor_add_one (S.y N l ω i / Mo.ρb)
        have h6 := Int.floor_le (S.y N l ω i / Mo.ρb)
        have e : ((k : ℤ) : ℝ) = (⌈Ry / Mo.ρb⌉₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
        refine Finset.mem_Icc.2 ⟨?_, ?_⟩
        · have : (((-(k : ℤ) : ℤ)) : ℝ) ≤ ((⌊S.y N l ω i / Mo.ρb⌋ : ℤ) : ℝ) := by
            rw [Int.cast_neg, e]; linarith
          exact_mod_cast this
        · have : ((⌊S.y N l ω i / Mo.ρb⌋ : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by rw [e]; linarith
          exact_mod_cast this
      · rw [ite_eq_right hb]
        exact Finset.mem_Icc.2 ⟨by simp, by simp⟩
    · rw [key, G.hjv N l ω hR]
  have hFc : (Fk.card : ℝ) ≤ G.Np * (2 * (2 * (c : ℝ) + 1)) * (2 * (k : ℝ) + 1) ^ K.d := by
    have h1 : Fk.card ≤ _ := Finset.card_image_le
    have h2 : ((Finset.Icc (-(k : ℤ)) k).card : ℝ) = 2 * (k : ℝ) + 1 := by
      rw [Int.card_Icc]
      have : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
    have h3 : ((Finset.Icc ((0 : ℤ) - c) (0 + c) ×ˢ (Finset.univ : Finset Bool)).card : ℝ) =
        2 * (2 * (c : ℝ) + 1) := by
      rw [Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
      have : ((0 : ℤ) + c + 1 - (0 - c)).toNat = 2 * c + 1 := by omega
      rw [this]; push_cast; ring
    have h4 : (Fk.card : ℝ) ≤ _ := Nat.cast_le.2 h1
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Fintype.card_piFinset_const,
      Nat.cast_mul, Nat.cast_mul, h3, Nat.cast_pow, h2] at h4
    refine h4.trans (le_of_eq ?_)
    ring
  -- the coordinates
  have hpc : ∀ (E : Submodule ℝ (Fin K.d → ℝ)) i, |projCoord rfl E i| ≤ 1 := fun E i => by
    refine (PiLp.norm_apply_le (((E.map (toE K.d).toLinearMap).starProjection)
      (EuclideanSpace.single (finProdFinEquiv.symm (Fin.cast rfl i)).2 1)) _).trans ?_
    refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
    simp
  have hz1 : ∀ {z x r : ℝ}, 0 < r → |z - x| ≤ r → |x| ≤ 1 → |z / r| ≤ 1 / r + 1 := by
    intro z x r hr h1 h2
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, add_mul, one_div, inv_mul_cancel₀ hr.ne', one_mul]
    have := abs_sub_abs_le_abs_sub z x
    linarith
  have hel : 1 ≤ Real.exp (l : ℝ) := Real.one_le_exp hl0
  have he2 : Real.exp (2 * (l : ℝ)) = Real.exp l * Real.exp l := by rw [← Real.exp_add, two_mul]
  have he2' : 1 ≤ Real.exp (2 * (l : ℝ)) := Real.one_le_exp (by positivity)
  have hzG : ∀ ω ∈ T, ∀ i, |G.zG (S.msg N l ω) i| ≤ R₀ * Real.exp (2 * l) := by
    intro ω hω i
    have hR := hT ω hω
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [zG, Fin.append_left]
      refine (hz1 (meshR_pos G.hcz _) (G.hzb N l ω hR i) (hpc _ i)).trans ?_
      have h1 : 1 / meshR G.cz (G.key (S.msg N l ω)) ≤
          Real.exp 1 * Ca / G.cz * Real.exp (2 * l) := by
        rw [div_le_iff₀ (meshR_pos G.hcz _), meshR]
        have e1 : (G.key (S.msg N l ω)).2.1 = l := G.hjv N l ω hR
        rw [e1]
        obtain ⟨-, h2⟩ := hα N l ω hR
        have ha : 0 < |Mo.alpha l ω| := by
          refine lt_of_le_of_ne (abs_nonneg _) fun h => ?_
          rw [← h, mul_zero] at h2
          linarith
        have h3 : |Mo.alpha l ω| ≤ Real.exp 1 *
            Real.exp ((G.key (S.msg N l ω)).2.2.1.1 : ℝ) := by
          rw [← Real.exp_add, ← Real.log_le_iff_le_exp ha]
          have h4 : (G.key (S.msg N l ω)).2.2.1 = sgnBin (Mo.alpha l ω) := Mo.hmsgBin N l ω hR
          rw [h4]
          have := Int.lt_floor_add_one (Real.log |Mo.alpha l ω|)
          change _ ≤ 1 + ((⌊Real.log |Mo.alpha l ω|⌋ : ℤ) : ℝ)
          linarith
        have h5 : Real.exp (-(l : ℝ)) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
        calc (1 : ℝ) ≤ Ca * Real.exp l * (Real.exp 1 *
              Real.exp ((G.key (S.msg N l ω)).2.2.1.1 : ℝ)) :=
              h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = Ca * Real.exp l * (Real.exp 1 * Real.exp ((G.key (S.msg N l ω)).2.2.1.1 : ℝ)) *
              (Real.exp (-(l : ℝ)) * Real.exp l) := by rw [h5, mul_one]
          _ = _ := by rw [he2]; field_simp
      have h6 : 0 ≤ 1 / G.ct * Real.exp (2 * l) := by positivity
      change 1 / meshR G.cz (G.key (S.msg N l ω)) + 1 ≤ _
      rw [hR₀, add_mul, add_mul]
      linarith
    · simp only [zG, Fin.append_right]
      have hq : G.q = true := by
        by_contra h
        have hi := i.2
        simp only [dimT, h] at hi
        exact absurd hi (Nat.not_lt_zero _)
      refine (hz1 (meshT_pos G.hct _) (G.hzt hq N l ω hR _) (hpc _ _)).trans ?_
      have h1 : 1 / meshT G.ct (G.key (S.msg N l ω)) ≤ 1 / G.ct * Real.exp (2 * l) := by
        rw [div_le_iff₀ (meshT_pos G.hct _), meshT]
        have e1 : (G.key (S.msg N l ω)).2.1 = l := G.hjv N l ω hR
        have h5 : Real.exp (-(l : ℝ)) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
        rw [e1, he2]
        calc (1 : ℝ) ≤ Real.exp l := hel
          _ = (1 / G.ct * G.ct) * (Real.exp (-(l : ℝ)) * Real.exp l) * Real.exp l := by
              rw [h5, one_div_mul_cancel hct.ne']; ring
          _ = _ := by ring
      have h6 : 0 ≤ Real.exp 1 * Ca / G.cz * Real.exp (2 * l) := by positivity
      change 1 / meshT G.ct (G.key (S.msg N l ω)) + 1 ≤ _
      rw [hR₀, add_mul, add_mul]
      linarith
  -- the count
  have hR : 0 ≤ R₀ * Real.exp (2 * l) := by positivity
  have hcount := card_le_of_keys_bins (T.image fun ω => S.msg N l ω) G.key G.zG (fun _ => 1)
    (fun _ => one_pos) hR (c := (Fk.card : ℝ))
    (fun μ _ μ' _ h => G.msg_code (congrArg Prod.fst h) (congrArg Prod.snd h))
    (by
      refine Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hμ
      exact hkm ω hω)
    (fun a => ⟨0, fun μ hμ _ i => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hμ
      rw [Pi.zero_apply, sub_zero, mul_one]
      exact hzG ω hω i⟩)
  set n := K.d * K.d + dimT G.q K.d with hn
  have h7 : (2 * (R₀ * Real.exp (2 * l)) + 2) ^ n ≤ (2 * R₀ + 2) ^ n * Real.exp (G.Bk * l) := by
    have e : Real.exp (G.Bk * l) = Real.exp (2 * l) ^ n := by
      rw [← Real.exp_natCast_mul, Bk]; congr 1; ring
    rw [e, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    nlinarith
  have h8 : 2 * (2 * (c : ℝ) + 1) ≤ (4 * (⌈Real.log Ca⌉₊ : ℝ) + 4) * (1 + l) := by
    have : (0 : ℝ) ≤ (⌈Real.log Ca⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [hc]; push_cast; nlinarith
  have h9 : (Fk.card : ℝ) ≤ G.Np * ((4 * (⌈Real.log Ca⌉₊ : ℝ) + 4) * (1 + l)) *
      (2 * (k : ℝ) + 1) ^ K.d := hFc.trans (by gcongr)
  calc _ ≤ (Fk.card : ℝ) * (2 * (R₀ * Real.exp (2 * l)) + 2) ^ n := by convert hcount
    _ ≤ (G.Np * ((4 * (⌈Real.log Ca⌉₊ : ℝ) + 4) * (1 + l)) * (2 * (k : ℝ) + 1) ^ K.d) *
        ((2 * R₀ + 2) ^ n * Real.exp (G.Bk * l)) :=
        mul_le_mul h9 h7 (by positivity) (by positivity)
    _ = _ := by rw [Cst, ← hn, ← hR₀, hk]; push_cast; ring

open Classical in
/-- the terminal row and patch of a source that has the initial outcome `o` -/
noncomputable def repI (S : Skeleton K.dc p₀) (tp : S.X → ℕ) (ty : S.X → Fin K.d → ℝ) (o : S.O) :
    (Fin K.d → ℝ) × ℕ :=
  if h : ∃ q : ℕ × ℕ × S.X, q.2.2 ∈ S.Ret q.1 q.2.1 ∧ S.init q.1 q.2.1 q.2.2 = o then
    (ty h.choose.2.2, tp h.choose.2.2) else (0, 0)

lemma repI_spec (G : MixedGridL Mo Db Dt) (tp : S.X → ℕ) (ty : S.X → Fin K.d → ℝ) {N l : ℕ}
    {ω : S.X} (hω : ω ∈ S.Ret N l) : ∃ N' ω', ω' ∈ S.Ret N' l ∧
      S.init N' l ω' = S.init N l ω ∧ repI S tp ty (S.init N l ω) = (ty ω', tp ω') := by
  have h : ∃ q : ℕ × ℕ × S.X, q.2.2 ∈ S.Ret q.1 q.2.1 ∧
      S.init q.1 q.2.1 q.2.2 = S.init N l ω := ⟨(N, l, ω), hω, rfl⟩
  have e : repI S tp ty (S.init N l ω) = (ty h.choose.2.2, tp h.choose.2.2) := by
    rw [repI, dite_eq_left h]
  have h0 := h.choose_spec
  revert e h0
  generalize h.choose = q
  obtain ⟨N', l', w⟩ := q
  rintro e ⟨h1, h2⟩
  have e3 : S.msg N' l' w = S.msg N l ω :=
    (S.hmsg_init _ _ _ h1).trans ((congrArg S.msgOf h2).trans (S.hmsg_init _ _ _ hω).symm)
  have hl : l' = l := (G.hjv _ _ _ h1).symm.trans ((congrArg G.jv e3).trans (G.hjv N l ω hω))
  subst hl
  exact ⟨N', w, h1, h2, e⟩

/-- the key of an initial outcome: its message and the terminal patch -/
noncomputable def keyIn (S : Skeleton K.dc p₀) (tp : S.X → ℕ) (ty : S.X → Fin K.d → ℝ) (o : S.O) :
    S.Msg × ℕ := (S.msgOf o, (repI S tp ty o).2)

/-- the initial outcome is determined by its key and the cell of the terminal row (tex 3943–3945) -/
theorem init_code (G : MixedGridL Mo Db Dt) {n : ℕ} {tp : S.X → ℕ} {ty : S.X → Fin K.d → ℝ}
    {cr R : ℝ} (hW : InitRows S n tp ty cr R) {N l : ℕ} {ω ω' : S.X} (hω : ω ∈ S.Ret N l)
    (hω' : ω' ∈ S.Ret N l)
    (h1 : keyIn S tp ty (S.init N l ω) = keyIn S tp ty (S.init N l ω'))
    (h2 : bin (cr * Real.exp (-(2 * l))) (repI S tp ty (S.init N l ω)).1 =
      bin (cr * Real.exp (-(2 * l))) (repI S tp ty (S.init N l ω')).1) :
    S.init N l ω = S.init N l ω' := by
  obtain ⟨N₁, w, hw, e, h⟩ := G.repI_spec tp ty hω
  obtain ⟨N₂, w', hw', e', h'⟩ := G.repI_spec tp ty hω'
  have h3 : S.msgOf (S.init N l ω) = S.msgOf (S.init N l ω') := congrArg Prod.fst h1
  have h4 : (repI S tp ty (S.init N l ω)).2 = (repI S tp ty (S.init N l ω')).2 :=
    congrArg (fun k : S.Msg × ℕ => k.2) h1
  rw [h, h'] at h4 h2
  have hr : 0 < cr * Real.exp (-(2 * (l : ℝ))) := mul_pos hW.1 (Real.exp_pos _)
  rw [← e, ← e']
  refine hW.2.2 N₁ N₂ l w w' hw hw' ?_ h4 fun i => ?_
  · rw [S.hmsg_init _ _ _ hw, S.hmsg_init _ _ _ hw', e, e', h3]
  · have h5 : ⌊ty w i / (cr * Real.exp (-(2 * (l : ℝ))))⌋ =
        ⌊ty w' i / (cr * Real.exp (-(2 * (l : ℝ))))⌋ := congrFun h2 i
    have h6 := (Int.abs_sub_lt_one_of_floor_eq_floor h5).le
    rwa [← sub_div, abs_div, abs_of_pos hr, div_le_one hr] at h6

/-- **The record `MixedGridC`**, from the ratio at every gap, the transport of the rows, the norms
of the matrices (facts of the skeleton, tex 3719–3723) and the transport of the planes -/
noncomputable def toC (G : MixedGridL Mo Db Dt) (hr : RatioAll Mo) (H : GridGiven S)
    (hTb : PlaneTr S Db) (hTt : PlaneTr S Dt) {Ca Ry : ℝ} (hI : InitAll Mo Ca Ry)
    {kt : ℕ} (hkt : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Dt j ω) = kt)
    {kb : ℕ} (hkb : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Db j ω) = kb)
    {n : ℕ} {tp : S.X → ℕ} {ty : S.X → Fin K.d → ℝ} {cr R : ℝ} (hW : InitRows S n tp ty cr R) :
    MixedGridC Mo where
  hratio := fun N j ω hω => hr N j h ω hω
  α := KeyM K.d
  key := G.key
  n₁ := K.d * K.d
  n₂ := dimT G.q K.d
  z₁ := G.zb
  z₂ := fun μ i => G.zt' μ (Fin.castLE (dimT_le _ _) i)
  r := meshR G.cz
  t := meshT G.ct
  hr := meshR_pos G.hcz
  ht := meshT_pos G.hct
  hmsg_code := fun μ μ' h1 h2 h3 => G.hmsg_code μ μ' h1 h2 fun hq => by
    have hd : dimT G.q K.d = K.d * K.d := by simp [dimT, hq]
    funext i
    exact congrFun h3 (Fin.cast hd.symm i)
  Cp := G.Np
  hkey_cell := fun N j T hT h1 h2 => by
    have e : ∀ ω ∈ T, S.msgOf (S.out N j (j + h) ω) = S.msg N (j + h) ω := fun ω hω =>
      (S.hmsg_out N j (j + h) ω (hT ω hω)).symm
    have h3 := G.card_key_cell N j h T (fun ω hω => (hT ω hω).2)
      (fun ω hω ω' hω' => by rw [← e ω hω, ← e ω' hω']; exact congrArg Prod.snd (h1 ω hω ω' hω'))
      (fun ω hω ω' hω' => by rw [← e ω hω, ← e ω' hω']; exact h2 ω hω ω' hω')
    rwa [Finset.image_congr (g := fun ω => G.key (S.msg N (j + h) ω)) fun ω hω => by
      simp only [e ω hω]]
  n := K.d * K.d + dimT G.q K.d
  zG := G.zG
  rG := fun _ => 1
  hrG := fun _ => one_pos
  hmsg_codeG := fun _ _ h1 h2 => G.msg_code h1 h2
  Ckl := G.Np * (4 * ⌈Real.log K.Cα⌉₊ + 4)
  hkey_gap := fun N j l T _ hT hm h1 => by
    have e : ∀ ω ∈ T, S.msgOf (S.out N j (j + l) ω) = S.msg N (j + l) ω := fun ω hω =>
      (S.hmsg_out N j (j + l) ω (hT ω hω)).symm
    have h3 := G.card_key_gap hr N j l T hT hm fun hb ω hω ω' hω' => by
      rw [Mo.hcurBin hb N _ ω (hT ω hω).2, Mo.hcurBin hb N _ ω' (hT ω' hω').2,
        H.row N j l ω (hT ω hω), H.row N j l ω' (hT ω' hω')]
      exact (h1 ω hω ω' hω').2
    rwa [Finset.image_congr (g := fun ω => G.key (S.msg N (j + l) ω)) fun ω hω => by
      simp only [e ω hω]]
  Rg := G.Rg
  hRg := G.Rg_nonneg
  hnear_gap := fun N j l T _ hT hm h1 k => by
    classical
    have e : ∀ ω ∈ T, S.msgOf (S.out N j (j + l) ω) = S.msg N (j + l) ω := fun ω hω =>
      (S.hmsg_out N j (j + l) ω (hT ω hω)).symm
    by_cases hex : ∃ ω₀ ∈ T, G.key (S.msg N (j + l) ω₀) = k
    · obtain ⟨ω₀, h₀, hk₀⟩ := hex
      refine ⟨G.zG (S.msg N (j + l) ω₀), fun ω hω hk i => ?_⟩
      rw [e ω hω] at hk ⊢
      rw [mul_one]
      exact G.near_gap hr H.norm hTb hTt hkt hkb (hT ω hω) (hT ω₀ h₀) (hm ω hω ω₀ h₀)
        (h1 ω hω ω₀ h₀).1 (hk.trans hk₀.symm) i
    · refine ⟨0, fun ω hω hk => absurd ⟨ω, hω, ?_⟩ hex⟩
      rwa [e ω hω] at hk
  β := S.Msg × ℕ
  dβ := Classical.decEq _
  nI := K.d
  keyI := keyIn S tp ty
  zt := fun o => (repI S tp ty o).1
  cr := cr
  hcr := hW.1
  hinit_code := fun N l ω ω' hω hω' h1 h2 => G.init_code hW hω hω' h1 h2
  Cst := n * G.Cst Ca Ry
  Bk := G.Bk
  hkeyI := fun N l T hT => by
    classical
    have h := G.card_init hI N l T hT
    have hsub : (T.image fun ω => keyIn S tp ty (S.init N l ω)) ⊆
        (T.image fun ω => S.msg N l ω) ×ˢ Finset.range n := by
      intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨N', w, hw, -, e⟩ := G.repI_spec tp ty (hT ω hω)
      refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨ω, hω, S.hmsg_init N l ω (hT ω hω)⟩, ?_⟩
      rw [keyIn, e]
      exact Finset.mem_range.2 (hW.2.1 N' l w hw).1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range] at h1
    have h2 : ((T.image fun ω => keyIn S tp ty (S.init N l ω)).card : ℝ) ≤
        ((T.image fun ω => S.msg N l ω).card : ℝ) * n := by exact_mod_cast h1
    have h3 : ((T.image fun ω => S.msg N l ω).card : ℝ) ≤
        G.Cst Ca Ry * (1 + l) * Real.exp (G.Bk * l) := by convert h
    calc _ ≤ ((T.image fun ω => S.msg N l ω).card : ℝ) * n := by convert h2
      _ ≤ G.Cst Ca Ry * (1 + l) * Real.exp (G.Bk * l) * n :=
          mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
      _ = _ := by ring
  ctrI := 0
  Rt := max R 0
  hRt := le_max_right _ _
  hbox := fun N l ω hω i => by
    obtain ⟨N', w, hw, -, e⟩ := G.repI_spec tp ty hω
    simp only [e, Pi.zero_apply, sub_zero]
    exact ((hW.2.1 N' l w hw).2 i).trans (le_max_left _ _)

end MixedGridL

/-- **The data of Lemma 9.6 at the successors, for the planes of the source** (tex 4450–4484): data
for `Sat8Mix.MixedNearCells`.  Its planes are `Db = D̃ + Q'` and `Dt = D̃`, its map is the matrix,
its coordinates are the projector entries; the condition `hz` on the next cells is proved from the
transport of the planes (`toNear`). -/
structure MixedNearL {Mo : MixedObjects S h} {Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)}
    (G : MixedGridL Mo Db Dt) (R : ℝ) where
  /-- (D) the planes of the partner label -/
  Db' : ℕ → S.Ξ → ℕ → S.Msg → S.Pt → Submodule ℝ (Fin K.d → ℝ)
  Dt' : ℕ → S.Ξ → ℕ → S.Msg → S.Pt → Submodule ℝ (Fin K.d → ℝ)
  Lz : ℝ
  /-- As `Sat8Mix.MixedNearCells.hnearAt` ("Both partner images are fixed for this matrix", tex
  4481) -/
  hnearAt : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) → a ∈ S.Suc N j ω →
    NearAt h (S.A (S.out N j (j + h) ω)) (S.A (S.out N j (j + h) ω)) (Db j ω)
      (Db' N ζ j m a) (Dt j ω) (Dt' N ζ j m a) (projCoord rfl)
      (fun P (i : Fin (dimT G.q K.d)) => projCoord rfl P (Fin.castLE (dimT_le _ _) i)) Lz R
      (meshR G.cz (G.key (S.msgOf (S.out N j (j + h) ω))))
      (meshT G.ct (G.key (S.msgOf (S.out N j (j + h) ω))))

/-- **The successor data `MixedNearCells`**, with `hz` proved -/
noncomputable def MixedNearL.toNear {Mo : MixedObjects S h}
    {Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {G : MixedGridL Mo Db Dt} {R : ℝ}
    (D : MixedNearL G R) (hr : RatioAll Mo) (H : GridGiven S)
    (hTb : PlaneTr S Db) (hTt : PlaneTr S Dt) {Ca Ry : ℝ} (hI : InitAll Mo Ca Ry)
    {kt : ℕ} (hkt : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Dt j ω) = kt)
    {kb : ℕ} (hkb : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Db j ω) = kb)
    {n : ℕ} {tp : S.X → ℕ} {ty : S.X → Fin K.d → ℝ} {cr Ri : ℝ} (hW : InitRows S n tp ty cr Ri)
    (hb : Mo.binned ≠ true → Mo.ρb = 1)
    (hρ : Mo.ρb ≤ 1) (hdC : (K.d : ℝ) ≤ K.C₀ ^ 2) :
    Sat8Mix.MixedNearCells ((G.toC hr H hTb hTt hI hkt hkb hW).toGrid H hb hρ hdC) R where
  d₁ := K.d
  Ab := fun A => A
  Db := fun _ => Db
  Dt := fun _ => Dt
  Db' := D.Db'
  Dt' := D.Dt'
  zc₁ := fun _ => projCoord rfl
  zc₂ := fun _ P i => projCoord rfl P (Fin.castLE (dimT_le _ _) i)
  hz := fun N j ω hω => by
    have e : S.msgOf (S.out N j (j + h) ω) = S.msg N (j + h) ω := (S.hmsg_out N j (j + h) ω hω).symm
    constructor
    · intro i
      have h1 := G.hzb N (j + h) ω hω.2 i
      rw [hTb N j h ω hω, ← e] at h1
      exact h1
    · intro i
      have hq : G.q = true := by
        by_contra h
        have hi := i.2
        change (i : ℕ) < dimT G.q K.d at hi
        simp only [dimT, h] at hi
        exact absurd hi (Nat.not_lt_zero _)
      have h1 := G.hzt hq N (j + h) ω hω.2 (Fin.castLE (dimT_le _ _) i)
      rw [hTt N j h ω hω, ← e] at h1
      exact h1
  Lz := D.Lz
  hnearAt := D.hnearAt

end Keys

end Sat13Mix
end RationalBilliards
