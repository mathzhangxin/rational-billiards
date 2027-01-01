/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.PrefixRelativeRow

/-!
# The degree and the wedge of the relative tests

For Section 11: the frame `[x, y, F]` in coordinates adapted to `V = 𝓑 ⊕ ⟨x, y⟩` (`augM`), the
lifted frame `Ê` by the decaying lift (5.3) (`hatFrame`), the kernel `K` (`Kspace`), and the
dimension `n + 1 ≥ 2` of the pencil space (`hdim_pin`). Paper: tex 4695–4696, 4890.
-/

open Matrix MeasureTheory
open scoped MatrixGroups

namespace RationalBilliards

namespace RelPins

open MixedCase StageRelV6 StageRelV7 CocyclePinS

variable {d k c : ℕ}

/-- a vector of `V` in adapted coordinates `e`: `𝓑`-part `u`, tautological part `s` -/
def aug (e : Fin d ≃ Fin (k + 2)) (u : Fin k → ℝ) (s : Fin 2 → ℝ) : Fin d → ℝ :=
  fun i => Fin.append u s (e i)

lemma embV_eq_aug (e : Fin d ≃ Fin (k + 2)) (u : Fin k → ℝ) : embV e u = aug e u 0 := rfl

lemma aug_dot (e : Fin d ≃ Fin (k + 2)) (u u' : Fin k → ℝ) (s s' : Fin 2 → ℝ) :
    aug e u s ⬝ᵥ aug e u' s' = u ⬝ᵥ u' + s ⬝ᵥ s' := by
  have h1 : aug e u s ⬝ᵥ aug e u' s' = Fin.append u s ⬝ᵥ Fin.append u' s' := by
    simp only [aug, dotProduct]
    exact Equiv.sum_comp e (fun j => Fin.append u s j * Fin.append u' s' j)
  rw [h1]
  simp [dotProduct, Fin.sum_univ_add]

lemma blk_mulVec_aug (e : Fin d ≃ Fin (k + 2)) (A : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → ℝ) (s : Fin 2 → ℝ) : blk e A *ᵥ aug e u s = aug e (A *ᵥ u) s := by
  funext i
  have h := congrFun (extMat_mulVec A (0 : Matrix (Fin 2) (Fin k) ℝ) u s) (e i)
  simp only [Matrix.zero_mulVec, zero_add] at h
  change ∑ j, blk e A i j * Fin.append u s (e j) = Fin.append (A *ᵥ u) s (e i)
  rw [← h]
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mulVec,
    dotProduct]
  exact Equiv.sum_comp e (fun j => extMat A 0 (e i) j * Fin.append u s j)

/-- **the frame `[x, y, F]`** in adapted coordinates `e`: the two unit vectors of the
tautological coordinates followed by the columns of `F` embedded in `𝓑` -/
def augM (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ) :
    Matrix (Fin d) (Fin (2 + c)) ℝ :=
  Matrix.of fun i j => Fin.addCases (fun t : Fin 2 => aug e 0 (Pi.single t 1) i)
    (fun b : Fin c => aug e (fun a => F a b) 0 i) j

lemma augM_col_castAdd (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ) (t : Fin 2) :
    (fun i => augM e F i (Fin.castAdd c t)) = aug e 0 (Pi.single t 1) := by
  funext i; simp [augM]

lemma augM_col_natAdd (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ) (b : Fin c) :
    (fun i => augM e F i (Fin.natAdd 2 b)) = aug e (fun a => F a b) 0 := by
  funext i; simp [augM]

lemma gram_entry {d c : ℕ} (M : Matrix (Fin d) (Fin c) ℝ) (j j' : Fin c) :
    (Mᵀ * M) j j' = (fun i => M i j) ⬝ᵥ (fun i => M i j') := by
  simp [Matrix.mul_apply, dotProduct]

lemma augM_gram (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ) :
    (augM e F)ᵀ * augM e F = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (Fᵀ * F)) := by
  ext j j'
  rw [gram_entry]
  refine Fin.addCases (fun t => ?_) (fun b => ?_) j <;>
    refine Fin.addCases (fun t' => ?_) (fun b' => ?_) j' <;>
    simp only [augM_col_castAdd, augM_col_natAdd, aug_dot, Matrix.reindex_apply,
      Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, dotProduct_zero, zero_dotProduct,
      add_zero, zero_add, Matrix.zero_apply]
  · simp [dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
  · simp [gram_entry]

/-- the Gram determinant of `[x, y, F]` is that of `F` -/
theorem gramDet_augM (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ) :
    gramDet (augM e F) = gramDet F := by
  rw [gramDet, augM_gram, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, gramDet]

/-- the transport `M ⊕ 1₂` acts on `[x, y, F]` through `F` -/
theorem blk_mul_augM (e : Fin d ≃ Fin (k + 2)) (A : Matrix (Fin k) (Fin k) ℝ)
    (F : Matrix (Fin k) (Fin c) ℝ) : blk e A * augM e F = augM e (A * F) := by
  ext i j
  have hcol : ∀ X : Matrix (Fin d) (Fin (2 + c)) ℝ, (fun i => (blk e A * X) i j) =
      blk e A *ᵥ (fun i => X i j) := fun X => by
    funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have := congrFun (hcol (augM e F)) i
  rw [this]
  refine Fin.addCases (fun t => ?_) (fun b => ?_) j
  · rw [augM_col_castAdd, blk_mulVec_aug, Matrix.mulVec_zero]
    exact (congrFun (augM_col_castAdd e (A * F) t) i).symm
  · rw [augM_col_natAdd, blk_mulVec_aug]
    have h2 : augM e (A * F) i (Fin.natAdd 2 b) = aug e (fun a => (A * F) a b) 0 i := by
      simp [augM]
    rw [h2]
    congr 1

/-- every vector of `V` splits in adapted coordinates -/
lemma eq_aug (e : Fin d ≃ Fin (k + 2)) (v : Fin d → ℝ) :
    v = aug e (fun a => v (e.symm (Fin.castAdd 2 a))) (fun t => v (e.symm (Fin.natAdd k t))) := by
  funext i
  simp only [aug]
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  rw [Equiv.apply_symm_apply]
  refine Fin.addCases (fun a => ?_) (fun t => ?_) j
  · simp
  · simp

lemma augM_transpose_mulVec (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ)
    (u : Fin k → ℝ) (s : Fin 2 → ℝ) :
    (augM e F)ᵀ *ᵥ aug e u s = Fin.append s (Fᵀ *ᵥ u) := by
  funext j
  have hrow : ((augM e F)ᵀ *ᵥ aug e u s) j = (fun i => augM e F i j) ⬝ᵥ aug e u s := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hrow]
  refine Fin.addCases (fun t => ?_) (fun b => ?_) j
  · rw [augM_col_castAdd, aug_dot]
    simp [dotProduct, Pi.single_apply]
  · rw [augM_col_natAdd, aug_dot]
    simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply]

/-- **the vectors orthogonal to `[x, y, F]` are exactly the vectors of `𝓑` orthogonal to `F`**
(the pencils `⊥ p₀ ∧ x ∧ y` are the pencils of `p₀ ∧ 𝓑`, tex 4695–4696) -/
theorem perp_augM_iff (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ)
    (v : Fin d → ℝ) :
    (augM e F)ᵀ *ᵥ v = 0 ↔ ∃ u : Fin k → ℝ, v = embV e u ∧ Fᵀ *ᵥ u = 0 := by
  constructor
  · intro hv
    rw [eq_aug e v, augM_transpose_mulVec] at hv
    refine ⟨fun a => v (e.symm (Fin.castAdd 2 a)), ?_, ?_⟩
    · rw [embV_eq_aug]
      conv_lhs => rw [eq_aug e v]
      congr 1
      funext t
      have := congrFun hv (Fin.castAdd c t)
      simpa using this
    · funext b
      have := congrFun hv (Fin.natAdd 2 b)
      simpa using this
  · rintro ⟨u, rfl, hu⟩
    rw [embV_eq_aug, augM_transpose_mulVec, hu]
    funext j
    refine Fin.addCases (fun t => ?_) (fun b => ?_) j <;> simp

/-- `[x, y, F]` with one more column of `𝓑` adjoined is `[x, y, [F | u]]` -/
lemma snocCol_augM (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ) (u : Fin k → ℝ) :
    snocCol (augM e F) (embV e u) =
      (augM e (snocCol F u)).submatrix id (finCongr (Nat.add_assoc 2 c 1)) := by
  ext i j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · have h : finCongr (Nat.add_assoc 2 c 1) (Fin.last (2 + c)) = Fin.natAdd 2 (Fin.last c) :=
      Fin.ext (by simp)
    simp only [Matrix.submatrix_apply, id, h, snocCol_last]
    simp only [augM, embV_eq_aug, Matrix.of_apply]
    rw [Fin.addCases_right]
    simp
  · simp only [Matrix.submatrix_apply, id, snocCol_castSucc]
    refine Fin.addCases (fun t => ?_) (fun b => ?_) j'
    · have h : finCongr (Nat.add_assoc 2 c 1) (Fin.castSucc (Fin.castAdd c t)) =
          Fin.castAdd (c + 1) t := Fin.ext (by simp)
      rw [h]; simp [augM]
    · have h : finCongr (Nat.add_assoc 2 c 1) (Fin.castSucc (Fin.natAdd 2 b)) =
          Fin.natAdd 2 (Fin.castSucc b) := Fin.ext (by simp)
      rw [h]; simp [augM]

lemma gramDet_submatrix_finCongr {a b : ℕ} (N : Matrix (Fin d) (Fin b) ℝ) (h : a = b) :
    gramDet (N.submatrix id (finCongr h)) = gramDet N := by
  have : (N.submatrix id (finCongr h))ᵀ * N.submatrix id (finCongr h) =
      (Nᵀ * N).submatrix (finCongr h) (finCongr h) := by
    ext j j'; simp [Matrix.mul_apply]
  rw [gramDet, this, Matrix.det_submatrix_equiv_self, gramDet]

/-- **every Gram quantity of the tests is the one in `𝓑`**: for the frame `[x, y, F]`, one
pencil vector `u ∈ 𝓑` and the pinned transport `M ⊕ 1₂`,
`gram((M ⊕ 1₂) [x, y, F, u]) = gram(M [F, u])` -/
theorem gramDet_blk_snoc (e : Fin d ≃ Fin (k + 2)) (A : Matrix (Fin k) (Fin k) ℝ)
    (F : Matrix (Fin k) (Fin c) ℝ) (u : Fin k → ℝ) :
    gramDet (blk e A * snocCol (augM e F) (embV e u)) = gramDet (A * snocCol F u) := by
  rw [snocCol_augM]
  have : blk e A * (augM e (snocCol F u)).submatrix id (finCongr (Nat.add_assoc 2 c 1)) =
      (blk e A * augM e (snocCol F u)).submatrix id (finCongr (Nat.add_assoc 2 c 1)) := by
    ext i j; simp [Matrix.mul_apply]
  rw [this, gramDet_submatrix_finCongr, blk_mul_augM, gramDet_augM]

theorem gramDet_snoc_augM (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ)
    (u : Fin k → ℝ) :
    gramDet (snocCol (augM e F) (embV e u)) = gramDet (snocCol F u) := by
  rw [snocCol_augM, gramDet_submatrix_finCongr, gramDet_augM]

/-- an invertible transport keeps the wedge `[x, y, F, u]` nondegenerate when `F` is a unit frame
and `u ≠ 0` is orthogonal to it in `𝓑` (`Exc115In.hW` on the non-vanishing pencils) -/
theorem gramDet_blk_snoc_pos (e : Fin d ≃ Fin (k + 2)) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsUnit A.det) {F : Matrix (Fin k) (Fin c) ℝ} (hF : gramDet F = 1) {u : Fin k → ℝ}
    (hu : Fᵀ *ᵥ u = 0) (hu0 : u ≠ 0) :
    0 < gramDet (blk e A * snocCol (augM e F) (embV e u)) := by
  rw [gramDet_blk_snoc]
  have hpos : 0 < gramDet (snocCol F u) := by
    rw [gramDet_snocCol_of_orth F u hu, hF, one_mul]
    exact lt_of_le_of_ne (dotProduct_self_star_nonneg u)
      (Ne.symm (dotProduct_self_eq_zero.not.2 hu0))
  exact gramDet_mul_left_pos hA ((gramDet_pos_iff _).1 hpos)

end RelPins

section HlinkJ

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  RelFlat RelPins CocyclePinS MixedCase

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **`hlinkJ` for the pinned frame `[x, y, p₀]`** (`hlinkJ_of_read` carried to `V`): if the
plane of the bundle at `w` is read as the span of `W = A₁ [p₀ | u]` (the start transport `A₁` of
the wedge `p₀ ∧ u` in `𝓑`), then for the frame `[x, y, p₀]` in adapted coordinates `e` and the
pinned transports `T₁ = A₁ ⊕ 1₂`, `T₂ = M(h, ·) ⊕ 1₂`, the squared `J`-volume ratio is the Gram
ratio, which is the form of the field `Exc115In.hlinkJ`. -/
theorem RelPins.hlinkJ_augM {G : Cover (g := g) (κ := κ) μ} {c : ℕ}
    {w : G.Mt × GrV G (c + 1)} (hz : planeInBR G w) (hx : G.pr w.1 ∈ G.good) (h : SL(2, ℝ))
    {dd : ℕ} (e : Fin dd ≃ Fin (G.V.N - 2 + G.V.r + 2))
    (A₁ : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (G.V.N - 2 + G.V.r)) ℝ)
    (F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin c) ℝ) (u : Fin (G.V.N - 2 + G.V.r) → ℝ)
    (hW : 0 < gramDet (A₁ * snocCol F u)) (hWs : colSpan (A₁ * snocCol F u) = readR G w) :
    RelBundle.jR (c + 1) h w ^ 2 * gramDet (blk e A₁ * snocCol (augM e F) (embV e u)) =
      gramDet (blk e (G.relCocycle.M h (G.pr w.1)) *
        (blk e A₁ * snocCol (augM e F) (embV e u))) := by
  rw [← Matrix.mul_assoc, ← blk_mul, gramDet_blk_snoc, gramDet_blk_snoc, Matrix.mul_assoc]
  exact hlinkJ_of_read hz hx h hW hWs

end HlinkJ

namespace RelPins

/-- the number of columns of `p₀`: `d₀ - 1 = (N - 2)/2 + r - 1` for `nB = N - 2` -/
def qP (nB r : ℕ) : ℕ := nB / 2 + r - 1

/-- **the degree of the tests**: `iP = 2 + (d₀ - 1)`, the wedge `p₀ ∧ x ∧ y` -/
abbrev iPpin (nB r : ℕ) : ℕ := 2 + qP nB r

lemma card_eq_of_equiv {dd nB r : ℕ} (e : Fin dd ≃ Fin (nB + r + 2)) : dd = nB + r + 2 := by
  simpa using Fintype.card_congr e

/-- **`hdim` derived**: the pencil space has dimension `dd - iP = nB/2 + 1 ≥ 2` -/
lemma hdim_pin {dd nB r : ℕ} (e : Fin dd ≃ Fin (nB + r + 2)) (hnB : 2 ≤ nB) :
    iPpin nB r + 2 ≤ dd := by
  rw [card_eq_of_equiv e]; unfold iPpin qP; omega

/-- **the lifted frame**: for a frame `P` of a plane of `B` at `x`, the frame `[P; lift P]` of its
decaying lift `Ê` in `𝓑 = B ⊕ K` (the series (5.3), `RelCocycle.lift`) -/
noncomputable def hatFrame {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r n : ℕ}
    (R : RelCocycle Ω d r) (x : Ω) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin (d + r)) (Fin n) ℝ :=
  Matrix.of fun a b => Fin.addCases (fun a' => P a' b) (fun c => R.lift x P c b) a

/-- **the kernel `K` in the coordinates of `𝓑 = B ⊕ K`**: the vectors with zero `B`-part -/
def Kspace (nB r : ℕ) : Submodule ℝ (Fin (nB + r) → ℝ) :=
  LinearMap.ker (LinearMap.funLeft ℝ ℝ (Fin.castAdd r : Fin nB → Fin (nB + r)))

end RelPins

end RationalBilliards
