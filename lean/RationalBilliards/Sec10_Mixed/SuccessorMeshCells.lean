/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.ExperimentObjects

/-!
# Section 10.5: the successor estimates with the mesh cells of the message

"Record the sign and unit logarithmic bin of `α`, the plane `D̄` at mesh comparable to `cd|α|`
fixed by this bin, and the `Q'` graph at mesh `c_r d`" (tex 4171–4175). `MixedNearCells.hnear`: the
images of the candidates with a successful partner lie in few such cells, by Lemma 9.6.
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal

namespace RationalBilliards
namespace Sat8Mix
open ExperimentCore StratumMixed MixedAssembly DiscreteAssembly

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ} {Mo : MixedObjects S h}
  {G : MixedGrid Mo} {R : ℝ}

/-! ## 2. The successor with cells -/

/-- **The data of Lemma 9.6 at the successors in the mixed case, with cells** (tex 4450–4476):
* `d₁`, `Ab` (D): coordinates for the planes `D̄` and the map of a block matrix on them (tex 4451).
  `Ab` depends on the matrix alone, while `Q'` depends on the ergodic label and the induced map on
  `V/Q'` sees the shear of `A` into `K`: so `Ab` is not the induced map on `V/Q'` for all labels at
  once.  Coordinates that work: `d₁ = d`, `Ab = id` and the planes `D̃ + Q'` in `V`;
* `Db`, `Dt` (D): the planes `D̄`, `D̃` of a source; `Db'`, `Dt'` (D): those of the partner label;
* `zc₁`, `zc₂` (D): the smooth coordinates at a key (tex 4171–4175);
* `hz` (D): the next message records the **cells** of the coordinates of the next planes: the
  recorded points `z₁, z₂` are within the mesh sides `r`, `t` of the key of them (tex 4172–4175);
* `Lz`, `hnearAt`: for almost every partner of the kernel, every source with the message and this
  partner successful satisfies `NearAt` ("Both partner images are fixed for this matrix", tex
  4481). -/
structure MixedNearCells {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}
    {Mo : MixedObjects S h} (G : MixedGrid Mo) (R : ℝ) where
  d₁ : ℕ
  Ab : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d₁) (Fin d₁) ℝ
  Db : ℕ → ℕ → S.X → Submodule ℝ (Fin d₁ → ℝ)
  Dt : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)
  Db' : ℕ → S.Ξ → ℕ → S.Msg → S.Pt → Submodule ℝ (Fin d₁ → ℝ)
  Dt' : ℕ → S.Ξ → ℕ → S.Msg → S.Pt → Submodule ℝ (Fin K.d → ℝ)
  zc₁ : G.α → Submodule ℝ (Fin d₁ → ℝ) → Fin G.n₁ → ℝ
  zc₂ : G.α → Submodule ℝ (Fin K.d → ℝ) → Fin G.n₂ → ℝ
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) →
    (∀ i, |G.z₁ (S.msgOf (S.out N j (j + h) ω)) i - zc₁ (G.key (S.msgOf (S.out N j (j + h) ω)))
      ((Db N j ω).map (Ab (S.A (S.out N j (j + h) ω))).mulVecLin) i| ≤
        G.r (G.key (S.msgOf (S.out N j (j + h) ω)))) ∧
    ∀ i, |G.z₂ (S.msgOf (S.out N j (j + h) ω)) i - zc₂ (G.key (S.msgOf (S.out N j (j + h) ω)))
      ((Dt N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤
        G.t (G.key (S.msgOf (S.out N j (j + h) ω)))
  Lz : ℝ
  hnearAt : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) → a ∈ S.Suc N j ω →
    NearAt h (Ab (S.A (S.out N j (j + h) ω))) (S.A (S.out N j (j + h) ω)) (Db N j ω)
      (Db' N ζ j m a) (Dt N j ω) (Dt' N ζ j m a)
      (zc₁ (G.key (S.msgOf (S.out N j (j + h) ω)))) (zc₂ (G.key (S.msgOf (S.out N j (j + h) ω))))
      Lz R (G.r (G.key (S.msgOf (S.out N j (j + h) ω))))
      (G.t (G.key (S.msgOf (S.out N j (j + h) ω))))

/-- **The hypothesis `hnear` of `MixedGrid.hcell` from Lemma 9.6 and the cells** (tex 4450–4484),
with one mesh more. -/
theorem MixedNearCells.hnear (Dn : MixedNearCells G R) :
    ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ (c₁ : Fin G.n₁ → ℝ) (c₂ : Fin G.n₂ → ℝ), ∀ ω,
        (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        (∀ i, |G.z₁ (S.msgOf (S.out N j (j + h) ω)) i - c₁ i| ≤ (R + 1) * G.r k) ∧
          ∀ i, |G.z₂ (S.msgOf (S.out N j (j + h) ω)) i - c₂ i| ≤ (R + 1) * G.t k := by
  intro N ζ j m
  filter_upwards [Dn.hnearAt N ζ j m] with a ha
  intro B k
  refine ⟨Dn.zc₁ k ((Dn.Db' N ζ j m a).map (Dn.Ab B).mulVecLin),
    Dn.zc₂ k ((Dn.Dt' N ζ j m a).map B.mulVecLin), fun ω hω hsuc hB hk => ?_⟩
  subst hB hk
  have H := (ha ω hω hsuc).coord_le
  obtain ⟨hz1, hz2⟩ := Dn.hz N j ω ⟨hω.1.1.2, hω.1.2⟩
  refine ⟨fun i => (abs_sub_le _ _ _).trans ((add_le_add (hz1 i) (H.1 i)).trans
      (le_of_eq (by ring))),
    fun i => (abs_sub_le _ _ _).trans ((add_le_add (hz2 i) (H.2 i)).trans (le_of_eq (by ring)))⟩

/-! ## 3. The experiment -/

/-- **The experiment from the successor data with cells** (`hcell` from `MixedNearCells.hnear`,
so the constant of `hCcell` has `R + 1` in place of `R`). -/
noncomputable def toExperimentCells (G : MixedGrid Mo) {I lamJ γ bud R : ℝ}
    (hinc : ∀ N, ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j))))
    (hR : 0 ≤ R) (Dn : MixedNearCells G R)
    (hCcell : G.Cp * ((2 * (R + 1) + 2) ^ G.n₁ * (2 * (R + 1) + 2) ^ G.n₂) ≤ K.Ccell)
    (hd : (K.d : ℝ) ≤ K.C₀ ^ 2) (hplane : MixedPlaneData Mo lamJ γ)
    (hBg : 4 * G.n + 2 * K.d ≤ K.B) (hBi : G.Bk + 2 * G.nI ≤ K.B) (hq : 1 ≤ K.q)
    (hCgap : G.Ckl * (2 * G.Rg + 2) ^ G.n *
      (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * G.Cj ^ K.d) ≤ K.Cgap)
    (hbudget : ∃ᶠ N : ℕ in atTop, meanLossN S.ρ S.E S.s N < bud) :
    MixedExperiment K I lamJ γ p₀ bud h where
  X := S.X
  ρ := S.ρ
  Ξ := S.Ξ
  P := S.P
  hP := S.hP
  ρc := S.ρc
  hρc := S.hρc
  hρ := S.hρ
  Lab := S.Lab
  hLab := S.hLab
  E := S.E
  hE := S.hE
  hpE := S.hpE
  s := S.s
  hs := S.hs
  hs01 := S.hs01
  Ret := S.Ret
  hRet := S.hRet
  hsRet := S.hsRet
  Msg := S.Msg
  O := S.O
  𝒯 := S.𝒯
  msg := S.msg
  out := S.out
  init := S.init
  msgOf := S.msgOf
  mat := S.mat
  retMat := S.retMat
  hout := S.hout
  hinit := S.hinit
  hretm := S.hretm
  hmsg_out := S.hmsg_out
  hmsg_init := S.hmsg_init
  hret_init := S.hret_init
  hret_out := G.hret_out
  Pt := S.Pt
  κ := S.κ
  hκ := S.hκ
  Suc := S.Suc
  hSuc := S.hSuc
  hs_le := S.hs_le
  hinc := hinc
  hgapc := G.hgapc hBg hq hCgap
  Cinit := G.Cst * (2 * G.Rt / G.cr + 2) ^ G.nI
  hinitc := G.hinitc hBi hq
  A := S.A
  y := S.y
  alpha := Mo.alpha
  msgBin := Mo.msgBin
  hmsgBin := Mo.hmsgBin
  hratio := G.hratio
  ρb := Mo.ρb
  hρb := Mo.hρb
  binned := Mo.binned
  rowBin := Mo.rowBin
  hrowBin := Mo.hrowBin
  hcell := G.hcell (add_nonneg hR zero_le_one) hCcell Dn.hnear
  hpack := G.hpack hd hplane
  hbudget := hbudget

end Sat8Mix
end RationalBilliards
