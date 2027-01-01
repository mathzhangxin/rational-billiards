/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.PrefixOnStratum

/-!
# `F = E_ℓ^⊥` at the earlier lift of a source

"Finally `F(x) = P_ℓ(x)^⊥`" (tex 4385–4391): the planes `a_{-j} F_ℓ(Y)` and `a_{-j} F_{2n-ℓ}(Y)` of
the canonical flag are orthogonal for the symplectic form at every lift (`flat_perp`), and a
dimension count gives equality (`mem_of_annih`).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G)

/-- the pairing of two frames as a matrix -/
lemma dot_zero_of_mat {a b c : ℕ} {P : Matrix (Fin a) (Fin b) ℝ} {J : Matrix (Fin a) (Fin a) ℝ}
    {Q : Matrix (Fin a) (Fin c) ℝ} (h : P.transpose * J * Q = 0) (w : Fin b → ℝ) (w' : Fin c → ℝ) :
    (P *ᵥ w) ⬝ᵥ (J *ᵥ (Q *ᵥ w')) = 0 := by
  have e : (P *ᵥ w) ⬝ᵥ (J *ᵥ (Q *ᵥ w')) = w ⬝ᵥ ((P.transpose * J * Q) *ᵥ w') := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w,
      Matrix.vecMul_transpose]
  rw [e, h, Matrix.zero_mulVec, dotProduct_zero]

/-- **The dimension count behind `F(x) = P_ℓ(x)^⊥`** (tex 4385–4391): in the absolute space of
dimension `N` with a nondegenerate alternating form, let `E` and `F` be orthogonal to each other and
to `x, y`, `Ω(x, y) = 1`, `dim E + dim F + 2 = N`.  Then the annihilator of `F` is `span(x, y) + E`.
-/
theorem mem_of_annih {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJ : J.transpose * J = 1)
    (hsk : ∀ u v, u ⬝ᵥ (J *ᵥ v) = -(v ⬝ᵥ (J *ᵥ u))) {x y : Fin N → ℝ} (hxy : x ⬝ᵥ (J *ᵥ y) = 1)
    {E F : Submodule ℝ (Fin N → ℝ)} (hEx : ∀ e ∈ E, e ⬝ᵥ (J *ᵥ x) = 0)
    (hEy : ∀ e ∈ E, e ⬝ᵥ (J *ᵥ y) = 0) (hFx : ∀ f ∈ F, x ⬝ᵥ (J *ᵥ f) = 0)
    (hFy : ∀ f ∈ F, y ⬝ᵥ (J *ᵥ f) = 0) (hEF : ∀ e ∈ E, ∀ f ∈ F, e ⬝ᵥ (J *ᵥ f) = 0)
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F + 2 = N) {v : Fin N → ℝ}
    (hv : ∀ f ∈ F, v ⬝ᵥ (J *ᵥ f) = 0) : ∃ a b : ℝ, ∃ e ∈ E, v = a • x + b • y + e := by
  set B : LinearMap.BilinForm ℝ (Fin N → ℝ) := Matrix.toBilin' J with hB
  have hBa : ∀ u w, B u w = u ⬝ᵥ (J *ᵥ w) := fun u w => Matrix.toBilin'_apply' J u w
  have hself : ∀ u, u ⬝ᵥ (J *ᵥ u) = 0 := fun u => by have := hsk u u; linarith
  have hdet : J.det ≠ 0 := fun h => by
    have := congrArg Matrix.det hJ
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hnd : B.Nondegenerate := Matrix.Nondegenerate.toBilin' (.of_det_ne_zero hdet)
  have hrefl : B.IsRefl := fun u w h => by
    rw [hBa] at h ⊢; rw [hsk, h, neg_zero]
  have h1 := LinearMap.BilinForm.finrank_orthogonal hnd F
  let φ : (ℝ × ℝ × E) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun t => t.1 • x + t.2.1 • y + (t.2.2 : Fin N → ℝ)
      map_add' := fun s t => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
      map_smul' := fun c t => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        module }
  have hφ : ∀ t, φ t = t.1 • x + t.2.1 • y + (t.2.2 : Fin N → ℝ) := fun _ => rfl
  have hyx : y ⬝ᵥ (J *ᵥ x) = -1 := by rw [hsk, hxy]
  have hpy : ∀ t, φ t ⬝ᵥ (J *ᵥ y) = t.1 := fun t => by
    rw [hφ, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hxy, hself,
      hEy _ t.2.2.2]; simp
  have hpx : ∀ t, φ t ⬝ᵥ (J *ᵥ x) = -t.2.1 := fun t => by
    rw [hφ, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hyx, hself,
      hEx _ t.2.2.2]; simp
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun t ht => ?_
    have e1 : t.1 = 0 := by rw [← hpy, ht, zero_dotProduct]
    have e2 : t.2.1 = 0 := by have := hpx t; rw [ht, zero_dotProduct] at this; linarith
    rw [hφ, e1, e2, zero_smul, zero_smul, zero_add, zero_add] at ht
    exact Prod.ext e1 (Prod.ext e2 (Subtype.ext ht))
  have hle : LinearMap.range φ ≤ B.orthogonal F := by
    rintro _ ⟨t, rfl⟩ f hf
    change B f (φ t) = 0
    rw [hBa, hsk, hφ, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hFx f hf,
      hFy f hf, hEF _ t.2.2.2 f hf]
    simp
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [LinearMap.finrank_range_of_inj hinj, h1]
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega)
  have hvm : v ∈ B.orthogonal F := fun f hf => by
    change B f v = 0
    rw [hBa, hsk, hv f hf, neg_zero]
  rw [← heq] at hvm
  obtain ⟨t, rfl⟩ := hvm
  exact ⟨t.1, t.2.1, t.2.2, t.2.2.2, rfl⟩

/-- a vector of a plane of `B_p`, moved to the section point, in the frame `frS` -/
lemma plane_repr {k : ℕ} {p : G.Mt} {P : Gr G.V.N k} (hB : G.planeInB (p, P)) (v : Fin G.V.N → ℝ) :
    ∃ w : Fin k → ℝ, G.ρabs (dkB FI p) *ᵥ (P.1 *ᵥ v) =
      G.bframe (secB FI (toBase FI p)) *ᵥ (frS FI k (FlatBundle.mk FI k (p, P)) *ᵥ w) := by
  have hρ := G.isUnit_ρabs (dkB FI p)
  set Q := (canS FI k (p, P)).1 with hQ
  have h1 : G.ρabs (dkB FI p) *ᵥ (P.1 *ᵥ v) = Q *ᵥ (G.ρabs (dkB FI p) *ᵥ (P.1 *ᵥ v)) := by
    have := push_mul_self hρ P.2.1
    change _ = push (G.ρabs (dkB FI p)) P.1 *ᵥ _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this]
  have hB' := planeInB_canS FI k (z := (p, P)) hB
  -- the frame spans the plane
  have hrange : LinearMap.range (colFrame k Q).mulVecLin = LinearMap.range Q.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact colFrame_mem Q w
    · rw [LinearMap.finrank_range_of_inj (f := (colFrame k Q).mulVecLin)
        (colFrame_injective (canS FI k (p, P)).2.1 (canS FI k (p, P)).2.2)]
      rw [finrank_range_of_isOrthProj (canS FI k (p, P)).2.1 (canS FI k (p, P)).2.2,
        Module.finrank_fin_fun]
  obtain ⟨w, hw⟩ : Q *ᵥ (G.ρabs (dkB FI p) *ᵥ (P.1 *ᵥ v)) ∈
      LinearMap.range (colFrame k Q).mulVecLin := by rw [hrange]; exact ⟨_, rfl⟩
  have hw' : colFrame k Q *ᵥ w = Q *ᵥ (G.ρabs (dkB FI p) *ᵥ (P.1 *ᵥ v)) := hw
  refine ⟨w, ?_⟩
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k Q
  have hproj := G.bframe_proj_mul (q := secB FI (toBase FI p)) (Q := Q) hB' M
  rw [← hM] at hproj
  rw [h1, ← hw', frS_mk, Matrix.mulVec_mulVec]
  change _ = (G.bframe (secB FI (toBase FI p)) * ((G.bframe (secB FI (toBase FI p))).transpose *
    G.hodgeG (secB FI (toBase FI p)) * colFrame k Q)) *ᵥ w
  rw [hproj]

/-- `J_B`-orthogonality of frames is preserved by the action -/
lemma frS_perp_smul {k k' : ℕ} (h : SL(2, ℝ)) {z : bSub FI k} {z' : bSub FI k'}
    (hπ : piB FI k z.1 = piB FI k' z'.1)
    (h0 : (frS FI k z.1).transpose * G.V.Jb * frS FI k' z'.1 = 0) :
    (frS FI k (h • z).1).transpose * G.V.Jb * (cocB FI h (piB FI k' z'.1) * frS FI k' z'.1) = 0 :=
        by
  obtain ⟨c, -, hc⟩ := frS_smul_bSub FI h z
  rw [hc, hπ]
  set C := cocB FI h (piB FI k' z'.1) with hC
  have hs : C.transpose * G.V.Jb * C = G.V.Jb := cocB_symp FI _ _
  calc (C * frS FI k z.1 * c).transpose * G.V.Jb * (C * frS FI k' z'.1)
      = c.transpose * ((frS FI k z.1).transpose * (C.transpose * G.V.Jb * C) * frS FI k' z'.1) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hs, h0, Matrix.mul_zero]

/-- the pairing of two vectors of `B_p` given in the frame of the section point -/
lemma pair_frame {p : G.Mt} {u v : Fin G.V.N → ℝ} {a b : Fin (G.V.N - 2) → ℝ}
    (hu : G.ρabs (dkB FI p) *ᵥ u = G.bframe (secB FI (toBase FI p)) *ᵥ a)
    (hv : G.ρabs (dkB FI p) *ᵥ v = G.bframe (secB FI (toBase FI p)) *ᵥ b) :
    u ⬝ᵥ (G.V.J *ᵥ v) = a ⬝ᵥ (G.V.Jb *ᵥ b) := by
  have key : ∀ (M : Matrix (Fin G.V.N) (Fin G.V.N) ℝ), M.transpose * G.V.J * M = G.V.J →
      ∀ x y, (M *ᵥ x) ⬝ᵥ (G.V.J *ᵥ (M *ᵥ y)) = x ⬝ᵥ (G.V.J *ᵥ y) := fun M hM x y => by
    have e : (M *ᵥ x) ⬝ᵥ (G.V.J *ᵥ (M *ᵥ y)) = x ⬝ᵥ ((M.transpose * G.V.J * M) *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
        Matrix.vecMul_transpose]
    rw [e, hM]
  rw [← key _ (G.ρabs_symp (dkB FI p)) u v, hu, hv, ← G.bframe_symp (secB FI (toBase FI p)),
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, dotProduct_comm]

/-- **Two `J_B`-orthogonal planes at `Y` are orthogonal at every lift of `h Y`** -/
theorem flat_perp {k k' : ℕ} (h : SL(2, ℝ)) {z : bSub FI k} {z' : bSub FI k'}
    (hπ : piB FI k z.1 = piB FI k' z'.1)
    (h0 : (frS FI k z.1).transpose * G.V.Jb * frS FI k' z'.1 = 0) {p : G.Mt}
    {P : Gr G.V.N k} {P' : Gr G.V.N k'} (hP : FlatBundle.mk FI k (p, P) = h • z.1)
    (hP' : FlatBundle.mk FI k' (p, P') = h • z'.1) (v v' : Fin G.V.N → ℝ) :
    (P.1 *ᵥ v) ⬝ᵥ (G.V.J *ᵥ (P'.1 *ᵥ v')) = 0 := by
  have hB : G.planeInB (p, P) := (mem_bSub_mk FI k _).1 (by rw [hP]; exact (h • z).2)
  have hB' : G.planeInB (p, P') := (mem_bSub_mk FI k' _).1 (by rw [hP']; exact (h • z').2)
  obtain ⟨w, hw⟩ := plane_repr FI hB v
  obtain ⟨w', hw'⟩ := plane_repr FI hB' v'
  rw [pair_frame FI hw hw', hP, hP']
  obtain ⟨c, -, hc⟩ := frS_smul_bSub FI h z'
  have h1 := frS_perp_smul FI h hπ h0
  have h2 : (frS FI k (h • z).1).transpose * G.V.Jb * frS FI k' (h • z').1 = 0 := by
    rw [hc, ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  change (frS FI k (h • z).1 *ᵥ w) ⬝ᵥ (G.V.Jb *ᵥ (frS FI k' (h • z').1 *ᵥ w')) = 0
  exact dot_zero_of_mat h2 w w'

end Sat10Mix
end RationalBilliards
