/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.TerminalVector
import RationalBilliards.Sec10_Mixed.GridFromCoding

/-!
# The truncations at the terminal label of the mixed case

At almost every point the canonical flag has the properties of Proposition 5.3 (i), (iii) that the
pairing with `F/G` uses (`ae_flagT`), and `F^⊥ = E` by a dimension count (`mem_of_perp`). The
bounds on the terminal frame and on the pairing hold off a set of arbitrarily small mass
(`exists_termPin_mass`). Paper: tex 4096, 4137–4149.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat13Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords StratumCharts Sat8Rel Thm18.Cover Thm18.Cover.FlatBundle Sat12Mix
  FlatGr MixedCase Cor59Alg

/-! ## 1. Annihilators in `B` -/

/-- **`F^⊥ = E` by a dimension count**: `E, F` subspaces orthogonal for a nondegenerate alternating
form with `dim E + dim F = N`; a vector orthogonal to `F` is in `E` -/
theorem mem_of_perp {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hdet : J.det ≠ 0)
    (hsk : ∀ u w, u ⬝ᵥ (J *ᵥ w) = -(w ⬝ᵥ (J *ᵥ u))) {E F : Submodule ℝ (Fin N → ℝ)}
    (hEF : ∀ e ∈ E, ∀ f ∈ F, e ⬝ᵥ (J *ᵥ f) = 0)
    (hd : Module.finrank ℝ E + Module.finrank ℝ F = N) {v : Fin N → ℝ}
    (hv : ∀ f ∈ F, v ⬝ᵥ (J *ᵥ f) = 0) : v ∈ E := by
  set B : LinearMap.BilinForm ℝ (Fin N → ℝ) := Matrix.toBilin' J with hB
  have hBa : ∀ u w, B u w = u ⬝ᵥ (J *ᵥ w) := fun u w => Matrix.toBilin'_apply' J u w
  have hnd : B.Nondegenerate := Matrix.Nondegenerate.toBilin' (.of_det_ne_zero hdet)
  have hrefl : B.IsRefl := fun u w h => by
    rw [hBa] at h ⊢; rw [hsk, h, neg_zero]
  have h1 := LinearMap.BilinForm.finrank_orthogonal hnd F
  have hle : E ≤ B.orthogonal F := fun e he f hf => by
    change B f e = 0
    rw [hBa, hsk, hEF e he f hf, neg_zero]
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [h1, Module.finrank_fin_fun]; omega)
  rw [heq]
  intro f hf
  change B f v = 0
  rw [hBa, hsk, hv f hf, neg_zero]

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} (I : StratumInputs 𝔐 μ)
  (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)

/-- the form of `B` is antisymmetric, in the dot product -/
lemma jb_skew (u w : Fin (I.G.V.N - 2) → ℝ) :
    u ⬝ᵥ (I.G.V.Jb *ᵥ w) = -(w ⬝ᵥ (I.G.V.Jb *ᵥ u)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, I.G.V.Jb_anti, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

lemma jb_det : I.G.V.Jb.det ≠ 0 := fun h => by
  have := congrArg Matrix.det I.G.V.Jb_orth
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

/-! ## 2. The pairing of the lifted planes with the terminal representative -/

section Pair

variable {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)

/-- the pairing of a flat vector at the terminal lift with the terminal representative `w` of `F/G`
-/
noncomputable def pairT (ω : unitAreaLocus A) (v : Fin I.G.V.dV → ℝ) : ℝ :=
  I.G.V.absP v ⬝ᵥ (I.G.V.J *ᵥ termQ I FI Fl hl ω)

/-- the terminal representative in the frame of the section point -/
lemma termQ_frame (ω : unitAreaLocus A) :
    I.G.ρabs (dkB FI (I.G.sec ω)) *ᵥ termQ I FI Fl hl ω =
      I.G.bframe (secB FI (toBase FI (I.G.sec ω))) *ᵥ
        I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω) := by
  rw [termQ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (I.G.isUnit_ρabs _),
    Matrix.one_mulVec]
  rfl

/-- the terminal representative is in `B` -/
lemma termQ_inB (ω : unitAreaLocus A) : I.G.inB (I.G.sec ω) (termQ I FI Fl hl ω) := by
  rw [← I.G.inB_deck_iff (dkB FI (I.G.sec ω)), termQ_frame, dkB_spec]
  exact I.G.bframe_perp _ _

/-- the absolute part of a vector of `ℝ y + Ê_k` at the terminal lift -/
lemma absP_relPl {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) {k : ℕ} (hk : k ≤ I.G.V.N - 2)
    (c : Fin (k + 1) → ℝ) : I.G.V.absP (I.relPl FI Fl k (I.G.sec ω) *ᵥ c) =
      I.G.bframe (I.G.sec ω) *ᵥ ((orthB FI ω).transpose *ᵥ
        (frS FI k (Fl k hk (τB FI ω)).1 *ᵥ fun j => c j.castSucc)) +
        c (Fin.last k) • I.G.V.absP (I.G.dev (I.G.sec ω)).2 := by
  have hpr : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec ω hω.2
  have hrep : I.G.repElt (I.G.sec ω) = 1 := by
    have h1 := I.G.repElt_spec (p := I.G.sec ω) (by rw [hpr]; exact hω)
    rw [hpr] at h1
    exact I.G.deck_free _ _ h1
  rw [StratumInputs.relPl, CD2.snocCol_mulVec, map_add, map_smul, I.ptLift_mulVec, hrep,
    I.G.absP_ρ, I.G.ρabs_one, Matrix.one_mulVec, hpr, StratumInputs.harmVec, VModel.absP_vec]
  congr 2
  rw [StratumInputs.canonFrames, dite_eq_left hk, relFrame, ← Matrix.mulVec_mulVec]

/-- **the pairing of `ℝ y + Ê_k` with `w` is that of `E_k` with `w` in `B`** -/
theorem pairT_relPl {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) {k : ℕ} (hk : k ≤ I.G.V.N - 2)
    (c : Fin (k + 1) → ℝ) : pairT I FI Fl hl ω (I.relPl FI Fl k (I.G.sec ω) *ᵥ c) =
      (frS FI k (Fl k hk (τB FI ω)).1 *ᵥ fun j => c j.castSucc) ⬝ᵥ (I.G.V.Jb *ᵥ
        I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) := by
  have hy := (termQ_inB I FI Fl hl ω).2
  have h2 : ∀ α, I.G.ρabs (dkB FI (I.G.sec ω)) *ᵥ (I.G.bframe (I.G.sec ω) *ᵥ α) =
      I.G.bframe (secB FI (toBase FI (I.G.sec ω))) *ᵥ (orthB FI ω *ᵥ α) := fun α => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ α) (bframe_mul_orthB FI ω).symm
  rw [pairT, absP_relPl I FI Fl hω hk, add_dotProduct, smul_dotProduct, hy, smul_zero, add_zero,
    pair_frame FI (h2 _) (termQ_frame I FI Fl hl ω)]
  congr 1
  rw [Matrix.mulVec_mulVec, orthB_mul_transpose, Matrix.one_mulVec]

lemma pairT_add (ω : unitAreaLocus A) (u v : Fin I.G.V.dV → ℝ) :
    pairT I FI Fl hl ω (u + v) = pairT I FI Fl hl ω u + pairT I FI Fl hl ω v := by
  rw [pairT, map_add, add_dotProduct]; rfl

lemma pairT_smul (ω : unitAreaLocus A) (c : ℝ) (v : Fin I.G.V.dV → ℝ) :
    pairT I FI Fl hl ω (c • v) = c * pairT I FI Fl hl ω v := by
  rw [pairT, map_smul, smul_dotProduct]; rfl

lemma pairT_K (ω : unitAreaLocus A) {v : Fin I.G.V.dV → ℝ} (hv : v ∈ I.G.V.K) :
    pairT I FI Fl hl ω v = 0 := by
  have h : I.G.V.absP v = 0 := hv
  rw [pairT, h, zero_dotProduct]

/-- **The flag at the terminal point** used by the pairing between `E_{ℓ+1}/E_ℓ` and `F/G`
(Proposition 5.3 (i), (iii), tex 1698–1731, 4096; almost sure, `ae_flagT`): `F^⊥ = E_ℓ`,
`G^⊥ = E_{ℓ+1}` for `F = F_{l+2}`, `G = F_{l+1}`, `G ⊂ F`, and the lifted flags are nested -/
structure FlagT (ω : unitAreaLocus A) : Prop where
  good : ω ∈ I.G.good
  nest : I.NestedAt (I.canonFrames FI Fl) ((I.G.V.N - 2) / 2) ω
  perpF : perpB FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω)) =
    Fl (I.G.V.N - 2 - (l + 1 + 1)) (Nat.sub_le _ _) (τB FI ω)
  perpG : perpB FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)) =
    Fl (I.G.V.N - 2 - (l + 1)) (Nat.sub_le _ _) (τB FI ω)
  sub : ∃ c, frS FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)).1 =
    frS FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω)).1 * c

lemma flag_orth {k k' : ℕ} (hk : k ≤ I.G.V.N - 2) (hk' : k' ≤ I.G.V.N - 2)
    (e : k = I.G.V.N - 2 - k') {t : FlatBundle FI 0}
    (h : perpB FI k' (Fl k' hk' t) = Fl (I.G.V.N - 2 - k') (Nat.sub_le _ _) t) :
    (frS FI k (Fl k hk t).1).transpose * I.G.V.Jb * frS FI k' (Fl k' hk' t).1 = 0 := by
  subst e
  rw [← h]
  exact perpB_orth FI k' hk' _

variable {I FI Fl hl}

/-- the terminal representative is in the frame of `F`, and with `G` it spans `F` -/
lemma FlagT.wCan_span {ω : unitAreaLocus A} (H : FlagT I FI Fl hl ω) :
    (∃ t, I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω) =
      frS FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω)).1 *ᵥ t) ∧
    ∀ t, ∃ (a : Fin (l + 1) → ℝ) (b : ℝ), frS FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω)).1 *ᵥ t =
      frS FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)).1 *ᵥ a +
        b • I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω) := by
  obtain ⟨c, hc⟩ := H.sub
  obtain ⟨E, hE, h⟩ := termRep_frame (frS_pos FI _ (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)))
    (frS_pos FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω))) hc
  constructor
  · refine ⟨E *ᵥ Pi.single (Fin.last _) 1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← h, CD2.snocCol_mulVec]
    ext a
    simp only [Pi.add_apply]
    simp [StratumInputs.wCan]
    exact congrFun (Matrix.mulVec_zero _) a
  · intro t
    refine ⟨fun j => (E⁻¹ *ᵥ t) j.castSucc, (E⁻¹ *ᵥ t) (Fin.last _), ?_⟩
    have h1 := CD2.snocCol_mulVec (frS FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)).1)
      (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) (E⁻¹ *ᵥ t)
    rw [← h1]
    change _ = snocCol _ (termRep _ _) *ᵥ _
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE, Matrix.mul_one]

/-- **`Ω(ℝ y + Ê_ℓ, w) = 0`** -/
theorem FlagT.pair_zero {ω : unitAreaLocus A} (H : FlagT I FI Fl hl ω) {ℓ : ℕ}
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (c : Fin (ℓ + 1) → ℝ) :
    pairT I FI Fl hl ω (I.relPl FI Fl ℓ (I.G.sec ω) *ᵥ c) = 0 := by
  have hk : ℓ ≤ I.G.V.N - 2 := by omega
  obtain ⟨⟨t, ht⟩, -⟩ := H.wCan_span
  rw [pairT_relPl I FI Fl hl H.good hk, ht]
  exact dot_zero_of_mat (flag_orth I FI Fl hk hl hℓ H.perpF) _ _

/-- **the pairing `E_{ℓ+1}/E_ℓ × F/G` is nondegenerate on the left** (tex 4142–4144): a vector of
`ℝ y + Ê_{ℓ+1}` with zero pairing with `w` is in `ℝ y + Ê_ℓ` -/
theorem FlagT.mem_of_pair {ω : unitAreaLocus A} (H : FlagT I FI Fl hl ω) {ℓ : ℕ}
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (hℓn : ℓ < (I.G.V.N - 2) / 2) (c : Fin (ℓ + 1 + 1) → ℝ)
    (h0 : pairT I FI Fl hl ω (I.relPl FI Fl (ℓ + 1) (I.G.sec ω) *ᵥ c) = 0) :
    I.relPl FI Fl (ℓ + 1) (I.G.sec ω) *ᵥ c ∈
      LinearMap.range (I.relPl FI Fl ℓ (I.G.sec ω)).mulVecLin := by
  have hk : ℓ ≤ I.G.V.N - 2 := by omega
  have hk1 : ℓ + 1 ≤ I.G.V.N - 2 := by omega
  have hg1 : l + 1 ≤ I.G.V.N - 2 := Nat.le_of_succ_le hl
  have hpr : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec ω H.good.2
  obtain ⟨-, hsp⟩ := H.wCan_span
  rw [pairT_relPl I FI Fl hl H.good hk1] at h0
  set a := frS FI (ℓ + 1) (Fl (ℓ + 1) hk1 (τB FI ω)).1 *ᵥ fun j => c j.castSucc with ha
  have hr : ∀ (k : ℕ) (hk : k ≤ I.G.V.N - 2), Module.finrank ℝ
      (LinearMap.range (frS FI k (Fl k hk (τB FI ω)).1).mulVecLin) = k := fun k hk => by
    rw [LinearMap.finrank_range_of_inj (f := (frS FI k (Fl k hk (τB FI ω)).1).mulVecLin)
      ((gramDet_pos_iff _).1 (frS_pos FI k (Fl k hk (τB FI ω)))), Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : a ∈ LinearMap.range (frS FI ℓ (Fl ℓ hk (τB FI ω)).1).mulVecLin := by
    refine mem_of_perp (F := LinearMap.range (frS FI _ (Fl _ hl (τB FI ω)).1).mulVecLin)
      (jb_det I) (jb_skew I) ?_ (by rw [hr, hr]; omega) ?_
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact dot_zero_of_mat (flag_orth I FI Fl hk hl hℓ H.perpF) _ _
    · rintro _ ⟨t, rfl⟩
      obtain ⟨p, b, hpb⟩ := hsp t
      rw [Matrix.mulVecLin_apply, hpb, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, h0, smul_zero, add_zero]
      exact dot_zero_of_mat (flag_orth I FI Fl hk1 hg1 (by omega) H.perpG) _ _
  have hu' : frS FI ℓ (Fl ℓ hk (τB FI ω)).1 *ᵥ u = a := hu
  set d : Fin (ℓ + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) u (c (Fin.last _)) with hd
  obtain ⟨c', hc'⟩ := I.range_relPl_le FI Fl (p := I.G.sec ω) (by rw [hpr]; exact H.nest) hℓn
    ⟨d, rfl⟩
  have hc'' : I.relPl FI Fl (ℓ + 1) (I.G.sec ω) *ᵥ c' = I.relPl FI Fl ℓ (I.G.sec ω) *ᵥ d := hc'
  have habs : I.G.V.absP (I.relPl FI Fl (ℓ + 1) (I.G.sec ω) *ᵥ c) =
      I.G.V.absP (I.relPl FI Fl ℓ (I.G.sec ω) *ᵥ d) := by
    rw [absP_relPl I FI Fl H.good hk1, absP_relPl I FI Fl H.good hk, ← ha]
    simp only [hd, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hu']
  have h1 := I.relPl_absP_injective FI Fl (ℓ + 1) hk1 (p := I.G.sec ω) (by rw [hpr]; exact H.good)
    (c - c') (by rw [Matrix.mulVec_sub, map_sub, hc'', habs, sub_self])
  rw [sub_eq_zero.1 h1]
  exact ⟨d, hc''.symm⟩

end Pair

/-! ## 3. The facts at the terminal label -/

section Label

variable {dw dq s ℓ : ℕ} (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **At the terminal point the plane `W = span(y, S, Ê_ℓ)` of the label is orthogonal to `w`, and
the mixed vector `v̂ + z₀` is not** (tex 4142–4144, "By the nondegenerate pairing between
`E_{ℓ+1}/E_ℓ` and `F/G`"), for the paper's coordinate data of the label -/
theorem FlagT.label {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ}
    {hl : l + 2 ≤ I.G.V.N - 2} {ω : unitAreaLocus A} (H : FlagT I FI Fl hl ω)
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (hℓn : ℓ < (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} (hs : Module.finrank ℝ (I.relStab η) = s)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hQ : QFrame I η D.ιQ)
    (hD : Props D (I.G.sec ω) (LinearMap.range (I.WposF FI Fl η s ℓ (I.G.sec ω)).mulVecLin)
      (LinearMap.range (I.WposF FI Fl η s (ℓ + 1) (I.G.sec ω)).mulVecLin))
    {dq' : ℕ} (Dq : CDQ.CoordDataQ D dq') :
    (∀ u, pairT I FI Fl hl ω (Mw D (I.G.sec ω) *ᵥ u) = 0) ∧
      pairT I FI Fl hl ω (Sat11Mix.mixU Dq (I.G.sec ω)) ≠ 0 := by
  obtain ⟨hA, -, -, he, hne⟩ := hD
  rw [I.range_WposF FI Fl hs] at hA he hne
  have hzero : ∀ v ∈ I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ (I.G.sec ω)).mulVecLin,
      pairT I FI Fl hl ω v = 0 := by
    intro v hv
    obtain ⟨a, ha, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    rw [pairT_add, pairT_K _ _ _ _ _ (I.relStab_le_K η ha), zero_add]
    exact H.pair_zero hℓ c
  constructor
  · intro u
    refine hzero _ ?_
    rw [Mw_mulVec]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (hA _)
    rw [StratumInputs.relPl, CD2.range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · intro h0
    rw [Sat11Mix.mixU_eq, pairT_add, pairT_smul, pairT_smul,
      pairT_K _ _ _ _ _ (v := Sat11Mix.relQ Dq _) (hQ.1 _), mul_zero, add_zero] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left (Sat11Mix.unitS_pos _).ne'
    obtain ⟨a, ha, _, ⟨c, rfl⟩, hac⟩ := Submodule.mem_sup.1 he
    rw [← hac, pairT_add, pairT_K _ _ _ _ _ (I.relStab_le_K η ha), zero_add] at h1
    refine hne ?_
    rw [← hac]
    exact Submodule.add_mem_sup ha (H.mem_of_pair hℓ hℓn c h1)

/-- the terminal representative is a measurable function of the source -/
theorem measurable_termQ {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2) (hFl : ∀ k hk, Measurable (Fl k hk)) :
    Measurable (termQ I FI Fl hl) := by
  have h1 : Measurable fun x : unitAreaLocus A => (I.G.ρabs (dkB FI (I.G.sec x)))⁻¹ := by
    let _ : MeasurableSpace I.G.Γ := ⊤
    have h2 : Measurable fun x : unitAreaLocus A => dkB FI (I.G.sec x) :=
      measurable_to_countable' fun γ => I.G.sec_meas (measurableSet_dkB_preimage FI γ)
    exact (measurable_from_top (f := fun γ : I.G.Γ => (I.G.ρabs γ)⁻¹)).comp h2
  have h3 : Measurable fun x : unitAreaLocus A => I.G.bframe (secB FI (τB FI x)) :=
    I.G.bframe_meas.comp ((measurable_secB FI).comp (measurable_τB FI))
  exact measurable_mulVec_gen h1
    (measurable_mulVec_gen h3 ((I.measurable_wCan FI (hFl _ _) (hFl _ _)).comp (measurable_τB FI)))

lemma measurable_pairT {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2) (hFl : ∀ k hk, Measurable (Fl k hk))
    {f : unitAreaLocus A → Fin I.G.V.dV → ℝ} (hf : Measurable f) :
    Measurable fun ω => pairT I FI Fl hl ω (f ω) := by
  have h1 : Measurable fun ω => I.G.V.absP (f ω) :=
    (LinearMap.continuous_of_finiteDimensional I.G.V.absP).measurable.comp hf
  have h2 : Measurable fun ω => I.G.V.J *ᵥ termQ I FI Fl hl ω :=
    measurable_mulVec_gen measurable_const (measurable_termQ I FI Fl hl hFl)
  unfold pairT dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp h1).mul ((measurable_pi_apply i).comp h2)

/-- **At almost every source of the stage the terminal plane `W` is orthogonal to `F/G` and the
terminal mixed vector is not** (tex 4096, 4140–4144).  Hypotheses: `hlab, hL` (D: labelling); `hPc`
(D: coordinate data of the stage at the labels of `ν`); `hS` (D: `dim S(η) = s` on the stage set);
`hF` (almost sure flag facts, `ae_flagT`); `hsup, hc` (almost every point is in the support and on
complete components). -/
theorem ae_pair_stage {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2) (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1))
    (hℓn : ℓ < (I.G.V.N - 2) / 2) (hFl : ∀ k hk, Measurable (Fl k hk))
    (ν : Measure (unitAreaLocus A)) {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) (hL : StratumDisc2.LabelData ν lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.r - s) → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hS : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hF : ∀ᵐ ω ∂ν, FlagT I FI Fl hl ω)
    (hc : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → (∀ u, pairT I FI Fl hl ω (planeAt lab Pc.D (I.G.sec ω) *ᵥ u) = 0) ∧
      pairT I FI Fl hl ω (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) ≠ 0 := by
  set P : unitAreaLocus A → Prop := fun ω => lab ω ∈ S →
    (∀ u, pairT I FI Fl hl ω (planeAt lab Pc.D (I.G.sec ω) *ᵥ u) = 0) ∧
      pairT I FI Fl hl ω (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) ≠ 0 with hP
  have hPm : MeasurableSet {ω | P ω} := by
    have hpl : Measurable fun ω => planeAt lab Pc.D (I.G.sec ω) :=
      (measurable_planeAt (I := I) Pc hL.meas).comp I.G.sec_meas
    have h1 : MeasurableSet (⋂ k, {ω | pairT I FI Fl hl ω
        ((planeAt lab Pc.D (I.G.sec ω)).col k) = 0}) := MeasurableSet.iInter fun k =>
      measurable_pairT I FI Fl hl hFl (measurable_pi_iff.2 fun i => hpl.eval_matrix)
        (measurableSet_singleton 0)
    have h2 : MeasurableSet {ω | pairT I FI Fl hl ω
        (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) = 0} :=
      measurable_pairT I FI Fl hl hFl ((measurable_mixAt Pc lq hlq Bq hL.meas).comp I.G.sec_meas)
        (measurableSet_singleton 0)
    refine (congrArg MeasurableSet ?_).mp ((hL.meas hSm).compl.union (h1.inter h2.compl))
    ext ω
    have e : (∀ u, pairT I FI Fl hl ω (planeAt lab Pc.D (I.G.sec ω) *ᵥ u) = 0) ↔
        ∀ k, pairT I FI Fl hl ω ((planeAt lab Pc.D (I.G.sec ω)).col k) = 0 := by
      refine ⟨fun h k => by simpa using h (Pi.single k 1), fun h u => ?_⟩
      have e2 : planeAt lab Pc.D (I.G.sec ω) *ᵥ u =
          ∑ k, u k • (planeAt lab Pc.D (I.G.sec ω)).col k := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      let L : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := pairT I FI Fl hl ω
          map_add' := pairT_add I FI Fl hl ω
          map_smul' := pairT_smul I FI Fl hl ω }
      change L _ = 0
      rw [e2, map_sum]
      exact Finset.sum_eq_zero fun k _ => by
        rw [map_smul]; exact smul_eq_zero.2 (Or.inr (h k))
    simp only [mem_union, mem_compl_iff, mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      hP, e]
    tauto
  suffices hz : ∀ᵐ z ∂ν, ∀ᵐ ω ∂(lab z), P ω by
    have h1 : ν.bind lab {ω | P ω}ᶜ = 0 := by
      rw [Measure.bind_apply hPm.compl hL.meas.aemeasurable]
      exact (lintegral_congr_ae (hz.mono fun z h => ae_iff.1 h)).trans lintegral_zero
    rw [← hL.bind] at h1
    exact ae_iff.2 h1
  filter_upwards [hlab.2, ae_of_ae_map hlab.1.aemeasurable hPc,
    ae_ae_of_bind ν lab hL.meas hL.bind hF, ae_ae_of_bind ν lab hL.meas hL.bind hc, hL.atom] with
    z h1 h2 h3 h4 h5
  by_cases hzS : lab z ∈ S
  swap
  · filter_upwards [h5] with x hx hxS
    exact absurd (hx ▸ hxS) hzS
  have hs := hS _ hzS
  have := h1.1
  obtain ⟨hQ, hpr⟩ := h2 hs
  have hsup : ∀ᵐ x ∂(lab z), x ∈ μ.support := h3.mono fun x hx => hx.good.2
  have hpt := ae_sec_of_ae_lift (lab z) hsup h4 hpr
  filter_upwards [hpt, h3, h5] with ω h6 h7 h8 _
  have hl0 : lab (I.G.pr (I.G.sec ω)) = lab z := by rw [I.G.pr_sec ω h7.good.2, h8]
  have h9 := h7.label hℓ hℓn hs hQ h6.1 (DmL Pc.D lq hlq Bq (lab z))
  rw [mixAt_of_lab lab _ hl0]
  simp only [planeAt, hl0]
  exact h9

end Label

/-! ## 4. The truncations cost little mass, for the one law `ν` -/

/-- a finite measurable function is bounded off small mass -/
lemma exists_bound_mass {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, ν {ω | (n : ℝ) < f ω} ≤ ε := by
  have hanti : Antitone fun n : ℕ => {ω | (n : ℝ) < f ω} := fun a b hab ω hω => by
    have h1 : (b : ℝ) < f ω := hω
    exact lt_of_le_of_lt (Nat.cast_le.2 hab) h1
  have h0 : ⋂ n : ℕ, {ω | (n : ℝ) < f ω} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (f ω)
    exact absurd (mem_iInter.1 hω n) (not_lt.2 hn)
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun n : ℕ => (measurableSet_lt measurable_const hf).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0, measure_empty] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  exact ⟨n, hn.le⟩

section Cut

variable {s ℓ : ℕ} (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

open Sat9Mix StageDiscV7 StageMixedV6 DiscreteAssembly in
/-- **The truncations of tex 4140–4142 lose arbitrarily little mass** ("At terminal hits truncate
`v̂_Y` above, and its absolute quotient norm away from zero.  These bounds lose arbitrarily little
mass"), for the one law `ν`: no visit enters.  Hypotheses as in `ae_pair_stage`. -/
theorem exists_termCut_mass {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (hℓn : ℓ < (I.G.V.N - 2) / 2)
    (hFl : ∀ k hk, Measurable (Fl k hk)) {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) (hL : StratumDisc2.LabelData ν lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.r - s) → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hS : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hF : ∀ᵐ ω ∂ν, FlagT I FI Fl hl ω)
    (hc : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Cf Cv : ℝ, 0 ≤ Cf ∧ 0 ≤ Cv ∧ ν {ω | lab ω ∈ S ∧
      ¬ TermCut I FI Fl hl hd lab Pc.D (DmL Pc.D lq hlq Bq) ω Cf Cv} ≤ ε := by
  have hae := ae_pair_stage I FI Fl Kc Γm Γp hl hℓ hℓn hFl ν hlab hL Pc hPc lq hlq Bq hSm hS hF hc
  have hpair : ∀ ω v, omCLM (omK I.G hd) (toEn I.G hd v) (absIn I.G hd (termQ I FI Fl hl ω)) =
      pairT I FI Fl hl ω v := fun ω v => by
    rw [form_absIn, absOut, LinearEquiv.symm_apply_apply, pairT]
  have hmU : Measurable fun ω => mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) :=
    (measurable_mixAt Pc lq hlq Bq hL.meas).comp I.G.sec_meas
  have hn1 : Measurable fun ω => ‖absIn I.G hd (termQ I FI Fl hl ω)‖ :=
    ((LinearMap.continuous_of_finiteDimensional (absIn I.G hd)).norm.measurable).comp
      (measurable_termQ I FI Fl hl hFl)
  have hn2 : Measurable fun ω =>
      ‖toEn I.G hd (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω))‖ :=
    ((LinearMap.continuous_of_finiteDimensional
      (toEn I.G hd).toLinearMap).norm.measurable).comp hmU
  obtain ⟨n, hn⟩ := exists_bound_mass ν ((hn1.div (continuous_abs.measurable.comp
    (measurable_pairT I FI Fl hl hFl hmU))).max hn2) hε
  refine ⟨n, n, Nat.cast_nonneg _, Nat.cast_nonneg _, (measure_mono_ae ?_).trans hn⟩
  filter_upwards [hae, hF] with ω h1 h2 hω
  obtain ⟨hωS, hcut⟩ := hω
  obtain ⟨h3, h4⟩ := h1 hωS
  by_contra hle
  have hle' : max (‖absIn I.G hd (termQ I FI Fl hl ω)‖ /
      |pairT I FI Fl hl ω (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω))|)
      ‖toEn I.G hd (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω))‖ ≤ n := not_lt.1 hle
  refine hcut ⟨h2.good, fun u => (hpair ω _).trans (h3 u), ?_, (le_max_right _ _).trans hle'⟩
  rw [hpair]
  exact (div_le_iff₀ (abs_pos.2 h4)).1 ((le_max_left _ _).trans hle')

open Sat9Mix StageDiscV7 StageMixedV6 DiscreteAssembly in
/-- **the truncations in the quotient by `W + K`**: "its absolute quotient norm away from zero" (tex
4141), from the pairing with the representative of `F_Y/G_Y` -/
theorem termPin_of_cut {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {ω : unitAreaLocus A}
    {Cf Cv : ℝ} (hCf : 0 ≤ Cf) (h : TermCut I FI Fl hl hd lab Dl Dq ω Cf Cv)
    (h0 : pairT I FI Fl hl ω (mixAt lab Dl Dq (I.G.sec ω)) ≠ 0) :
    AlphaPin lab Dl Dq (I.G.sec ω) (mixAt lab Dl Dq (I.G.sec ω)) 1
      (max Cv (Cf * ‖omCLM (omK I.G hd)‖)) := by
  have hpair : ∀ v, omCLM (omK I.G hd) (toEn I.G hd v) (absIn I.G hd (termQ I FI Fl hl ω)) =
      pairT I FI Fl hl ω v := fun v => by
    rw [form_absIn, absOut, LinearEquiv.symm_apply_apply, pairT]
  have hnm : ∀ v, ‖toEn I.G hd v‖ = eucl v := fun v => by
    rw [toEn_apply, ← eucl_eq_norm, eucl_rowCast7]
  set q := absIn I.G hd (termQ I FI Fl hl ω) with hq
  have hq0 : 0 < ‖q‖ := by
    refine norm_pos_iff.2 fun e => h0 ?_
    rw [← hpair, e, map_zero]
  refine ⟨one_ne_zero, ⟨0, I.G.V.K.zero_mem, 0, ?_⟩, ?_, fun k hk u => ?_⟩
  · rw [one_smul, Matrix.mulVec_zero]
  · rw [← hnm]; exact h.up.trans (le_max_left _ _)
  · set v := mixAt lab Dl Dq (I.G.sec ω) + (k + planeAt lab Dl (I.G.sec ω) *ᵥ u) with hv
    have h1 : pairT I FI Fl hl ω v = pairT I FI Fl hl ω (mixAt lab Dl Dq (I.G.sec ω)) := by
      rw [hv, pairT_add, pairT_add, pairT_K I FI Fl hl ω hk, ← hpair (planeAt _ _ _ *ᵥ u), h.perp u,
        add_zero, add_zero]
    have h2 := h.low
    rw [hpair, ← h1, ← hpair] at h2
    have h3 := (omCLM (omK I.G hd)).le_opNorm₂ (toEn I.G hd v) q
    rw [Real.norm_eq_abs, hnm] at h3
    have h4 : 1 * ‖q‖ ≤ (Cf * ‖omCLM (omK I.G hd)‖ * eucl v) * ‖q‖ := by
      rw [one_mul]
      exact (h2.trans (mul_le_mul_of_nonneg_left h3 hCf)).trans (le_of_eq (by ring))
    exact (le_of_mul_le_mul_right h4 hq0).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (eucl_nonneg _))

/-- **The field `hterm` of the mixed builder costs arbitrarily little mass, for the one law `ν`**
(tex 4140–4142: "These bounds lose arbitrarily little mass").  Hypotheses as in
`exists_termCut_mass` -/
theorem exists_termPin_mass {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1 + 1)) (hℓn : ℓ < (I.G.V.N - 2) / 2)
    (hFl : ∀ k hk, Measurable (Fl k hk)) {K : DiscreteAssembly.DiscreteConstants}
    (hd : K.d = I.G.V.dV)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : IsLabelling ν lab) (hL : StratumDisc2.LabelData ν lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp ν lab s ℓ Pc.D)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.r - s) → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hS : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hF : ∀ᵐ ω ∂ν, FlagT I FI Fl hl ω)
    (hc : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ, ν {ω | lab ω ∈ S ∧ ¬ AlphaPin lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)
      (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) 1 C} ≤ ε := by
  obtain ⟨Cf, Cv, hCf, -, hm⟩ := exists_termCut_mass I FI Fl Kc Γm Γp hl hℓ hℓn hFl hd ν hlab hL Pc
    hPc lq hlq Bq hSm hS hF hc hε
  refine ⟨max Cv (Cf * ‖Sat9Mix.omCLM (StageDiscV7.omK I.G hd)‖), (measure_mono_ae ?_).trans hm⟩
  filter_upwards [ae_pair_stage I FI Fl Kc Γm Γp hl hℓ hℓn hFl ν hlab hL Pc hPc lq hlq Bq hSm hS hF
    hc] with ω h1 hω
  exact ⟨hω.1, fun hcut => hω.2 (termPin_of_cut I FI Fl hl hd hCf hcut (h1 hω.1).2)⟩

end Cut

/-! ## 5. The flag facts hold almost surely -/

/-- **`FlagT` at almost every point** (Proposition 5.3 (i), (iii), tex 1698–1731): from the
canonical flag -/
theorem ae_flagT [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFl : I.IsCanonFlag FI ν Fl) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2) :
    ∀ᵐ ω ∂ν, FlagT I FI Fl hl ω := by
  have hBG := I.ae_baseGood hg hκ x₀ FI ν hgoodν Fl hFl
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := flat_heights hg hκ x₀ I FI ν hgoodν hU hheight
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hl1 : l + 1 ≤ I.G.V.N - 2 := Nat.le_of_succ_le hl
  have hnest := ae_nested_stratum FI (l + 1) (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hl Cb hCb (ν.map (τB FI)) hρ hHB (hm _ hl1) (hπ _ hl1) (hun _ hl1)
    (hm _ hl) (hπ _ hl) (hun _ hl)
  have hperp : ∀ (k : ℕ) (hk : k ≤ I.G.V.N - 2), ∀ᵐ t ∂(ν.map (τB FI)),
      perpB FI k (Fl k hk t) = Fl (I.G.V.N - 2 - k) (Nat.sub_le _ _) t := fun k hk =>
    ae_perpB_eq FI k (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
      ⟨∅, Or.inl rfl⟩ hk (ν.map (τB FI)) (hm _ hk) (hπ _ hk) (hFU _ hk)
      (hm _ (Nat.sub_le _ _)) (hπ _ (Nat.sub_le _ _)) (hun _ (Nat.sub_le _ _))
  have hτ := (measurable_τB FI).aemeasurable (μ := ν)
  filter_upwards [hBG, ae_of_ae_map hτ hnest, ae_of_ae_map hτ (hperp _ hl),
    ae_of_ae_map hτ (hperp _ hl1)] with ω h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h3, h4, h2⟩

end Sat13Mix
end RationalBilliards
