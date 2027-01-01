/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.RestrictionRegularPoints
import RationalBilliards.Sec09_Counting.FineCells

/-!
# The keys and the cells of the messages of the relative stage

Definition 9.1(c) (tex 3600–3610) for the relative stage: messages are cells of the source plane at
the mesh `c e^{-j}` ("in the same cell of `D` of side `cd`, with no random depth", tex 4783–4784)
with a remainder of boundedly many values. Planes with close projector entries are close
(`distTo_le_of_projCoord`); the counts for the gaps and the first visit (tex 3924–3947, 4927–4936).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat13Rel

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 ChartRestStage Sat7Rel Sat11Com

section Proj

variable {d : ℕ}

/-- **planes with close projectors are close**: if the entries of the orthogonal projectors differ
by
at most `s`, every vector of `F` has distance at most `d² s ‖v‖` to `E` -/
theorem distTo_le_of_projCoord {E F : Submodule ℝ (Fin d → ℝ)} {s : ℝ}
    (h : ∀ i, |projCoord rfl E i - projCoord rfl F i| ≤ s) :
    ∀ v ∈ F, distTo E v ≤ (d * d * s) * eucl v := by
  intro v hv
  set PE := (E.map (toE d).toLinearMap).starProjection with hPE
  set PF := (F.map (toE d).toLinearMap).starProjection with hPF
  set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v with hx
  have h1 : PF x = x := Submodule.starProjection_eq_self_iff.2 ⟨v, hv, rfl⟩
  obtain ⟨e, he, hee⟩ := (E.map (toE d).toLinearMap).starProjection_apply_mem x
  have h2 : distTo E v ≤ ‖x - PE x‖ := by
    refine (distTo_le E v he).trans (le_of_eq ?_)
    rw [eucl_eq_norm, WithLp.toLp_sub]
    exact congrArg (fun y => ‖x - y‖) hee
  have h3 : ∀ r c : Fin d, |(PE (EuclideanSpace.single c 1)) r -
      (PF (EuclideanSpace.single c 1)) r| ≤ s := fun r c => by
    have h4 := h (finProdFinEquiv (r, c))
    simpa [projCoord, hPE, hPF] using h4
  have hxs : x = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := by
    ext r
    simp [hx, Finset.sum_apply, Pi.single_apply]
  have h5 : ∀ r : Fin d, |(PF x - PE x) r| ≤ d * s * eucl v := fun r => by
    have e1 : (PF x - PE x) r = ∑ c, v c * ((PF (EuclideanSpace.single c 1)) r -
        (PE (EuclideanSpace.single c 1)) r) := by
      conv_lhs => rw [hxs]
      simp [map_sum, map_smul, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
    rw [e1]
    calc _ ≤ ∑ c, |v c * ((PF (EuclideanSpace.single c 1)) r -
          (PE (EuclideanSpace.single c 1)) r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c : Fin d, eucl v * s := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (by rw [abs_sub_comm]; exact h3 r c) (abs_nonneg _) (eucl_nonneg v)
          rw [eucl_eq_norm]
          exact PiLp.norm_apply_le x c
      _ = _ := by simp; ring
  have h6 : ‖PF x - PE x‖ ≤ ∑ r, |(PF x - PE x) r| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp_rw [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  calc distTo E v ≤ ‖x - PE x‖ := h2
    _ = ‖PF x - PE x‖ := by rw [h1]
    _ ≤ ∑ r, |(PF x - PE x) r| := h6
    _ ≤ ∑ _r : Fin d, d * s * eucl v := Finset.sum_le_sum fun r _ => h5 r
    _ = _ := by simp; ring

/-- the entries of an orthogonal projector are bounded by one -/
theorem abs_projCoord_le (Pl : Submodule ℝ (Fin d → ℝ)) (i : Fin (d * d)) :
    |projCoord rfl Pl i| ≤ 1 := by
  unfold projCoord
  simp only
  refine (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ _).trans ?_)
  refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
  simp

/-- the middle of the cell of a number is within the side of the number -/
lemma abs_mid_sub_le {M : ℝ} (hM : 0 < M) (x : ℝ) : |((⌊x / M⌋ : ℝ) + 1 / 2) * M - x| ≤ M := by
  have h1 := Int.floor_le (x / M)
  have h2 := Int.lt_floor_add_one (x / M)
  rw [le_div_iff₀ hM] at h1
  rw [div_lt_iff₀ hM] at h2
  rw [abs_le]
  constructor <;> nlinarith

end Proj

/-! ## The cells of the messages -/

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- the side of the cells at the visit `j`: "of side `cd`", `d = e^{-j}` (tex 4783) -/
noncomputable def side (c : ℝ) (j : ℕ) : ℝ := c * Real.exp (-(j : ℝ))

lemma side_pos {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 < side c j := mul_pos hc (Real.exp_pos _)

/-- **A reading of the messages of a skeleton** (D; Definition 9.1(c), tex 3600–3612, 4783–4784):
the
remainder, with at most `Nr` values at a visit (patches, coarse first-row cell), the visit, and the
cell of the plane `E` of the source at the side `c e^{-j}`; they determine the messages that occur
-/
structure MsgCells (S : Skeleton K p₀) (E : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) (c : ℝ)
    (Nr : ℕ) where
  hc : 0 < c
  α : Type
  rm : S.Msg → α
  hrm : ∀ N j, ∃ F : Finset α, F.card ≤ Nr ∧ ∀ ω ∈ S.Ret N j, rm (S.msg N j ω) ∈ F
  vis : S.Msg → ℕ
  hvis : ∀ N j, ∀ ω ∈ S.Ret N j, vis (S.msg N j ω) = j
  cl : S.Msg → Fin (K.d * K.d) → ℤ
  hcl : ∀ N j, ∀ ω ∈ S.Ret N j,
    cl (S.msg N j ω) = cellZ (side c j) (projCoord rfl (E N j ω))
  hinj : ∀ N N' j j', ∀ ω ∈ S.Ret N j, ∀ ω' ∈ S.Ret N' j',
    rm (S.msg N j ω) = rm (S.msg N' j' ω') → vis (S.msg N j ω) = vis (S.msg N' j' ω') →
    cl (S.msg N j ω) = cl (S.msg N' j' ω') → S.msg N j ω = S.msg N' j' ω'

namespace MsgCells

variable {S : Skeleton K p₀} {E : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {c : ℝ} {Nr : ℕ}
  (R : MsgCells S E c Nr)

/-- the message occurs at a retained visit -/
def Occ (S : Skeleton K p₀) (m : S.Msg) : Prop := ∃ N j, ∃ ω ∈ S.Ret N j, S.msg N j ω = m

open Classical in
/-- **the key of a message**: the remainder and the visit -/
noncomputable def key (m : S.Msg) : (R.α × ℕ) ⊕ S.Msg :=
  if Occ S m then Sum.inl (R.rm m, R.vis m) else Sum.inr m

/-- **the width of a key**: the mesh of the visit that it names -/
noncomputable def wid : (R.α × ℕ) ⊕ S.Msg → ℝ := Sum.elim (fun q => side c q.2) fun _ => 1

/-- **the coordinates of a message**: the middle of the cell of the plane -/
noncomputable def z (m : S.Msg) (i : Fin (K.d * K.d)) : ℝ :=
  ((R.cl m i : ℝ) + 1 / 2) * R.wid (R.key m)

lemma wid_pos (k : (R.α × ℕ) ⊕ S.Msg) : 0 < R.wid k := by
  rcases k with q | q
  · exact side_pos R.hc _
  · exact one_pos

lemma key_msg {N j : ℕ} {ω : S.X} (h : ω ∈ S.Ret N j) :
    R.key (S.msg N j ω) = Sum.inl (R.rm (S.msg N j ω), j) := by
  rw [key, ite_eq_left ⟨N, j, ω, h, rfl⟩, R.hvis N j ω h]

lemma wid_msg {N j : ℕ} {ω : S.X} (h : ω ∈ S.Ret N j) :
    R.wid (R.key (S.msg N j ω)) = side c j := by
  rw [R.key_msg h]; rfl

lemma bin_z (m : S.Msg) : bin (R.wid (R.key m)) (R.z m) = R.cl m := by
  funext i
  have h := R.wid_pos (R.key m)
  rw [bin, z, mul_div_assoc, div_self h.ne', mul_one]
  exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩

/-- the coordinates of a retained message are those of the plane up to the mesh -/
theorem abs_z_sub_le {N j : ℕ} {ω : S.X} (h : ω ∈ S.Ret N j) (i : Fin (K.d * K.d)) :
    |R.z (S.msg N j ω) i - projCoord rfl (E N j ω) i| ≤ side c j := by
  rw [z, R.wid_msg h, R.hcl N j ω h]
  exact abs_mid_sub_le (side_pos R.hc j) _

/-- **the messages are determined by the key and the cells** -/
theorem code (m m' : S.Msg) (h : R.key m = R.key m')
    (h' : bin (R.wid (R.key m)) (R.z m) = bin (R.wid (R.key m')) (R.z m')) : m = m' := by
  rw [R.bin_z, R.bin_z] at h'
  by_cases h1 : Occ S m <;> by_cases h2 : Occ S m'
  · rw [key, key, ite_eq_left h1, ite_eq_left h2] at h
    obtain ⟨N, j, ω, hω, rfl⟩ := h1
    obtain ⟨N', j', ω', hω', rfl⟩ := h2
    have h3 := Prod.ext_iff.1 (Sum.inl_injective h)
    exact R.hinj N N' j j' ω hω ω' hω' h3.1 h3.2 h'
  · rw [key, key, ite_eq_left h1, ite_eq_right h2] at h
    exact absurd h (by simp)
  · rw [key, key, ite_eq_right h1, ite_eq_left h2] at h
    exact absurd h (by simp)
  · rw [key, key, ite_eq_right h1, ite_eq_right h2] at h
    exact Sum.inr_injective h

open Classical in
/-- **the number of keys at one visit** (tex 4935–4936), one number for all visits -/
theorem card_key_le (N j : ℕ) (T : Finset S.X) (hT : ∀ ω ∈ T, ω ∈ S.Ret N j) :
    ((T.image fun ω => R.key (S.msg N j ω)).card : ℝ) ≤ Nr := by
  obtain ⟨F, hF, hF'⟩ := R.hrm N j
  have h : (T.image fun ω => R.key (S.msg N j ω)) ⊆ F.image fun a => Sum.inl (a, j) := by
    intro k hk
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hk
    rw [R.key_msg (hT ω hω)]
    exact Finset.mem_image_of_mem _ (hF' ω (hT ω hω))
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_image_le.trans hF)

/-- the radius of the occupied successor cells over a gap, in units `e^{4l}` -/
noncomputable def Rgap (K : DiscreteConstants) : ℝ := 2 + 4 * K.C ^ 2 * (K.d * K.d)

lemma Rgap_nonneg (K : DiscreteConstants) : 0 ≤ Rgap K := by
  unfold Rgap; positivity

/-- **The successor cells over a gap** (tex 3924–3937, "The same estimate works for the single mesh
`cd` in Section 11"): sources with one message and one block matrix have the cells of their next
planes
within `R_g e^{4l}` meshes -/
theorem near_gap (hN : GridNorm S K.C) {D : ℕ}
    (hD : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (E N j ω) = D)
    (hE : ∀ N j l ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + l) →
      E N (j + l) ω = (E N j ω).map (S.A (S.out N j (j + l) ω)).mulVecLin)
    {N j l : ℕ} {ω ω' : S.X} (h1 : ω ∈ S.Ret N j ∩ S.Ret N (j + l))
    (h1' : ω' ∈ S.Ret N j ∩ S.Ret N (j + l)) (hm : S.msg N j ω = S.msg N j ω')
    (hA : S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω')) (i : Fin (K.d * K.d)) :
    |R.z (S.msg N (j + l) ω) i - R.z (S.msg N (j + l) ω') i| ≤
      Rgap K * Real.exp (4 * l) * side c (j + l) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs := side_pos R.hc j
  have hs' := side_pos R.hc (j + l)
  obtain ⟨hup, hlow⟩ := Sat12Disc.eucl_of_norm (K := K) (hN N j l ω h1.1 h1.2)
  have hcell : cellZ (side c j) (projCoord rfl (E N j ω)) =
      cellZ (side c j) (projCoord rfl (E N j ω')) := by
    rw [← R.hcl N j ω h1.1, ← R.hcl N j ω' h1'.1, hm]
  have hclose := Sat12Disc.abs_sub_le_of_cellZ hs hcell
  have hgap := distTo_le_of_projCoord (E := E N j ω) (F := E N j ω') hclose
  have hrat : side c j = Real.exp l * side c (j + l) := by
    unfold side; push_cast
    rw [show -(j : ℝ) = l + -((j : ℝ) + l) by ring, Real.exp_add]; ring
  have key := Sat12Disc.cells_near (i := i) (E := E N j ω) (E₀ := E N j ω')
    (B := S.A (S.out N j (j + l) ω)) (b := K.C * Real.exp l) (δ := K.d * K.d * side c j)
    (M := side c (j + l)) (ρ := 4 * K.C ^ 2 * (K.d * K.d) * Real.exp (4 * l))
    (x := R.cl (S.msg N (j + l) ω) i + 1 / 2) (y := R.cl (S.msg N (j + l) ω') i + 1 / 2)
    (mul_nonneg K.hC (Real.exp_pos _).le) (by positivity) hs' hup hlow
    ((hD N j ω h1.1).trans (hD N j ω' h1'.1).symm) hgap
    (by rw [← hE N j l ω h1.1 h1.2, R.hcl N (j + l) ω h1.2]; exact abs_mid_sub_le hs' _)
    (by rw [hA, ← hE N j l ω' h1'.1 h1'.2, R.hcl N (j + l) ω' h1'.2]
        exact abs_mid_sub_le hs' _)
    (by
      have e : Real.exp (l : ℝ) ^ 2 * Real.exp l ≤ Real.exp (4 * l) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
      calc 4 * ((K.C * Real.exp l) ^ 2 * (K.d * K.d * side c j))
          = 4 * K.C ^ 2 * (K.d * K.d) * (Real.exp (l : ℝ) ^ 2 * Real.exp l) * side c (j + l) := by
            rw [hrat]; ring
        _ ≤ _ := by gcongr)
  rw [z, z, R.wid_msg h1.2, R.wid_msg h1'.2, ← sub_mul, abs_mul, abs_of_pos hs']
  refine mul_le_mul_of_nonneg_right (key.trans ?_) hs'.le
  unfold Rgap
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity))) le_rfl

/-- the constant of the number of messages at a visit -/
noncomputable def Cmsg (K : DiscreteConstants) (c : ℝ) (Nr : ℕ) : ℝ :=
  Nr * (2 / c + 3) ^ (K.d * K.d)

include R in
open Classical in
/-- **the number of messages at a visit** (tex 3943–3947: "send the initial cells outright") -/
theorem card_msg_le (N j : ℕ) (T : Finset S.X) (hT : ∀ ω ∈ T, ω ∈ S.Ret N j) :
    ((T.image fun ω => S.msg N j ω).card : ℝ) ≤
      Cmsg K c Nr * Real.exp ((K.d * K.d : ℕ) * j) := by
  obtain ⟨F, hF, hF'⟩ := R.hrm N j
  have hs := side_pos R.hc j
  set M := side c j with hM
  set Q : Finset (Fin (K.d * K.d) → ℤ) := Fintype.piFinset fun _ => Finset.Icc ⌊-1 / M⌋ ⌊1 / M⌋
    with hQ
  have h1 : (T.image fun ω => S.msg N j ω).card ≤ (F ×ˢ Q).card := by
    refine Finset.card_le_card_of_injOn (fun m => (R.rm m, R.cl m)) ?_ ?_
    · intro m hm
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hm
      refine Finset.mem_product.2 ⟨hF' ω (hT ω hω), Fintype.mem_piFinset.2 fun i => ?_⟩
      have h3 := abs_le.1 (abs_projCoord_le (E N j ω) i)
      show R.cl (S.msg N j ω) i ∈ _
      rw [R.hcl N j ω (hT ω hω)]
      exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h3.1 hs.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right h3.2 hs.le)⟩
    · intro m hm m' hm' he
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.1 hm'
      have he' := Prod.ext_iff.1 he
      exact R.hinj N N j j ω (hT ω hω) ω' (hT ω' hω') he'.1
        ((R.hvis N j ω (hT ω hω)).trans (R.hvis N j ω' (hT ω' hω')).symm) he'.2
  have h2 : ((Finset.Icc ⌊-1 / M⌋ ⌊1 / M⌋).card : ℝ) ≤ (2 / c + 3) * Real.exp j := by
    rw [Int.card_Icc]
    have h3 : (⌊-1 / M⌋ : ℝ) > -1 / M - 1 := Int.sub_one_lt_floor _
    have h4 : (⌊1 / M⌋ : ℝ) ≤ 1 / M := Int.floor_le _
    have h5 : -1 / M ≤ 1 / M := div_le_div_of_nonneg_right (by norm_num) hs.le
    have h6 : ((⌊1 / M⌋ + 1 - ⌊-1 / M⌋).toNat : ℝ) = (⌊1 / M⌋ : ℝ) + 1 - ⌊-1 / M⌋ := by
      have : ((⌊1 / M⌋ + 1 - ⌊-1 / M⌋).toNat : ℤ) = ⌊1 / M⌋ + 1 - ⌊-1 / M⌋ :=
        Int.toNat_of_nonneg (by linarith [Int.floor_le_floor h5])
      exact_mod_cast this
    have h7 : 1 / M = Real.exp j / c := by
      rw [hM, side, Real.exp_neg]
      field_simp
    have h8 : (1 : ℝ) ≤ Real.exp j := Real.one_le_exp (Nat.cast_nonneg j)
    rw [h6]
    have h9 : -1 / M = -(1 / M) := by ring
    rw [h9, h7] at h3 ⊢
    rw [h7] at h4
    have h10 : (2 / c + 3) * Real.exp j = 2 * (Real.exp j / c) + 3 * Real.exp j := by ring
    rw [h10]
    linarith
  have h3 : (Q.card : ℝ) ≤ ((2 / c + 3) * Real.exp j) ^ (K.d * K.d) := by
    rw [hQ, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have hc := R.hc
  calc ((T.image fun ω => S.msg N j ω).card : ℝ) ≤ F.card * Q.card := by
        have := h1; rw [Finset.card_product] at this; exact_mod_cast this
    _ ≤ Nr * ((2 / c + 3) * Real.exp j) ^ (K.d * K.d) := by
        gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, Cmsg]; ring

/-- the rate of the initial objects -/
def Brate (K : DiscreteConstants) : ℝ := 2 * K.d + (K.d * K.d : ℕ)

include R in
open Classical in
/-- **the number of the objects at a first visit** (tex 3943–3947) from the number of first
matrices -/
theorem card_init_le {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hO : ∀ o o' : S.O, S.mat o = S.mat o' → S.msgOf o = S.msgOf o' → o = o')
    (hmat : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
      ((T.image fun ω => S.mat (S.init N l ω)).card : ℝ) ≤ Cm * Real.exp (2 * K.d * l))
    (N l : ℕ) (T : Finset S.X) (hT : ∀ ω ∈ T, ω ∈ S.Ret N l) :
    ((T.image fun ω => S.init N l ω).card : ℝ) ≤
      (Cm * Cmsg K c Nr) * (1 + l) * Real.exp (Brate K * l) := by
  have hc := R.hc
  have h1 : (T.image fun ω => S.init N l ω).card ≤ ((T.image fun ω => S.mat (S.init N l ω)) ×ˢ
      (T.image fun ω => S.msg N l ω)).card := by
    refine Finset.card_le_card_of_injOn (fun o => (S.mat o, S.msgOf o)) ?_ ?_
    · intro o ho
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 ho
      refine Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hω, ?_⟩
      show S.msgOf (S.init N l ω) ∈ _
      rw [← S.hmsg_init N l ω (hT ω hω)]
      exact Finset.mem_image_of_mem _ hω
    · intro o _ o' _ he
      have he' := Prod.ext_iff.1 he
      exact hO o o' he'.1 he'.2
  rw [Finset.card_product] at h1
  have h2 : (0 : ℝ) ≤ Cmsg K c Nr := by unfold Cmsg; positivity
  calc ((T.image fun ω => S.init N l ω).card : ℝ)
      ≤ ((T.image fun ω => S.mat (S.init N l ω)).card : ℝ) *
          ((T.image fun ω => S.msg N l ω).card : ℝ) := by exact_mod_cast h1
    _ ≤ (Cm * Real.exp (2 * K.d * l)) * (Cmsg K c Nr * Real.exp ((K.d * K.d : ℕ) * l)) :=
        mul_le_mul (hmat N l T hT) (R.card_msg_le N l T hT) (Nat.cast_nonneg _) (by positivity)
    _ = (Cm * Cmsg K c Nr) * 1 * Real.exp (Brate K * l) := by
        rw [Brate, add_mul, Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (Nat.cast_nonneg l)

open Classical in
/-- **The grid of the keys and cells** (`Sat12Rel.KeyGrid`), constructed.  The initial objects are
their own keys (`n_I = 0`): their number, at the linear rate, is all that is used -/
noncomputable def toGrid (h : ℕ) (hN : GridNorm S K.C) {D : ℕ}
    (hD : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (E N j ω) = D)
    (hE : ∀ N j l ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + l) →
      E N (j + l) ω = (E N j ω).map (S.A (S.out N j (j + l) ω)).mulVecLin)
    {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hO : ∀ o o' : S.O, S.mat o = S.mat o' → S.msgOf o = S.msgOf o' → o = o')
    (hmat : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
      ((T.image fun ω => S.mat (S.init N l ω)).card : ℝ) ≤ Cm * Real.exp (2 * K.d * l)) :
    Sat12Rel.KeyGrid S h where
  n := K.d * K.d
  α := (R.α × ℕ) ⊕ S.Msg
  key := R.key
  z := R.z
  r := R.wid
  hr := R.wid_pos
  hmsg_code := R.code
  Cp := Nr
  hkc := fun N j T hT => by convert R.card_key_le N j T hT
  Rg := Rgap K
  hRg := Rgap_nonneg K
  hnear_gap := fun N j l T _ hT hm hA k => by
    by_cases h0 : ∃ ω₀ ∈ T, R.key (S.msgOf (S.out N j (j + l) ω₀)) = k
    · obtain ⟨ω₀, h1, rfl⟩ := h0
      refine ⟨R.z (S.msgOf (S.out N j (j + l) ω₀)), fun ω hω _ i => ?_⟩
      rw [← S.hmsg_out N j (j + l) ω (hT ω hω), ← S.hmsg_out N j (j + l) ω₀ (hT ω₀ h1),
        R.wid_msg (hT ω₀ h1).2]
      exact R.near_gap hN hD hE (hT ω hω) (hT ω₀ h1) (hm ω hω ω₀ h1) (hA ω hω ω₀ h1) i
    · exact ⟨0, fun ω hω hk => absurd ⟨ω, hω, hk⟩ h0⟩
  β := S.O
  nI := 0
  keyI := fun o => o
  zt := fun _ => 0
  cr := 1
  hcr := one_pos
  hinit_code := fun _ _ _ h _ => h
  Cst := Cm * Cmsg K c Nr
  Bk := Brate K
  hkeyI := fun N l T hT => by convert R.card_init_le hCm hO hmat N l T hT
  ctrI := 0
  Rt := 0
  hRt := le_rfl
  hbox := fun _ _ _ _ i => i.elim0

end MsgCells

/-- **The keys and the cells of the messages of a skeleton** (what `NearGrid` and `KeyGrid` ask):
the grid of the keys exists, with at most `Nk` keys at a visit, and the coordinates of a next
message
are those of the next plane `A E` up to its width, which is `c e^{-(j+h)}` -/
def KeysOk (S : Skeleton K p₀) (h : ℕ) (c : ℝ) (Nk : ℕ)
    (E : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) : Prop :=
  ∃ (Kg : Sat12Rel.KeyGrid S h) (hn : Kg.n = K.d * K.d), Kg.Cp = Nk ∧ Kg.Rg = MsgCells.Rgap K ∧
    Kg.Bk = MsgCells.Brate K ∧ Kg.nI = 0 ∧
    ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) →
      (∀ i, |Kg.z (S.msgOf (S.out N j (j + h) ω)) i -
        projCoord hn ((E N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤
          Kg.r (Kg.key (S.msgOf (S.out N j (j + h) ω)))) ∧
      Kg.r (Kg.key (S.msgOf (S.out N j (j + h) ω))) = side c (j + h)

open Classical in
/-- **the keys and the cells of a skeleton read by `MsgCells`** -/
theorem MsgCells.keysOk {S : Skeleton K p₀} {E : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {c : ℝ}
    {Nr : ℕ} (R : MsgCells S E c Nr) (h : ℕ) (hN : GridNorm S K.C) {D : ℕ}
    (hD : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (E N j ω) = D)
    (hE : ∀ N j l ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + l) →
      E N (j + l) ω = (E N j ω).map (S.A (S.out N j (j + l) ω)).mulVecLin)
    {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hO : ∀ o o' : S.O, S.mat o = S.mat o' → S.msgOf o = S.msgOf o' → o = o')
    (hmat : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
      ((T.image fun ω => S.mat (S.init N l ω)).card : ℝ) ≤ Cm * Real.exp (2 * K.d * l)) :
    KeysOk S h c Nr E := by
  refine ⟨R.toGrid h hN hD hE hCm hO hmat, rfl, rfl, rfl, rfl, rfl, fun N j ω hω => ?_⟩
  have h1 := R.wid_msg hω.2
  rw [← S.hmsg_out N j (j + h) ω hω]
  refine ⟨fun i => ?_, h1⟩
  rw [← hE N j h ω hω.1 hω.2]
  exact (R.abs_z_sub_le hω.2 i).trans_eq h1.symm

/-- the radius of the next cells of one matrix, in next meshes (tex 4927–4934): the constant of
`NearGrid.hRn` at `C_nx = 1` -/
noncomputable def Rnear (K : DiscreteConstants) (Cx Cy Cz : ℝ) : ℝ :=
  4 * (2 * (Cy * 1 * (Cz + K.C * Cx) + Cy * K.C * Cx * 1 + K.C ^ 2 * 1))

lemma Rnear_nonneg (K : DiscreteConstants) {Cx Cy Cz : ℝ} (hx : 0 ≤ Cx) (hy : 0 ≤ Cy)
    (hz : 0 ≤ Cz) : 0 ≤ Rnear K Cx Cy Cz := by
  have := K.hC
  unfold Rnear; positivity

end Sat13Rel
end RationalBilliards
