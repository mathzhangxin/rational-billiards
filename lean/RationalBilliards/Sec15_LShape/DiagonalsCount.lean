/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.MiddleCircleOfDiagonal
import RationalBilliards.Sec15_LShape.CylinderDiagonalReduction

/-!
# Lemma 15.2, second equality

The billiard families off the axes of the L-shaped table correspond one-to-one to the generalized
diagonals off the axes between two different convex corners, the family being twice as long as the
diagonal (tex 5679–5688). `IsM F x`: the diagonal `x` is half of a middle circle over the family
`F`; every family has exactly one, and every diagonal belongs to exactly one family. `lDiagInputs`:
Lemma 15.2 for every table; `diagPersist`: finitely many diagonals persist under a small change of
the table.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem
namespace Dims

variable {D : Dims} {v : ℂ}

/-! ### Periods under shifts and sign changes -/

lemma least_shift {ι : Type*} {c : ℝ → State ι} {L : ℝ} (hL : IsLeast {L | IsPer c L} L) {t : ℝ}
    (ht : 0 ≤ t) : IsLeast {L | IsPer (fun s => c (t + s)) L} L := by
  refine ⟨hL.1.shift ht, fun M hM => hL.2 ⟨hM.1, fun s hs => ?_⟩⟩
  have hL0 := hL.1.1
  obtain ⟨q, hq⟩ := exists_nat_gt (t / L)
  have h1 : t < q * L := (div_lt_iff₀ hL0).1 hq
  have h2 := hM.2 (s + q * L - t) (by linarith)
  dsimp only at h2
  rw [show t + (s + q * L - t + M) = s + M + q * L by ring,
    show t + (s + q * L - t) = s + q * L by ring, hL.1.nat q hs,
    hL.1.nat q (by linarith [hM.1])] at h2
  exact h2

lemma least_flip {c : ℝ → State (Fin 3)} {L ς₁ ς₂ : ℝ} (hς₁ : ς₁ = 1 ∨ ς₁ = -1)
    (hς₂ : ς₂ = 1 ∨ ς₂ = -1) (hL : IsLeast {L | IsPer c L} L) :
    IsLeast {L | IsPer (fun s => D.flip ς₁ ς₂ (c s)) L} L := by
  have hinv : ∀ A, D.flip ς₁ ς₂ (D.flip ς₁ ς₂ A) = A := fun A => by
    rw [flip_flip]
    have e1 : ς₁ * ς₁ = 1 := by rcases hς₁ with rfl | rfl <;> norm_num
    have e2 : ς₂ * ς₂ = 1 := by rcases hς₂ with rfl | rfl <;> norm_num
    rw [e1, e2, flip_one]
  refine ⟨⟨hL.1.1, fun t ht => by dsimp only; rw [hL.1.2 t ht]⟩, fun M hM => hL.2 ⟨hM.1,
    fun t ht => ?_⟩⟩
  have h1 := congrArg (D.flip ς₁ ς₂) (hM.2 t ht)
  dsimp only at h1
  rwa [hinv, hinv] at h1

/-- (D) **a middle circle**: a periodic trajectory in the direction `v`, of length `L`, from the
regular vertex `i`, half of it ending at the regular vertex `j` -/
structure MC (D : Dims) (v : ℂ) (i j : Fin 5) (L : ℝ) (c : ℝ → State (Fin 3)) : Prop where
  gn : Gn v
  norm : ‖v‖ = 1
  curve : D.surf.IsCurve c
  zero : c 0 = D.wst v i
  least : IsLeast {L | IsPer c L} L
  half : c (L / 2) = D.wst v j

namespace MC

variable {i j : Fin 5} {L : ℝ} {c : ℝ → State (Fin 3)}

lemma vel (h : D.MC v i j L c) {t : ℝ} (ht : 0 ≤ t) : (c t).vel = v :=
  (h.curve.vel_eq D.isTranslationSurface ht).trans (vel_wst h.zero)

lemma mem (h : D.MC v i j L c) {t : ℝ} (ht : 0 ≤ t) (hp : D.surf.Pt (c t)) :
    c t ∈ D.surf.periodicStates :=
  h.curve.mem D.isTranslationSurface.wellFormed h.least.1 ht hp

lemma swap (h : D.MC v i j L c) : D.MC v j i L fun t => c (L / 2 + t) := by
  have hL := h.least.1.1
  refine ⟨h.gn, h.norm, h.curve.shift (half_pos hL).le, by rw [add_zero, h.half],
    least_shift h.least (half_pos hL).le, ?_⟩
  rw [add_halves]
  have := h.least.1.2 0 le_rfl
  rw [zero_add] at this
  rw [this, h.zero]

lemma flip (h : D.MC v i j L c) {ς₁ ς₂ : ℝ} (hς₁ : ς₁ = 1 ∨ ς₁ = -1) (hς₂ : ς₂ = 1 ∨ ς₂ = -1) :
    D.MC ⟨ς₁ * v.re, ς₂ * v.im⟩ i j L fun t => D.flip ς₁ ς₂ (c t) := by
  have e1 : |ς₁ * v.re| = |v.re| := by rcases hς₁ with rfl | rfl <;> simp
  have e2 : |ς₂ * v.im| = |v.im| := by rcases hς₂ with rfl | rfl <;> simp
  have hv := vel_wst h.zero
  refine ⟨gen_of_abs e1 e2 h.gn, ?_, flip_isCurve hς₁ hς₂ h.curve (by rw [hv]; exact h.gn.1)
    (by rw [hv]; exact h.gn.2), ?_, least_flip hς₁ hς₂ h.least, ?_⟩
  · rw [← h.norm, Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    congr 1
    show ς₁ * v.re * (ς₁ * v.re) + ς₂ * v.im * (ς₂ * v.im) = _
    rw [← abs_mul_abs_self (ς₁ * v.re), ← abs_mul_abs_self (ς₂ * v.im), e1, e2, abs_mul_abs_self,
      abs_mul_abs_self]
  · rw [h.zero]; exact flip_ct hς₁ hς₂ h.gn.1 h.gn.2 _ _ _
  · rw [h.half]; exact flip_ct hς₁ hς₂ h.gn.1 h.gn.2 _ _ _

lemma ne (h : D.MC v i j L c) : i ≠ j := ne_half h.curve h.zero h.least h.half

/-- the times at which the circle is at a regular vertex -/
lemma eq_or (h : D.MC v i j L c) {t : ℝ} (ht : 0 ≤ t) {l : Fin 5} (hl : c t = D.wst v l) :
    l = i ∨ l = j := by
  have hL := h.least.1.1
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊t / L⌋₊ := ⟨_, rfl⟩
  have h1 : (n : ℝ) ≤ t / L := by rw [hn]; exact Nat.floor_le (div_nonneg ht hL.le)
  have h2 : t / L < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  have h3 := h.least.1.nat n (sub_nonneg.2 h1)
  rw [sub_add_cancel, hl] at h3
  rcases (sub_nonneg.2 h1).eq_or_lt with h4 | h4
  · rw [← h4, h.zero] at h3
    exact Or.inl (wst_inj h3)
  · have h5 := wst_time h.gn.1 h.gn.2 h.curve h.zero h.least h4 (by linarith) h3.symm
    rw [h5, h.half] at h3
    exact Or.inr (wst_inj h3)

end MC

/-! ### One cylinder has one middle circle -/

/-- the exchange sequence of a cycle -/
lemma cyc_seq (hg : Gn v) (hv : ‖v‖ = 1) {β : State (Fin 3)} {n : ℕ} (hc : D.surf.IsCycle β n)
    (hβ : β.vel = v) : ∃ (p : ℕ → Fin 3 × ℝ) (P : ℕ), D.Seq v p P ∧
      ∀ j, D.surf.orbit β j = some (D.en v (p j).1 (p j).2) := by
  have hS := D.isTranslationSurface
  have hW := hS.wellFormed
  obtain ⟨e, he⟩ := hc.entry
  have hT := he.hitTime_pos hS
  have hu : ‖β.vel‖ = 1 := by rw [hβ]; exact hv
  have h1 : D.surf.OnCycle β (β.fwd (D.surf.hitTime β / 2)) :=
    ⟨β, mem_cyc_self _ β, _, half_pos hT, half_lt_self hT, rfl⟩
  obtain ⟨p, P, y₁, y₂, hn, hper, hp, hb, h2, h3, h4, h5⟩ :=
    exists_exchange hg.1 hg.2 (h1.mem hS hc hu) hβ
  obtain ⟨-, s, hs0, hs, h6⟩ := eq_en_fwd (D := D) hg.1 hg.2 h3 h4
  rw [h5] at hs h6
  obtain ⟨z₁, z₂, g1, g2, g3, g4, g5, g6, g7⟩ := en_spec hg.1 hg.2 (hb 0)
  have h7 : β = D.en v (p 0).1 (p 0).2 := by
    refine fwd_inj_of_boundary (he.not_mem hW) ?_ (half_pos hT) (half_lt_self hT) hs0 hs
      (h2.trans h6)
    rw [g1]
    intro h11
    have h12 := (D.mem_piece v _ z₁ z₂).1 h11
    rw [abs_lt, abs_lt] at h12
    rcases g7 with h10 | h10
    · linarith [h12.1.1]
    · linarith [h12.2.1]
  refine ⟨p, P, ⟨hn, hp, hb, hper⟩, fun j => ?_⟩
  rcases j with _ | j
  · rw [← h7]; rfl
  · rw [h7, g1]
    exact (orbit_en hg.1 hg.2 hp (hb 0) g2 g3 g4 g5 g6 j).2

lemma en_piece (k : Fin 3) (x : ℝ) : (D.en v k x).piece = k := by
  unfold en; split <;> rfl

/-- a cycle through a regular vertex has a leg through it -/
lemma exists_wl (hg : Gn v) {β : State (Fin 3)} {n : ℕ} (hc : D.surf.IsCycle β n)
    {p : ℕ → Fin 3 × ℝ} {P : ℕ} (hp : D.Seq v p P)
    (ho : ∀ j, D.surf.orbit β j = some (D.en v (p j).1 (p j).2)) {i j : Fin 5} {L : ℝ}
    {c : ℝ → State (Fin 3)} (h : D.MC v i j L c) {t : ℝ} (ht : 0 ≤ t)
    (hon : D.surf.OnCycle β (c t)) : ∃ l, p l = D.wl v i := by
  have hS := D.isTranslationSurface
  have hL := h.least.1.1
  obtain ⟨q, hq⟩ := exists_nat_gt (t / L)
  have h1 : t < q * L := (div_lt_iff₀ hL).1 hq
  obtain ⟨γ, ⟨l, hl⟩, s, -, -, h2⟩ := (curve_onCycle hS hc (h.curve.shift ht)
    (by rw [add_zero]; exact hon)).1 (q * L - t) (by linarith)
  have h3 := h.least.1.nat q (le_refl (0 : ℝ))
  rw [zero_add, h.zero] at h3
  rw [add_sub_cancel, h3] at h2
  rw [ho l] at hl
  obtain ⟨y₁, y₂, g1, -, -, -, -, g6, -⟩ := en_spec hg.1 hg.2 (hp.bd l)
  rw [← Option.some.inj hl, g1, ct_fwd] at h2
  obtain ⟨k1, k2, k3⟩ := D.ct_inj h2
  refine ⟨l, Prod.ext k1.symm ?_⟩
  show (p l).2 = |v.re| * D.w₂ i - |v.im| * D.w₁ i
  rw [k2, k3, ← g6]; ring

/-- **two middle circles in the same direction of one cylinder have the same vertices** -/
lemma MC.same {i j i' j' : Fin 5} {L L' : ℝ} {c c' : ℝ → State (Fin 3)} (h : D.MC v i j L c)
    (h' : D.MC v i' j' L' c') {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hs : D.surf.SameFam (c t) (c' t')) : (i' = i ∨ i' = j) ∧ (j' = i ∨ j' = j) := by
  have hS := D.isTranslationSurface
  have hW := hS.wellFormed
  have hg := h.gn
  obtain ⟨hA, hB, he⟩ := hs
  obtain ⟨β, n, hc, hβ, s, hs0, hs, h1⟩ := exists_cycle_of_periodic hS hA
  rw [h.vel ht] at hβ
  have hon : D.surf.OnCycle β (c t) := ⟨β, mem_cyc_self _ β, s, hs0, hs, h1⟩
  have hin : D.surf.InBand β (c t) := by rw [h1]; exact inBand_fwd _ hs0 hs
  have hon' : D.surf.OnCycle β (c' t') := by
    rcases (inBand_of_eqvGen hS hc he).1 hin with ⟨η, h2, h3⟩ | ⟨η, h2, h3⟩
    · have hBd := h2 η right_mem_uIcc
      have hc' := hBd.isCycle hS hc
      have h3 : D.surf.OnCycle (D.surf.slide β η) (c' t') := h3
      obtain ⟨p, P, hp, ho⟩ := cyc_seq hg h.norm hc hβ
      obtain ⟨p', P', hp', ho'⟩ := cyc_seq hg h.norm hc' (hβ : (D.surf.slide β η).vel = v)
      obtain ⟨l, hl⟩ := exists_wl hg hc hp ho h ht hon
      obtain ⟨l', hl'⟩ := exists_wl hg hc' hp' ho' h' ht' h3
      obtain ⟨a, b, hab⟩ := coin hg.1 hg.2 hp hl
      obtain ⟨a', b', hab'⟩ := coin hg.1 hg.2 hp' hl'
      have hpieces : ∀ m, (p' m).1 = (p m).1 := fun m => by
        have h4 := hBd.orbit_slide hS hc m _ (ho m)
        rw [ho' m] at h4
        have h5 := congrArg State.piece (Option.some.inj h4)
        rwa [slide_piece, en_piece, en_piece] at h5
      have hq := hp.toMul hp'.pos
      have hq' := hp'.toMul hp.pos
      rw [mul_comm] at hq'
      have h4 := hq.unique hq' hpieces hab hab' 0
      have h5 := ho 0
      have h6 := ho' 0
      rw [h4, ← h5] at h6
      have h7 : D.surf.slide β η = β := Option.some.inj h6
      rwa [h7] at h3
    · have hBd := h2 η right_mem_uIcc
      have h4 := OnCycle.vel hS (hBd.isCycle hS hc) h3
      rw [slide_vel, hβ] at h4
      have h5 : -(c' t').vel = v := h4
      rw [h'.vel ht'] at h5
      have h6 := congrArg Complex.re h5
      rw [Complex.neg_re] at h6
      exact absurd (by linarith : v.re = 0) hg.1
  obtain ⟨γ, hγ, s', hs0', hs', h2⟩ := hon'
  obtain ⟨r, hr, h3⟩ := (curve_onCycle hS hc (h.curve.shift ht)
    (by rw [add_zero]; exact hon)).2 γ hγ s' hs0'.le hs'
  rw [← h2] at h3
  -- the second circle is a shift of the first
  have key : ∀ τ, 0 ≤ τ → ∃ σ, 0 ≤ σ ∧ c' τ = c σ := fun τ hτ => by
    have hL := h'.least.1.1
    obtain ⟨q, hq⟩ := exists_nat_gt (t' / L')
    have h4 : t' < q * L' := (div_lt_iff₀ hL).1 hq
    refine ⟨t + r + (τ + q * L' - t'), by linarith, ?_⟩
    have h5 := (h.curve.shift (add_nonneg ht hr)).unique hW (h'.curve.shift ht')
      (by rw [add_zero, add_zero]; exact h3) (t := τ + q * L' - t') (by linarith)
    rw [h5, show t' + (τ + q * L' - t') = τ + q * L' by ring, h'.least.1.nat q hτ]
  obtain ⟨σ, h4, h5⟩ := key 0 le_rfl
  obtain ⟨σ', h6, h7⟩ := key (L' / 2) (half_pos h'.least.1.1).le
  rw [h'.zero] at h5
  rw [h'.half] at h7
  exact ⟨h.eq_or h4 h5.symm, h.eq_or h6 h7.symm⟩

/-! ### The diagonal of a family -/

section

variable (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)

/-- (D) `x` is a diagonal of the family `F` -/
def IsM (D : Dims) (F : D.tab.billiard.Family) (x : (Fin 5 × Fin 5) × ℂ) : Prop :=
  x.1.1 < x.1.2 ∧ ∃ v L c t, D.MC v x.1.1 x.1.2 L c ∧ D.dir v x.1.1 = x.2 ∧ 0 ≤ t ∧
    ∃ hm : c t ∈ D.surf.periodicStates, D.Rel (D.surf.fam ⟨c t, hm⟩) F

include hQ hL

omit hQ hL in
/-- the relation of the families, up to sign changes -/
lemma Rel.of_eqv {A A' : D.surf.periodicStates} (hg : Gn A.1.vel) (h : D.Eqv A.1 A'.1)
    {F : D.tab.billiard.Family} (hR : D.Rel (D.surf.fam A) F) : D.Rel (D.surf.fam A') F := by
  rcases h with h | h
  · rwa [← sameFam_iff.1 h]
  · obtain ⟨A₀, hf, hG, h1, h2⟩ := hR
    have hg₀ : Gn A₀.1.vel := gnF_surf (a := A) hg A₀ h1
    obtain ⟨g1, g2, -⟩ := flip_good hG hg₀
    have h3 := flip_sameFam (Or.inl rfl) (Or.inr rfl) (sameFam_iff.2 h1) hg₀.1 hg₀.2
      (ς₁ := 1) (ς₂ := -1)
    refine ⟨⟨_, h3.1⟩, by rw [g2]; exact hf, g1, (sameFam_iff (a := ⟨_, h3.1⟩)).1 (h3.trans h), ?_⟩
    rw [← h2]
    congr 1
    exact Subtype.ext g2

/-- the cylinders over one family are the same up to sign changes -/
lemma eqv_of_rel {A A' : D.surf.periodicStates} (hg : Gn A.1.vel) {F : D.tab.billiard.Family}
    (h : D.Rel (D.surf.fam A) F) (h' : D.Rel (D.surf.fam A') F) : D.Eqv A.1 A'.1 := by
  obtain ⟨A₀, hf, hG, h1, h2⟩ := h
  obtain ⟨A₁, hf', hG', h1', h2'⟩ := h'
  have hg₀ : Gn A₀.1.vel := gnF_surf (a := A) hg A₀ h1
  have h3 := eqv_of_fold hQ hL A₀.2 A₁.2 hG hG' hg₀ (sameFam_iff (a := ⟨_, hf⟩) (b := ⟨_, hf'⟩) |>.2
    (h2.trans h2'.symm))
  have h4 : D.Eqv A.1 A₀.1 := Or.inl (sameFam_iff.2 h1.symm)
  have h5 : D.Eqv A₁.1 A'.1 := Or.inl (sameFam_iff.2 h1')
  exact (h4.trans hg.1 hg.2 h3).trans hg.1 hg.2 h5

/-- the length of the family is twice the length of the circle -/
lemma IsM.length {F : D.tab.billiard.Family} {i j : Fin 5} {L : ℝ} {c : ℝ → State (Fin 3)}
    (h : D.MC v i j L c) {t : ℝ} (ht : 0 ≤ t) {hm : c t ∈ D.surf.periodicStates}
    (hR : D.Rel (D.surf.fam ⟨c t, hm⟩) F) {b : D.tab.billiard.periodicStates}
    (hb : D.tab.billiard.fam b = F) : D.tab.billiard.primLength b.1 = 2 * L := by
  have hS := D.isTranslationSurface
  have hg : Gn (c t).vel := by rw [h.vel ht]; exact h.gn
  have hF := (hR.gn hQ hL).1 (gnF_surf (a := ⟨c t, hm⟩) hg)
  obtain ⟨A, hA, hG, hf, hs, hgA, hl⟩ := exists_lift hQ hL b.2 (hF b hb)
  have h1 : D.Rel (D.surf.fam ⟨A, hA⟩) F :=
    ⟨⟨A, hA⟩, hf, hG, rfl, ((sameFam_iff (b := ⟨D.fold A, hf⟩)).1 hs).symm.trans hb⟩
  have h2 : D.surf.primLength (c t) = L := by
    have h3 := (h.curve.shift ht).isLeast hS.wellFormed (h.least.1.shift ht)
    rw [add_zero] at h3
    exact h3.unique (least_shift h.least ht)
  have h3 : D.surf.primLength (c t) = D.surf.primLength A := by
    rcases eqv_of_rel hQ hL (A := ⟨A, hA⟩) (A' := ⟨c t, hm⟩) hgA h1 hR with h4 | h4
    · exact primLength_sameFam hS h4
    · rw [primLength_sameFam hS h4]
      exact (flip_mem (Or.inl rfl) (Or.inr rfl) hA hgA.1 hgA.2).2
  rw [hl, ← h3, h2]

/-- **every family off the axes has a diagonal** -/
theorem exists_isM {F : D.tab.billiard.Family} (hF : D.tab.billiard.GnF F) : ∃ x, D.IsM F x := by
  have hS := D.isTranslationSurface
  obtain ⟨b, rfl⟩ := D.tab.billiard.exists_fam F
  obtain ⟨A, hA, hG, hf, hs, hg, -⟩ := exists_lift hQ hL b.2 (hF b rfl)
  have hv := hA.2.2.1
  obtain ⟨p, P, i, hp, h0, h1⟩ := exists_middle hg.1 hg.2 hv hA rfl
  obtain ⟨c, h2, h3, L₀, hL₀⟩ := exists_wcurve hg.1 hg.2 hv hp h0
  have h4 := h2.isLeast hS.wellFormed hL₀
  obtain ⟨j, hj⟩ := exists_half_time hg.1 hg.2 h2 h3 h4
  have hM : D.MC A.vel i j _ c := ⟨hg, hv, h2, h3, h4, hj⟩
  obtain ⟨ε, h5, h6⟩ := h2.start
  have h7 := h6 (ε / 2) (half_pos h5) (half_lt_self h5)
  have ht : 0 ≤ ε / 2 := (half_pos h5).le
  have hm := hM.mem ht h7.2
  have h8 : D.surf.SameFam A (c (ε / 2)) := by
    have h9 := h7
    rw [h7.1, h3] at h9 ⊢
    unfold wst at h9 ⊢
    rw [ct_fwd] at h9 ⊢
    have h10 := (D.pt_ct _ _ _ _).1 h9.2
    exact h1 _ _ h10.1 h10.2 (by unfold wx; ring)
  have hR : D.Rel (D.surf.fam ⟨c (ε / 2), hm⟩) (D.tab.billiard.fam b) :=
    ⟨⟨A, hA⟩, hf, hG, (sameFam_iff (a := ⟨A, hA⟩) (b := ⟨c (ε / 2), hm⟩)).1 h8,
      ((sameFam_iff (b := ⟨D.fold A, hf⟩)).1 hs).symm⟩
  rcases lt_trichotomy i j with h9 | h9 | h9
  · exact ⟨((i, j), D.dir A.vel i), h9, _, _, c, _, hM, rfl, ht, hm, hR⟩
  · exact absurd h9 hM.ne
  · have hL := h4.1.1
    have e : c (D.surf.primLength (c 0) / 2 + (ε / 2 + D.surf.primLength (c 0) / 2)) =
        c (ε / 2) := by
      rw [show D.surf.primLength (c 0) / 2 + (ε / 2 + D.surf.primLength (c 0) / 2) =
        ε / 2 + D.surf.primLength (c 0) by ring, h4.1.2 _ ht]
    refine ⟨((j, i), D.dir A.vel j), h9, _, _, _, _, hM.swap, rfl, add_nonneg ht (half_pos hL).le,
      by rw [e]; exact hm, ?_⟩
    simp only [e]
    exact hR

/-- what the diagonal of a family is -/
theorem IsM.spec {F : D.tab.billiard.Family} {x : (Fin 5 × Fin 5) × ℂ} (h : D.IsM F x)
    {b : D.tab.billiard.periodicStates} (hb : D.tab.billiard.fam b = F) :
    D.tab.IsDiagonal (D.cr x.1.1) (D.cr x.1.2) x.2 (D.tab.billiard.primLength b.1 / 2) := by
  obtain ⟨-, v, L, c, t, h1, h2, ht, hm, hR⟩ := h
  rw [IsM.length hQ hL h1 ht hR hb, mul_div_cancel_left₀ L two_ne_zero, ← h2]
  exact isDiagonal_fold hQ h1.gn.1 h1.gn.2 h1.norm h1.curve h1.zero h1.least h1.half

omit hQ hL in
lemma dir_gn (hg : Gn v) (i : Fin 5) : Gn (D.dir v i) ∧ |(D.dir v i).re| = |v.re| ∧
    |(D.dir v i).im| = |v.im| := by
  have h : ∀ {e y a : ℝ}, (e = 1 ∨ e = -1) → |e * sg y * (|a|)| = |a| := fun {e y a} he => by
    rcases he with rfl | rfl <;> rcases sg_pm y with h | h <;> rw [h] <;> simp
  have h1 : |(D.dir v i).re| = |v.re| := h (e_pm (kk i)).1
  have h2 : |(D.dir v i).im| = |v.im| := h (e_pm (kk i)).2
  exact ⟨gen_of_abs h1 h2 hg, h1, h2⟩

omit hQ hL in
lemma dir_congr {v' : ℂ} (h1 : |v'.re| = |v.re|) (h2 : |v'.im| = |v.im|) (i : Fin 5) :
    D.dir v' i = D.dir v i := by unfold dir; rw [h1, h2]

omit hQ hL in
lemma IsM.gn {F : D.tab.billiard.Family} {x : (Fin 5 × Fin 5) × ℂ} (h : D.IsM F x) : Gn x.2 := by
  obtain ⟨-, v, L, c, t, h1, h2, -⟩ := h
  rw [← h2]; exact (dir_gn h1.gn _).1

/-- **a family has one diagonal** -/
theorem IsM.unique {F : D.tab.billiard.Family} {x x' : (Fin 5 × Fin 5) × ℂ} (h : D.IsM F x)
    (h' : D.IsM F x') : x = x' := by
  have hS := D.isTranslationSurface
  obtain ⟨hlt, v, L, c, t, h1, h2, ht, hm, hR⟩ := h
  obtain ⟨hlt', v', L', c', t', h1', h2', ht', hm', hR'⟩ := h'
  have hg : Gn (c t).vel := by rw [h1.vel ht]; exact h1.gn
  have he := eqv_of_rel hQ hL (A := ⟨c t, hm⟩) (A' := ⟨c' t', hm'⟩) hg hR hR'
  -- a sign change that brings the first circle into the cylinder and the direction of the second
  have key : ∃ ς₁ ς₂ : ℝ, (ς₁ = 1 ∨ ς₁ = -1) ∧ (ς₂ = 1 ∨ ς₂ = -1) ∧
      D.surf.SameFam (D.flip ς₁ ς₂ (c t)) (c' t') ∧ (⟨ς₁ * v.re, ς₂ * v.im⟩ : ℂ) = v' := by
    have hstep : ∀ ς₂ : ℝ, (ς₂ = 1 ∨ ς₂ = -1) → D.surf.SameFam (D.flip 1 ς₂ (c t)) (c' t') →
        ∃ ς₁ ς₂ : ℝ, (ς₁ = 1 ∨ ς₁ = -1) ∧ (ς₂ = 1 ∨ ς₂ = -1) ∧
          D.surf.SameFam (D.flip ς₁ ς₂ (c t)) (c' t') ∧ (⟨ς₁ * v.re, ς₂ * v.im⟩ : ℂ) = v' := by
      intro ς₂ hς₂ hs
      have hvB : (D.flip 1 ς₂ (c t)).vel = ⟨1 * v.re, ς₂ * v.im⟩ := by
        show (⟨1 * (c t).vel.re, ς₂ * (c t).vel.im⟩ : ℂ) = _
        rw [h1.vel ht]
      have h3 := vel_of_sameFam hS hs
      rw [h1'.vel ht', hvB] at h3
      rcases h3 with h3 | h3
      · exact ⟨1, ς₂, Or.inl rfl, hς₂, hs, h3.symm⟩
      · have hgB : Gn (D.flip 1 ς₂ (c t)).vel := by
          rw [hvB]
          refine gen_of_abs (w := v) (by simp) ?_ h1.gn
          rcases hς₂ with rfl | rfl <;> simp
        have h4 := half_sameFam hs.1 hgB.1 hgB.2
        have h5 : D.surf.SameFam (D.flip 1 ς₂ (c t)) (D.flip (-1) (-1) (D.flip 1 ς₂ (c t))) := by
          refine h4.trans (sameFam_of_reversal h4.2.1 ?_ ?_)
          · rw [flip_neg]; exact rev_mem_periodicStates hS h4.2.1
          · rw [flip_neg]; rfl
        rw [flip_flip] at h5
        refine ⟨-1 * 1, -1 * ς₂, Or.inr (by ring), ?_, h5.symm.trans hs, ?_⟩
        · rcases hς₂ with rfl | rfl
          · exact Or.inr (by ring)
          · exact Or.inl (by ring)
        · rw [h3]
          refine Complex.ext ?_ ?_
          · show -1 * 1 * v.re = -(1 * v.re); ring
          · show -1 * ς₂ * v.im = -(ς₂ * v.im); ring
    rcases he with he | he
    · exact hstep 1 (Or.inl rfl) (by rw [flip_one]; exact he)
    · exact hstep (-1) (Or.inr rfl) he
  obtain ⟨ς₁, ς₂, hς₁, hς₂, hs, rfl⟩ := key
  obtain ⟨h3, h4⟩ := (h1.flip hς₁ hς₂).same h1' ht ht' hs
  have h5 : x.1.1 = x'.1.1 ∧ x.1.2 = x'.1.2 := by
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [h3, h4] at hlt'
    · exact absurd hlt' (lt_irrefl _)
    · exact ⟨h3.symm, h4.symm⟩
    · exact absurd hlt' (lt_asymm hlt)
    · exact absurd hlt' (lt_irrefl _)
  refine Prod.ext (Prod.ext h5.1 h5.2) ?_
  rw [← h2, ← h2', ← h5.1]
  refine (dir_congr ?_ ?_ _).symm
  · rcases hς₁ with rfl | rfl <;> simp
  · rcases hς₂ with rfl | rfl <;> simp

/-- **a diagonal belongs to one family** -/
theorem IsM.inj {F F' : D.tab.billiard.Family} {x : (Fin 5 × Fin 5) × ℂ} (h : D.IsM F x)
    (h' : D.IsM F' x) : F = F' := by
  have hS := D.isTranslationSurface
  obtain ⟨-, v, L, c, t, h1, h2, ht, hm, hR⟩ := h
  obtain ⟨-, v', L', c', t', h1', h2', ht', hm', hR'⟩ := h'
  have hg : Gn (c t).vel := by rw [h1.vel ht]; exact h1.gn
  have g1 := dir_gn (D := D) h1.gn x.1.1
  have g2 := dir_gn (D := D) h1'.gn x.1.1
  rw [h2] at g1
  rw [h2'] at g2
  have hsign : ∀ {a b : ℝ}, |a| = |b| → ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ b = ς * a := fun {a b} h => by
    rcases abs_eq_abs.1 h with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨ς₁, hς₁, e1⟩ := hsign (g1.2.1.symm.trans g2.2.1)
  obtain ⟨ς₂, hς₂, e2⟩ := hsign (g1.2.2.symm.trans g2.2.2)
  obtain rfl : v' = ⟨ς₁ * v.re, ς₂ * v.im⟩ := Complex.ext e1 e2
  have h3 := h1.flip hς₁ hς₂
  have h4 : ∀ s, 0 ≤ s → D.flip ς₁ ς₂ (c s) = c' s := fun s hs =>
    h3.curve.unique hS.wellFormed h1'.curve (h3.zero.trans h1'.zero.symm) hs
  have h5 := (flip_mem hς₁ hς₂ hm hg.1 hg.2).1
  have h6 : D.Eqv (c t) (D.flip ς₁ ς₂ (c t)) :=
    eqv_of_flip hm hg.1 hg.2 hς₁ hς₂ ⟨h5, h5, Relation.EqvGen.refl _⟩
  have h7 := Rel.of_eqv (A := ⟨c t, hm⟩) (A' := ⟨_, h5⟩) hg h6 hR
  have h8 : D.surf.SameFam (D.flip ς₁ ς₂ (c t)) (c' t') := by
    have h9 := h5
    rw [h4 t ht] at h9 ⊢
    exact h1'.curve.sameFam hS.wellFormed hS.regular h1'.least.1 ht ht' ⟨h9.1, h9.2.1⟩
      ⟨hm'.1, hm'.2.1⟩
  have h9 := (sameFam_iff (a := ⟨_, h5⟩) (b := ⟨c' t', hm'⟩)).1 h8
  rw [h9] at h7
  exact Rel.uniq hQ hL (gnF_surf (a := ⟨c' t', hm'⟩) (by rw [h1'.vel ht']; exact h1'.gn)) h7 hR'

/-- **every diagonal off the axes belongs to a family, twice as long** -/
theorem exists_isM_of_diagonal {i j : Fin 5} (hij : i < j) {w : ℂ} (hw : Gn w) {ℓ : ℝ}
    (h : D.tab.IsDiagonal (D.cr i) (D.cr j) w ℓ) : ∃ b : D.tab.billiard.periodicStates,
      D.tab.billiard.GnF (D.tab.billiard.fam b) ∧ D.IsM (D.tab.billiard.fam b) ((i, j), w) ∧
        D.tab.billiard.primLength b.1 = 2 * ℓ := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := exists_wcurve_of_diagonal hQ hL hij.ne hw.1 hw.2 h
  have hM : D.MC w i j ℓ c := ⟨hw, h.1, h1, h2, h3, h4⟩
  obtain ⟨ε, h6, h7⟩ := h1.start
  have h8 := h7 (ε / 2) (half_pos h6) (half_lt_self h6)
  have ht : 0 ≤ ε / 2 := (half_pos h6).le
  have hm := hM.mem ht h8.2
  have hg : Gn (c (ε / 2)).vel := by rw [hM.vel ht]; exact hw
  obtain ⟨A, hG, hf, hs, -⟩ := exists_folds hQ hL hm hg
  have hR : D.Rel (D.surf.fam ⟨c (ε / 2), hm⟩) (D.tab.billiard.fam ⟨_, hf⟩) :=
    ⟨⟨A, hs.2.1⟩, hf, hG, ((sameFam_iff (a := ⟨c (ε / 2), hm⟩) (b := ⟨A, hs.2.1⟩)).1 hs).symm, rfl⟩
  exact ⟨⟨_, hf⟩, (hR.gn hQ hL).1 (gnF_surf (a := ⟨c (ε / 2), hm⟩) hg),
    ⟨hij, w, ℓ, c, _, hM, h5, ht, hm, hR⟩, IsM.length hQ hL hM ht hR rfl⟩

end

/-- (D) the second equality of Lemma 15.2 for a table with five marked corners -/
def Corr (Q : Table) (C : Fin 5 → ℂ) : Prop :=
  ∃ diag : Q.billiard.Family → (Fin 5 × Fin 5) × ℂ,
    (∀ F, Q.billiard.GnF F → (diag F).1.1 < (diag F).1.2 ∧ Gn (diag F).2) ∧
    (∀ b : Q.billiard.periodicStates, Q.billiard.GnF (Q.billiard.fam b) →
      Q.IsDiagonal (C (diag (Q.billiard.fam b)).1.1) (C (diag (Q.billiard.fam b)).1.2)
        (diag (Q.billiard.fam b)).2 (Q.billiard.primLength b.1 / 2)) ∧
    (∀ (i j : Fin 5) (w : ℂ) (ℓ : ℝ), i < j → Gn w → Q.IsDiagonal (C i) (C j) w ℓ →
      ∃ b : Q.billiard.periodicStates, Q.billiard.GnF (Q.billiard.fam b) ∧
        diag (Q.billiard.fam b) = ((i, j), w) ∧ Q.billiard.primLength b.1 = 2 * ℓ) ∧
    ∀ F F', Q.billiard.GnF F → Q.billiard.GnF F' → diag F = diag F' → F = F'

open Classical in
/-- **the second equality of Lemma 15.2** for the table `D.tab` -/
theorem corr (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented) : Corr D.tab D.cr := by
  let diag : D.tab.billiard.Family → (Fin 5 × Fin 5) × ℂ := fun F =>
    if h : ∃ x, D.IsM F x then h.choose else ((0, 0), 0)
  have hd : ∀ F, D.tab.billiard.GnF F → D.IsM F (diag F) := fun F hF => by
    have h := exists_isM hQ hL hF
    have h1 : diag F = h.choose := dite_eq_left_of_eq_true (eq_true h)
    rw [h1]; exact h.choose_spec
  refine ⟨diag, fun F hF => ⟨(hd F hF).1, (hd F hF).gn⟩, fun b hb => (hd _ hb).spec hQ hL rfl,
    fun i j w ℓ hij hw h => ?_, fun F F' hF hF' h => ?_⟩
  · obtain ⟨b, h1, h2, h3⟩ := exists_isM_of_diagonal hQ hL hij hw h
    exact ⟨b, h1, (hd _ h1).unique hQ hL h2, h3⟩
  · have h1 := hd F hF
    rw [h] at h1
    exact h1.inj hQ hL (hd F' hF')

end Dims
end PolySystem

/-! ### The tables of the paper -/

open PolySystem PolySystem.Dims

lemma lE_cr {z : ℝ × ℝ} (h : z ∈ lParams) : (lE z).cr = lCorner z := by
  have e1 : (lE z).a₀ = Table.lScale z.1 z.2 * z.1 := by rw [lE_eq h]; rfl
  have e2 : (lE z).a₀ + (lE z).a₁ = Table.lScale z.1 z.2 := by
    rw [lE_eq h]
    show Table.lScale z.1 z.2 * z.1 + Table.lScale z.1 z.2 * (1 - z.1) = _; ring
  have e3 : (lE z).b₀ = Table.lScale z.1 z.2 * z.2 := by rw [lE_eq h]; rfl
  have e4 : (lE z).b₀ + (lE z).b₁ = Table.lScale z.1 z.2 := by
    rw [lE_eq h]
    show Table.lScale z.1 z.2 * z.2 + Table.lScale z.1 z.2 * (1 - z.2) = _; ring
  obtain ⟨c0, c1, c2, c3, c4⟩ := (lE z).cr_val
  rw [e2] at c1 c2
  rw [e3] at c2
  rw [e1, e4] at c3
  rw [e4] at c4
  funext i
  fin_cases i
  exacts [c0, c1, c2, c3, c4]

lemma bGeneric_iff {z : ℝ × ℝ} (hz : z ∈ lParams) (F : (lQ z).billiard.Family) :
    Table.BGeneric (lQ_hQ hz) F ↔ (lQ z).billiard.GnF F := by
  constructor
  · intro h b hb
    rw [← hb] at h
    exact gn_of_isGeneric hz h
  · intro h
    obtain ⟨b, rfl⟩ := (lQ z).billiard.exists_fam F
    have h1 := h b rfl
    exact isGeneric_of_gn hz h1.1 h1.2

/-- **the second equality of Lemma 15.2** (tex 5664–5688) for the tables of the paper -/
theorem corr_lQ {z : ℝ × ℝ} (hz : z ∈ lParams) : Corr (lQ z) (lCorner z) := by
  have h := corr (D := lE z) (by rw [lE_tab hz]; exact lQ_hQ hz)
    (by rw [lE_tab hz]; exact lQ_left hz)
  rwa [lE_tab hz, lE_cr hz] at h

/-- the structure `LDiagCore` for every table: **a theorem** -/
noncomputable def lDiagCore (z : ℝ × ℝ) (hz : z ∈ lParams) : LDiagCore z hz where
  diag := (corr_lQ hz).choose
  mem F hF := by
    have := ((corr_lQ hz).choose_spec.1 F ((bGeneric_iff hz F).1 hF)).1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
  generic F hF := by
    have := ((corr_lQ hz).choose_spec.1 F ((bGeneric_iff hz F).1 hF)).2
    exact isGeneric_of_gn hz this.1 this.2
  isDiagonal b hb := (corr_lQ hz).choose_spec.2.1 b ((bGeneric_iff hz _).1 hb)
  surj p hp w ℓ hw h := by
    obtain ⟨b, h1, h2, h3⟩ := (corr_lQ hz).choose_spec.2.2.1 p.1 p.2 w ℓ
      (Finset.mem_filter.1 hp).2 (gn_of_isGeneric hz hw) h
    exact ⟨b, (bGeneric_iff hz _).2 h1, h2, h3⟩
  inj F F' hF hF' h := (corr_lQ hz).choose_spec.2.2.2 F F' ((bGeneric_iff hz F).1 hF)
    ((bGeneric_iff hz F').1 hF') h

/-- **Lemma 15.2** for every table, in the form `LDiagInputs` -/
noncomputable def lDiagInputs (z : ℝ × ℝ) (hz : z ∈ lParams) : LDiagInputs z hz :=
  (lDiagCore z hz).toLDiagInputs

/-- **"A finite list persists on an open subbox"** (tex 6007–6008), without input -/
theorem diagPersist : DiagPersist := diagPersist_of_inputs lDiagInputs

end RationalBilliards
