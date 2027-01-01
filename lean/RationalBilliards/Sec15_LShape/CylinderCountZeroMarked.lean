/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.UnfoldingZeroMarked
import RationalBilliards.Sec14_Billiards.PrimitiveLength

/-!
# The first equality of Lemma 15.2 for the surface with only its zero marked

"Off the horizontal and vertical directions, `N_Q(R) = N_X(R/2)/2`" (tex 5664–5670).  The relation
`Rel C F` between the cylinders `C` of `X = D.surf` and the billiard families `F` of the table
`D.tab`: some trajectory of `C` folds to `F`.  Off the axes

* every `C` is related to exactly one `F` (`exists_rel`, `Rel.uniq`), tex 5680–5682;
* every `F` is related to exactly two cylinders, exchanged by the reflection (`rel_pair`),
  tex 5684–5688;
* the lengths are in the ratio `1 : 2` (`rel_length`).
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem

/-- (D) off the horizontal and vertical directions -/
def Gn (v : ℂ) : Prop := v.re ≠ 0 ∧ v.im ≠ 0

/-- (D) a family off the axes -/
def GnF {ι : Type*} (S : PolySystem ι) (F : S.Family) : Prop :=
  ∀ a : S.periodicStates, S.fam a = F → Gn a.1.vel

lemma sameFam_iff {ι : Type*} {S : PolySystem ι} {a b : S.periodicStates} :
    S.SameFam a.1 b.1 ↔ S.fam a = S.fam b :=
  ⟨fun ⟨_, _, h⟩ => (fam_eq_iff S).2 h, fun h => ⟨a.2, b.2, (fam_eq_iff S).1 h⟩⟩

namespace Dims

variable {D : Dims}

lemma unf_fold {A : State (Fin 3)} (h : D.Good A) (hg : Gn A.vel) :
    D.unf A.vel (D.fold A) = A := by
  obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := h
  have g6 : D.fold A = D.fo |A.vel.re| |A.vel.im| A.piece y₁ y₂ := by
    conv_lhs => rw [g1]
    exact D.fold_ct _ _ _ _
  rw [g6, unf_fo (abs_pos.2 hg.1) (abs_pos.2 hg.2) g2 g3 g4 g5]
  exact g1.symm

lemma flip_good {A : State (Fin 3)} (h : D.Good A) (hg : Gn A.vel) :
    D.Good (D.flip 1 (-1) A) ∧ D.fold (D.flip 1 (-1) A) = D.fold A ∧
      (D.flip 1 (-1) A).vel = ⟨A.vel.re, -A.vel.im⟩ := by
  obtain ⟨y₁, y₂, g1, g2, g3, g4, g5⟩ := h
  have e1 : D.flip 1 (-1) A = D.ct ⟨A.vel.re, -A.vel.im⟩ A.piece y₁ y₂ := by
    conv_lhs => rw [g1]
    rw [flip_ct (Or.inl rfl) (Or.inr rfl) hg.1 hg.2, one_mul, neg_one_mul]
  have e2 : D.fold A = D.fo |A.vel.re| |A.vel.im| A.piece y₁ y₂ := by
    conv_lhs => rw [g1]
    exact D.fold_ct _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact ⟨y₁, y₂, rfl, g2, g3, g4, g5⟩
  · rw [e1, e2, D.fold_ct]
    show D.fo |A.vel.re| |(-A.vel.im)| _ _ _ = _
    rw [abs_neg]
  · rw [e1]; rfl

section

variable (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
include hQ hL

/-- **the length of a trajectory that folds** -/
lemma primLength_fold {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (h : D.Good A)
    (hg : Gn A.vel) (hf : D.fold A ∈ D.tab.billiard.periodicStates) :
    D.tab.billiard.primLength (D.fold A) = 2 * D.surf.primLength A := by
  obtain ⟨h1, -, h2, h3⟩ := h.fold
  have h4 := (lift_mem hQ hL hf h1 hg.1 hg.2 hA.2.2.1 h2 h3).2.1
  rwa [unf_fold h hg] at h4

/-- a periodic state is over itself -/
lemma over_fold {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (h : D.Good A)
    (hf : D.fold A ∈ D.tab.billiard.periodicStates) : D.Over (D.fold A) A := by
  obtain ⟨C, hC, h0, M, hM⟩ := exists_curve hQ.billiard_wellFormed (Table.billiard_regular hQ hL) hf
  exact ⟨hA, h, C, hC, h0, ⟨M, hM⟩, 0, le_rfl, h0⟩

/-- every cylinder off the axes has, for each of its trajectories, a trajectory of the same length
that folds -/
lemma exists_folds {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) (hg : Gn A.vel) :
    ∃ A', D.Good A' ∧ D.fold A' ∈ D.tab.billiard.periodicStates ∧ D.surf.SameFam A A' ∧
      D.surf.primLength A' = D.surf.primLength A := by
  have hS := D.isTranslationSurface
  obtain ⟨β, n, hc, hv, s, hs0, hs, rfl⟩ := exists_cycle_of_periodic hS hA
  have hu : ‖β.vel‖ = 1 := by rw [hv]; exact hA.2.2.1
  have hg' : β.vel.re ≠ 0 ∧ β.vel.im ≠ 0 := by rw [hv]; exact hg
  obtain ⟨ε, h0, h1⟩ := exists_free hc
  obtain ⟨ε', h0', h1'⟩ := hc.exists_sameFam_slide hS hu
  have hm : 0 < min ε ε' / 2 := by positivity
  have hm1 : |min ε ε' / 2| < ε := by
    rw [abs_of_pos hm]; have := min_le_left ε ε'; linarith
  have hm2 : |min ε ε' / 2| < ε' := by
    rw [abs_of_pos hm]; have := min_le_right ε ε'; linarith
  set η := min ε ε' / 2
  obtain ⟨hB, hF⟩ := h1 η hm1
  have hF := hF (Or.inl hm.ne')
  have hc' := hB.isCycle hS hc
  obtain ⟨A', hA', hG⟩ := exists_good hc' hg'
  have h2 := Free.fold hQ hL hc' hu hg' hF hA' hA' hG hG
  have h3 : D.surf.OnCycle β (β.fwd s) := ⟨β, mem_cyc_self _ β, s, hs0, hs, rfl⟩
  have hT : 0 < D.surf.hitTime (D.surf.slide β η) := by
    obtain ⟨e, he⟩ := hc'.entry; exact he.hitTime_pos hS
  have h4 := (h1' η hm2).2 s _ hs0 hs (half_pos hT) (half_lt_self hT)
  have h5 : D.surf.OnCycle (D.surf.slide β η)
      ((D.surf.slide β η).fwd (D.surf.hitTime (D.surf.slide β η) / 2)) :=
    ⟨_, mem_cyc_self _ _, _, half_pos hT, half_lt_self hT, rfl⟩
  refine ⟨A', hG, h2.1, h4.trans ?_, primLength_slide hS hc hu hB h3 hA'⟩
  exact sameFam_of_sameTrajectory (h5.mem hS hc' hu) (hA'.mem hS hc' hu)
    (h5.sameTrajectory hS hc' hA')

/-- every billiard trajectory off the axes has a lift, of half the length -/
lemma exists_lift {b : State Unit} (hb : b ∈ D.tab.billiard.periodicStates) (hg : Gn b.vel) :
    ∃ A, A ∈ D.surf.periodicStates ∧ D.Good A ∧ D.fold A ∈ D.tab.billiard.periodicStates ∧
      D.tab.billiard.SameFam b (D.fold A) ∧ Gn A.vel ∧
      D.tab.billiard.primLength b = 2 * D.surf.primLength A := by
  have hW := hQ.billiard_wellFormed
  have hR := Table.billiard_regular hQ hL
  obtain ⟨A, hA⟩ := exists_over hQ hL hb hg
  have hv := hA.vel hQ
  have hgA := gen_of_abs hv.1 hv.2 hg
  obtain ⟨C, hC, h0, ⟨M, hM⟩, t, ht, h1⟩ := hA.ex
  have hPt : D.tab.billiard.Pt (D.fold A) := ⟨hA.good.fold.2.1, Finset.notMem_empty _⟩
  have hf : D.fold A ∈ D.tab.billiard.periodicStates := by
    rw [← h1] at hPt ⊢; exact hC.mem hW hM ht hPt
  have h2 : D.tab.billiard.SameFam b (D.fold A) := by
    rw [← h1, ← h0]
    exact hC.sameFam hW hR hM le_rfl ht (by rw [h0]; exact ⟨hb.1, hb.2.1⟩) (by rw [h1]; exact hPt)
  refine ⟨A, hA.mem, hA.good, hf, h2, hgA, ?_⟩
  rw [← primLength_fold hQ hL hA.mem hA.good hgA hf, ← h1, ← h0]
  -- the trajectory returns to its later points
  have hM0 := hM.1
  have h3 : D.tab.billiard.SameTrajectory (C 0) (C t) := by
    rw [← h1] at hPt
    have h4 := hC.sameTrajectory hW hM (t := t + M) (by linarith)
      (hC.straight_of_mem hR (by linarith) (by
        rw [hM.2 _ (by linarith), hM.2 _ ht]; exact hPt.1))
    rwa [hM.2 _ ht] at h4
  exact (primLength_of_sameTrajectory hW hR (by rw [h0]; exact hb) h3).symm

/-- two trajectories off the axes that fold to one family -/
lemma eqv_of_fold {A A' : State (Fin 3)} (hA : A ∈ D.surf.periodicStates)
    (hA' : A' ∈ D.surf.periodicStates) (h : D.Good A) (h' : D.Good A') (hg : Gn A.vel)
    (hs : D.tab.billiard.SameFam (D.fold A) (D.fold A')) : D.Eqv A A' := by
  obtain ⟨hf, hf', h1⟩ := hs
  have h2 := h.fold.2.2
  exact lift_unique hQ hL h1 (gen_of_abs h2.1 h2.2 hg) A A' (over_fold hQ hL hA h hf)
    (over_fold hQ hL hA' h' hf')

end

/-! ### The relation of the families -/

/-- (D) some trajectory of the cylinder `C` folds to the billiard family `F` -/
def Rel (D : Dims) (C : D.surf.Family) (F : D.tab.billiard.Family) : Prop :=
  ∃ (A : D.surf.periodicStates) (hf : D.fold A.1 ∈ D.tab.billiard.periodicStates),
    D.Good A.1 ∧ D.surf.fam A = C ∧ D.tab.billiard.fam ⟨D.fold A.1, hf⟩ = F

lemma gnF_surf {a : D.surf.periodicStates} (h : Gn a.1.vel) : D.surf.GnF (D.surf.fam a) := by
  intro b hb
  rcases vel_of_sameFam D.isTranslationSurface (sameFam_iff.2 hb.symm) with h1 | h1 <;> rw [h1]
  · exact h
  · exact ⟨neg_ne_zero.2 h.1, neg_ne_zero.2 h.2⟩

section

variable (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
include hQ hL

lemma gnF_tab {a : D.tab.billiard.periodicStates} (h : Gn a.1.vel) :
    D.tab.billiard.GnF (D.tab.billiard.fam a) := by
  intro b hb
  have h1 := billiard_gen hQ hL ((fam_eq_iff _).1 hb)
  exact gen_of_abs h1.1.symm h1.2.symm h

omit hL in
lemma Rel.gn {C : D.surf.Family} {F : D.tab.billiard.Family} (h : D.Rel C F)
    (hL : D.tab.LeftOriented) : D.surf.GnF C ↔ D.tab.billiard.GnF F := by
  obtain ⟨A, hf, hG, rfl, rfl⟩ := h
  have h2 := hG.fold.2.2
  exact ⟨fun h => gnF_tab hQ hL (gen_of_abs h2.1 h2.2 (h A rfl)),
    fun h => gnF_surf (gen_of_abs h2.1.symm h2.2.symm (h _ rfl))⟩

lemma exists_rel {C : D.surf.Family} (hC : D.surf.GnF C) : ∃ F, D.Rel C F := by
  obtain ⟨A, rfl⟩ := D.surf.exists_fam C
  obtain ⟨A', h1, h2, h3, -⟩ := exists_folds hQ hL A.2 (hC A rfl)
  exact ⟨_, ⟨A', h3.2.1⟩, h2, h1, (sameFam_iff.1 h3).symm, rfl⟩

lemma Rel.uniq {C : D.surf.Family} (hC : D.surf.GnF C) {F F' : D.tab.billiard.Family}
    (h : D.Rel C F) (h' : D.Rel C F') : F = F' := by
  obtain ⟨A, hf, hG, rfl, rfl⟩ := h
  obtain ⟨A', hf', hG', h1, rfl⟩ := h'
  exact sameFam_iff.1 (fold_sameFam hQ hL (sameFam_iff.2 h1.symm) (hC A rfl) hG hG' hf hf')

/-- **every billiard family off the axes comes from exactly two cylinders** -/
lemma rel_pair {F : D.tab.billiard.Family} (hF : D.tab.billiard.GnF F) :
    ∃ C C', C ≠ C' ∧ ∀ X, D.Rel X F ↔ X = C ∨ X = C' := by
  obtain ⟨b, rfl⟩ := D.tab.billiard.exists_fam F
  obtain ⟨A, hA, hG, hf, hs, hg, -⟩ := exists_lift hQ hL b.2 (hF b rfl)
  obtain ⟨hG', hfo, hv⟩ := flip_good hG hg
  have hA' := (flip_mem (Or.inl rfl) (Or.inr rfl) hA hg.1 hg.2).1
  refine ⟨D.surf.fam ⟨A, hA⟩, D.surf.fam ⟨_, hA'⟩, fun h => ?_, fun X => ⟨?_, ?_⟩⟩
  · rcases vel_of_sameFam D.isTranslationSurface (sameFam_iff.2 h) with h1 | h1
    · have h2 := congrArg Complex.im (hv.symm.trans h1)
      simp only at h2
      exact hg.2 (by linarith)
    · have h2 := congrArg Complex.re (hv.symm.trans h1)
      simp only [Complex.neg_re] at h2
      exact hg.1 (by linarith)
  · rintro ⟨A₂, hf₂, hG₂, rfl, h2⟩
    have h3 : D.tab.billiard.SameFam (D.fold A) (D.fold A₂.1) :=
      hs.symm.trans (sameFam_iff.2 h2.symm)
    rcases eqv_of_fold hQ hL hA A₂.2 hG hG₂ hg h3 with h4 | h4
    · exact Or.inl (sameFam_iff (a := A₂) (b := ⟨A, hA⟩) |>.1 h4.symm)
    · exact Or.inr (sameFam_iff (a := A₂) (b := ⟨_, hA'⟩) |>.1 h4.symm)
  · have h5 : D.tab.billiard.fam ⟨D.fold A, hf⟩ = D.tab.billiard.fam b :=
      (sameFam_iff (b := ⟨D.fold A, hf⟩)).1 hs |>.symm
    rintro (rfl | rfl)
    · exact ⟨⟨A, hA⟩, hf, hG, rfl, h5⟩
    · refine ⟨⟨_, hA'⟩, by rw [hfo]; exact hf, hG', rfl, ?_⟩
      rw [← h5]
      congr 1
      exact Subtype.ext hfo

/-- **the lengths are in the ratio `1 : 2`** -/
lemma rel_length {C : D.surf.Family} {F : D.tab.billiard.Family} (hC : D.surf.GnF C)
    (h : D.Rel C F) (R : ℝ) :
    C ∈ D.surf.familiesUpTo (R / 2) ↔ F ∈ D.tab.billiard.familiesUpTo R := by
  have hF := (h.gn hQ hL).1 hC
  constructor
  · intro h1 b hb
    have hb : D.tab.billiard.fam b = F := hb
    obtain ⟨A, hA, hG, hf, hs, hg, hl⟩ := exists_lift hQ hL b.2 (hF b hb)
    obtain ⟨A₀, hf₀, hG₀, h2, h3⟩ := h
    have h4 : D.tab.billiard.SameFam (D.fold A) (D.fold A₀.1) :=
      hs.symm.trans (sameFam_iff.2 (hb.trans h3.symm))
    rw [hl]
    rcases eqv_of_fold hQ hL hA A₀.2 hG hG₀ hg h4 with h5 | h5
    · have := h1 ⟨A, hA⟩ ((sameFam_iff (a := ⟨A, hA⟩) (b := A₀)).1 h5 |>.trans h2)
      dsimp only at this
      linarith
    · obtain ⟨h6, h7⟩ := flip_mem (Or.inl rfl) (Or.inr rfl) hA hg.1 hg.2
      have := h1 ⟨_, h6⟩ ((sameFam_iff (a := ⟨_, h6⟩) (b := A₀)).1 h5 |>.trans h2)
      dsimp only at this
      rw [h7] at this
      linarith
  · intro h1 A hA
    have hA : D.surf.fam A = C := hA
    have hg := hC A hA
    obtain ⟨A', hG, hf, hs, hl⟩ := exists_folds hQ hL A.2 hg
    have h2 : D.Rel C (D.tab.billiard.fam ⟨_, hf⟩) :=
      ⟨⟨A', hs.2.1⟩, hf, hG, ((sameFam_iff (a := A) (b := ⟨A', hs.2.1⟩)).1 hs).symm.trans hA, rfl⟩
    have h3 := h1 _ (Rel.uniq hQ hL hC h2 h)
    dsimp only at h3
    rw [primLength_fold hQ hL hs.2.1 hG (hC ⟨A', hs.2.1⟩
      (((sameFam_iff (a := A) (b := ⟨A', hs.2.1⟩)).1 hs).symm.trans hA)) hf, hl] at h3
    linarith

/-- **`N_X(R/2) = 2 N_Q(R)` off the axes** -/
theorem ncard_generic (hfin : ∀ R, (D.surf.familiesUpTo R).Finite) (R : ℝ) :
    {C | C ∈ D.surf.familiesUpTo (R / 2) ∧ D.surf.GnF C}.ncard =
      2 * {F | F ∈ D.tab.billiard.familiesUpTo R ∧ D.tab.billiard.GnF F}.ncard := by
  set t := {F | F ∈ D.tab.billiard.familiesUpTo R ∧ D.tab.billiard.GnF F} with ht
  have hinj : Function.Injective (fun F : D.tab.billiard.Family => ({F} : Set _)) :=
    singleton_injective
  rw [← ncard_image_of_injective t hinj]
  have hf : ∀ C, D.surf.GnF C → ∀ F, D.Rel C F → {F | D.Rel C F} = {F} := fun C hC F h =>
    eq_singleton_iff_unique_mem.2 ⟨h, fun F' h' => Rel.uniq hQ hL hC h' h⟩
  refine ncard_eq_two_mul_of_fibers ((hfin (R / 2)).subset fun _ h => h.1)
    (fun C => {F | D.Rel C F}) ?_ ?_
  · rintro C ⟨h1, h2⟩
    obtain ⟨F, h3⟩ := exists_rel hQ hL h2
    exact ⟨F, ⟨(rel_length hQ hL h2 h3 R).1 h1, (h3.gn hQ hL).1 h2⟩, (hf C h2 F h3).symm⟩
  · rintro _ ⟨F, ⟨h1, h2⟩, rfl⟩
    obtain ⟨C, C', hne, h3⟩ := rel_pair hQ hL h2
    have h4 : {x | x ∈ {C | C ∈ D.surf.familiesUpTo (R / 2) ∧ D.surf.GnF C} ∧
        {F | D.Rel x F} = {F}} = {C, C'} := by
      ext X
      rw [mem_insert_iff, mem_singleton_iff, ← h3 X]
      constructor
      · rintro ⟨-, h5⟩
        have : F ∈ {F | D.Rel X F} := by rw [h5]; rfl
        exact this
      · intro h5
        have h6 := (h5.gn hQ hL).2 h2
        exact ⟨⟨(rel_length hQ hL h6 h5 R).2 h1, h6⟩, hf X h6 F h5⟩
    exact (congrArg ncard h4).trans (ncard_pair hne)

end

/-! ### The horizontal and vertical directions -/

lemma finite_axial (D : Dims) : {C : D.surf.Family | ¬ D.surf.GnF C}.Finite := by
  have hS := D.isTranslationSurface
  have h1 : ({1, -1, Complex.I, -Complex.I} : Set ℂ).Finite := by simp
  refine (h1.biUnion fun v _ => finite_families_of_direction hS v).subset fun C hC => ?_
  obtain ⟨A, hA, hv⟩ : ∃ A : D.surf.periodicStates, D.surf.fam A = C ∧ ¬ Gn A.1.vel := by
    by_contra h
    push Not at h
    exact hC h
  refine mem_iUnion₂.2 ⟨A.1.vel, ?_, A, hA, rfl⟩
  have hn : A.1.vel.re * A.1.vel.re + A.1.vel.im * A.1.vel.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, A.2.2.2.1, one_pow]
  have hv : A.1.vel.re = 0 ∨ A.1.vel.im = 0 := by
    by_contra h
    push Not at h
    exact hv h
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hv with h2 | h2 <;> rw [h2] at hn
  · rcases mul_self_eq_one_iff.1 (by linarith : A.1.vel.im * A.1.vel.im = 1) with h3 | h3
    · exact Or.inr (Or.inr (Or.inl (Complex.ext (by simp [h2]) (by simp [h3]))))
    · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simp [h2]) (by simp [h3]))))
  · rcases mul_self_eq_one_iff.1 (by linarith : A.1.vel.re * A.1.vel.re = 1) with h3 | h3
    · exact Or.inl (Complex.ext (by simp [h3]) (by simp [h2]))
    · exact Or.inr (Or.inl (Complex.ext (by simp [h3]) (by simp [h2])))

/-- the number of families up to a length, split into the two kinds -/
lemma count_split {ι : Type*} {S : PolySystem ι} {P : S.Family → Prop} {R : ℝ}
    (h : (S.familiesUpTo R).Finite) (hP : {F | ¬ P F}.Finite) :
    {F | F ∈ S.familiesUpTo R ∧ P F}.ncard ≤ S.count R ∧
      S.count R ≤ {F | F ∈ S.familiesUpTo R ∧ P F}.ncard + {F | ¬ P F}.ncard := by
  have hsub : {F | F ∈ S.familiesUpTo R ∧ P F} ⊆ S.familiesUpTo R := fun _ h => h.1
  refine ⟨ncard_le_ncard hsub h, ?_⟩
  refine (ncard_le_ncard (t := {F | F ∈ S.familiesUpTo R ∧ P F} ∪ {F | ¬ P F}) (fun F hF => ?_)
    ((h.subset hsub).union hP)).trans (ncard_union_le _ _)
  by_cases h1 : P F
  · exact Or.inl ⟨hF, h1⟩
  · exact Or.inr h1

/-- **`N_Q(R) = N_X(R/2)/2 + O(1)`** for the table `D.tab` -/
theorem half_count (D : Dims) (hQ : D.tab.IsPolygonalDomain) (hL : D.tab.LeftOriented)
    (hB : ∀ R, (D.tab.billiard.familiesUpTo R).Finite)
    (hax : {F : D.tab.billiard.Family | ¬ D.tab.billiard.GnF F}.Finite) :
    ∃ K : ℝ, ∀ R : ℝ,
      |(D.tab.billiard.count R : ℝ) - 1 / 2 * (D.surf.count (R / 2) : ℝ)| ≤ K := by
  have hX : ∀ R, (D.surf.familiesUpTo R).Finite := finite_familiesUpTo' D.isTranslationSurface
  refine ⟨{F : D.tab.billiard.Family | ¬ D.tab.billiard.GnF F}.ncard +
    {C : D.surf.Family | ¬ D.surf.GnF C}.ncard, fun R => ?_⟩
  have h1 := count_split (hB R) hax
  have h2 := count_split (hX (R / 2)) D.finite_axial
  have h3 := ncard_generic hQ hL hX R
  rw [h3] at h2
  have a1 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h1.1
  have a2 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h1.2
  have a3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h2.1
  have a4 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h2.2
  push_cast at a1 a2 a3 a4
  have a5 : (0 : ℝ) ≤ {F : D.tab.billiard.Family | ¬ D.tab.billiard.GnF F}.ncard :=
      Nat.cast_nonneg _
  have a6 : (0 : ℝ) ≤ {C : D.surf.Family | ¬ D.surf.GnF C}.ncard := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

end Dims
end PolySystem

/-! ### The table of the paper -/

open PolySystem PolySystem.Dims

lemma lDims_tab {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    (lDims ha ha1 hb hb1).tab = Table.LShape a b := by
  have e1 : (lDims ha ha1 hb hb1).a₀ = Table.lScale a b * a := rfl
  have e2 : (lDims ha ha1 hb hb1).a₀ + (lDims ha ha1 hb hb1).a₁ = Table.lScale a b := by
    show Table.lScale a b * a + Table.lScale a b * (1 - a) = _; ring
  have e3 : (lDims ha ha1 hb hb1).b₀ = Table.lScale a b * b := rfl
  have e4 : (lDims ha ha1 hb hb1).b₀ + (lDims ha ha1 hb hb1).b₁ = Table.lScale a b := by
    show Table.lScale a b * b + Table.lScale a b * (1 - b) = _; ring
  unfold PolySystem.Dims.tab Table.LShape
  rw [e2, e4, e1, e3]

/-- finitely many families along the axes -/
lemma lQ_finite_axial {z : ℝ × ℝ} (hz : z ∈ lParams) :
    {F : (lQ z).billiard.Family | ¬ (lQ z).billiard.GnF F}.Finite := by
  refine ((lQ_finite_nonGeneric hz).image (Table.projFamily (lQ_hQ hz))).subset fun F hF => ?_
  obtain ⟨F', rfl⟩ := Table.projFamily_surjective (lQ_hQ hz) (lQ_rat hz) F
  refine ⟨F', fun hg => hF ?_, rfl⟩
  have h1 := (Table.bGeneric_projFamily (lQ_hQ hz) F').2 hg
  intro b hb
  rw [← hb] at h1
  have h2 : (lQ z).IsGeneric b.1.vel := h1
  by_contra h3
  have h4 : b.1.vel.re = 0 ∨ b.1.vel.im = 0 := by
    by_contra h
    push Not at h
    exact h3 h
  have h5 := h2 cnj (cnj_mem_lQ hz) (by
    rcases h4 with h4 | h4
    · exact Or.inr (Complex.ext (by simp [h4]) (by simp))
    · exact Or.inl (Complex.ext (by simp) (by simp [h4])))
  rcases h5 with h5 | h5
  · have := congrArg Complex.im (h5 Complex.I)
    simp at this
    norm_num at this
  · have := congrArg Complex.re (h5 1)
    simp at this
    norm_num at this

lemma half_count_lQ (D : PolySystem.Dims) {z : ℝ × ℝ} (hz : z ∈ lParams) (e : D.tab = lQ z) :
    ∃ K : ℝ, ∀ R : ℝ, |((lQ z).N R : ℝ) - 1 / 2 * (D.surf.count (R / 2) : ℝ)| ≤ K := by
  have h := D.half_count (by rw [e]; exact lQ_hQ hz) (by rw [e]; exact lQ_left hz)
    (by rw [e]; exact lQ_finite_billiard hz) (by rw [e]; exact lQ_finite_axial hz)
  rw [e] at h
  exact h

/-- **the first equality of Lemma 15.2** (tex 5664–5670), for the surface with only its zero marked,
with a bounded error for the horizontal and vertical directions -/
theorem lShapeHalfCount : LShapeHalfCountStatement := fun a b ha ha1 hb hb1 =>
  half_count_lQ _ (z := (a, b)) ⟨⟨ha, ha1⟩, hb, hb1⟩ (lDims_tab ha ha1 hb hb1)

end RationalBilliards
