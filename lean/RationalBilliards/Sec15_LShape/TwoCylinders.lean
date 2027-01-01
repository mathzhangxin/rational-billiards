/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.OneCylinder

/-!
# Section 15.2: the surfaces with two horizontal cylinders

`Is2 r u x y p w t₁ t₂ h₁ h₂`: the surface has a cylinder of width `p` and height `h₁`, with the
zero at the corner of `x` as the only one on its lower side, and a cylinder of width `w > p` and
height `h₂`, with the corner of `y` on its lower side; the loop at `y` has length `p` and is glued
to the upper side of the narrow cylinder; `t₁`, `t₂` are the twists.  Every surface that has not one
cylinder has such data (`exists_is2`), they are unique (`Is2.unique`) and determine the surface
(`Is2.conj`).
-/

open Set Function Equiv

namespace RationalBilliards
namespace Sq

section Data

variable {ι : Type} {r u : Perm ι}

variable (r u) in
/-- the data of a two-cylinder surface -/
structure Is2 (x y : ι) (p w t₁ t₂ h₁ h₂ : ℕ) : Prop where
  sx : Sing r u x
  sy : Sing r u y
  gx : gap r u x = p
  px : minimalPeriod r x = p
  gy : gap r u y = p
  py : minimalPeriod r y = w
  hpw : p < w
  hx : ret r u x = h₁
  hy : ret r u y = h₂
  ht₁ : t₁ < p
  ht₂ : t₂ < w
  hTx : (u ^ h₁) ((r ^ t₁) x) = y
  hTy : (u ^ h₂) ((r ^ t₂) y) = x

lemma Is2.map {ι' : Type} {r' u' : Perm ι'} {e : ι ≃ ι'} (hc : Conj r u r' u' e) {x y : ι}
    {p w t₁ t₂ h₁ h₂ : ℕ} (H : Is2 r u x y p w t₁ t₂ h₁ h₂) :
    Is2 r' u' (e x) (e y) p w t₁ t₂ h₁ h₂ where
  sx := (hc.sing x).2 H.sx
  sy := (hc.sing y).2 H.sy
  gx := by rw [hc.gap_eq, H.gx]
  px := by rw [hc.period, H.px]
  gy := by rw [hc.gap_eq, H.gy]
  py := by rw [hc.period, H.py]
  hpw := H.hpw
  hx := by rw [hc.ret_eq, H.hx]
  hy := by rw [hc.ret_eq, H.hy]
  ht₁ := H.ht₁
  ht₂ := H.ht₂
  hTx := by rw [← hc.r_pow, ← hc.u_pow, H.hTx]
  hTy := by rw [← hc.r_pow, ← hc.u_pow, H.hTy]

variable [Finite ι]

namespace Is2

variable {x y : ι} {p w t₁ t₂ h₁ h₂ : ℕ} (H : Is2 r u x y p w t₁ t₂ h₁ h₂)
include H

lemma hp : 0 < p := by have := (gap_spec H.sx).1; rwa [H.gx] at this
lemma sz : Sing r u ((r ^ p) y) := by have := (gap_spec H.sy).2; rwa [H.gy] at this
lemma rx : (r ^ p) x = x := by have := rpow_period (r := r) x; rwa [H.px] at this
lemma ry : (r ^ w) y = y := by have := rpow_period (r := r) y; rwa [H.py] at this

/-- the two rows are different -/
lemma rows (k m : ℕ) : (r ^ k) x ≠ (r ^ m) y := fun e => by
  have := congrArg (minimalPeriod r) e
  rw [period_rpow_eq, period_rpow_eq, H.px, H.py] at this
  exact absurd this H.hpw.ne

lemma ney {k k' : ℕ} (hk : k < w) (hk' : k' < w) (h : k ≠ k') : (r ^ k) y ≠ (r ^ k') y :=
  fun e => h (rpow_inj (by rw [H.py]; exact hk) (by rw [H.py]; exact hk') e)

lemma nex {k k' : ℕ} (hk : k < p) (hk' : k' < p) (h : k ≠ k') : (r ^ k) x ≠ (r ^ k') x :=
  fun e => h (rpow_inj (by rw [H.px]; exact hk) (by rw [H.px]; exact hk') e)

lemma sing_set (h2 : IsH2 r u) : {j | Sing r u j} = {x, y, (r ^ p) y} := by
  have hp := H.hp; have hpw := H.hpw
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro j (rfl | rfl | rfl)
    · exact H.sx
    · exact H.sy
    · exact H.sz
  · rw [h2.2, Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩]
    · exact H.rows 0 0
    · exact H.rows 0 p
    · exact H.ney (k := 0) (by omega) (by omega) (by omega)

lemma sing_iff (h2 : IsH2 r u) (j : ι) : Sing r u j ↔ j = x ∨ j = y ∨ j = (r ^ p) y := by
  have := H.sing_set h2
  have h3 : j ∈ {j | Sing r u j} ↔ j ∈ ({x, y, (r ^ p) y} : Set ι) := by rw [this]
  simpa using h3

lemma gz (h2 : IsH2 r u) : gap r u ((r ^ p) y) = w - p := by
  have hp := H.hp; have hpw := H.hpw
  refine gap_of (by omega) ?_ fun k hk hk' hs => ?_
  · rw [pw, Nat.sub_add_cancel hpw.le, H.ry]; exact H.sy
  · rw [pw] at hs
    rcases (H.sing_iff h2 _).1 hs with e | e | e
    · exact H.rows 0 _ e.symm
    · exact H.ney (k' := 0) (by omega) (by omega) (by omega) e
    · exact H.ney (by omega) (by omega) (by omega) e

lemma low_iff (h2 : IsH2 r u) (j : ι) :
    Low r u j ↔ (∃ k < p, (r ^ k) x = j) ∨ ∃ k < w, (r ^ k) y = j := by
  constructor
  · intro hj
    obtain ⟨s, hs, k, hk, rfl⟩ := hj.exists_sing
    rcases (H.sing_iff h2 _).1 hs with rfl | rfl | rfl
    · exact Or.inl ⟨k, by rwa [H.px] at hk, rfl⟩
    · exact Or.inr ⟨k, by rwa [H.py] at hk, rfl⟩
    · refine Or.inr ?_
      rw [pw, ← H.py]
      exact exists_lt_period y _
  · rintro (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩)
    · exact (low_rpow x k).2 H.sx.low
    · exact (low_rpow y k).2 H.sy.low

lemma not_oneCyl : ¬ OneCyl r u := fun h => by
  obtain ⟨k, hk⟩ := h x y H.sx H.sy
  exact H.rows k 0 hk

/-- **the first return** -/
lemma fr_eq (h2 : IsH2 r u) :
    (∀ k < p, fr r u ((r ^ (t₁ + k)) x) = (r ^ k) y) ∧
    (∀ k < p, fr r u ((r ^ (t₂ + k)) y) = (r ^ k) x) ∧
    (∀ k < w - p, fr r u ((r ^ (t₂ + p + k)) y) = (r ^ (p + k)) y) := by
  have hp := H.hp; have hpw := H.hpw
  have hlx : ∀ k, Low r u ((r ^ k) x) := fun k => (low_rpow x k).2 H.sx.low
  have hly : ∀ k, Low r u ((r ^ k) y) := fun k => (low_rpow y k).2 H.sy.low
  have f1 : fr r u ((r ^ t₁) x) = y := by
    unfold fr; rw [ret_rpow H.sx.low, H.hx]; exact H.hTx
  have f2 : fr r u ((r ^ t₂) y) = x := by
    unfold fr; rw [ret_rpow H.sy.low, H.hy]; exact H.hTy
  have p1 := fr_gap (hly t₂) (by rw [f2]; exact H.sx)
  rw [f2, H.gx, pw, Nat.add_comm p t₂, H.rx] at p1
  have f3 : fr r u ((r ^ (t₂ + p)) y) = (r ^ p) y := by
    rcases (H.sing_iff h2 _).1 p1.1 with e | e | e
    · exact absurd e p1.2
    · exact absurd (fr_inj (hly _) (hlx _) (e.trans f1.symm)) (H.rows _ _).symm
    · exact e
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Nat.add_comm t₁ k, ← pw, fr_rpow (hlx t₁), f1]
    intro i hi hi'
    rw [f1]; exact gap_min hi (by rw [H.gy]; omega)
  · rw [Nat.add_comm t₂ k, ← pw, fr_rpow (hly t₂), f2]
    intro i hi hi'
    rw [f2]; exact gap_min hi (by rw [H.gx]; omega)
  · rw [Nat.add_comm (t₂ + p) k, ← pw, fr_rpow (hly _), f3, pw, Nat.add_comm k]
    intro i hi hi'
    rw [f3]; exact gap_min hi (by rw [H.gz h2]; omega)

/-- **the data are unique** -/
lemma unique (h2 : IsH2 r u) {x' y' : ι} {p' w' t₁' t₂' h₁' h₂' : ℕ}
    (H' : Is2 r u x' y' p' w' t₁' t₂' h₁' h₂') :
    p = p' ∧ w = w' ∧ t₁ = t₁' ∧ t₂ = t₂' ∧ h₁ = h₁' ∧ h₂ = h₂' := by
  have hp := H.hp; have hpw := H.hpw
  have hpz : minimalPeriod r ((r ^ p) y) = w := by rw [period_rpow_eq, H.py]
  have hle : ∀ j, Sing r u j → minimalPeriod r j ≤ w := fun j hj => by
    rcases (H.sing_iff h2 _).1 hj with rfl | rfl | rfl
    · rw [H.px]; exact hpw.le
    · exact H.py.le
    · exact hpz.le
  have hlt : minimalPeriod r x' < w := by
    rw [H'.px]; exact H'.hpw.trans_le (H'.py ▸ hle _ H'.sy)
  obtain rfl : x' = x := by
    rcases (H.sing_iff h2 _).1 H'.sx with e | e | e
    · exact e
    · rw [e, H.py] at hlt; omega
    · rw [e, hpz] at hlt; omega
  obtain rfl : p = p' := H.px.symm.trans H'.px
  obtain rfl : h₁ = h₁' := H.hx.symm.trans H'.hx
  obtain rfl : y' = y := by
    rcases (H.sing_iff h2 _).1 H'.sy with e | e | e
    · exact absurd e.symm (H'.rows 0 0)
    · exact e
    · -- `y'` is not the third square
      exfalso
      have h3 := (H'.fr_eq h2).1 0 hp
      have ht := H'.ht₁
      have ht' := H.ht₁
      obtain ⟨k, hk, hk1⟩ : ∃ k < p, (r ^ (t₁' + 0)) x' = (r ^ (t₁ + k)) x' := by
        by_cases h : t₁ ≤ t₁'
        · exact ⟨t₁' - t₁, by omega, by congr 2; omega⟩
        · refine ⟨t₁' + p - t₁, by omega, ?_⟩
          rw [show t₁ + (t₁' + p - t₁) = (t₁' + 0) + p by omega, ← pw r _ p, H.rx]
      rw [hk1, (H.fr_eq h2).1 k hk, e] at h3
      exact H.ney (by omega) hpw hk.ne h3
  obtain rfl : w = w' := H.py.symm.trans H'.py
  obtain rfl : h₂ = h₂' := H.hy.symm.trans H'.hy
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  · exact rpow_inj (by rw [H.px]; exact H.ht₁) (by rw [H.px]; exact H'.ht₁)
      ((u ^ h₁).injective (H.hTx.trans H'.hTx.symm))
  · exact rpow_inj (by rw [H.py]; exact H.ht₂) (by rw [H.py]; exact H'.ht₂)
      ((u ^ h₂).injective (H.hTy.trans H'.hTy.symm))

end Is2

/-! ### Every surface has one or two cylinders -/

lemma gap_inj {i j : ι} (hi : Sing r u i) (hj : Sing r u j)
    (h : (r ^ gap r u i) i = (r ^ gap r u j) j) : i = j := by
  have key : ∀ {i j : ι}, Sing r u i → Sing r u j → gap r u i ≤ gap r u j →
      (r ^ gap r u i) i = (r ^ gap r u j) j → i = j := by
    intro i j hi hj hle h
    have h1 : i = (r ^ (gap r u j - gap r u i)) j := by
      refine (r ^ gap r u i).injective ?_
      rw [pw, Nat.add_sub_cancel' hle]; exact h
    rcases Nat.eq_zero_or_pos (gap r u j - gap r u i) with h3 | h3
    · rw [h3] at h1; exact h1
    · have := (gap_spec hi).1
      exact absurd hi (h1 ▸ gap_min h3 (by omega))
  rcases le_total (gap r u i) (gap r u j) with h1 | h1
  · exact key hi hj h1 h
  · exact (key hj hi h1 h.symm).symm

lemma fr_gap_inj {i j : ι} (hi : Low r u i) (hj : Low r u j) (si : Sing r u (fr r u i))
    (sj : Sing r u (fr r u j))
    (h : (r ^ gap r u (fr r u i)) i = (r ^ gap r u (fr r u j)) j) : i = j := by
  have key : ∀ {i j : ι}, Low r u i → Low r u j → Sing r u (fr r u i) → Sing r u (fr r u j) →
      gap r u (fr r u i) ≤ gap r u (fr r u j) →
      (r ^ gap r u (fr r u i)) i = (r ^ gap r u (fr r u j)) j → i = j := by
    intro i j hi hj si sj hle h
    set g := gap r u (fr r u i)
    set g' := gap r u (fr r u j)
    have g0 : 0 < g := (gap_spec si).1
    have h1 : i = (r ^ (g' - g)) j := by
      refine (r ^ g).injective ?_
      rw [pw, Nat.add_sub_cancel' hle]; exact h
    rcases Nat.eq_zero_or_pos (g' - g) with h3 | h3
    · rw [h3] at h1; exact h1
    · have h4 : fr r u ((r ^ (g' - g)) j) = (r ^ (g' - g)) (fr r u j) :=
        fr_rpow hj fun m hm hm' => gap_min hm (by omega)
      rw [← h1] at h4
      exact absurd si (h4 ▸ gap_min h3 (by omega))
  rcases le_total (gap r u (fr r u i)) (gap r u (fr r u j)) with h1 | h1
  · exact key hi hj si sj h1 h
  · exact (key hj hi sj si h1 h.symm).symm

lemma period_le_gap {j : ι} (hj : Sing r u j) (h : (r ^ gap r u j) j = j) :
    minimalPeriod r j ≤ gap r u j := period_le (gap_spec hj).1 h

lemma gap_le_period {j : ι} (hj : Sing r u j) : gap r u j ≤ minimalPeriod r j := by
  by_contra hlt
  exact gap_min (period_pos (r := r) j) (not_le.1 hlt) (by rw [rpow_period]; exact hj)

/-- **"every surface has one or two horizontal cylinders"** ([LR06, Sections 2–3]) -/
theorem exists_is2 (h2 : IsH2 r u) (h1 : ¬ OneCyl r u) :
    ∃ x y p w t₁ t₂ h₁ h₂, Is2 r u x y p w t₁ t₂ h₁ h₂ := by
  have third : ∀ i j : ι, ∃ k, Sing r u k ∧ k ≠ i ∧ k ≠ j := fun i j => by
    obtain ⟨k, hk, hne⟩ : ∃ k ∈ {j | Sing r u j}, k ∉ ({i, j} : Set ι) := by
      refine Set.exists_mem_notMem_of_ncard_lt_ncard ?_ (Set.toFinite _)
      rw [h2.2]
      exact lt_of_le_of_lt (Set.ncard_insert_le _ _) (by rw [Set.ncard_singleton]; norm_num)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact ⟨k, hk, hne⟩
  -- three different squares at the zero are all
  have all : ∀ {i j k : ι}, Sing r u i → Sing r u j → Sing r u k → i ≠ j → i ≠ k → j ≠ k →
      ∀ l, Sing r u l → l = i ∨ l = j ∨ l = k := by
    intro i j k hi hj hk hij hik hjk l hl
    have h3 : ({i, j, k} : Set ι) = {j | Sing r u j} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro m (rfl | rfl | rfl) <;> assumption
      · rw [h2.2, Set.ncard_eq_three.2 ⟨_, _, _, hij, hik, hjk, rfl⟩]
    have : l ∈ ({i, j, k} : Set ι) := by rw [h3]; exact hl
    simpa using this
  set N : ι → ι := fun j => (r ^ gap r u j) j with hN
  have sN : ∀ {j}, Sing r u j → Sing r u (N j) := fun hj => (gap_spec hj).2
  have iN : ∀ {i j}, Sing r u i → Sing r u j → N i = N j → i = j := fun hi hj h => gap_inj hi hj h
  -- one of the loops is a whole row
  obtain ⟨x, sx, Nx⟩ : ∃ x, Sing r u x ∧ N x = x := by
    by_contra hcon
    push Not at hcon
    refine h1 fun i j hi hj => ?_
    have e1 := hcon i hi
    have e2 := hcon (N i) (sN hi)
    have e3 : N (N i) ≠ i := fun e => by
      obtain ⟨m, hm, m1, m2⟩ := third i (N i)
      obtain ⟨m', hm', m3, m4⟩ : ∃ m', Sing r u m' ∧ m' ≠ i ∧ m' ≠ N i := ⟨m, hm, m1, m2⟩
      rcases all hi (sN hi) hm e1.symm m1.symm m2.symm _ (sN hm) with h | h | h
      · exact m2 (iN hm (sN hi) (h.trans e.symm))
      · exact m1 (iN hm hi h)
      · exact hcon m hm h
    rcases all hi (sN hi) (sN (sN hi)) e1.symm e3.symm e2.symm j hj with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, (pw r _ _ i).symm⟩
  -- the preimages under the first return
  obtain ⟨x', lx, fx⟩ := fr_surj sx.low
  have jump : ∀ {s s' : ι}, Sing r u s → Low r u s' → fr r u s' = s →
      Sing r u (fr r u ((r ^ gap r u s) s')) ∧ fr r u ((r ^ gap r u s) s') ≠ N s := by
    intro s s' hs hl hf
    have := fr_gap hl (by rw [hf]; exact hs)
    rwa [hf] at this
  have jinj : ∀ {s s' l l' : ι}, Sing r u s → Low r u s' → fr r u s' = s →
      Sing r u l → Low r u l' → fr r u l' = l →
      fr r u ((r ^ gap r u s) s') = fr r u ((r ^ gap r u l) l') → s = l := by
    intro s s' l l' hs ls fs hl ll fl h
    have h3 := fr_inj ((low_rpow s' _).2 ls) ((low_rpow l' _).2 ll) h
    have h4 := fr_gap_inj ls ll (by rw [fs]; exact hs) (by rw [fl]; exact hl) (by rwa [fs, fl])
    rw [← fs, ← fl, h4]
  obtain ⟨sz, nz⟩ := jump sx lx fx
  set z' := (r ^ gap r u x) x' with hz'
  set z := fr r u z' with hz
  rw [Nx] at nz
  have lz : Low r u z' := (low_rpow x' _).2 lx
  obtain ⟨y, sy, yx, yz⟩ := third x z
  obtain ⟨y', ly, fy⟩ := fr_surj sy.low
  have al := all sx sz sy nz.symm yx.symm yz.symm
  -- if every loop were a whole row, one row would have three different lengths
  have Nz : N z ≠ z := fun Nz => by
    have Ny : N y = y := by
      rcases al _ (sN sy) with h | h | h
      · exact absurd (iN sy sx (h.trans Nx.symm)) yx
      · exact absurd (iN sy sz (h.trans Nz.symm)) yz
      · exact h
    have ry : ∃ k, (r ^ k) x' = y' := by
      obtain ⟨s1, n1⟩ := jump sy ly fy
      rw [Ny] at n1
      obtain ⟨m, hm⟩ := exists_back (r := r) y' (gap r u y)
      rcases al _ s1 with h | h | h
      · have := fr_inj ((low_rpow y' _).2 ly) lx (h.trans fx.symm)
        exact ⟨m, by rw [← this, hm]⟩
      · have := fr_inj ((low_rpow y' _).2 ly) lz (h.trans hz)
        exact ⟨m + gap r u x, by rw [← pw, ← hz', ← this, hm]⟩
      · exact absurd h n1
    -- the row of `x'` has the period of one loop
    obtain ⟨s, ss, k, -, hk⟩ := lx.exists_sing
    have hper : minimalPeriod r x' = gap r u s := by
      rw [← hk, period_rpow_eq]
      refine le_antisymm (period_le_gap ss ?_) (gap_le_period ss)
      rcases al _ ss with rfl | rfl | rfl
      · exact Nx
      · exact Nz
      · exact Ny
    have fin : ∀ {l l' : ι}, Sing r u l → Low r u l' → fr r u l' = l → N l = l →
        (∃ k, (r ^ k) x' = l') → l ≠ s := by
      rintro l l' sl ll fl Nl ⟨k, rfl⟩ rfl
      refine (jump sl ll fl).2 ?_
      rw [Nl]
      have := rpow_period (r := r) ((r ^ k) x')
      rw [period_rpow_eq, hper] at this
      rw [this]; exact fl
    rcases al _ ss with h | h | h
    · exact fin sx lx fx Nx ⟨0, rfl⟩ h.symm
    · exact fin sz lz rfl Nz ⟨_, rfl⟩ h.symm
    · exact fin sy ly fy Ny ry h.symm
  have Nzy : N z = y := by
    rcases al _ (sN sz) with h | h | h
    · exact absurd (iN sz sx (h.trans Nx.symm)) nz
    · exact absurd h Nz
    · exact h
  have Nyz : N y = z := by
    rcases al _ (sN sy) with h | h | h
    · exact absurd (iN sy sx (h.trans Nx.symm)) yx
    · exact h
    · exact absurd (iN sy sz (h.trans Nzy.symm)) yz
  -- the jumps of `z` and `y`
  have jz : fr r u ((r ^ gap r u z) z') = x := by
    obtain ⟨s1, n1⟩ := jump sz lz rfl
    rw [Nzy] at n1
    rcases al _ s1 with h | h | h
    · exact h
    · exact absurd (jinj sz lz rfl sx lx fx h) nz
    · exact absurd h n1
  have jy : (r ^ gap r u y) y' = y' := by
    obtain ⟨s1, n1⟩ := jump sy ly fy
    rw [Nyz] at n1
    rcases al _ s1 with h | h | h
    · exact absurd (jinj sy ly fy sz lz rfl (h.trans jz.symm)) yz
    · exact absurd h n1
    · exact fr_inj ((low_rpow y' _).2 ly) ly (h.trans fy.symm)
  have pxg : minimalPeriod r x = gap r u x :=
    le_antisymm (period_le_gap sx Nx) (gap_le_period sx)
  have pyg : gap r u y < minimalPeriod r y := by
    refine lt_of_le_of_ne (gap_le_period sy) fun h => yz ?_
    rw [← Nyz]
    have := rpow_period (r := r) y
    rw [← h] at this; exact this.symm
  have pz : minimalPeriod r z = minimalPeriod r y := by rw [← Nyz]; exact period_rpow_eq y _
  have py' : minimalPeriod r y' ≤ gap r u y := period_le (gap_spec sy).1 jy
  -- `y'` is in the row of `x`
  obtain ⟨t₁, ht₁, e1⟩ : ∃ k < minimalPeriod r x, (r ^ k) x = y' := by
    obtain ⟨s, ss, k, hk, hk1⟩ := ly.exists_sing
    have h3 : minimalPeriod r y' = minimalPeriod r s := by rw [← hk1, period_rpow_eq]
    rcases al _ ss with rfl | rfl | rfl
    · exact ⟨k, hk, hk1⟩
    · omega
    · omega
  have h4 : minimalPeriod r y' = minimalPeriod r x := by rw [← e1, period_rpow_eq]
  have gyx : gap r u y = gap r u x := by
    refine le_antisymm ?_ (by omega)
    by_contra hlt
    have h5 : fr r u ((r ^ gap r u x) y') = (r ^ gap r u x) (fr r u y') :=
      fr_rpow ly fun i hi hi' => by rw [fy]; exact gap_min hi (by omega)
    have h6 := rpow_period (r := r) y'
    rw [h4, pxg] at h6
    rw [h6, fy] at h5
    have := period_le (gap_spec sx).1 h5.symm
    omega
  -- `x'` is in the row of `y`
  obtain ⟨t₂, ht₂, e2⟩ : ∃ k < minimalPeriod r y, (r ^ k) y = x' := by
    obtain ⟨s, ss, k, hk, hk1⟩ := lx.exists_sing
    rcases al _ ss with rfl | rfl | rfl
    · exfalso
      have h5 : minimalPeriod r x' = minimalPeriod r s := by rw [← hk1, period_rpow_eq]
      have h6 := rpow_period (r := r) x'
      rw [h5, pxg] at h6
      refine nz ?_
      rw [hz, hz', h6]; exact fx
    · obtain ⟨k', h5, h6⟩ := exists_lt_period (r := r) y (k + gap r u y)
      refine ⟨k', h5, h6.trans ?_⟩
      rw [← pw, show (r ^ gap r u y) y = z from Nyz]; exact hk1
    · exact ⟨k, hk, hk1⟩
  refine ⟨x, y, gap r u x, minimalPeriod r y, t₁, t₂, ret r u x, ret r u y, sx, sy, rfl, pxg, gyx,
    rfl, by omega, rfl, rfl, by omega, ht₂, ?_, ?_⟩
  · rw [← ret_rpow sx.low t₁, e1]; exact fy
  · rw [← ret_rpow sy.low t₂, e2]; exact fx

end Data

/-! ## The model -/

section Model

variable {p w : ℕ}

/-- right on the bottom rows: `[0, p)` is the narrow one, `[p, p + w)` the wide one -/
def f2 (p w m : ℕ) : ℕ := if m + 1 = p then 0 else if m + 1 = p + w then p else m + 1
/-- its inverse -/
def f2' (p w m : ℕ) : ℕ := if m = 0 then p - 1 else if m = p then p + w - 1 else m - 1

/-- right on the bottom rows -/
def R2 (hp : 0 < p) (hw : p < w) : Perm (Fin (p + w)) where
  toFun m := ⟨f2 p w m, by have := m.2; unfold f2; split_ifs <;> omega⟩
  invFun m := ⟨f2' p w m, by have := m.2; unfold f2'; split_ifs <;> omega⟩
  left_inv m := by
    have := m.2
    apply Fin.ext
    change f2' p w (f2 p w m) = m
    unfold f2
    split_ifs <;> (unfold f2'; split_ifs <;> first | omega | contradiction)
  right_inv m := by
    have := m.2
    apply Fin.ext
    change f2 p w (f2' p w m) = m
    unfold f2'
    split_ifs <;> (unfold f2; split_ifs <;> first | omega | contradiction)

/-- the first return on the bottom rows, as numbers -/
def t2 (p w t₁ t₂ m : ℕ) : ℕ :=
  if m < p then p + (if t₁ ≤ m then m - t₁ else m + p - t₁)
  else
    let k := if t₂ ≤ m - p then m - p - t₂ else m - p + w - t₂
    if k < p then k else p + k

/-- its inverse -/
def t2' (p w t₁ t₂ q : ℕ) : ℕ :=
  if q < p then p + (if q + t₂ < w then q + t₂ else q + t₂ - w)
  else if q < p + p then (if q - p + t₁ < p then q - p + t₁ else q - p + t₁ - p)
  else p + (if q - p + t₂ < w then q - p + t₂ else q - p + t₂ - w)

/-- the first return: the upper side of the narrow cylinder is glued to the first `p` squares of the
wide one, with twist `t₁`; the upper side of the wide cylinder to the narrow one and to the rest of
the wide one, with twist `t₂` -/
def T2 (hw : p < w) {t₁ t₂ : ℕ} (ht₁ : t₁ < p) (ht₂ : t₂ < w) : Perm (Fin (p + w)) where
  toFun m := ⟨t2 p w t₁ t₂ m, by have := m.2; unfold t2; dsimp only; split_ifs <;> omega⟩
  invFun m := ⟨t2' p w t₁ t₂ m, by have := m.2; unfold t2'; split_ifs <;> omega⟩
  left_inv m := by
    have := m.2
    apply Fin.ext
    change t2' p w t₁ t₂ (t2 p w t₁ t₂ m) = m
    unfold t2; dsimp only
    split_ifs <;> (unfold t2'; split_ifs <;> omega)
  right_inv m := by
    have := m.2
    apply Fin.ext
    change t2 p w t₁ t₂ (t2' p w t₁ t₂ m) = m
    unfold t2'
    split_ifs <;> (unfold t2; dsimp only; split_ifs <;> omega)

/-- the heights -/
def ht2 (p h₁ h₂ : ℕ) {n : ℕ} (m : Fin n) : ℕ := if m.1 < p then h₁ else h₂

lemma ht2_pos {h₁ h₂ : ℕ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {n : ℕ} (m : Fin n) :
    0 < ht2 p h₁ h₂ m := by
  unfold ht2; split_ifs <;> assumption

lemma ht2_R (hp : 0 < p) (hw : p < w) (h₁ h₂ : ℕ) (m : Fin (p + w)) :
    ht2 p h₁ h₂ (R2 hp hw m) = ht2 p h₁ h₂ m := by
  have := m.2
  have h : f2 p w m < p ↔ m.1 < p := by unfold f2; split_ifs <;> omega
  unfold ht2
  exact if_congr h rfl rfl

/-- the squares of the model -/
abbrev Sq2 (p w h₁ h₂ : ℕ) : Type := SSq (B := Fin (p + w)) (ht2 p h₁ h₂)

/-- right in the model -/
abbrev r2 (hp : 0 < p) (hw : p < w) (h₁ h₂ : ℕ) : Perm (Sq2 p w h₁ h₂) :=
  rS (R2 hp hw) (ht2 p h₁ h₂) (ht2_R hp hw h₁ h₂)

/-- up in the model -/
abbrev u2 (hw : p < w) {t₁ t₂ : ℕ} (ht₁ : t₁ < p) (ht₂ : t₂ < w) {h₁ h₂ : ℕ} (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : Perm (Sq2 p w h₁ h₂) :=
  uS (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂)

/-- **the data determine the surface** -/
theorem Is2.conj {ι : Type} [Finite ι] {r u : Perm ι} (h2 : IsH2 r u) {x y : ι}
    {t₁ t₂ h₁ h₂ : ℕ} (H : Is2 r u x y p w t₁ t₂ h₁ h₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∃ e, Conj (r2 H.hp H.hpw h₁ h₂) (u2 H.hpw H.ht₁ H.ht₂ hh₁ hh₂) r u e := by
  have hp := H.hp; have hpw := H.hpw; have ht₁ := H.ht₁; have ht₂ := H.ht₂
  obtain ⟨e1, e2, e3⟩ := H.fr_eq h2
  refine conj_susp (R2 H.hp H.hpw) (T2 H.hpw H.ht₁ H.ht₂) (ht2 p h₁ h₂) (ht2_pos hh₁ hh₂)
    (ht2_R H.hp H.hpw h₁ h₂) h2
    (φ := fun m => if m.1 < p then (r ^ m.1) x else (r ^ (m.1 - p)) y) ?_ ?_ ?_ ?_ ?_ ?_
  · intro m m' e
    have := m.2; have := m'.2
    dsimp only at e
    apply Fin.ext
    split_ifs at e with c1 c2 c2
    · by_contra hne; exact H.nex c1 c2 hne e
    · exact absurd e (H.rows _ _)
    · exact absurd e.symm (H.rows _ _)
    · by_contra hne; exact H.ney (by omega) (by omega) (by omega) e
  · rintro ⟨m, hm⟩
    change (if f2 p w m < p then (r ^ f2 p w m) x else (r ^ (f2 p w m - p)) y) =
      r (if m < p then (r ^ m) x else (r ^ (m - p)) y)
    unfold f2
    by_cases c1 : m + 1 = p
    · rw [ite_eq_left c1, ite_eq_left hp, ite_eq_left (show m < p by omega), ← Perm.mul_apply,
        ← pow_succ', c1, H.rx]; rfl
    rw [ite_eq_right c1]
    by_cases c2 : m + 1 = p + w
    · rw [ite_eq_left c2, ite_eq_right (lt_irrefl p), ite_eq_right (show ¬ m < p by omega),
        ← Perm.mul_apply, ← pow_succ', show m - p + 1 = w by omega, H.ry, Nat.sub_self]; rfl
    rw [ite_eq_right c2]
    by_cases c3 : m < p
    · rw [ite_eq_left (show m + 1 < p by omega), ite_eq_left c3, ← Perm.mul_apply, ← pow_succ']
    · rw [ite_eq_right (show ¬ m + 1 < p by omega), ite_eq_right c3, ← Perm.mul_apply, ← pow_succ',
        show m + 1 - p = m - p + 1 by omega]
  · rintro ⟨m, hm⟩
    change (if t2 p w t₁ t₂ m < p then (r ^ t2 p w t₁ t₂ m) x else (r ^ (t2 p w t₁ t₂ m - p)) y) =
      fr r u (if m < p then (r ^ m) x else (r ^ (m - p)) y)
    by_cases c1 : m < p
    · -- the narrow cylinder
      obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, k < p ∧ (r ^ m) x = (r ^ (t₁ + k)) x ∧
          t2 p w t₁ t₂ m = p + k := by
        by_cases c : t₁ ≤ m
        · exact ⟨m - t₁, by omega, by rw [Nat.add_sub_cancel' c], by
            unfold t2; rw [ite_eq_left c1, ite_eq_left c]⟩
        · exact ⟨m + p - t₁, by omega, by
            rw [Nat.add_sub_cancel' (by omega), ← pw r m, H.rx], by
            unfold t2; rw [ite_eq_left c1, ite_eq_right c]⟩
      rw [ite_eq_left c1, hk1, e1 k hk, hk2, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    · obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, k < w ∧ (r ^ (m - p)) y = (r ^ (t₂ + k)) y ∧
          t2 p w t₁ t₂ m = if k < p then k else p + k := by
        by_cases c : t₂ ≤ m - p
        · exact ⟨m - p - t₂, by omega, by rw [Nat.add_sub_cancel' c], by
            unfold t2; dsimp only; rw [ite_eq_right c1, ite_eq_left c]⟩
        · exact ⟨m - p + w - t₂, by omega, by
            rw [Nat.add_sub_cancel' (by omega), ← pw r (m - p), H.ry], by
            unfold t2; dsimp only; rw [ite_eq_right c1, ite_eq_right c]⟩
      rw [ite_eq_right c1, hk1, hk2]
      by_cases c2 : k < p
      · rw [ite_eq_left c2, ite_eq_left c2, e2 k c2]
      · have := e3 (k - p) (by omega)
        rw [show t₂ + p + (k - p) = t₂ + k by omega, show p + (k - p) = k by omega] at this
        rw [ite_eq_right c2, ite_eq_right (by omega), Nat.add_sub_cancel_left, this]
  · intro m
    unfold ht2
    split_ifs
    · rw [ret_rpow H.sx.low, H.hx]
    · rw [ret_rpow H.sy.low, H.hy]
  · intro m
    split_ifs
    · exact (low_rpow x _).2 H.sx.low
    · exact (low_rpow y _).2 H.sy.low
  · intro j hj
    rcases (H.low_iff h2 j).1 hj with ⟨k, hk, h3⟩ | ⟨k, hk, h3⟩
    · exact ⟨⟨k, by omega⟩, by dsimp only; rw [ite_eq_left hk]; exact h3⟩
    · exact ⟨⟨p + k, by omega⟩, by
        dsimp only; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact h3⟩

variable (hp : 0 < p) (hw : p < w)

lemma R2_pow_zero (k : ℕ) (hk : k < p) : ((R2 hp hw ^ k) ⟨0, by omega⟩).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change f2 p w _ = _
    rw [ih (by omega)]; unfold f2; split_ifs <;> omega

lemma R2_pow_p (k : ℕ) (hk : k < w) : ((R2 hp hw ^ k) ⟨p, by omega⟩).1 = p + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change f2 p w _ = _
    rw [ih (by omega)]; unfold f2; split_ifs <;> omega

lemma R2_period_zero : (R2 hp hw ^ p) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [pow_succ', Perm.mul_apply]
  change f2 (q + 1) w _ = _
  rw [R2_pow_zero hp hw q (by omega)]; unfold f2; simp

lemma R2_period_p : (R2 hp hw ^ w) ⟨p, by omega⟩ = ⟨p, by omega⟩ := by
  apply Fin.ext
  obtain ⟨q, rfl⟩ : ∃ q, w = q + 1 := ⟨w - 1, by omega⟩
  rw [pow_succ', Perm.mul_apply]
  change f2 p (q + 1) _ = p
  rw [R2_pow_p hp hw q (by omega)]; unfold f2; split_ifs <;> omega

variable {t₁ t₂ h₁ h₂ : ℕ} (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)

lemma sing_T2 (m : Fin (p + w)) :
    Sing (R2 hp hw) (T2 hw ht₁ ht₂) m ↔ m.1 = 0 ∨ m.1 = p ∨ m.1 = p + p := by
  unfold Sing
  rw [Ne, Fin.ext_iff]
  change ¬ (t2' p w t₁ t₂ (f2' p w m) = f2' p w (t2' p w t₁ t₂ m)) ↔ _
  have := m.2
  generalize e1 : f2' p w m = a
  generalize e2 : t2' p w t₁ t₂ m = b
  generalize e3 : t2' p w t₁ t₂ a = c
  generalize e4 : f2' p w b = d
  unfold f2' at e1 e4
  unfold t2' at e2 e3
  split_ifs at e1 <;> split_ifs at e2 <;> split_ifs at e3 <;> split_ifs at e4 <;> omega

theorem isH2_2 : IsH2 (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) := by
  refine isH2_S _ _ _ _ _ ?_ ?_
  · have h1 : ∀ m : Fin (p + w), m.1 < p →
        ∃ v, Walk (R2 hp hw) (T2 hw ht₁ ht₂) ⟨0, by omega⟩ m v := fun m hm => by
      have := walk_rpow (r := R2 hp hw) (u := T2 hw ht₁ ht₂) ⟨0, by omega⟩ m.1
      have e : (R2 hp hw ^ m.1) (⟨0, by omega⟩ : Fin (p + w)) = m :=
        Fin.ext (R2_pow_zero hp hw m.1 hm)
      rw [e] at this; exact ⟨_, this⟩
    have h3 : ∀ m : Fin (p + w), p ≤ m.1 →
        ∃ v, Walk (R2 hp hw) (T2 hw ht₁ ht₂) ⟨p, by omega⟩ m v := fun m hm => by
      have := walk_rpow (r := R2 hp hw) (u := T2 hw ht₁ ht₂) ⟨p, by omega⟩ (m.1 - p)
      have e : (R2 hp hw ^ (m.1 - p)) (⟨p, by omega⟩ : Fin (p + w)) = m :=
        Fin.ext (by have := m.2; rw [R2_pow_p hp hw _ (by omega)]; omega)
      rw [e] at this; exact ⟨_, this⟩
    -- up from the narrow cylinder one reaches the wide one
    have h4 : p ≤ (T2 hw ht₁ ht₂ ⟨0, by omega⟩).1 := by
      change p ≤ t2 p w t₁ t₂ 0
      unfold t2; rw [ite_eq_left hp]; omega
    obtain ⟨v, hv⟩ := h3 _ h4
    have h5 := (Walk.refl (r := R2 hp hw) (u := T2 hw ht₁ ht₂) (i := ⟨0, by omega⟩)).up
    have h6 := h5.trans hv.symm
    have h7 : ∀ m, ∃ v, Walk (R2 hp hw) (T2 hw ht₁ ht₂) ⟨0, by omega⟩ m v := fun m => by
      rcases lt_or_ge m.1 p with hm | hm
      · exact h1 m hm
      · obtain ⟨v', hv'⟩ := h3 m hm; exact ⟨_, h6.trans hv'⟩
    intro m m'
    obtain ⟨a, ha⟩ := h7 m
    obtain ⟨b, hb⟩ := h7 m'
    exact ⟨_, ha.symm.trans hb⟩
  · rw [Set.ncard_eq_three]
    refine ⟨⟨0, by omega⟩, ⟨p, by omega⟩, ⟨p + p, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · ext k
      simp only [Set.mem_ofPred_eq, sing_T2 hp hw ht₁ ht₂, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff]

/-- the data of the model -/
theorem is2_model : ∃ x y, Is2 (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) x y p w t₁ t₂ h₁ h₂ := by
  have h2 := isH2_2 hp hw ht₁ ht₂ hh₁ hh₂
  have hh := ht2_pos (p := p) hh₁ hh₂ (n := p + w)
  let b : Fin (p + w) → Sq2 p w h₁ h₂ := fun m => ⟨(m, 0), hh m⟩
  have binj : ∀ {m m'}, b m = b m' → m = m' := fun h => congrArg (fun q : Sq2 p w h₁ h₂ => q.1.1) h
  have hpow : ∀ k m, (r2 hp hw h₁ h₂ ^ k) (b m) = b ((R2 hp hw ^ k) m) := fun k m =>
    Subtype.ext (rS_pow (R2 hp hw) (ht2 p h₁ h₂) (ht2_R hp hw h₁ h₂) m (hh m) k)
  have hs : ∀ m, Sing (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) (b m) ↔
      m.1 = 0 ∨ m.1 = p ∨ m.1 = p + p := fun m => by
    rw [sing_S, sing_T2 hp hw ht₁ ht₂]; simp
  have hup : ∀ m, (u2 hw ht₁ ht₂ hh₁ hh₂ ^ ht2 p h₁ h₂ m) (b m) = b (T2 hw ht₁ ht₂ m) := fun m =>
    uS_pow_ht (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) hh m
  let o : Fin (p + w) := ⟨0, by omega⟩
  let q : Fin (p + w) := ⟨p, by omega⟩
  have ho : ht2 p h₁ h₂ o = h₁ := ite_eq_left hp
  have hq : ht2 p h₁ h₂ q = h₂ := ite_eq_right (lt_irrefl p)
  have po : ∀ k (hk : k < p), (R2 hp hw ^ k) o = ⟨k, by omega⟩ := fun k hk =>
    Fin.ext (R2_pow_zero hp hw k hk)
  have pq : ∀ k (hk : k < w), (R2 hp hw ^ k) q = ⟨p + k, by omega⟩ := fun k hk =>
    Fin.ext (R2_pow_p hp hw k hk)
  have so := (hs o).2 (Or.inl rfl)
  have sq := (hs q).2 (Or.inr (Or.inl rfl))
  have hlow : ∀ m, Low (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) (b m) := fun m => by
    have := m.2
    rcases lt_or_ge m.1 p with hm | hm
    · have := (low_rpow (b o) m.1).2 so.low
      rwa [hpow, po m.1 hm] at this
    · have h3 := (low_rpow (b q) (m.1 - p)).2 sq.low
      rw [hpow, pq (m.1 - p) (by omega)] at h3
      have e : (⟨p + (m.1 - p), by omega⟩ : Fin (p + w)) = m := Fin.ext (by dsimp only; omega)
      rwa [e] at h3
  have hret : ∀ m, ret (r2 hp hw h₁ h₂) (u2 hw ht₁ ht₂ hh₁ hh₂) (b m) = ht2 p h₁ h₂ m := fun m => by
    refine ret_eq (hh m) ?_ fun y hy hy' => ?_
    · rw [hup]; exact hlow _
    · rw [uS_pow (T2 hw ht₁ ht₂) (ht2 p h₁ h₂) hh m hy', low_S]; omega
  refine ⟨b o, b q, so, sq, ?_, ?_, ?_, ?_, hw, ?_, ?_, ht₁, ht₂, ?_, ?_⟩
  · refine gap_of hp ?_ fun y hy hy' => ?_
    · rw [hpow, R2_period_zero hp hw]; exact so
    · rw [hpow, po y hy', hs]; dsimp only; omega
  · refine period_of hp ?_ fun y hy hy' e => ?_
    · rw [hpow, R2_period_zero hp hw]
    · rw [hpow, po y hy'] at e
      have := congrArg Fin.val (binj e); dsimp only [o] at this; omega
  · refine gap_of hp ?_ fun y hy hy' => ?_
    · rw [hpow, pq p hw, hs]; exact Or.inr (Or.inr rfl)
    · rw [hpow, pq y (by omega), hs]; dsimp only; omega
  · refine period_of (by omega) ?_ fun y hy hy' e => ?_
    · rw [hpow, R2_period_p hp hw]
    · rw [hpow, pq y hy'] at e
      have := congrArg Fin.val (binj e); dsimp only [q] at this; omega
  · rw [hret, ho]
  · rw [hret, hq]
  · rw [hpow, po t₁ ht₁]
    have h3 := hup ⟨t₁, by omega⟩
    rw [show ht2 p h₁ h₂ (⟨t₁, by omega⟩ : Fin (p + w)) = h₁ from ite_eq_left ht₁] at h3
    rw [h3]
    congr 1; apply Fin.ext
    change t2 p w t₁ t₂ t₁ = p
    unfold t2; simp [ht₁]
  · rw [hpow, pq t₂ ht₂]
    have h3 := hup ⟨p + t₂, by omega⟩
    rw [show ht2 p h₁ h₂ (⟨p + t₂, by omega⟩ : Fin (p + w)) = h₂ from
      ite_eq_right (by dsimp only; omega)] at h3
    rw [h3]
    congr 1; apply Fin.ext
    change t2 p w t₁ t₂ (p + t₂) = 0
    unfold t2; simp [hp]

end Model

/-! ## The sums `S` and `P` -/

section Sums

variable {ι : Type} [Fintype ι] {r u : Perm ι} {x y : ι} {p w t₁ t₂ h₁ h₂ : ℕ}

lemma Is2.sumP (H : Is2 r u x y p w t₁ t₂ h₁ h₂) : sumP r u = 0 := by
  unfold Sq.sumP; exact ite_eq_right H.not_oneCyl

lemma Is2.sumS (H : Is2 r u x y p w t₁ t₂ h₁ h₂) (h2 : IsH2 r u) :
    sumS r u = ((p : ℝ)⁻¹) ^ 2 + ((w : ℝ)⁻¹) ^ 2 := by
  classical
  have hp := H.hp; have hpw := H.hpw
  have h1 : (Finset.univ.filter fun j => Low r u j) =
      ((Finset.range p).image fun k => (r ^ k) x) ∪ (Finset.range w).image fun k => (r ^ k) y := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
      Finset.mem_union]
    exact H.low_iff h2 j
  have hd : Disjoint ((Finset.range p).image fun k => (r ^ k) x)
      ((Finset.range w).image fun k => (r ^ k) y) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨m, -, e⟩ := Finset.mem_image.1 hj'
    exact H.rows k m e.symm
  unfold Sq.sumS
  rw [← Finset.sum_filter, h1, Finset.sum_union hd, Finset.sum_image, Finset.sum_image]
  · rw [Finset.sum_congr rfl fun k _ => by rw [period_rpow_eq, H.px],
      Finset.sum_congr (s₁ := Finset.range w) rfl fun k _ => by rw [period_rpow_eq, H.py],
      Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range, nsmul_eq_mul,
      nsmul_eq_mul]
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have : (w : ℝ) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
    field_simp
  · intro k hk k' hk' e
    exact rpow_inj (by rw [H.py]; simpa using hk) (by rw [H.py]; simpa using hk') e
  · intro k hk k' hk' e
    exact rpow_inj (by rw [H.px]; simpa using hk) (by rw [H.px]; simpa using hk') e

end Sums

end Sq
end RationalBilliards
