/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.WeierstrassPoints
import RationalBilliards.Sec15_LShape.PolynomialZeroSets

/-!
# Section 15.3: the cusps of an orbit of square-tiled surfaces

The data of Lemma 15.5 for the constructed surfaces: the cusps are the orbits of the horizontal
twist on the orbit `𝒪` ("These widths count the horizontal twist orbits by their sizes", tex
5786–5787), of index `|𝒪|`; `S` and `P` are constant on them (`sS_shear`, `sP_shear`); the
circumferences and pair sums of a surface are read from its cylinders.
-/

open Set Function Equiv Real Filter Topology

namespace RationalBilliards
namespace Sq

/-! ## The horizontal twist preserves `S` and `P` -/

section Shear

variable {ι : Type} (r u : Perm ι)

lemma low_shear (j : ι) : Low r (u * r⁻¹) j ↔ Low r u j :=
  exists_congr fun _ => sing_shear _

lemma gap_shear (j : ι) : gap r (u * r⁻¹) j = gap r u j := by
  unfold gap
  congr 1; ext k
  exact and_congr Iff.rfl (sing_shear _)

lemma oneCyl_shear : OneCyl r (u * r⁻¹) ↔ OneCyl r u :=
  forall₂_congr fun _ _ => imp_congr (sing_shear _) (imp_congr (sing_shear _) Iff.rfl)

lemma sumS_shear [Fintype ι] : sumS r (u * r⁻¹) = sumS r u := by
  classical
  unfold sumS
  exact Finset.sum_congr rfl fun j _ => if_congr (low_shear r u j) rfl rfl

lemma sumP_shear [Fintype ι] : sumP r (u * r⁻¹) = sumP r u := by
  classical
  unfold sumP
  refine if_congr (oneCyl_shear r u) (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [gap_shear]
  exact if_congr (sing_shear _) rfl rfl

end Shear

lemma sS_shear (Y : Surf) : sS (shear Y) = sS Y :=
  Quotient.inductionOn Y fun A => sumS_shear A.r A.u

lemma sP_shear (Y : Surf) : sP (shear Y) = sP Y :=
  Quotient.inductionOn Y fun A => sumP_shear A.r A.u

/-! ## Circumferences and pair sums -/

/-- the horizontal cylinder circumferences and the pair sums of loop lengths of a surface -/
structure Lens (Y : Surf) where
  /-- the number of horizontal cylinders -/
  nw : ℕ
  /-- their circumferences -/
  wd : Fin nw → ℝ
  wd_pos : ∀ i, 0 < wd i
  S_eq : sS Y = ∑ i, (wd i)⁻¹ ^ 2
  /-- the number of pairs of loops -/
  np : ℕ
  /-- their combined lengths -/
  ps : Fin np → ℝ
  ps_pos : ∀ j, 0 < ps j
  P_eq : sP Y = ∑ j, (ps j)⁻¹ ^ 2

/-- one cylinder, with the loops `a`, `b`, `c`: circumference `a + b + c`, pairs `a + b`, `b + c`,
`c + a` -/
noncomputable def lens1 {a b c t h : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c)
    (hh : 0 < h) : Lens (S1 ha hb hc ht hh) where
  nw := 1
  wd := ![((a + b + c : ℕ) : ℝ)]
  wd_pos i := by
    fin_cases i
    change (0 : ℝ) < ((a + b + c : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < a + b + c)
  S_eq := by
    letI := Fintype.ofFinite (Sq1 a b c h)
    rw [Fin.sum_univ_one]
    have h2 := isH2_1 ha hb hc ht hh
    exact (sS_ofPair h2).trans ((is1_model ha hb hc ht hh).sumS h2)
  np := 3
  ps := ![((a + b : ℕ) : ℝ), ((b + c : ℕ) : ℝ), ((c + a : ℕ) : ℝ)]
  ps_pos j := by
    fin_cases j
    · change (0 : ℝ) < ((a + b : ℕ) : ℝ)
      exact_mod_cast (by omega : 0 < a + b)
    · change (0 : ℝ) < ((b + c : ℕ) : ℝ)
      exact_mod_cast (by omega : 0 < b + c)
    · change (0 : ℝ) < ((c + a : ℕ) : ℝ)
      exact_mod_cast (by omega : 0 < c + a)
  P_eq := by
    letI := Fintype.ofFinite (Sq1 a b c h)
    rw [Fin.sum_univ_three]
    have h2 := isH2_1 ha hb hc ht hh
    exact (sP_ofPair h2).trans ((is1_model ha hb hc ht hh).sumP h2)

/-- two cylinders, of circumferences `p`, `w`: no pairs -/
noncomputable def lens2 {p w t₁ t₂ h₁ h₂ : ℕ} (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p)
    (ht₂ : t₂ < w) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) : Lens (S2 hp hw ht₁ ht₂ hh₁ hh₂) where
  nw := 2
  wd := ![(p : ℝ), (w : ℝ)]
  wd_pos i := by
    fin_cases i
    · change (0 : ℝ) < (p : ℝ)
      exact_mod_cast hp
    · change (0 : ℝ) < (w : ℝ)
      exact_mod_cast hp.trans hw
  S_eq := by
    letI := Fintype.ofFinite (Sq2 p w h₁ h₂)
    obtain ⟨_, _, M⟩ := is2_model hp hw ht₁ ht₂ hh₁ hh₂
    have h2 := isH2_2 hp hw ht₁ ht₂ hh₁ hh₂
    rw [Fin.sum_univ_two]
    exact (sS_ofPair h2).trans (M.sumS h2)
  np := 0
  ps := Fin.elim0
  ps_pos j := j.elim0
  P_eq := by
    letI := Fintype.ofFinite (Sq2 p w h₁ h₂)
    obtain ⟨_, _, M⟩ := is2_model hp hw ht₁ ht₂ hh₁ hh₂
    rw [Fin.sum_univ_zero]
    exact (sP_ofPair (isH2_2 hp hw ht₁ ht₂ hh₁ hh₂)).trans M.sumP

/-- the lengths of a list of cylinder data are those of the surface with these data -/
def IsLens {Y : Surf} (l : Lens Y) : Prop :=
  (∃ (a b c t h : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : t < a + b + c) (hh : 0 < h)
    (e : S1 ha hb hc ht hh = Y), l = e ▸ lens1 ha hb hc ht hh) ∨
  ∃ (p w t₁ t₂ h₁ h₂ : ℕ) (hp : 0 < p) (hw : p < w) (ht₁ : t₁ < p) (ht₂ : t₂ < w) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) (e : S2 hp hw ht₁ ht₂ hh₁ hh₂ = Y), l = e ▸ lens2 hp hw ht₁ ht₂ hh₁ hh₂

lemma exists_lens (Y : Surf) : ∃ l : Lens Y, IsLens l := by
  rcases exists_data Y with ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl⟩ |
    ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl⟩
  · exact ⟨lens1 ha hb hc ht hh, Or.inl ⟨a, b, c, t, h, ha, hb, hc, ht, hh, rfl, rfl⟩⟩
  · exact ⟨lens2 hp hw ht₁ ht₂ hh₁ hh₂,
      Or.inr ⟨p, w, t₁, t₂, h₁, h₂, hp, hw, ht₁, ht₂, hh₁, hh₂, rfl, rfl⟩⟩

/-- **the circumferences and pair sums of a surface**, read from its cylinder data -/
noncomputable def lens (Y : Surf) : Lens Y := (exists_lens Y).choose

lemma isLens (Y : Surf) : IsLens (lens Y) := (exists_lens Y).choose_spec

/-! ## The cusps -/

/-- the surfaces of the orbit `O` with `n` squares -/
noncomputable def orb (n : ℕ) (O : data.Orb) : Finset Surf := data.orbSet n O

/-- the horizontal twist -/
def Twist (Y Y' : Surf) : Prop := Y' = shear Y

/-- (D) **the cusps**: the orbits of the horizontal twist on `𝒪` -/
def Cusp (n : ℕ) (O : data.Orb) : Type := {q : Quot Twist // ∃ Y ∈ orb n O, Quot.mk Twist Y = q}

instance (n : ℕ) (O : data.Orb) : Finite (Cusp n O) := by
  have : {q : Quot Twist | ∃ Y ∈ orb n O, Quot.mk Twist Y = q}.Finite := by
    have h := (orb n O).finite_toSet.image (Quot.mk Twist)
    refine h.subset ?_
    rintro q ⟨Y, hY, rfl⟩; exact ⟨Y, hY, rfl⟩
  exact this.to_subtype

noncomputable instance (n : ℕ) (O : data.Orb) : Fintype (Cusp n O) := Fintype.ofFinite _

/-- a surface of `𝒪` whose horizontal direction represents the cusp -/
noncomputable def Cusp.rep {n : ℕ} {O : data.Orb} (c : Cusp n O) : Surf := c.2.choose

lemma Cusp.mk_rep {n : ℕ} {O : data.Orb} (c : Cusp n O) : Quot.mk Twist c.rep = c.1 :=
  c.2.choose_spec.2

open Classical in
/-- the cusp of the horizontal direction of a surface (of the surface `Y₀` outside of `𝒪`) -/
noncomputable def cuspOf {n : ℕ} {O : data.Orb} (Y₀ : {Y // Y ∈ orb n O}) (Y : Surf) : Cusp n O :=
  if h : Y ∈ orb n O then ⟨Quot.mk Twist Y, Y, h, rfl⟩ else ⟨Quot.mk Twist Y₀.1, Y₀.1, Y₀.2, rfl⟩

lemma sS_eq_of_twist {Y Y' : Surf} (h : Quot.mk Twist Y = Quot.mk Twist Y') : sS Y = sS Y' :=
  congrArg (Quot.lift sS (by rintro Y _ rfl; exact (sS_shear Y).symm)) h

lemma sP_eq_of_twist {Y Y' : Surf} (h : Quot.mk Twist Y = Quot.mk Twist Y') : sP Y = sP Y' :=
  congrArg (Quot.lift sP (by rintro Y _ rfl; exact (sP_shear Y).symm)) h

lemma cuspOf_eq {n : ℕ} {O : data.Orb} (Y₀ : {Y // Y ∈ orb n O}) {Y : Surf} (hY : Y ∈ orb n O) :
    cuspOf Y₀ Y = ⟨Quot.mk Twist Y, Y, hY, rfl⟩ := dite_eq_left hY

lemma mk_rep_cuspOf {n : ℕ} {O : data.Orb} (Y₀ : {Y // Y ∈ orb n O}) {Y : Surf} (hY : Y ∈ orb n O) :
    Quot.mk Twist Y = Quot.mk Twist (cuspOf Y₀ Y).rep := by
  rw [Cusp.mk_rep, cuspOf_eq Y₀ hY]

open Classical in
/-- the width of a cusp: the number of surfaces of the twist orbit ("These widths count the
horizontal twist orbits by their sizes", tex 5786–5787) -/
noncomputable def Cusp.width {n : ℕ} {O : data.Orb} (c : Cusp n O) : ℕ :=
  ((orb n O).filter fun Y => Quot.mk Twist Y = c.1).card

/-- **data for the input `CuspGeom` of Lemma 15.5**: the counting functions of the cusps, Veech's
formula for them, and the comparison of the augmented count with them -/
structure CuspCount (n : ℕ) (O : data.Orb) (z0 : ℝ × ℝ) (aug : ℝ × ℝ → ℝ → ℝ) where
  /-- (D) as in `CuspGeom`: the number of unoriented primitive vectors `v` of the cusp `c` with
  `|D v| ≤ R` -/
  N : Cusp n O → ℝ → ℝ
  /-- Veech's lattice orbit formula ([Le06, Lemma 2 and its proof]), tex 5782–5785, as in
  `CuspGeom`, with the width and the index of the constructed cusps -/
  veech : ∀ c, Tendsto (fun R => N c R / R ^ 2) atTop
    (𝓝 (3 / π * ((c.width : ℝ) / (orb n O).card)))
  /-- (G) the constant of "Omitting the axes costs `O(1)`" -/
  K : ℝ
  /-- (G) tex 5779–5782, 5788–5790, as in `CuspGeom` -/
  aug_le : ∀ L, aug z0 L ≤ ∑ c : Cusp n O, (∑ i, N c (√n * L / (lens c.rep).wd i) +
    (1 / 2) * ∑ j, N c (√n * L / (lens c.rep).ps j)) + K
  /-- (G) tex 5788–5790, "squeezing gives strict cutoffs", as in `CuspGeom` -/
  aug_ge : ∀ L' L, L' < L → ∑ c : Cusp n O, (∑ i, N c (√n * L' / (lens c.rep).wd i) +
    (1 / 2) * ∑ j, N c (√n * L' / (lens c.rep).ps j)) - K ≤ aug z0 L

/-- **the input `CuspGeom` from data for it** -/
noncomputable def CuspCount.toCuspGeom {n : ℕ} {O : data.Orb} {z0 : ℝ × ℝ} {aug : ℝ × ℝ → ℝ → ℝ}
    (C : CuspCount n O z0 aug) (hn : 0 < n) (Y₀ : {Y // Y ∈ orb n O}) :
    CuspGeom data n O z0 aug where
  n_pos := hn
  Cusp := Cusp n O
  rep := Cusp.rep
  cuspOf := cuspOf Y₀
  S_const _ hY := sS_eq_of_twist (mk_rep_cuspOf Y₀ hY)
  P_const _ hY := sP_eq_of_twist (mk_rep_cuspOf Y₀ hY)
  nw c := (lens c.rep).nw
  wd c := (lens c.rep).wd
  wd_pos c := (lens c.rep).wd_pos
  S_rep c := (lens c.rep).S_eq
  np c := (lens c.rep).np
  ps c := (lens c.rep).ps
  ps_pos c := (lens c.rep).ps_pos
  P_rep c := (lens c.rep).P_eq
  N := C.N
  index := (orb n O).card
  width := Cusp.width
  veech := C.veech
  index_eq := rfl
  width_eq c := by
    classical
    refine congrArg Finset.card ?_
    ext Y
    refine Finset.mem_filter.trans (Iff.trans ?_ mem_filterProp.symm)
    refine and_congr_right fun hY => ?_
    change _ ↔ cuspOf Y₀ Y = c
    rw [cuspOf_eq Y₀ hY]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  K := C.K
  aug_le := C.aug_le
  aug_ge := C.aug_ge

end Sq
end RationalBilliards
