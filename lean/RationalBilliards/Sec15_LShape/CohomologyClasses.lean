/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CyclicCoversAverage
import RationalBilliards.Sec15_LShape.CohomologyModP
import RationalBilliards.Sec14_Billiards.StatementsFromCover

/-!
# The classes `χ ∈ H¹(Z; 𝔽_p)` of a polygonal surface, and the probability `β`

For a connected translation surface glued from polygons (`IsPolygonal`: the sides of each piece form
one cycle), the sides, vertices and pieces are `Cells`.  The nonzero classes are the closed cochains
that are not coboundaries (`NonzeroClass`; every class is counted the same number of times, once for
each coboundary, so an average over them is the average over the nonzero classes).

* `hol_cob`: a coboundary vanishes on every closed trajectory;
* `hasProb_of_crossing`: **`χ(γ) = 0` with probability `β = (p^{2h-1} - 1)/(p^{2h} - 1)`, for every
  cylinder** (tex 6131–6136), if the genus read from Euler's formula is `h` and
* `cyclic_average_classes`, `convergesAtRate_of_classes`: Lemma 15.14 with these classes.
-/

open Set Module

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} (S : PolySystem ι)

/-- (D) the oriented sides of the pieces -/
abbrev Side : Type _ := Σ i, {e : ℂ × ℂ // e ∈ S.sides i}

variable {S}

lemma Side.ext' {x y : S.Side} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  obtain ⟨i, e, he⟩ := x
  obtain ⟨j, e', he'⟩ := y
  obtain rfl : i = j := h1
  obtain rfl : e = e' := h2
  rfl

variable (S)

/-- (D) the sides of each piece form one cycle, as for a polygon -/
def IsPolygonal : Prop := ∀ i, (S.sides i).Nonempty ∧
  ∃ c : Equiv.Perm {e : ℂ × ℂ // e ∈ S.sides i}, (∀ e, (c e).1.1 = e.1.2) ∧
    ∀ e e', ∃ k : ℕ, (c ^ k) e = e'

/-- (D) the pieces are connected through the gluings (as in `IsDoubleZeroSurface`) -/
def IsLinked : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => ∃ e ∈ S.sides a, S.next a e = b) i j

/-- (D) the vertices: the classes of corners -/
abbrev Vertex : Type _ := ↥(S.cornerClass '' S.cornerSet)

variable {S}

/-- (D) the glued side -/
def glueSide (hS : S.IsTranslationSurface) (x : S.Side) : S.Side :=
  ⟨S.next x.1 x.2.1, S.glue x.1 x.2.1, hS.glued_mem x.1 _ x.2.2⟩

lemma cornerClass_eq {v w : ι × ℂ} (h : S.CornerStep v w) : S.cornerClass v = S.cornerClass w := by
  ext u
  exact ⟨fun hu => ((Relation.EqvGen.rel _ _ h).symm).trans _ _ _ hu,
    fun hu => (Relation.EqvGen.rel _ _ h).trans _ _ _ hu⟩

/-- (D) the cell structure of the surface -/
noncomputable def cells (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked) :
    Cells S.Side S.Vertex ι where
  τ := glueSide hS
  ττ x := Side.ext' (hS.next_next x.1 _ x.2.2) (by
    show S.glue (S.next x.1 x.2.1) (S.glue x.1 x.2.1) = x.2.1
    have h1 : S.shift (S.next x.1 x.2.1) (S.glue x.1 x.2.1) = -S.shift x.1 x.2.1 :=
      hS.shift_glued x.1 _ x.2.2
    unfold glue at h1 ⊢
    rw [h1]
    ext1 <;> simp)
  τ_ne x h := by
    have h1 : S.glue x.1 x.2.1 = x.2.1 := by
      have := congrArg (fun y : S.Side => y.2.1) h
      exact this
    have h2 : x.2.1.2 + S.shift x.1 x.2.1 = x.2.1.1 := congrArg Prod.fst h1
    have h3 : x.2.1.1 + S.shift x.1 x.2.1 = x.2.1.2 := congrArg Prod.snd h1
    refine hS.wellFormed.side_ne x.1 _ x.2.2 ?_
    linear_combination (1 / 2 : ℂ) * h3 - (1 / 2 : ℂ) * h2
  rot := Equiv.sigmaCongrRight fun i => (hP i).2.choose
  start x := ⟨S.cornerClass (x.1, x.2.1.1), (x.1, x.2.1.1), ⟨x.2.1, x.2.2, Or.inl rfl⟩, rfl⟩
  start_surj := by
    rintro ⟨_, ⟨i, q⟩, ⟨e, he, h⟩, rfl⟩
    rcases h with h | h
    · obtain rfl : q = e.1 := h
      exact ⟨⟨i, e, he⟩, rfl⟩
    · obtain rfl : q = e.2 := h
      exact ⟨glueSide hS ⟨i, e, he⟩, Subtype.ext (cornerClass_eq
        (v := (i, e.2)) (w := (S.next i e, e.2 + S.shift i e)) ⟨e, he, Or.inr rfl, rfl⟩).symm⟩
  face := Sigma.fst
  face_surj i := let ⟨e, he⟩ := (hP i).1; ⟨⟨i, e, he⟩, rfl⟩
  face_rot _ := rfl
  start_rot x := Subtype.ext (by
    show S.cornerClass (x.1, ((hP x.1).2.choose x.2).1.1) =
      S.cornerClass (S.next x.1 x.2.1, x.2.1.2 + S.shift x.1 x.2.1)
    rw [(hP x.1).2.choose_spec.1]
    exact cornerClass_eq ⟨x.2.1, x.2.2, Or.inr rfl, rfl⟩)
  conn := by
    -- within one piece
    have h1 : ∀ i (e e' : {e : ℂ × ℂ // e ∈ S.sides i}), Relation.ReflTransGen
        (fun a b : S.Side => b = Equiv.sigmaCongrRight (fun i => (hP i).2.choose) a ∨
          b = glueSide hS a) ⟨i, e⟩ ⟨i, e'⟩ := fun i e e' => by
      obtain ⟨k, rfl⟩ := (hP i).2.choose_spec.2 e e'
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        refine ih.tail (Or.inl ?_)
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
    rintro ⟨i, e⟩ ⟨j, e'⟩
    have h2 := hL i j
    induction h2 with
    | refl => exact h1 i e e'
    | tail _ h ih =>
      obtain ⟨f, hf, rfl⟩ := h
      exact ((ih ⟨f, hf⟩).tail (Or.inr rfl)).trans (h1 _ _ _)

/-! ### Cochains as functions of the sides -/

variable {p : ℕ}

open Classical in
/-- (D) values on the sides, extended by zero -/
noncomputable def ofSide (x : S.Side → ZMod p) (i : ι) (e : ℂ × ℂ) : ZMod p :=
  if h : e ∈ S.sides i then x ⟨i, e, h⟩ else 0

lemma ofSide_mem (x : S.Side → ZMod p) {i : ι} {e : ℂ × ℂ} (h : e ∈ S.sides i) :
    ofSide x i e = x ⟨i, e, h⟩ := by
  unfold ofSide; simp only [h, ↓reduceDIte]

lemma stepχ_ofSide (x : S.Side → ZMod p) {a : State ι} (h : S.RegularHit a) :
    S.stepχ (ofSide x) a = x ⟨a.piece, h.2.choose, h.2.choose_spec.1⟩ := by
  unfold stepχ
  simp only [h, ↓reduceDIte]
  exact ofSide_mem x _

lemma stepχ_of_not (χ : ι → ℂ × ℂ → ZMod p) {a : State ι} (h : ¬ S.RegularHit a) :
    S.stepχ χ a = 0 := by
  unfold stepχ
  simp only [h, ↓reduceDIte]

/-- (D) the value on `n` crossings as a linear form -/
noncomputable def monL (p : ℕ) (a : State ι) (n : ℕ) : (S.Side → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun x := S.mon (ofSide x) a n
  map_add' x y := by
    induction n with
    | zero => simp [mon]
    | succ n ih =>
      simp only [mon, ih]
      cases S.orbit a n with
      | none => simp
      | some b =>
        show _ + S.stepχ (ofSide (x + y)) b =
          _ + S.stepχ (ofSide x) b + (_ + S.stepχ (ofSide y) b)
        by_cases h : S.RegularHit b
        · rw [stepχ_ofSide _ h, stepχ_ofSide _ h, stepχ_ofSide _ h, Pi.add_apply]; ring
        · rw [stepχ_of_not _ h, stepχ_of_not _ h, stepχ_of_not _ h]; ring
  map_smul' c x := by
    induction n with
    | zero => simp [mon]
    | succ n ih =>
      simp only [mon, ih]
      cases S.orbit a n with
      | none => simp
      | some b =>
        show _ + S.stepχ (ofSide (c • x)) b = c • (_ + S.stepχ (ofSide x) b)
        by_cases h : S.RegularHit b
        · rw [stepχ_ofSide _ h, stepχ_ofSide _ h, Pi.smul_apply, smul_add]; rfl
        · rw [stepχ_of_not _ h, stepχ_of_not _ h]; simp

/-- (D) the value on the closed trajectory as a linear form -/
noncomputable def holL (p : ℕ) (a : State ι) : (S.Side → ZMod p) →ₗ[ZMod p] ZMod p :=
  monL p a (1 + S.period a) - monL p a 1

lemma holL_apply (a : State ι) (x : S.Side → ZMod p) : holL p a x = S.hol (ofSide x) a := rfl

/-- the value of a coboundary on a path is the difference of the values at the ends -/
lemma mon_cob (hS : S.IsTranslationSurface) (hP : S.IsPolygonal) (hL : S.IsLinked)
    (c : ι → ZMod p) (a : State ι) : ∀ (n : ℕ) (b : State ι), S.orbit a n = some b →
      S.mon (ofSide fun x : S.Side => c ((cells hS hP hL).face ((cells hS hP hL).τ x)) -
        c ((cells hS hP hL).face x)) a n = c b.piece - c a.piece := by
  intro n
  induction n with
  | zero =>
    intro b hb
    obtain rfl : a = b := Option.some.inj hb
    simp [mon]
  | succ n ih =>
    intro b hb
    have hb1 : (S.orbit a n).bind S.step = some b := hb
    obtain ⟨b', hb', hs⟩ := Option.bind_eq_some_iff.1 hb1
    have hreg := regularHit_of_step_eq_some hs
    simp only [mon, ih b' hb', hb', Option.elim]
    rw [stepχ_ofSide _ hreg]
    have h1 : S.next b'.piece hreg.2.choose = b.piece := by
      unfold step at hs
      simp only [hreg, ↓reduceDIte, Option.some.injEq] at hs
      rw [← hs]
    show c b'.piece - c a.piece + (c (S.next b'.piece hreg.2.choose) - c b'.piece) = _
    rw [h1]; ring

section Classes

noncomputable instance [Finite ι] : Fintype S.Side :=
  letI := Fintype.ofFinite ι; inferInstance

variable [Finite ι] [hp : Fact p.Prime] (hS : S.IsTranslationSurface) (hP : S.IsPolygonal)
  (hL : S.IsLinked)

variable (p) in
/-- (D) closed cochains -/
noncomputable def closedCo : Submodule (ZMod p) (S.Side → ZMod p) :=
  open Classical in (cells hS hP hL).closed (ZMod p)

variable (p) in
/-- (D) coboundaries -/
noncomputable def exactCo : Submodule (ZMod p) (S.Side → ZMod p) :=
  (cells hS hP hL).exact (ZMod p)

variable (p) in
/-- (D) **the nonzero classes**: closed cochains that are not coboundaries -/
abbrev NonzeroClass : Type _ :=
  {x : S.Side → ZMod p // x ∈ closedCo p hS hP hL ∧ x ∉ exactCo p hS hP hL}

/-- (D) **Euler's formula with genus `h`**: `#vertices - #edges + #pieces = 2 - 2h` (every edge is
two oriented sides) -/
def HasGenus (S : PolySystem ι) (h : ℕ) : Prop :=
  Nat.card S.Side + 4 = 2 * (S.cornerClass '' S.cornerSet).ncard + 2 * Nat.card ι + 4 * h

lemma isCochain_ofSide {x : S.Side → ZMod p}
    (hx : x ∈ closedCo p hS hP hL) : S.IsCochain (ofSide x) := fun i e he => by
  rw [ofSide_mem x he]
  exact (ofSide_mem x (hS.glued_mem i e he)).trans (hx.1 ⟨i, e, he⟩)

omit [Finite ι] in
/-- **a coboundary vanishes on every closed trajectory** -/
lemma hol_cob {x : S.Side → ZMod p} (hx : x ∈ LinearMap.range ((cells hS hP hL).cob (ZMod p)))
    {a : State ι} (ha : S.IsPeriodic a) : holL p a x = 0 := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨-, hs, hq⟩ := isPeriodicWith_period ha
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  have h1 := mon_cob hS hP hL c a _ b hb
  have h2 := mon_cob hS hP hL c a _ b (hq.trans hb)
  rw [add_comm] at h2
  exact sub_eq_zero.2 (h2.trans h1.symm)

/-- **`χ(γ) = 0` with probability `β`, for every cylinder** (tex 6131–6136).  `hcross` is "its
class is nonzero in `H₁(Z; 𝔽_p)`" (tex 6131–6134). -/
theorem hasProb_of_crossing {h : ℕ} (hh : 1 ≤ h) (hE : S.HasGenus h)
    (hcross : ∀ a : S.periodicStates, ∃ x ∈ closedCo p hS hP hL, S.hol (ofSide x) a.1 ≠ 0)
    [Fintype (NonzeroClass p hS hP hL)] :
    S.HasProb (fun j : NonzeroClass p hS hP hL => ofSide j.1)
      (((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) := by
  classical
  intro F
  obtain ⟨a, rfl⟩ : ∃ a : S.periodicStates, S.fam a = F := Quotient.exists_rep F
  let := Fintype.ofFinite ι
  have : Finite S.Vertex := Finite.of_surjective _ (cells hS hP hL).start_surj
  let := Fintype.ofFinite S.Vertex
  have : Nonempty S.Side := by
    obtain ⟨e, he⟩ := (hP a.1.piece).1
    exact ⟨⟨_, e, he⟩⟩
  have h1 := (cells hS hP hL).finrank_closed (ZMod p) (h := h) (by
    have h2 := hE
    unfold HasGenus at h2
    rw [← Nat.card_coe_set_eq] at h2
    simpa only [Nat.card_eq_fintype_card] using h2)
  have hle : exactCo p hS hP hL ≤ closedCo p hS hP hL :=
    (cells hS hP hL).exact_le_closed (ZMod p)
  obtain ⟨x, hx, hxa⟩ := hcross a
  have h3 := ncard_vanishing (Nat.card_zmod p) hle hh h1 (holL p a.1)
    (fun x hx => hol_cob hS hP hL hx a.2.2.2.2)
    ⟨x, hx, hxa⟩
  have h4 : ({j : NonzeroClass p hS hP hL | Vanishes (ofSide j.1) (S.fam a)}).ncard =
      {x | (x ∈ closedCo p hS hP hL ∧ x ∉ exactCo p hS hP hL) ∧ holL p a.1 x = 0}.ncard := by
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.2, (vanishes_fam hS (isCochain_ofSide hS hP hL j.2.1) a).1 hj⟩
    · rintro ⟨h5, h6⟩
      exact ⟨⟨x, h5⟩, (vanishes_fam hS (isCochain_ofSide hS hP hL h5.1) a).2 h6, rfl⟩
  rw [h4, h3, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

/-- **The average over the nonzero classes**, (15.8) of the paper (tex 6121–6125) -/
theorem cyclic_average_classes {h : ℕ} (hh : 1 ≤ h) (hE : S.HasGenus h)
    (hcross : ∀ a : S.periodicStates, ∃ x ∈ closedCo p hS hP hL, S.hol (ofSide x) a.1 ≠ 0)
    [Fintype (NonzeroClass p hS hP hL)] [Nonempty (NonzeroClass p hS hP hL)] {R : ℝ}
    (hR : 0 < R) :
    (∑ j : NonzeroClass p hS hP hL, (S.cyclicCover (ofSide j.1)).rate R) /
        Fintype.card (NonzeroClass p hS hP hL) =
      p * (((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) * S.rate R +
        (1 - ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) / (p : ℝ) ^ 2 *
          S.rate (R / p) :=
  cyclic_average hS (fun j => isCochain_ofSide hS hP hL j.2.1)
    (hasProb_of_crossing hS hP hL hh hE hcross) hR

/-- **Lemma 15.14, "Consequently"** (tex 6126–6128): if `Φ_{Z_χ}` converges at rate `r` for every
nonzero class `χ`, so does `Φ_Z` -/
theorem convergesAtRate_of_classes {h : ℕ} (hh : 2 ≤ h) (hE : S.HasGenus h)
    (hcross : ∀ a : S.periodicStates, ∃ x ∈ closedCo p hS hP hL, S.hol (ofSide x) a.1 ≠ 0)
    [Fintype (NonzeroClass p hS hP hL)] [Nonempty (NonzeroClass p hS hP hL)] {ρ : ℝ → ℝ}
    (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
    (hc : ∀ j : NonzeroClass p hS hP hL,
      ConvergesAtRate (S.cyclicCover (ofSide j.1)).rate (majorant ρ)) :
    ConvergesAtRate S.rate (majorant ρ) :=
  convergesAtRate_of_covers hS (fun j : NonzeroClass p hS hP hL =>
    isCochain_ofSide hS hP hL j.2.1) hh
    (hasProb_of_crossing hS hP hL (one_le_two.trans hh) hE hcross) hρ hc

end Classes

end PolySystem
end RationalBilliards
