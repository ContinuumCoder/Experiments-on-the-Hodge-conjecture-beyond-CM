import OAI.AlgebraicGeometry.SheafCohomology.Cech.Differential
import Mathlib.Tactic.Abel

/-! # Low-degree Čech equations on smaller open sets -/

namespace MumfordUpstream.CubicAnalyticCechRestrictions

open CategoryTheory Opposite CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.SheafCohomology

universe u

noncomputable section

variable {T : Type u} [TopologicalSpace T] {ι : Type u}
variable (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (U : ι → Opens T)

abbrev TupleOpen {n : ℕ} (t : Fin (n + 1) → ι) := ∏ᶜ fun k => U (t k)

abbrev Sections (V : Opens T) := ↥(P.obj (op V))

abbrev Cochain (n : ℕ) := ↥(((cechComplexFunctor U).obj P).X n)

abbrev delete {n : ℕ} (t : Fin (n + 2) → ι) (k : Fin (n + 2)) : Fin (n + 1) → ι :=
  t ∘ (SimplexCategory.δ k).toOrderHom

noncomputable def restrict {V W : Opens T} (h : V ≤ W) : Sections P W →+ Sections P V :=
  (P.map (homOfLE h).op).hom

@[simp]
theorem restrict_self (V : Opens T) (a : Sections P V) : restrict P le_rfl a = a := by
  change P.map (𝟙 (op V)) a = a
  rw [P.map_id]
  rfl

@[simp]
theorem restrict_restrict {V W X : Opens T} (h₁ : V ≤ W) (h₂ : W ≤ X) (a : Sections P X) :
    restrict P h₁ (restrict P h₂ a) = restrict P (h₁.trans h₂) a := by
  change P.map (homOfLE h₁).op (P.map (homOfLE h₂).op a) = P.map (homOfLE (h₁.trans h₂)).op a
  rw [← ConcreteCategory.comp_apply, ← P.map_comp]
  rfl

theorem le_tupleOpen {n : ℕ} {V : Opens T} {t : Fin (n + 1) → ι}
    (h : ∀ k, V ≤ U (t k)) : V ≤ TupleOpen U t := by
  rw [TupleOpen, Cech.Cochains.TopologicalSpace.Opens.piObj_eq_iInf]
  exact le_iInf h

theorem tupleOpen_le {n : ℕ} (t : Fin (n + 1) → ι) (k : Fin (n + 1)) :
    TupleOpen U t ≤ U (t k) := by
  rw [TupleOpen, Cech.Cochains.TopologicalSpace.Opens.piObj_eq_iInf]
  exact iInf_le _ k

noncomputable def cochainOn {n : ℕ} (z : Cochain P U n) {V : Opens T}
    (t : Fin (n + 1) → ι) (h : V ≤ TupleOpen U t) : Sections P V :=
  restrict P h (Cech.Cochains.TopologicalSpace.cechCochainAddEquiv P U n z t)

theorem cochainOn_congr {n : ℕ} (z : Cochain P U n) {V : Opens T} {t s : Fin (n + 1) → ι}
    (h : V ≤ TupleOpen U t) (h' : V ≤ TupleOpen U s) (e : t = s) :
    cochainOn P U z t h = cochainOn P U z s h' := by
  subst s
  rfl

theorem deletion_le {n : ℕ} {V : Opens T} (t : Fin (n + 2) → ι) (h : V ≤ TupleOpen U t)
    (k : Fin (n + 2)) : V ≤ TupleOpen U (delete t k) := by
  apply le_tupleOpen
  intro j
  change V ≤ U (t ((SimplexCategory.δ k).toOrderHom j))
  exact h.trans (tupleOpen_le U t ((SimplexCategory.δ k).toOrderHom j))

theorem cochainOn_d {n : ℕ} (z : Cochain P U n) {V : Opens T}
    (t : Fin (n + 2) → ι) (h : V ≤ TupleOpen U t) :
    cochainOn P U (((cechComplexFunctor U).obj P).d n (n + 1) z) t h =
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ k.val • cochainOn P U z (delete t k)
        (deletion_le U t h k) := by
  let f (k : Fin (n + 2)) : TupleOpen U t ⟶ TupleOpen U (delete t k) :=
    ((FormalCoproduct.mk _ U).mapPower (SimplexCategory.δ k).toOrderHom.toFun).φ t
  let a (k : Fin (n + 2)) : Sections P (TupleOpen U t) :=
    (-1 : ℤ) ^ k.val • P.map (f k).op
      (Cech.Cochains.TopologicalSpace.cechCochainAddEquiv P U n z (delete t k))
  have hdiff : Cech.Cochains.TopologicalSpace.cechCochainAddEquiv P U (n + 1)
      (((cechComplexFunctor U).obj P).d n (n + 1) z) t = ∑ k, a k :=
    Cech.Differential.TopologicalSpace.cechDifferential_apply P U n z t
  change restrict P h _ = _
  rw [hdiff]
  refine (map_sum (restrict P h) a _).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  change restrict P h ((-1 : ℤ) ^ k.val • P.map (f k).op _) = _
  rw [map_zsmul (restrict P h)]
  have hf : f k = homOfLE (leOfHom (f k)) := Subsingleton.elim _ _
  rw [hf]
  change (-1 : ℤ) ^ k.val • restrict P h (restrict P (leOfHom (f k)) _) = _
  rw [restrict_restrict]
  rfl

abbrev one (a : ι) : Fin 1 → ι := ![a]
abbrev two (a b : ι) : Fin 2 → ι := ![a,b]
abbrev three (a b c : ι) : Fin 3 → ι := ![a,b,c]

theorem one_le {V : Opens T} {a : ι} (ha : V ≤ U a) : V ≤ TupleOpen U (one a) :=
  le_tupleOpen U (fun k => by fin_cases k; exact ha)

theorem two_le {V : Opens T} {a b : ι} (ha : V ≤ U a) (hb : V ≤ U b) :
    V ≤ TupleOpen U (two a b) := by
  apply le_tupleOpen
  intro k
  fin_cases k <;> assumption

theorem three_le {V : Opens T} {a b c : ι} (ha : V ≤ U a) (hb : V ≤ U b) (hc : V ≤ U c) :
    V ≤ TupleOpen U (three a b c) := by
  apply le_tupleOpen
  intro k
  fin_cases k <;> assumption

noncomputable def zeroOn (v : Cochain P U 0) {V : Opens T} {a : ι} (ha : V ≤ U a) : Sections P V :=
  cochainOn P U v (one a) (one_le U ha)

noncomputable def pairOn (z : Cochain P U 1) {V : Opens T} {a b : ι}
    (ha : V ≤ U a) (hb : V ≤ U b) : Sections P V := cochainOn P U z (two a b) (two_le U ha hb)

@[simp]
theorem restrict_pairOn (z : Cochain P U 1) {V W : Opens T} (h : V ≤ W) {a b : ι}
    (ha : W ≤ U a) (hb : W ≤ U b) : restrict P h (pairOn P U z ha hb) =
      pairOn P U z (h.trans ha) (h.trans hb) := by
  unfold pairOn cochainOn
  rw [restrict_restrict]

theorem pairOn_boundary (v : Cochain P U 0) {V : Opens T} {a b : ι}
    (ha : V ≤ U a) (hb : V ≤ U b) :
    pairOn P U (((cechComplexFunctor U).obj P).d 0 1 v) ha hb =
      zeroOn P U v hb - zeroOn P U v ha := by
  unfold pairOn zeroOn
  rw [cochainOn_d, Fin.sum_univ_two]
  simp only [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl,
    pow_zero, pow_one, one_zsmul, neg_one_zsmul, sub_eq_add_neg]
  have h₀ := cochainOn_congr P U v (deletion_le U (two a b) (two_le U ha hb) 0)
    (one_le U hb) (show delete (two a b) 0 = one b by funext k; fin_cases k; rfl)
  have h₁ := cochainOn_congr P U v (deletion_le U (two a b) (two_le U ha hb) 1)
    (one_le U ha) (show delete (two a b) 1 = one a by funext k; fin_cases k; rfl)
  rw [h₀, h₁]

theorem pairOn_cycle (z : Cochain P U 1) (hz : ((cechComplexFunctor U).obj P).d 1 2 z = 0)
    {V : Opens T} {a b c : ι} (ha : V ≤ U a) (hb : V ≤ U b) (hc : V ≤ U c) :
    pairOn P U z ha hc = pairOn P U z ha hb + pairOn P U z hb hc := by
  have h := cochainOn_d P U z (three a b c) (three_le U ha hb hc)
  rw [hz, cochainOn, map_zero, Pi.zero_apply, map_zero, Fin.sum_univ_three] at h
  simp only [show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl, pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by decide,
    one_zsmul, neg_one_zsmul] at h
  have h₀ := cochainOn_congr P U z (deletion_le U (three a b c) (three_le U ha hb hc) 0)
    (two_le U hb hc) (show delete (three a b c) 0 = two b c by
      funext k; fin_cases k <;> rfl)
  have h₁ := cochainOn_congr P U z (deletion_le U (three a b c) (three_le U ha hb hc) 1)
    (two_le U ha hc) (show delete (three a b c) 1 = two a c by
      funext k; fin_cases k <;> rfl)
  have h₂ := cochainOn_congr P U z (deletion_le U (three a b c) (three_le U ha hb hc) 2)
    (two_le U ha hb) (show delete (three a b c) 2 = two a b by
      funext k; fin_cases k <;> rfl)
  unfold pairOn
  have hh := h.symm
  rw [h₀, h₁, h₂] at hh
  apply sub_eq_zero.mp
  calc
    _ = -(cochainOn P U z (two b c) (two_le U hb hc) +
      -cochainOn P U z (two a c) (two_le U ha hc) +
      cochainOn P U z (two a b) (two_le U ha hb)) := by abel
    _ = 0 := by rw [hh, neg_zero]

end

end MumfordUpstream.CubicAnalyticCechRestrictions
