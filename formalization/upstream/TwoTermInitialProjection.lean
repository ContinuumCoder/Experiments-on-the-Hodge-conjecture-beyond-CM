import MumfordUpstream.TwoTermResidueSequence

/-! The first two terms of a bounded-below complex receive a canonical
projection. The component equations give natural maps into two-term
complexes in the same degrees. -/

namespace MumfordUpstream.TwoTermResidueSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.TwoTermHypercohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {C : Type*} [Category C] [Abelian C]

private theorem prev_rel (n : ℤ) : (ComplexShape.up ℤ).Rel (n-1) n := by
  change n-1+1=n
  omega

private theorem prev_ne (n : ℤ) : n-1 ≠ n := by omega

private def doubleProjection {A B : C} {f : A ⟶ B} (K : CochainComplex C ℤ)
    (n : ℤ) [K.IsStrictlyGE (n-1)] (a : K.X (n-1) ⟶ A) (b : K.X n ⟶ B)
    (h : a ≫ f = K.d (n-1) n ≫ b) :
    K ⟶ double f (prev_rel n) where
  f k :=
    if ha : k = n-1 then
      eqToHom (congrArg K.X ha) ≫ a ≫ (doubleXIso₀ f (prev_rel n)).inv ≫
        eqToHom (congrArg (double f (prev_rel n)).X ha.symm)
    else if hb : k = n then
      eqToHom (congrArg K.X hb) ≫ b ≫ (doubleXIso₁ f (prev_rel n) (prev_ne n)).inv ≫
        eqToHom (congrArg (double f (prev_rel n)).X hb.symm)
    else 0
  comm' k l hkl := by
    change k + 1 = l at hkl
    by_cases hk : k = n-1
    · subst k
      have hl : l = n := by omega
      rw [hl]
      simp [double_d _ _ (prev_ne n),prev_ne n,(prev_ne n).symm,Category.assoc,h]
    · by_cases hl : l = n
      · exact (hk (by omega)).elim
      · by_cases hl₀ : l = n-1
        · exact (K.isZero_of_isStrictlyGE (n-1) k (by omega)).eq_of_src _ _
        · rw [double_d_eq_zero₀ _ _ _ _ hk,comp_zero]
          simp [hl,hl₀]

/-- A cochain map to the two-term complex is specified by its first two
components when the source starts in the first retained degree. -/
def initialTwoTermProjection {A B : C} {f : A ⟶ B} (K : CochainComplex.Plus C) (n : ℤ)
    [K.obj.IsStrictlyGE (n-1)] (a : K.obj.X (n-1) ⟶ A) (b : K.obj.X n ⟶ B)
    (h : a ≫ f = K.obj.d (n-1) n ≫ b) : K ⟶ twoTerm f n :=
  (CochainComplex.Plus.fullyFaithfulι C).preimage
    (doubleProjection K.obj n a b h ≫ (twoTermDoubleIso f n).hom)

theorem initialTwoTermProjection_f_isIso {A B : C} {f : A ⟶ B} (K : CochainComplex.Plus C) (n : ℤ)
    [K.obj.IsStrictlyGE (n-1)] (a : K.obj.X (n-1) ⟶ A) (b : K.obj.X n ⟶ B)
    (h : a ≫ f = K.obj.d (n-1) n ≫ b) [IsIso a] [IsIso b]
    (i : ℤ) (hi : i = n - 1 ∨ i = n) :
    IsIso ((initialTwoTermProjection K n a b h).hom.f i) := by
  let p := initialTwoTermProjection K n a b h
  have hP : p.hom = doubleProjection K.obj n a b h ≫ (twoTermDoubleIso f n).hom := by
    exact (CochainComplex.Plus.fullyFaithfulι C).map_preimage _
  haveI : IsIso ((twoTermDoubleIso f n).hom.f i) :=
    (HomologicalComplex.eval C (.up ℤ) i).map_isIso (twoTermDoubleIso f n).hom
  haveI : IsIso ((doubleProjection K.obj n a b h).f i) := by
    rcases hi with ho | ho
    · subst i
      simp only [doubleProjection,dite_eq_left,eqToHom_refl,Category.id_comp,Category.comp_id]
      infer_instance
    · subst i
      simp only [doubleProjection,dif_neg (prev_ne n).symm,dite_eq_left,eqToHom_refl,
        Category.id_comp,Category.comp_id]
      infer_instance
  change IsIso (p.hom.f i)
  rw [hP,comp_f]
  infer_instance

theorem initialTwoTermProjection_f_previous {A B : C} {f : A ⟶ B}
    (K : CochainComplex.Plus C) (n : ℤ) [K.obj.IsStrictlyGE (n-1)]
    (a : K.obj.X (n-1) ⟶ A) (b : K.obj.X n ⟶ B)
    (h : a ≫ f = K.obj.d (n-1) n ≫ b) :
    (initialTwoTermProjection K n a b h).hom.f (n-1) ≫ (twoTermPreviousTermIso f n).hom = a := by
  let p := initialTwoTermProjection K n a b h
  have hP : p.hom = doubleProjection K.obj n a b h ≫ (twoTermDoubleIso f n).hom :=
    (CochainComplex.Plus.fullyFaithfulι C).map_preimage _
  change p.hom.f (n-1) ≫ _ = a
  have h₁ : (twoTermDoubleIso f n).hom.f (n-1) =
      (doubleXIso₀ f (prev_rel n)).hom ≫ (twoTermPreviousTermIso f n).inv := by
    simp only [twoTermDoubleIso,asIso_hom,mkHomFromDouble_f₀]
  rw [hP,comp_f,h₁,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [doubleProjection,dite_eq_left,eqToHom_refl,Category.id_comp,Category.comp_id]
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem initialTwoTermProjection_f_last {A B : C} {f : A ⟶ B}
    (K : CochainComplex.Plus C) (n : ℤ) [K.obj.IsStrictlyGE (n-1)]
    (a : K.obj.X (n-1) ⟶ A) (b : K.obj.X n ⟶ B)
    (h : a ≫ f = K.obj.d (n-1) n ≫ b) :
    (initialTwoTermProjection K n a b h).hom.f n ≫ (twoTermLastTermIso f n).hom = b := by
  let p := initialTwoTermProjection K n a b h
  have hP : p.hom = doubleProjection K.obj n a b h ≫ (twoTermDoubleIso f n).hom :=
    (CochainComplex.Plus.fullyFaithfulι C).map_preimage _
  change p.hom.f n ≫ _ = b
  have h₁ : (twoTermDoubleIso f n).hom.f n =
      (doubleXIso₁ f (prev_rel n) (prev_ne n)).hom ≫ (twoTermLastTermIso f n).inv := by
    simp only [twoTermDoubleIso,asIso_hom,mkHomFromDouble_f₁]
  rw [hP,comp_f,h₁,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [doubleProjection,dif_neg (prev_ne n).symm,dite_eq_left,eqToHom_refl,Category.id_comp,Category.comp_id]
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

#print axioms initialTwoTermProjection
#print axioms initialTwoTermProjection_f_isIso
#print axioms initialTwoTermProjection_f_previous
#print axioms initialTwoTermProjection_f_last

end
end MumfordUpstream.TwoTermResidueSequence
