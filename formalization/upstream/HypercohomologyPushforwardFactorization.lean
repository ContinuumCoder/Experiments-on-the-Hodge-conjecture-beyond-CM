import MumfordUpstream.LastTermHypercohomologyPushforward

/-! The same derived restriction is obtained by first applying a
cochain map and then mapping into direct image. -/

namespace MumfordUpstream.LastTermHypercohomologyPushforward

open CategoryTheory
open MumfordUpstream.DerivedPushforwardCoefficient

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D V : Type*} [Category C] [Category D] [Category V]
  [Abelian C] [Abelian D] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) (F : C ⥤ V) (G : D ⥤ V)
  [P.Additive] [F.Additive] [G.Additive] [P.PreservesInjectiveObjects]
  (e : P ⋙ F ≅ G)

theorem hypercohomologyAlongPushforward_precomp (n : ℤ) {J K : CochainComplex.Plus C}
    {L : CochainComplex.Plus D} (a : J ⟶ K) (b : K ⟶ P.mapCochainComplexPlus.obj L) :
    hypercohomologyAlongPushforward P F G e n (a ≫ b) =
      (DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor V n).map a ≫
        hypercohomologyAlongPushforward P F G e n b := by
  let H := DerivedCategory.Plus.homologyFunctor V n
  let Q := DerivedCategory.Plus.Q (C := C)
  let R := F.rightDerivedFunctorPlus
  let u := P.rightDerivedFunctorPlusUnit.app L
  let v := (derivedPushSectionsIso P F G e).hom.app ((DerivedCategory.Plus.Q (C := D)).obj L)
  change H.map (R.map (Q.map (a ≫ b) ≫ u) ≫ v) =
    H.map (R.map (Q.map a)) ≫ H.map (R.map (Q.map b ≫ u) ≫ v)
  rw [Q.map_comp,Category.assoc,R.map_comp,Category.assoc,H.map_comp]

theorem hypercohomologyAlongPushforward_postcomp (n : ℤ) {K : CochainComplex.Plus C}
    {L M : CochainComplex.Plus D} (b : K ⟶ P.mapCochainComplexPlus.obj L) (c : L ⟶ M) :
    hypercohomologyAlongPushforward P F G e n
        (b ≫ P.mapCochainComplexPlus.map c) =
      hypercohomologyAlongPushforward P F G e n b ≫
        (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor V n).map c := by
  let H := DerivedCategory.Plus.homologyFunctor V n
  let Q := DerivedCategory.Plus.Q (C := C)
  let Q' := DerivedCategory.Plus.Q (C := D)
  let R := F.rightDerivedFunctorPlus
  let S := G.rightDerivedFunctorPlus
  let T := P.rightDerivedFunctorPlus
  let u := P.rightDerivedFunctorPlusUnit
  let v := (derivedPushSectionsIso P F G e).hom
  have hu : Q.map (P.mapCochainComplexPlus.map c) ≫ u.app M =
      u.app L ≫ T.map (Q'.map c) := u.naturality c
  have hv : R.map (T.map (Q'.map c)) ≫ v.app (Q'.obj M) =
      v.app (Q'.obj L) ≫ S.map (Q'.map c) := v.naturality (Q'.map c)
  change H.map (R.map (Q.map (b ≫ P.mapCochainComplexPlus.map c) ≫ u.app M) ≫ v.app (Q'.obj M)) =
    H.map (R.map (Q.map b ≫ u.app L) ≫ v.app (Q'.obj L)) ≫ H.map (S.map (Q'.map c))
  rw [Q.map_comp,Category.assoc,hu,← Category.assoc (Q.map b),R.map_comp,Category.assoc,hv]
  rw [← H.map_comp,Category.assoc]

#print axioms hypercohomologyAlongPushforward_precomp
#print axioms hypercohomologyAlongPushforward_postcomp

end
end MumfordUpstream.LastTermHypercohomologyPushforward
