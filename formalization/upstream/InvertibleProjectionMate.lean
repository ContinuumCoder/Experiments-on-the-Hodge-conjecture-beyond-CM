import OAI.AlgebraicGeometry.SheafCohomology.Projective.EquivalenceRightAdjointMate

/-! The counit equation characterizes the projection isomorphism
defined using the right mate of the inverse tensor equivalence. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicGeometry.SheafCohomology.Projective.EquivalenceRightAdjointMate

universe u₁ u₂ v₁ v₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

noncomputable section

theorem inverseEquivalenceCommutesWithRightAdjoint_counit
    (EC : C ≌ C) (ED : D ≌ D) (L : C ⥤ D) (U : D ⥤ C) (adj : L ⊣ U)
    (h : EC.functor ⋙ L ≅ L ⋙ ED.functor) (d : D) :
    let r := inverseEquivalenceCommutesWithRightAdjoint EC ED L U adj h
    ED.functor.map (L.map (r.hom.app d)) ≫
      ED.functor.map (adj.counit.app (ED.inverse.obj d)) ≫ ED.counit.app d =
      h.inv.app (EC.inverse.obj (U.obj d)) ≫ L.map (EC.counit.app (U.obj d)) ≫ adj.counit.app d := by
  let A := EC.toAdjunction.comp adj
  let B := adj.comp ED.toAdjunction
  let K := A.ofNatIsoLeft h
  let r := inverseEquivalenceCommutesWithRightAdjoint EC ED L U adj h
  have hr := K.rightAdjointUniq_hom_app_counit B d
  change ED.functor.map (L.map (r.hom.app d)) ≫ B.counit.app d = K.counit.app d at hr
  have hb : B.counit.app d = ED.functor.map (adj.counit.app (ED.inverse.obj d)) ≫ ED.counit.app d :=
    adj.comp_counit_app ED.toAdjunction d
  have ha : A.counit.app d = L.map (EC.counit.app (U.obj d)) ≫ adj.counit.app d :=
    EC.toAdjunction.comp_counit_app adj d
  have hk : K.counit.app d = h.inv.app (EC.inverse.obj (U.obj d)) ≫ A.counit.app d := rfl
  rwa [hb,hk,ha] at hr

#print axioms inverseEquivalenceCommutesWithRightAdjoint_counit

end
end MumfordUpstream
