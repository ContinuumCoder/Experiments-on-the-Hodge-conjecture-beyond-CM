import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnderlyingAdditiveSheafExactness

/-! Exactness of the underlying additive sheaf of a module on a ringed space.
The reflector argument is adapted from OpenAI's
`UnderlyingAdditiveSheafExactness`, itself based on AINTLIB's
`SchemeModuleSheaf.lean` (Apache 2.0). -/

namespace MumfordUpstream.RingedSpaceUnderlyingAdditiveExactness

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u₁ u₂ u₃ v₁ v₂ v₃ w w'

private theorem preservesColimitsOfShape_of_reflector_comp
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (R : C ⥤ D) [Reflective R]
    {J : Type w} [Category.{w'} J] (F : C ⥤ E)
    [PreservesColimitsOfShape J (reflector R ⋙ F)] [HasColimitsOfShape J D] :
    PreservesColimitsOfShape J F := by
  constructor
  intro K
  refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ _
    (NatIso.hcomp (asIso (𝟙 K)) (asIso (reflectorAdjunction R).counit).symm).symm
      ⟨fun hK ↦ ⟨?_⟩⟩
  let hR := colimit.isColimit (K ⋙ R)
  let e := IsColimit.uniqueUpToIso (isColimitOfPreserves (reflector R) hR) hK
  have h := IsColimit.ofIsoColimit
    (isColimitOfPreserves (reflector R ⋙ F) hR)
    (Functor.mapCoconeMapCocone (H := reflector R) (H' := F)
      (colimit.cocone (K ⋙ R))).symm
  exact IsColimit.ofIsoColimit h ((Cocone.functoriality _ F).mapIso e)

theorem preservesColimitsToSheaf (T : Type) [TopologicalSpace T]
    (R : Sheaf (Opens.grothendieckTopology T) RingCat.{0}) :
    PreservesColimits (SheafOfModules.toSheaf.{0} R) := by
  let : Reflective (SheafOfModules.forget.{0} R) :=
    { L := PresheafOfModules.sheafification (𝟙 R.obj)
      adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj) }
  have : PreservesColimits (reflector (SheafOfModules.forget.{0} R) ⋙
      SheafOfModules.toSheaf.{0} R) :=
    comp_preservesColimits (PresheafOfModules.toPresheaf R.obj)
      (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat)
  exact ⟨preservesColimitsOfShape_of_reflector_comp (SheafOfModules.forget R) _⟩

#print axioms preservesColimitsToSheaf

end MumfordUpstream.RingedSpaceUnderlyingAdditiveExactness
