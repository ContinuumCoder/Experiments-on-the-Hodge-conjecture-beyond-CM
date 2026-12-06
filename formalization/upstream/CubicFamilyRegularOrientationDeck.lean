import MumfordUpstream.CubicFamilyOrientationDeck
import MumfordUpstream.OpenDeckRestriction

/-! The moving normal orientation remains equivariant on the actual open
obtained by deleting the two moving sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.OpenDeckRestriction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev X := ambientTop
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegular q
private abbrev C := ModuleCat.{0} ℚ
private abbrev P := rationalSheafPushforward E.hom
private abbrev R (q : CubicPlaneParameter) := TopCat.Sheaf.pullback C (U q).inclusion'

local instance hasRationalSheafify (Y : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology Y) C := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget C) := preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private theorem ambientSign_mem_sectionRange_iff (q : CubicPlaneParameter) (x : X) :
    E.hom x ∈ range (movingSectionAmbientPoint q.rows q.2) ↔ x ∈ range (movingSectionAmbientPoint q.rows q.2) := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,ambientSignHomeomorphism.injective ?_⟩
    exact (ambientSign_movingSection q.rows q.2 i).trans hi
  · rintro ⟨i,rfl⟩
    exact ⟨i,(ambientSign_movingSection q.rows q.2 i).symm⟩

/-- The restriction of the actual deck homeomorphism to the regular
ambient open of a moving cubic. -/
def cubicFamilyAmbientRegularDeck (q : CubicPlaneParameter) : U q ≃ₜ U q :=
  ambientSignHomeomorphism.subtype (fun x => not_congr (ambientSign_mem_sectionRange_iff q x).symm)

private abbrev e (q : CubicPlaneParameter) : TopCat.of (U q) ≅ TopCat.of (U q) :=
  TopCat.isoOfHomeo (cubicFamilyAmbientRegularDeck q)
private abbrev Q (q : CubicPlaneParameter) := rationalSheafPushforward (e q).hom

theorem cubicFamilyAmbientRegularDeck_square (q : CubicPlaneParameter) :
    (U q).inclusion' ≫ E.hom = (e q).hom ≫ (U q).inclusion' := rfl

/-- The normalized degree-two orientation comparison on the actual regular
ambient open intertwines the two geometric pullbacks. -/
theorem cubicFamilyRegularOrientationMap_deck (q : CubicPlaneParameter) :
    let η := openDeckTopologicalPullbackIso (U q) E (e q) (cubicFamilyAmbientRegularDeck_square q)
    let s := cubicFamilyOrientationMap q
    let d := cubicFamilyRelativeSheafDeck q
    (R q).map s ≫ (R q).map d ≫ η.hom.app (cubicFamilyRelativeSheaf q 2) =
      (R q).map (constantSheafRestriction E.hom) ≫ η.hom.app (constantRationalSheaf X) ≫ (Q q).map ((R q).map s) := by
  intro η s d
  let n := cubicFamilyRelativeSheaf q 2
  let a := constantRationalSheaf X
  have hS : s ≫ d = constantSheafRestriction E.hom ≫ P.map s := cubicFamilyOrientationMap_deck q
  have hη : (R q).map (P.map s) ≫ η.hom.app n = η.hom.app a ≫ (Q q).map ((R q).map s) := η.hom.naturality s
  rw [← Category.assoc,← Functor.map_comp,hS,Functor.map_comp,Category.assoc,hη]

#print axioms cubicFamilyAmbientRegularDeck_square
#print axioms cubicFamilyRegularOrientationMap_deck

end

end MumfordUpstream.CubicAmbientTopology
