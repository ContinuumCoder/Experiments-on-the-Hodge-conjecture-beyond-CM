import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.DerivedGlobalScalarShift
import MumfordUpstream.DerivedNatIsoShift
import MumfordUpstream.DerivedExactCoefficientGlobalSquare

/-! Restriction of complex scalars on derived sections respects the
canonical cohomological degree shift. -/

namespace MumfordUpstream.ComplexDerivedSectionsShift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.DerivedNatIsoShift
open MumfordUpstream.DerivedGlobalScalarShift
open MumfordUpstream.DerivedExactCoefficientGlobalSquare

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev F (X : TopCat.{0}) := complexSheafUnderlying X
private abbrev V : C ⥤ Ab := forget₂ _ _
private abbrev W (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev G (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab

local instance complexShiftComplexSheaf (X : TopCat.{0}) : HasDerivedCategory (W X) := HasDerivedCategory.standard _
local instance complexShiftAdditiveSheaf (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance complexShiftModule : HasDerivedCategory C := HasDerivedCategory.standard _
local instance complexShiftGroup : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance complexShiftJAdd (X : TopCat.{0}) : (J X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance complexShiftGAdd (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance (priority := 2000) complexShiftStandard {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift F

/-- The usual comparison between complex and underlying additive
derived global sections preserves shifts. -/
theorem forgetDerivedSectionsIso_commShift (X : TopCat.{0}) :
    NatTrans.CommShift (forgetDerivedSectionsIso X).hom ℤ := by
  let e := forgetSectionsIso X
  let a := (rightDerivedCompositionIsoOfExact (J X) V).symm ≪≫ rightDerivedNatIso e
  let b := rightDerivedCompositionIsoOfPreservesInjectives (F X) (G X)
  let : NatTrans.CommShift a.hom ℤ :=
    rightDerivedCompositeComparisonExact_commShift (J X) V (F X ⋙ G X) e
  let : NatTrans.CommShift b.symm.hom ℤ := by
    have h := rightDerivedCompositeComparison_commShift (F X) (G X) (F X ⋙ G X) (Iso.refl _)
    simpa only [Iso.trans_hom,Iso.symm_hom,rightDerivedNatIso_refl_hom,Category.comp_id] using h
  let : NatTrans.CommShift b.hom ℤ := NatTrans.CommShift.of_iso_inv b.symm ℤ
  let : NatTrans.CommShift (a ≪≫ b).hom ℤ := NatTrans.CommShift.comp a.hom b.hom ℤ
  have h : forgetDerivedSectionsIso X = a ≪≫ b := by
    apply Iso.ext
    apply NatTrans.ext
    funext K
    simp only [forgetDerivedSectionsIso,a,b,Iso.trans_hom,NatTrans.comp_app,Category.assoc]
    rfl
  rw [h]
  infer_instance

set_option linter.defProp false in
/-- Removing the normal degree commutes with the underlying additive
cohomology comparison on complex sheaves. -/
def complexSections_shiftTwo (X : TopCat.{0}) (Z : DerivedCategory.Plus (W X)) :=
  letI : NatTrans.CommShift (forgetDerivedSectionsIso X).hom ℤ := forgetDerivedSectionsIso_commShift X
  letI : NatTrans.CommShift (forgetDerivedSectionsIso X).symm.hom ℤ :=
    NatTrans.CommShift.of_iso_inv (forgetDerivedSectionsIso X) ℤ
  scalarGlobalCohomologyIso_shiftTwo (F X) (J X) (G X) V (forgetDerivedSectionsIso X).symm 6 4
    (by decide) Z

#print axioms forgetDerivedSectionsIso_commShift
#print axioms complexSections_shiftTwo

end
end MumfordUpstream.ComplexDerivedSectionsShift
