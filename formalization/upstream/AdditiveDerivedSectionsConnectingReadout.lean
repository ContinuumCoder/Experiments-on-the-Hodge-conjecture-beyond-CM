import MumfordUpstream.AdditiveDerivedSESConnectingReadout
import MumfordUpstream.DerivedPlusSectionsBoundary

/-! In the ordinary additive coefficient group, applying derived
sections to a short exact triangle preserves the native boundary. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.BoundedBelowShortExactTriangle
open MumfordUpstream.DerivedCompositeShift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev B := AddCommGrpCat.{0}
local instance additiveSectionsConnectingDerived : HasDerivedCategory B := HasDerivedCategory.standard _

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

private abbrev M := F.mapCochainComplexPlus
private abbrev R := F.rightDerivedFunctorPlus
private abbrev u := F.rightDerivedFunctorPlusUnit
private abbrev Q (C : Type*) [Category C] [Abelian C] [HasDerivedCategory C] := DerivedCategory.Plus.Q (C := C)
private abbrev H := DerivedCategory.Plus.homologyFunctor B

local instance additiveSectionsConnectingCommShift : (R F).CommShift ℤ := standardRightDerivedCommShift F
local instance additiveSectionsMapAdditive : (M F).Additive := by
  constructor
  intro X Y a b
  apply (CochainComplex.Plus.ι B).map_injective
  apply HomologicalComplex.Hom.ext
  funext n
  apply F.map_add
local instance additiveSectionsMapZero : (M F).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

variable (S : ShortComplex (CochainComplex.Plus A))

private abbrev T := S.map (M F)

/-- The exact cochain sections of a complex compute its derived sections
using the actual sections unit. -/
def additiveDerivedSectionsCochainReadout (K : CochainComplex.Plus A)
    (hK : IsIso ((u F).app K)) (n : ℤ) :
    (H n).obj ((R F).obj ((Q A).obj K)) ≅ ((M F).obj K).obj.homology n :=
  (H n).mapIso (@asIso _ _ _ _ ((u F).app K) hK).symm ≪≫ additivePlusCochainReadout ((M F).obj K) n

/-- The boundary of derived sections, read in the exact cochain
sections of the supported and open injective models. -/
theorem additiveDerivedSectionsConnecting_readout
    (hS : (S.map (CochainComplex.Plus.ι A)).ShortExact)
    (hT : ((T F S).map (CochainComplex.Plus.ι B)).ShortExact)
    (h₁ : IsIso ((u F).app S.X₁)) (h₃ : IsIso ((u F).app S.X₃)) (n : ℤ) :
    (H 0).shiftMap (n := (1 : ℤ))
      ((R F).map (triangle S hS).mor₃ ≫ ((R F).commShiftIso (1 : ℤ)).hom.app ((Q A).obj S.X₁))
      n (n+1) (by omega) ≫ (additiveDerivedSectionsCochainReadout F S.X₁ h₁ (n+1)).hom =
    (additiveDerivedSectionsCochainReadout F S.X₃ h₃ n).hom ≫ hT.δ n (n+1) rfl := by
  let a := @asIso _ _ _ _ ((u F).app S.X₁) h₁
  let b := @asIso _ _ _ _ ((u F).app S.X₃) h₃
  let t := (R F).map (triangle S hS).mor₃ ≫ ((R F).commShiftIso (1 : ℤ)).hom.app ((Q A).obj S.X₁)
  let v := (triangle (T F S) hT).mor₃
  let p := H 0
  have h : b.hom ≫ t = v ≫ a.hom⟦(1 : ℤ)⟧' := mappedTriangleConnecting F S hS hT
  have hc : (H n).map b.hom ≫ p.shiftMap t n (n+1) (by omega) =
      p.shiftMap v n (n+1) (by omega) ≫ (H (n+1)).map a.hom := by
    erw [← p.shiftMap_comp',← p.shiftMap_comp,h]
  let e := additivePlusCochainReadout ((M F).obj S.X₁) (n+1)
  let f := additivePlusCochainReadout ((M F).obj S.X₃) n
  have hv : p.shiftMap v n (n+1) (by omega) ≫ e.hom = f.hom ≫ hT.δ n (n+1) rfl :=
    additivePlusSESConnecting_readout (T F S) hT n
  apply (cancel_epi ((H n).map b.hom)).mp
  change (H n).map b.hom ≫ p.shiftMap t n (n+1) (by omega) ≫ (H (n+1)).map a.inv ≫ e.hom =
    (H n).map b.hom ≫ ((H n).map b.inv ≫ f.hom) ≫ hT.δ n (n+1) rfl
  simp only [Category.assoc]
  erw [reassoc_of% hc, ← (H (n+1)).map_comp_assoc, a.hom_inv_id, (H (n+1)).map_id,
    Category.id_comp, hv, ← (H n).map_comp_assoc, b.hom_inv_id, (H n).map_id,Category.id_comp]

#print axioms additiveDerivedSectionsConnecting_readout

end
end MumfordUpstream.RelativeOpenDeRhamCone
