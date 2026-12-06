import OAI.Algebra.Homology.MapExtend
import MumfordUpstream.DerivedRestrictionAdjunction

/-! A concrete nonnegative cochain map into an ordinary direct image
canonically induces a map into the right-derived direct image. -/

namespace MumfordUpstream.PositiveCochainDerivedDirectImage

open CategoryTheory CategoryTheory.Limits
open OAI.Algebra.Homology.MapExtend

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]

private abbrev E := ComplexShape.embeddingUpIntGE 0

/-- The integer-indexed presentation of a nonnegative cochain complex. -/
def positiveComplex {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℕ) :
    CochainComplex.Plus C := ⟨K.extend E,⟨0,inferInstance⟩⟩

def positiveComplexMap {C : Type*} [Category C] [Abelian C]
    {K L : CochainComplex C ℕ} (u : K ⟶ L) : positiveComplex K ⟶ positiveComplex L :=
  ⟨HomologicalComplex.extendMap u E⟩

variable (P : A ⥤ B) [P.Additive]

/-- The map obtained by extending the source and comparison to integer
cochains, then applying the canonical right-derived direct image unit. -/
def positiveCochainToRightDerivedPushforward (K : CochainComplex B ℕ) (L : CochainComplex A ℕ)
    (u : K ⟶ (P.mapHomologicalComplex (.up ℕ)).obj L) :
    DerivedCategory.Plus.Q.obj (positiveComplex K) ⟶
      P.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (positiveComplex L)) := by
  let e := HomologicalComplex.mapExtendCanonicalIso P L E
  let a : positiveComplex K ⟶ (P.mapCochainComplexPlus).obj (positiveComplex L) :=
    ⟨HomologicalComplex.extendMap u E ≫ e.inv⟩
  exact DerivedCategory.Plus.Q.map a ≫ P.rightDerivedFunctorPlusUnit.app (positiveComplex L)

#print axioms positiveCochainToRightDerivedPushforward

end
end MumfordUpstream.PositiveCochainDerivedDirectImage
