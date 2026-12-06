import MumfordUpstream.PositiveCochainDerivedDirectImage
import MumfordUpstream.DerivedPushforwardCoefficient

/-! A positive cochain isomorphism computes the derived direct image
under an exact additive functor. -/

namespace MumfordUpstream.PositiveCochainDerivedDirectImage

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem positiveCochainToRightDerivedPushforward_isIso
    {K : CochainComplex B ℕ} {L : CochainComplex A ℕ}
    (u : K ⟶ (F.mapHomologicalComplex (.up ℕ)).obj L) [IsIso u] :
    IsIso (positiveCochainToRightDerivedPushforward F K L u) := by
  let e := ComplexShape.embeddingUpIntGE 0
  let E := (mapExtendCanonicalIso F L e).inv
  let f := (e.extendFunctor B).map u
  let v : positiveComplex K ⟶ F.mapCochainComplexPlus.obj (positiveComplex L) := ⟨f ≫ E⟩
  letI : IsIso ((CochainComplex.Plus.ι B).map v) := inferInstanceAs (IsIso (f ≫ E))
  letI : IsIso v := isIso_of_reflects_iso v (CochainComplex.Plus.ι B)
  let Q := DerivedCategory.Plus.Q (C := B)
  let η := F.rightDerivedFunctorPlusUnit.app (positiveComplex L)
  letI : IsIso η := isIso_rightDerivedUnit_of_exact F _
  letI : IsIso (Q.map v) := Q.map_isIso v
  exact inferInstanceAs (IsIso (Q.map v ≫ η))

#print axioms positiveCochainToRightDerivedPushforward_isIso

end
end MumfordUpstream.PositiveCochainDerivedDirectImage
