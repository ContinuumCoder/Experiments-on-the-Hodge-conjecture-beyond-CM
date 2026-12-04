import Mumford.RationalCoefficientSheaves

/-! # The localization triangle after forgetting rational scalars -/

namespace MumfordUpstream.NativeSupportTriangle

open CategoryTheory CategoryTheory.Pretriangulated
open Mumford.DerivedOpenSupport Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves

noncomputable section

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (X.Sheaf AddCommGrpCat.{0}) := HasDerivedCategory.standard _

/-- The native support triangle with its rational sheaves viewed as sheaves of additive groups. -/
def rationalSupportForgottenTriangle {U X : TopCat.{0}} (j : U ⟶ X) :
    Triangle (DerivedCategory.Plus (X.Sheaf AddCommGrpCat.{0})) :=
  (rationalSheafForget X).rightDerivedFunctorPlus.mapTriangle.obj (openSupportSheafTriangle j).triangle

theorem rationalSupportForgottenTriangle_distinguished {U X : TopCat.{0}} (j : U ⟶ X) :
    rationalSupportForgottenTriangle j ∈ distTriang _ :=
  (rationalSheafForget X).rightDerivedFunctorPlus.map_distinguished _ (openSupportSheafTriangle j).distinguished

end

end MumfordUpstream.NativeSupportTriangle
