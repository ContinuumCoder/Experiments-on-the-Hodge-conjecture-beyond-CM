import MumfordUpstream.CurveDirectImageStalkNaturality
import MumfordUpstream.CurveOddCoefficientImage

/-! The odd restriction on the fourth higher direct image is the
actual odd restriction on fourth Betti cohomology of each fibre. -/

namespace MumfordUpstream.CurveOddRestrictionFibre

open CategoryTheory TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.CurveDirectImageStalkNaturality
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C (S : TopCat.{0}) := RationalSheaves S
local instance (S : TopCat.{0}) : HasDerivedCategory (C S) := HasDerivedCategory.standard _
private abbrev T {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R S ⋙ stalkFunctor R s
private abbrev H (S : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (C S) n
local instance (S : TopCat.{0}) : (TopCat.Sheaf.forget R S).Additive where map_add := rfl

variable {X U S : TopCat.{0}}
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace U] [StronglyLocallyContractibleSpace U] [MetrizableSpace U]
  (i : U ⟶ X) (f : X ⟶ S) (d : X ⟶ X) (hd : d ≫ f = f)
  (J : InjectiveResolution (constantRationalSheaf X))
  (I : InjectiveResolution (constantRationalSheaf U))

/-- Subtraction of the native involution followed by restriction has
the same normalization as subtraction on the actual Betti fibre. -/
theorem sourceOddRestriction_stalkToFibre (n : ℕ) (s : S) :
    (T s).map ((H S (n : ℤ)).map ((𝟙 _ - sourceOverEndomorphism f d hd) ≫ sourceRestriction i f)) ≫
      derivedStalkToFiberBetti (i ≫ f) I n s =
    derivedStalkToFiberBetti f J n s ≫
      (𝟙 _ - Functor.singularCohomologyPullback Q (fibreEndomorphism f d hd s) n) ≫
      Functor.singularCohomologyPullback Q (sourceRestriction_fibreMap i f s) n := by
  have hr := sourceRestriction_stalkToFibre i f J I n s
  have hs := sourceOverEndomorphism_stalkToFibre f J d hd n s
  let G := H S (n : ℤ)
  let P := T s
  let v := derivedStalkToFiberBetti f J n s
  let a := Functor.singularCohomologyPullback Q (sourceRestriction_fibreMap i f s) n
  let b := Functor.singularCohomologyPullback Q (fibreEndomorphism f d hd s) n
  change P.map (G.map ((𝟙 _ - sourceOverEndomorphism f d hd) ≫ sourceRestriction i f)) ≫
      derivedStalkToFiberBetti (i ≫ f) I n s = v ≫ (𝟙 _ - b) ≫ a
  rw [G.map_comp,P.map_comp,Category.assoc,hr]
  rw [G.map_sub,P.map_sub,G.map_id,P.map_id,Preadditive.sub_comp,Category.id_comp,
    ← Category.assoc (P.map (G.map (sourceOverEndomorphism f d hd))),hs]
  rw [← Category.assoc v,Preadditive.comp_sub,Category.comp_id,Preadditive.sub_comp,Category.assoc]

#print axioms sourceOddRestriction_stalkToFibre

end
end MumfordUpstream.CurveOddRestrictionFibre
