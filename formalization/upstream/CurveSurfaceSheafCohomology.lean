import MumfordUpstream.CurveSurfaceOpenCochainSquare

/-! The genuine derived surface map, expressed on the homology of the
sheafified ordinary cochain complexes. -/

namespace MumfordUpstream.CurveSurfaceSheafCohomology

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveFamilyCochainAction
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveSurfaceOpenCochainSquare
open MumfordUpstream.SurfaceCochainShift MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev e := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)
private abbrev S₀ (S : TopCat.{0}) := RationalSheaves S

local instance (S : TopCat.{0}) : HasDerivedCategory (S₀ S) := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (S : TopCat.{0}) : (presheafToSheaf (Opens.grothendieckTopology S) R).Additive :=
  Functor.additive_of_preserves_binary_products _

private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (S₀ S) 4
private abbrev Hc (S : TopCat.{0}) := HomologicalComplex.homologyFunctor (S₀ S) (.up ℤ) 4
private abbrev I (S : TopCat.{0}) := CochainComplex.Plus.ι (S₀ S)
private abbrev T (S : TopCat.{0}) := shiftFunctor (DerivedCategory.Plus (S₀ S)) k
private abbrev QD (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := S₀ S)
private abbrev τ {S : TopCat.{0}} (L : CochainComplex.Plus (S₀ S)) :=
  (DerivedCategory.homologyFunctorFactors (S₀ S) 4).app L.obj

variable {X S : TopCat.{0}} (f : X ⟶ S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (J : InjectiveResolution (constantRationalSheaf X))

/-- Cohomology of the unshifted native object is computed by the extended
Betti sheaf complex. -/
def targetModelIso : (H S).obj (directImageConstant f) ≅ ((bettiSheafComplex f).extend e).homology 4 :=
  (H S).mapIso (bettiDerivedImageIso f J).symm ≪≫ τ (bettiPlusComplex f)

/-- On the source, the same comparison transports the actual degree-four
shift to the ordinary shift of the original complex. -/
def sourceModelIso : (H S).obj ((directImageConstant f)⟦k⟧) ≅
    (((bettiSheafComplex f).extend e)⟦k⟧).homology 4 :=
  (H S).mapIso ((T S).mapIso (bettiDerivedImageIso f J).symm) ≪≫
    (H S).mapIso (((QD S).commShiftIso k).app (bettiPlusComplex f)).symm ≪≫
    τ ((bettiPlusComplex f)⟦k⟧) ≪≫ (Hc S).mapIso (((I S).commShiftIso k).app (bettiPlusComplex f))

variable {E C : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
  (γ : (K E).X 4) (hγ : (K E).d 4 5 γ = 0)
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (J₀ : InjectiveResolution (constantRationalSheaf C))

/-- The actual homology sheaf map is exactly the homology of the original
shifted cochain operation, after the canonical source and target comparisons. -/
theorem actionDerived_homologyModel :
    (H S).map (actionDerived P f q g h γ hγ J₀ J) ≫ (targetModelIso f J).hom =
      (sourceModelIso g J₀).hom ≫ homologyMap
        ((((I S).commShiftIso k).app (bettiPlusComplex g)).inv ≫ (actionPlus P f q g h γ hγ).hom) 4 := by
  let v := actionPlus P f q g h γ hγ
  let L := bettiPlusComplex g
  let L' := bettiPlusComplex f
  let j := ((I S).commShiftIso k).app L
  let w := ((QD S).commShiftIso k).app L
  let β := bettiDerivedImageIso g J₀
  let β' := bettiDerivedImageIso f J
  let ξ := (H S).mapIso β'
  let a := (H S).map ((T S).map β.inv)
  let b := (H S).map w.inv
  have hn := (DerivedCategory.homologyFunctorFactors (S₀ S) 4).hom.naturality v.hom
  change (H S).map ((T S).map β.inv ≫ w.inv ≫ (QD S).map v ≫ β'.hom) ≫
      (ξ.inv ≫ (τ L').hom) =
      (a ≫ b ≫ (τ (L⟦k⟧)).hom ≫ homologyMap j.hom 4) ≫ homologyMap (j.inv ≫ v.hom) 4
  simp only [Functor.map_comp, Category.assoc]
  change a ≫ b ≫ (H S).map ((QD S).map v) ≫ ξ.hom ≫ ξ.inv ≫ (τ L').hom =
    a ≫ b ≫ (τ (L⟦k⟧)).hom ≫ homologyMap j.hom 4 ≫ homologyMap (j.inv ≫ v.hom) 4
  rw [ξ.hom_inv_id_assoc, ← homologyMap_comp, j.hom_inv_id_assoc]
  exact congrArg (fun z => a ≫ b ≫ z) hn

#print axioms actionDerived_homologyModel

end
end MumfordUpstream.CurveSurfaceSheafCohomology
