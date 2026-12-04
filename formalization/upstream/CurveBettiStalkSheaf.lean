import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.ExactAdjunctionHomology

/-! Compatibility of the section sheafification and the direct stalk
comparisons for the same derived direct-image model. -/

namespace Mumford.CurveFiberStalk

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat.Presheaf Opposite
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.FiberBettiStalk
open MumfordUpstream.ExactHomologyComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private abbrev R := ModuleCat.{0} ℚ
private abbrev J (S : TopCat.{0}) := Opens.grothendieckTopology S

local instance curveStalkSheafification (S : TopCat.{0}) : HasSheafify (J S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance curveStalkDerived (S : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

local instance curveStalkExact {S : TopCat.{0}} (s : S) :
    PreservesFiniteLimits (stalkFunctor R s) := by
  let F : ((Opens S)ᵒᵖ ⥤ R) ⥤ ((OpenNhds s)ᵒᵖ ⥤ R) :=
    (Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion s).op
  exact comp_preservesFiniteLimits F (colim : ((OpenNhds s)ᵒᵖ ⥤ R) ⥤ _)

private abbrev F (S : TopCat.{0}) := TopCat.Sheaf.forget R S
private abbrev G (S : TopCat.{0}) := presheafToSheaf (J S) R
private abbrev T {S : TopCat.{0}} (s : S) := stalkFunctor R s
private abbrev adj (S : TopCat.{0}) := sheafificationAdjunction (J S) R

local instance curveStalkSheafifyAdditive (S : TopCat.{0}) :
    (presheafToSheaf (J S) R).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance curveStalkSheafifyZero (S : TopCat.{0}) :
    (presheafToSheaf (J S) R).PreservesZeroMorphisms := by
  let : (presheafToSheaf (J S) R).Additive := curveStalkSheafifyAdditive S
  infer_instance

private theorem curveStalkSheafifyLimits (S : TopCat.{0}) :
    PreservesFiniteLimits (presheafToSheaf (J S) R) := inferInstance

private theorem curveStalkSheafifyColimits (S : TopCat.{0}) :
    PreservesFiniteColimits (presheafToSheaf (J S) R) := inferInstance

local instance curveStalkCompositeAdditive {S : TopCat.{0}} (s : S) :
    (F S ⋙ T s).Additive := inferInstance

local instance curveStalkCompositeZero {S : TopCat.{0}} (s : S) :
    (F S ⋙ T s).PreservesZeroMorphisms := inferInstance

local instance curveStalkCompositeColimits {S : TopCat.{0}} (s : S) :
    PreservesFiniteColimits (F S ⋙ T s) := by
  classical
  let : (F S ⋙ T s).IsLeftAdjoint := (stalkSkyscraperSheafAdjunction (C := R) s).isLeftAdjoint
  infer_instance

private def sheafCounitComplex {S : TopCat.{0}} (K : CochainComplex (RationalSheaves S) ℤ) :
    ((G S).mapHomologicalComplex (.up ℤ)).obj (((F S).mapHomologicalComplex (.up ℤ)).obj K) ≅ K :=
  let : (G S).PreservesZeroMorphisms := curveStalkSheafifyZero S
  (NatIso.mapHomologicalComplex (asIso (adj S).counit) (.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso _ _).app K

private theorem sheafCounitHomology_stalk {S : TopCat.{0}} (s : S)
    (K : CochainComplex (RationalSheaves S) ℤ) (n : ℤ) :
    let : (G S).Additive := curveStalkSheafifyAdditive S
    let : (G S).PreservesZeroMorphisms := curveStalkSheafifyZero S
    let : PreservesFiniteLimits (G S) := curveStalkSheafifyLimits S
    let : PreservesFiniteColimits (G S) := curveStalkSheafifyColimits S
    let A := K.sc n
    let B := A.map (F S)
    (T s).map (toSheafify (J S) B.homology) ≫
      (F S ⋙ T s).map ((B.mapHomologyIso (G S)).inv ≫
        HomologicalComplex.homologyMap (sheafCounitComplex K).hom n) =
      (B.mapHomologyIso (T s)).inv ≫ (A.mapHomologyIso (F S ⋙ T s)).hom := by
  let : (G S).Additive := curveStalkSheafifyAdditive S
  let : (G S).PreservesZeroMorphisms := curveStalkSheafifyZero S
  let : PreservesFiniteLimits (G S) := curveStalkSheafifyLimits S
  let : PreservesFiniteColimits (G S) := curveStalkSheafifyColimits S
  let : PreservesFiniteColimits (F S ⋙ T s) := curveStalkCompositeColimits s
  let : (sheafToPresheaf (J S) R ⋙ presheafToSheaf (J S) R).PreservesZeroMorphisms := by
    change (F S ⋙ G S).PreservesZeroMorphisms
    infer_instance
  let : (𝟭 (Sheaf (J S) R)).PreservesZeroMorphisms :=
    { map_zero := fun _ _ => rfl }
  let A := K.sc n
  let B := A.map (F S)
  have h := homology_right_triangle (F S) (G S) (T s) (adj S) A
  let u := (HomologicalComplex.shortComplexFunctor (RationalSheaves S) (.up ℤ) n).map
    (sheafCounitComplex K).hom
  have hu : u = A.mapNatTrans (adj S).counit := by
    ext
    all_goals rfl
  change (T s).map (toSheafify (J S) B.homology) ≫
    (F S ⋙ T s).map ((B.mapHomologyIso (G S)).inv ≫ ShortComplex.homologyMap u) = _
  rw [hu]
  exact h

/-- The stalk of the actual sheafification unit followed by the inverse
section-cohomology comparison is the inverse direct stalk comparison. -/
theorem directImageModelStalk_of_sheafification {X S : TopCat.{0}} (f : X ⟶ S)
    (I : ConstantInjectiveModel X) (n : ℤ) (s : S) :
    (T s).map (toSheafify (J S) (directImageModelPresheaf f I n)) ≫
      (F S ⋙ T s).map (directImageSheafModelIso f I n).inv =
        (directImageStalkModelIso f I n s).inv := by
  let K := (pushedComplex f I).obj
  let H := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n
  let e : H.obj (directImageConstant f) ≅ K.homology n :=
    H.mapIso (pushedComplexIso f I).symm ≪≫
      (DerivedCategory.homologyFunctorFactors (RationalSheaves S) n).app K
  let A := K.sc n
  let B := A.map (F S)
  let Φ := F S ⋙ T s
  let : (G S).Additive := curveStalkSheafifyAdditive S
  let : (G S).PreservesZeroMorphisms := curveStalkSheafifyZero S
  let : PreservesFiniteLimits (G S) := curveStalkSheafifyLimits S
  let : PreservesFiniteColimits (G S) := curveStalkSheafifyColimits S
  have h := sheafCounitHomology_stalk s K n
  change (T s).map (toSheafify (J S) B.homology) ≫
    Φ.map ((B.mapHomologyIso (G S)).inv ≫
      HomologicalComplex.homologyMap (sheafCounitComplex K).hom n ≫ e.inv) =
    (B.mapHomologyIso (T s)).inv ≫ (A.mapHomologyIso Φ).hom ≫ Φ.map e.inv
  rw [← Category.assoc ((B.mapHomologyIso (G S)).inv), Φ.map_comp,
    ← Category.assoc, h, Category.assoc]

/-- The two native Betti comparisons use the same section germs. -/
theorem directImageBettiStalk_of_sheafification {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S) :
    (T s).map (toSheafify (J S) (fiberBettiPresheaf f n)) ≫
      (F S ⋙ T s).map (directImageBettiSheafIso f I n).inv =
        (directImageBettiStalkIso f I n s).inv := by
  let P := fiberBettiPresheaf f n
  let M := ofInjectiveResolution X I
  let e := directImageModelBettiPresheafIso f I n
  let u := toSheafify (J S) P
  let v := toSheafify (J S) (directImageModelPresheaf f M (n : ℤ))
  let Φ := F S ⋙ T s
  have h₁ : u ≫ (F S).map ((G S).map e.hom) = e.hom ≫ v :=
    (toSheafify_naturality (J S) e.hom).symm
  change (T s).map u ≫ Φ.map ((G S).map e.hom ≫ (directImageSheafModelIso f M (n : ℤ)).inv) =
    (T s).map e.hom ≫ (directImageStalkModelIso f M (n : ℤ) s).inv
  rw [Φ.map_comp, ← Category.assoc]
  change (T s).map u ≫ (T s).map ((F S).map ((G S).map e.hom)) ≫ _ = _
  rw [← (T s).map_comp_assoc, h₁, (T s).map_comp, Category.assoc,
    directImageModelStalk_of_sheafification]

#print axioms directImageBettiStalk_of_sheafification

end
end Mumford.CurveFiberStalk
