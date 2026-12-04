import MumfordUpstream.CurveSurfaceBettiPresheafComparison
import MumfordUpstream.CurveSurfaceDerivedFibreCoefficient
import MumfordUpstream.CurveBettiStalkSheaf

/-! The coefficient calculation and the ordinary sheaf comparison
use the same canonical higher direct-image Betti model. -/

namespace MumfordUpstream.CurveSurfaceBettiSheafComparison

open CategoryTheory Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.CurveFiberStalk
open Mumford.FiberBettiStalk TopCat.Presheaf
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveSurfacePresheafNormalization
open MumfordUpstream.CurveSurfaceSheafCohomology MumfordUpstream.CurveSurfaceDerivedPresheafModel
open MumfordUpstream.CurveSurfaceDerivedFibreCoefficient MumfordUpstream.CurveSurfaceSheafComparisonCochain
open MumfordUpstream.CurveSurfaceBettiPresheafComparison
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev N := ComplexShape.embeddingUpNat
private abbrev R := ModuleCat.{0} ℚ
private abbrev C (S : TopCat.{0}) := RationalSheaves S
local instance surfaceBettiComparisonDerived (S : TopCat.{0}) : HasDerivedCategory (C S) :=
  HasDerivedCategory.standard _
local instance surfaceBettiComparisonSheafify (S : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) := preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
private abbrev G (S : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology S) R
private abbrev F (S : TopCat.{0}) := TopCat.Sheaf.forget R S
private abbrev Gz (S : TopCat.{0}) := (G S).mapHomologicalComplex (.up ℤ)
private abbrev Fz (S : TopCat.{0}) := (F S).mapHomologicalComplex (.up ℤ)
private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (C S) 4
private abbrev Q (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := C S)
local instance surfaceBettiComparisonAdd (S : TopCat.{0}) : (G S).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance surfaceBettiComparisonZero (S : TopCat.{0}) : (G S).PreservesZeroMorphisms :=
  inferInstanceAs ((presheafToSheaf (Opens.grothendieckTopology S) R).PreservesZeroMorphisms)
local instance surfaceBettiComparisonForgetAdd (S : TopCat.{0}) : (F S).Additive where map_add := rfl
local instance surfaceBettiComparisonHomology (S : TopCat.{0}) : (G S).PreservesHomology := by
  let : PreservesFiniteLimits (G S) :=
    inferInstanceAs (PreservesFiniteLimits (presheafToSheaf (Opens.grothendieckTopology S) R))
  let : PreservesFiniteColimits (G S) :=
    inferInstanceAs (PreservesFiniteColimits (presheafToSheaf (Opens.grothendieckTopology S) R))
  infer_instance

private def mapHomologyIso' (S : TopCat.{0}) (L : CochainComplex (S.Presheaf R) ℤ) :
    ((Gz S).obj L).homology 4 ≅ (G S).obj (L.homology 4) := by
  letI : (G S).PreservesZeroMorphisms := surfaceBettiComparisonZero S
  letI : (G S).PreservesHomology := surfaceBettiComparisonHomology S
  exact (L.sc 4).mapHomologyIso (G S)

private theorem mapHomologyIso'_natural {S : TopCat.{0}} {A B : CochainComplex (S.Presheaf R) ℤ} (u : A ⟶ B) :
    homologyMap ((Gz S).map u) 4 ≫ (mapHomologyIso' S B).hom =
      (mapHomologyIso' S A).hom ≫ (G S).map (homologyMap u 4) := by
  letI : (G S).PreservesZeroMorphisms := surfaceBettiComparisonZero S
  letI : (G S).PreservesHomology := surfaceBettiComparisonHomology S
  exact ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ 4).map u) (G S)

variable {X S : TopCat.{0}} (f : X ⟶ S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

private abbrev A := (bettiPresheafComplex f).extend N
private abbrev L := bettiPlusComplex f
private abbrev K := pushedComplex f (ofInjectiveResolution X I)
private abbrev φ := mapExtendCanonicalIso (G S) (bettiPresheafComplex f) N
private abbrev e := (counitCochainIso S (.up ℤ)).app (K f I).obj
private abbrev D := directImageSheafModelIso f (ofInjectiveResolution X I) 4
private abbrev w := extendedBettiPresheafComparison f I
private abbrev v := bettiToPushComplex f I

private theorem targetModelIso_inv_comp_native :
    (targetModelIso f I).inv ≫ (D f I).hom =
      homologyMap (v f I).hom 4 ≫ homologyMap (e f I).inv 4 ≫ (mapHomologyIso' S ((Fz S).obj (K f I).obj)).hom := by
  let h := H S
  let u := pushedComplexIso f (ofInjectiveResolution X I)
  let v₀ := v f I
  let a := (DerivedCategory.homologyFunctorFactors (C S) 4).app (L f).obj
  let b := (DerivedCategory.homologyFunctorFactors (C S) 4).app (K f I).obj
  let θ := bettiDerivedImageIso f I
  let g := homologyMap (e f I).inv 4 ≫ (mapHomologyIso' S ((Fz S).obj (K f I).obj)).hom
  have h₀ : θ.hom ≫ u.inv = (Q S).map v₀ := by
    rw [bettiDerivedImageIso_hom,Category.assoc,u.hom_inv_id,Category.comp_id]
  have h₁ : h.map ((Q S).map v₀) ≫ b.hom = a.hom ≫ homologyMap v₀.hom 4 :=
    (DerivedCategory.homologyFunctorFactors (C S) 4).hom.naturality v₀.hom
  change (a.inv ≫ h.map θ.hom) ≫ (h.map u.inv ≫ b.hom) ≫ g = _
  simp only [Category.assoc]
  rw [← h.map_comp_assoc,h₀,reassoc_of% h₁,a.inv_hom_id_assoc]

/-- The target of the actual surface coefficient computation is the
same ordinary Betti sheaf as for restriction and the covering sign. -/
theorem targetBettiSheafIso_eq_directImageBettiSheafIso :
    targetBettiSheafIso f I = directImageBettiSheafIso f I 4 := by
  let x := targetBettiSheafIso f I
  let b := targetBettiPresheafIso f
  let c := directImageModelBettiPresheafIso f I 4
  let E₁ := mapHomologyIso' S (A f)
  let E₂ := mapHomologyIso' S ((Fz S).obj (K f I).obj)
  let u := (Gz S).map (w f I)
  let v₀ := (v f I).hom
  let q := (φ f).hom
  let e₀ := e f I
  have hq : q ≫ v₀ = u ≫ e₀.hom := bettiToPushComplex_sheafified f I
  have hHom : homologyMap q 4 ≫ homologyMap v₀ 4 ≫ homologyMap e₀.inv 4 = homologyMap u 4 := by
    have h' : q ≫ v₀ ≫ e₀.inv = u := by
      rw [← Category.assoc,hq,Category.assoc,e₀.hom_inv_id]
      exact Category.comp_id u
    rw [← homologyMap_comp,← homologyMap_comp,h']
  have hA : x.inv ≫ (D f I).hom = (G S).map c.hom := by
    change ((G S).map b.inv ≫ E₁.inv ≫ homologyMap q 4 ≫ (targetModelIso f I).inv) ≫
      (D f I).hom = _
    simp only [Category.assoc]
    rw [targetModelIso_inv_comp_native]
    rw [reassoc_of% hHom,mapHomologyIso'_natural,E₁.inv_hom_id_assoc,← Functor.map_comp,
      extendedBettiPresheafComparison_homology]
  apply Iso.ext
  apply (cancel_epi x.inv).mp
  change x.inv ≫ x.hom = x.inv ≫ (D f I).hom ≫ (G S).map c.inv
  rw [x.inv_hom_id,← Category.assoc,hA,← Functor.map_comp,c.hom_inv_id]
  exact ((G S).map_id _).symm

/-- The coefficient-action readout is the literal canonical fourth
Betti comparison to the geometric fibre. -/
theorem targetToFibre_eq_derivedStalkToFiberBetti (s : S) :
    targetToFibre f I s = derivedStalkToFiberBetti f I 4 s := by
  let T := stalkFunctor R s
  let Φ := F S ⋙ T
  let P := fiberBettiPresheaf f 4
  let η := T.map (toSheafify (Opens.grothendieckTopology S) P)
  let : IsIso η := stalkFunctor_map_unit_toSheafify_isIso (X := S) s R P
  let κ := asIso η
  let A := Φ.mapIso (directImageBettiSheafIso f I 4) ≪≫ κ.symm
  let B := directImageBettiStalkIso f I 4 s
  have h : A.inv = B.inv := directImageBettiStalk_of_sheafification f I 4 s
  have hAB : A = B := Iso.ext_inv h
  change Φ.map (targetBettiSheafIso f I).hom ≫ κ.inv ≫ stalkToFiberBetti f s 4 = B.hom ≫ stalkToFiberBetti f s 4
  rw [targetBettiSheafIso_eq_directImageBettiSheafIso,← Category.assoc]
  exact congrArg (fun z => z.hom ≫ stalkToFiberBetti f s 4) hAB

#print axioms targetBettiSheafIso_eq_directImageBettiSheafIso
#print axioms targetToFibre_eq_derivedStalkToFiberBetti

end
end MumfordUpstream.CurveSurfaceBettiSheafComparison
