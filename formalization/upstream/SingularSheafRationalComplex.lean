import MumfordUpstream.SingularPresheafRationalComplex
import Mumford.RationalCoefficientSheaves
import OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget
import OAI.AlgebraicTopology.Cohomology.Singular.SheafResolution

/-! Rational-to-complex coefficients on the actual sheafified singular
cochain complexes, normalized by the original presheaf maps. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open Mumford.RationalCoefficientSheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Z : ModuleCat.{0} ℤ ⥤ Ab := forget₂ _ _
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev F (K : Type) [CommRing K] : ModuleCat.{0} K ⥤ Ab := forget₂ _ _
private abbrev D (K : Type) [CommRing K] (X : TopCat.{0}) :=
  (Functor.whiskeringRight (Opens X)ᵒᵖ (ModuleCat.{0} K) Ab).obj (F K)
private abbrev P (K : Type) [CommRing K] (X : TopCat.{0}) :=
  singularPresheafComplex (ModuleCat.of K K) X

local instance scalarForgetLeft (K : Type) [CommRing K] : (F K).IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom K)).comp Z.asEquivalence.toAdjunction).isLeftAdjoint
local instance scalarForgetRight (K : Type) [CommRing K] : (F K).IsRightAdjoint := by
  have h := (Z.asEquivalence.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom K))).isRightAdjoint
  exact h
local instance scalarSheafify (K : Type) [CommRing K] (X : TopCat.{0}) :
    HasSheafify (J X) (ModuleCat.{0} K) := by
  let : PreservesFilteredColimitsOfSize.{0,0} (forget (ModuleCat.{0} K)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev S (K : Type) [CommRing K] (X : TopCat.{0}) := sheafCompose (J X) (F K)
private abbrev c := ComplexShape.up ℕ
private abbrev A (X : TopCat.{0}) := presheafToSheaf (J X) Ab
private abbrev H (K : Type) [CommRing K] (X : TopCat.{0}) :=
  ((S K X).mapHomologicalComplex c).obj (SheafQuasiIso.sheafifiedCochainComplex (P K X))

private def comparison (K : Type) [CommRing K] (X : TopCat.{0}) :
    (D K X) ⋙ A X ≅ presheafToSheaf (J X) (ModuleCat.{0} K) ⋙ S K X :=
  sheafComposeNatIso (J X) (F K) (sheafificationAdjunction (J X) (ModuleCat.{0} K))
    (sheafificationAdjunction (J X) Ab)

private def additiveModelIso (K : Type) [CommRing K] (X : TopCat.{0}) :
    ((A X).mapHomologicalComplex c).obj (((D K X).mapHomologicalComplex c).obj (P K X)) ≅
      H K X :=
  (NatIso.mapHomologicalComplex (comparison K X) c).app (P K X)

private def additivePresheafCoefficients (X : TopCat.{0}) :
    ((D ℚ X).mapHomologicalComplex c).obj (P ℚ X) ⟶
      ((D ℂ X).mapHomologicalComplex c).obj (P ℂ X) :=
  ((D ℚ X).mapHomologicalComplex c).map (rationalToComplexSingularPresheafMap X)

/-- The additive maps for the two coefficient fields are induced by the
same field inclusion before and after sheafifying. -/
def rationalToComplexSingularSheafMap (X : TopCat.{0}) :
    ((rationalSheafForget X).mapHomologicalComplex c).obj (SheafQuasiIso.sheafifiedCochainComplex (P ℚ X)) ⟶
    ((sheafForget X).mapHomologicalComplex c).obj (SheafQuasiIso.sheafifiedCochainComplex (P ℂ X)) :=
  (additiveModelIso ℚ X).inv ≫ ((A X).mapHomologicalComplex c).map (additivePresheafCoefficients X) ≫
    (additiveModelIso ℂ X).hom

private abbrev unit (K : Type) [CommRing K] (X : TopCat.{0}) (n : ℕ) :=
  Functor.whiskerRight (toSheafify (J X) ((P K X).X n)) (F K)

private theorem comparison_unit (K : Type) [CommRing K] (X : TopCat.{0}) (n : ℕ) :
    toSheafify (J X) ((((D K X).mapHomologicalComplex c).obj (P K X)).X n) ≫
      ((additiveModelIso K X).hom.f n).hom = unit K X n := by
  exact sheafComposeNatTrans_fac (J X) (F K)
    (sheafificationAdjunction (J X) (ModuleCat.{0} K)) (sheafificationAdjunction (J X) Ab) ((P K X).X n)

/-- The sheafified comparison sends each original cochain to the same
complex-valued cochain on the given open. -/
theorem rationalToComplexSingularSheafMap_unit (X : TopCat.{0}) (n : ℕ) :
    unit ℚ X n ≫ ((rationalToComplexSingularSheafMap X).f n).hom =
      (additivePresheafCoefficients X).f n ≫ unit ℂ X n := by
  let d := (additivePresheafCoefficients X).f n
  let a := (additiveModelIso ℚ X)
  let b := (additiveModelIso ℂ X)
  let P₀ := ((D ℚ X).mapHomologicalComplex c).obj (P ℚ X)
  let P₁ := ((D ℂ X).mapHomologicalComplex c).obj (P ℂ X)
  let u := toSheafify (J X) (P₀.X n)
  let v := toSheafify (J X) (P₁.X n)
  let w := TopCat.Sheaf.forget Ab X
  change unit ℚ X n ≫ (w.map (a.inv.f n) ≫ w.map ((A X).map d) ≫ w.map (b.hom.f n)) =
      d ≫ unit ℂ X n
  have ha : w.map (a.hom.f n) ≫ w.map (a.inv.f n) = 𝟙 _ := by
    rw [← w.map_comp]
    exact (congrArg w.map (HomologicalComplex.congr_hom a.hom_inv_id n)).trans (w.map_id _)
  have hu : u ≫ w.map ((A X).map d) = d ≫ v := (toSheafify_naturality (J X) d).symm
  have h₀ : u ≫ w.map (a.hom.f n) = unit ℚ X n := comparison_unit ℚ X n
  have h₁ : v ≫ w.map (b.hom.f n) = unit ℂ X n := comparison_unit ℂ X n
  rw [← h₀,← h₁]
  simp only [Category.assoc,reassoc_of% ha,reassoc_of% hu]

#print axioms rationalToComplexSingularSheafMap_unit

end
end MumfordUpstream
