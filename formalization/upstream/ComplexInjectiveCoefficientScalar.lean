import MumfordUpstream.ComplexDerivedConstantScalar
import MumfordUpstream.ComplexLocalizationPurity

/-! Multiplication on the constant coefficients, represented on the
injective complex actually used to define ordinary localization. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open MumfordUpstream.ComplexLocalizationPurity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev e := ComplexShape.embeddingUpNat
private abbrev I (X : TopCat.{0}) :=
  OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)
private abbrev K (X : TopCat.{0}) := complexConstantInjectiveComplex X
private abbrev L (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (complexSupportConstant X)

local instance injectiveCoefficientScalarDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _

def complexResolutionScalar (X : TopCat.{0}) (s : ℂ) :
    (I X).cocomplex ⟶ (I X).cocomplex :=
  InjectiveResolution.desc (complexConstantSheafScalar X s) (I X) (I X)

theorem constantAugmentationNat_complexResolutionScalar (X : TopCat.{0}) (s : ℂ) :
    (I X).ι ≫ complexResolutionScalar X s = complexStandardConstantScalar X s ≫ (I X).ι :=
  InjectiveResolution.desc_commutes _ _ _

def complexInjectiveScalar (X : TopCat.{0}) (s : ℂ) : K X ⟶ K X :=
  extendMap (complexResolutionScalar X s) e

theorem constantAugmentation_complexInjectiveScalar (X : TopCat.{0}) (s : ℂ) :
    constantAugmentation X ≫ complexInjectiveScalar X s =
      extendMap (complexStandardConstantScalar X s) e ≫ constantAugmentation X := by
  change extendMap (I X).ι e ≫ extendMap (complexResolutionScalar X s) e =
    extendMap (complexStandardConstantScalar X s) e ≫ extendMap (I X).ι e
  rw [← extendMap_comp,← extendMap_comp,constantAugmentationNat_complexResolutionScalar]

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)

private abbrev H (X : TopCat.{0}) (U : Opens X) := sheafSectionsSupportedOutside X U
private abbrev T (X : TopCat.{0}) (U : Opens X) := ordinaryLocalizationTriangle X U

def relativeSupportComplexScalar (X : TopCat.{0}) (U : Opens X) (s : ℂ) :
    relativeSupportComplex X U ⟶ relativeSupportComplex X U :=
  ⟨((H X U).mapHomologicalComplex (.up ℤ)).map (complexInjectiveScalar X s)⟩

/-- The scalar on the third term of ordinary localization is the
shifted endomorphism of the actual supported injective complex. -/
def ordinaryLocalizationSupportScalar (X : TopCat.{0}) (U : Opens X) (s : ℂ) :
    (T X U).obj₃ ⟶ (T X U).obj₃ :=
  ((Q X).map (relativeSupportComplexScalar X U s))⟦(1 : ℤ)⟧'

theorem ordinaryLocalizationDegreeOneIso_scalar (X : TopCat.{0}) (U : Opens X) (s : ℂ) :
    (DerivedCategory.Plus.homologyFunctor (A X) 1).map (ordinaryLocalizationSupportScalar X U s) ≫
      (ordinaryLocalizationDegreeOneIso X U).hom =
    (ordinaryLocalizationDegreeOneIso X U).hom ≫
      homologyMap (relativeSupportComplexScalar X U s).hom 2 := by
  let a := relativeSupportComplexScalar X U s
  let h := (((DerivedCategory.Plus.homologyFunctor (A X) 0).shiftIso (1 : ℤ) 1 2 (by decide)))
  let q := DerivedCategory.homologyFunctorFactors (A X) 2
  let b := (relativeSupportComplex X U)
  let G := DerivedCategory.Plus.homologyFunctor (A X) 1
  let G' := DerivedCategory.Plus.homologyFunctor (A X) 2
  change G.map (((Q X).map a)⟦(1 : ℤ)⟧') ≫ h.hom.app ((Q X).obj b) ≫ q.hom.app b.obj =
    (h.hom.app ((Q X).obj b) ≫ q.hom.app b.obj) ≫ homologyMap a.hom 2
  have hh := h.hom.naturality ((Q X).map a)
  change G.map (((Q X).map a)⟦(1 : ℤ)⟧') ≫ h.hom.app ((Q X).obj b) =
    h.hom.app ((Q X).obj b) ≫ G'.map ((Q X).map a) at hh
  have hq := q.hom.naturality a.hom
  change G'.map ((Q X).map a) ≫ q.hom.app b.obj =
    q.hom.app b.obj ≫ homologyMap a.hom 2 at hq
  rw [← Category.assoc,hh,Category.assoc,hq,Category.assoc]

#print axioms constantAugmentation_complexInjectiveScalar
#print axioms ordinaryLocalizationDegreeOneIso_scalar

end
end MumfordUpstream.ComplexSupportInjective
