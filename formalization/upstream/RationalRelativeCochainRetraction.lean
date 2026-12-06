import MumfordUpstream.RelativeRationalComplex

/-! A rational retraction of complex coefficients respects the actual
relative singular cochain kernels. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev F := restrictToRational.mapHomologicalComplex (.up ℕ)

private theorem coefficientCochain_pullback {M N : ModuleCat.{0} ℚ} (u : M ⟶ N) {X Y : TopCat.{0}}
    (f : X ⟶ Y) :
    Functor.singularPullback M f ≫ Coefficients.coefficientCochainMap u X =
      Coefficients.coefficientCochainMap u Y ≫ Functor.singularPullback N f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply OAI.AlgebraicTopology.Products.Cup.cochain_ext (TopCat.toSSet.obj X) N
  intro s
  change Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) N s
      ((Coefficients.coefficientCochainMap u X).f n ((Functor.singularPullback M f).f n a)) =
    Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) N s
      ((Functor.singularPullback N f).f n ((Coefficients.coefficientCochainMap u Y).f n a))
  have h (Z : TopCat.{0}) (c : (Basic.singularCochains M Z).X n)
      (s : Basic.singularSimplices Z n) :
      Coefficients.simplicialEvaluation (TopCat.toSSet.obj Z) N s
        ((Coefficients.coefficientCochainMap u Z).f n c) =
      u (Coefficients.simplicialEvaluation (TopCat.toSSet.obj Z) M s c) :=
    ConcreteCategory.congr_hom (Coefficients.coefficientCochainMap_evaluation u Z s) c
  rw [h]
  change u (Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) M s
      ((Functor.simplicialPullback M (TopCat.toSSet.map f)).f n a)) =
    Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) N s
      ((Functor.simplicialPullback N (TopCat.toSSet.map f)).f n ((Coefficients.coefficientCochainMap u Y).f n a))
  rw [Formulas.evaluation_pullback_apply,Formulas.evaluation_pullback_apply,h]

private abbrev j (X : TopCat.{0}) :=
  Chains.singularCochainsRestrictScalarsIso (algebraMap ℚ ℂ) C X
private abbrev a (X : TopCat.{0}) :=
  Coefficients.coefficientCochainMap RationalComplex.complexCoefficientsRestrictionIso.inv X
private abbrev b (X : TopCat.{0}) :=
  Coefficients.coefficientCochainMap (ModuleCat.ofHom RationalRetraction.rationalRetraction) X
private abbrev retraction (X : TopCat.{0}) := (j X).hom ≫ a X ≫ b X

private theorem retraction_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    F.map (Functor.singularPullback C f) ≫ retraction X =
      retraction Y ≫ Functor.singularPullback Q f := by
  let k := RationalComplex.complexCoefficientsRestrictionIso.inv
  let v := ModuleCat.ofHom RationalRetraction.rationalRetraction
  have h₀ : F.map (Functor.singularPullback C f) ≫ (j X).hom =
      (j Y).hom ≫ Functor.singularPullback (restrictToRational.obj C) f :=
    Chains.singularCochainsRestrictScalarsIso_naturality (algebraMap ℚ ℂ) C f
  have h₁ := coefficientCochain_pullback k f
  have h₂ := coefficientCochain_pullback v f
  simp only [retraction,Category.assoc]
  rw [reassoc_of% h₀,reassoc_of% h₁,h₂]

private theorem rationalToComplexCochain_retraction (X : TopCat.{0}) :
    rationalToComplexCochain X ≫ retraction X = 𝟙 _ := by
  unfold rationalToComplexCochain
  simp only [retraction,Category.assoc,(j X).inv_hom_id_assoc]
  rw [← Coefficients.coefficientCochainMap_comp,← Coefficients.coefficientCochainMap_comp,
    RationalComplex.complexCoefficientsRestrictionIso.hom_inv_id_assoc, ← Coefficients.coefficientCochainMap_comp,
    RationalInjection.rationalCoefficient_split,
    Coefficients.coefficientCochainMap_id]

variable (X : TopCat.{0}) (U : Set X)

private abbrev r := subspaceCochainRestriction C X U
private abbrev s := subspaceCochainRestriction Q X U
private abbrev iC := relativeCochainInclusion C X U
private abbrev iQ := relativeCochainInclusion Q X U

private def relativeRetraction :
    restrictComplex (relativeSingularCochains C X U) ⟶ relativeSingularCochains Q X U :=
  (PreservesKernel.iso F (r X U)).hom ≫
    kernel.map (F.map (r X U)) (s X U) (retraction X) (retraction (TopCat.of U))
      (retraction_naturality _)

private theorem relativeRetraction_inclusion :
    relativeRetraction X U ≫ iQ X U = F.map (iC X U) ≫ retraction X := by
  rw [relativeRetraction,Category.assoc,kernel.map,kernel.lift_ι]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ retraction X) (kernelComparison_comp_ι (r X U) F))

theorem rationalToComplexRelativeCohomology_injective (n : ℕ) :
    Function.Injective (rationalToComplexRelativeCohomology X U n) := by
  let f := rationalToComplexRelativeCochains X U
  let g := relativeRetraction X U
  have h : f ≫ g = 𝟙 _ := by
    apply (cancel_mono (iQ X U)).mp
    rw [Category.assoc,relativeRetraction_inclusion,← Category.assoc,rationalToComplexRelativeCochains_inclusion,
      Category.assoc,rationalToComplexCochain_retraction,Category.comp_id,Category.id_comp]
  have hh : homologyMap f n ≫ homologyMap g n = 𝟙 _ := by
    rw [← homologyMap_comp,h,homologyMap_id]
  let e := ((relativeSingularCochains C X U).sc n).mapHomologyIso restrictToRational
  change Function.Injective (homologyMap f n ≫ e.hom)
  exact e.toLinearEquiv.injective.comp (Function.LeftInverse.injective (fun x => ConcreteCategory.congr_hom hh x))

#print axioms rationalToComplexRelativeCohomology_injective

end
end MumfordUpstream
