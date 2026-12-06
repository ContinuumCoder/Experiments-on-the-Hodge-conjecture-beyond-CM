import MumfordUpstream.CubicFamilyHodgeType
import MumfordUpstream.CubicFamilyIntrinsicOrdinaryDeck
import MumfordUpstream.RelativeBettiCoefficientExtension
import MumfordUpstream.CubicOddRelativeCohomology

/-! The intrinsic odd intersection classes of the moving cubic in the
ordinary complex Betti cohomology of its actual complement. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicOddRelativeCohomology MumfordUpstream.RelativeBettiCoefficientExtension
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev X := ambientTop
private abbrev O (q : CubicPlaneParameter) : Set X := (range (cubicFamilyClosedInclusion q))ᶜ
private abbrev d : X ⟶ X := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev hd (q : CubicPlaneParameter) : MapsTo d (O q) (O q) := cubicFamilyAmbientDeck_mapsTo_complement q
private abbrev deck (q : CubicPlaneParameter) : TopCat.of (O q) ⟶ TopCat.of (O q) :=
  OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap d (hd q)
private abbrev relative (K : Type) [Field K] (q : CubicPlaneParameter) :=
  relativeSingularCohomology (ModuleCat.of K K) X (O q) 6
private abbrev relativeDeck (K : Type) [Field K] (q : CubicPlaneParameter) :=
  relativeSingularCohomologyMap (ModuleCat.of K K) d (hd q) 6
private abbrev complementDeck (q : CubicPlaneParameter) :=
  Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) (deck q) 5

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))

private abbrev e := cubicFamilyIH4OrdinaryPointKernelDeckEquiv
private def rationalRelative : cubicFamilyIntersectionCohomology q 4 →ₗ[ℚ] relative ℚ q :=
  (cubicFamilyOrdinaryPointKernel q).subtype.comp (e q hJ).toLinearMap

/-- Base change of the normalized intrinsic-to-relative Betti inclusion. -/
def cubicFamilyComplexIH4ToRelative : ComplexCubicFamilyIH4 q →ₗ[ℂ] relative ℂ q :=
  (relativeCohomologyCoefficientMap ℂ X (O q) 6).comp ((rationalRelative q hJ).baseChange ℂ)

theorem cubicFamilyComplexIH4ToRelative_injective : Function.Injective (cubicFamilyComplexIH4ToRelative q hJ) := by
  let f := rationalRelative q hJ
  have hi : Function.Injective f := Subtype.val_injective.comp (e q hJ).injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hbase : (g.baseChange ℂ).comp (f.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]
  exact (relativeCohomologyCoefficientMap_injective ℂ X (O q) 6).comp
    (Function.LeftInverse.injective (fun x => LinearMap.congr_fun hbase x))

theorem cubicFamilyComplexIH4ToRelative_deck (x : ComplexCubicFamilyIH4 q) :
    relativeDeck ℂ q (cubicFamilyComplexIH4ToRelative q hJ x) =
      cubicFamilyComplexIH4ToRelative q hJ (cubicFamilyIH4ComplexSign q x) := by
  let c := relativeCohomologyCoefficientMap ℂ X (O q) 6
  change relativeDeck ℂ q (c ((rationalRelative q hJ).baseChange ℂ x)) =
    c ((rationalRelative q hJ).baseChange ℂ (cubicFamilyIH4ComplexSign q x))
  rw [relativeCohomologyCoefficientMap_naturality]
  congr 1
  have h : (relativeDeck ℚ q).hom.comp (rationalRelative q hJ) =
      (rationalRelative q hJ).comp (cubicFamilyIH4Sign q).toLinearMap :=
    LinearMap.ext (fun v => (cubicFamilyIH4OrdinaryPointKernelDeckEquiv_deck q hJ v).symm)
  have h' := congrArg (LinearMap.baseChange ℂ) h
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h'
  exact LinearMap.congr_fun h' x

private def oddToRelative : cubicFamilyOddIH4 q →ₗ[ℂ] negativeSubmodule (relativeDeck ℂ q).hom :=
  ((cubicFamilyComplexIH4ToRelative q hJ).domRestrict (cubicFamilyOddIH4 q)).codRestrict _ (fun x => by
    apply (mem_negativeSubmodule _ _).mpr
    have hx : cubicFamilyIH4ComplexSign q x.val = -x.val := (mem_negativeSubmodule _ _).mp x.property
    change relativeDeck ℂ q (cubicFamilyComplexIH4ToRelative q hJ x.val) = -cubicFamilyComplexIH4ToRelative q hJ x.val
    rw [cubicFamilyComplexIH4ToRelative_deck,hx,map_neg])

/-- The degree-five lift of the odd intrinsic class along the actual
relative connecting map. -/
def cubicFamilyOddIH4ToComplement : cubicFamilyOddIH4 q →ₗ[ℂ] negativeSubmodule (complementDeck q).hom :=
  (cubicFamilyOddRelativeEquiv ℂ q).symm.toLinearMap.comp (oddToRelative q hJ)

theorem cubicFamilyOddIH4ToComplement_injective : Function.Injective (cubicFamilyOddIH4ToComplement q hJ) :=
  (cubicFamilyOddRelativeEquiv ℂ q).symm.injective.comp (fun _ _ h =>
    Subtype.ext (cubicFamilyComplexIH4ToRelative_injective q hJ (congrArg Subtype.val h)))

theorem cubicFamilyOddIH4ToComplement_connecting (x : cubicFamilyOddIH4 q) :
    relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) X (O q) 5 (cubicFamilyOddIH4ToComplement q hJ x).val =
      cubicFamilyComplexIH4ToRelative q hJ x.val := by
  have h := (cubicFamilyOddRelativeEquiv ℂ q).apply_symm_apply (oddToRelative q hJ x)
  exact congrArg Subtype.val h

#print axioms cubicFamilyComplexIH4ToRelative_deck
#print axioms cubicFamilyOddIH4ToComplement_injective
#print axioms cubicFamilyOddIH4ToComplement_connecting

end

end MumfordUpstream.CubicAmbientTopology
