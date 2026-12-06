import MumfordUpstream.RegularOrientationAdditiveComparison
import MumfordUpstream.ComplexRegularOrientationGlobal

/-! The additive orientation agrees with the complex-linear orientation
on the actual absolute and relative Betti cohomology groups. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev AΓ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _

local instance bettiOrientationTopGlobalAdditive (X : TopCat.{0}) : (AΓ X).Additive :=
  ⟨by intros; rfl⟩

private abbrev TΓ (X : TopCat.{0}) (n : ℤ) :=
  (AΓ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n

variable {Z X : TopCat.{0}} [MetrizableSpace X] [StronglyLocallyContractibleSpace X]
  [MetrizableSpace Z] [StronglyLocallyContractibleSpace Z]
  (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i)
  (V : Opens X) (hV : (V : Set X) = (Set.range i)ᶜ)
  (N : ∀ x : Z, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
    Nonempty (ImmersionNormalPair E ℂ i x))
  (θ : (relativeCohomologyPresheaf k X (V : Set X) 2).obj (op ⊤))
  (hθ : ∀ z : Z, (relativeCohomologyPresheaf k X (V : Set X) 2).germ ⊤ (i z)
    (by trivial) θ ≠ 0)

private abbrev L := (TopCat.Sheaf.pushforward C i).obj (fieldConstantSheaf ℂ Z)
private abbrev Q₀ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev K (X : TopCat.{0}) (V : Opens X) := (Q₀ X).obj (relativeSupportComplex X V)

def absoluteBettiToAdditiveNormalSource :
    UC.obj (Basic.singularCohomology k Z 4) ≅
      (TΓ X 6).obj
        ((DerivedCategory.Plus.singleFunctor (A X) 2).obj ((complexSheafUnderlying X).obj (L i))) :=
  UC.mapIso (closedComplexModuleConstantBettiIso i hi 4).symm ≪≫
    regularComplexOrientationSourceGlobalUnderlying i 6

def relativeBettiToAdditiveNormalTarget (X : TopCat.{0}) [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (V : Opens X) :
    UC.obj (relativeSingularCohomology k (TopCat.of (⊤ : Opens X))
        (relativeOpenSubspace (V : Set X) (⊤ : Opens X)) 6) ≅
      (TΓ X 6).obj (K X V) :=
  UC.mapIso (complexRelativeBettiToSupportedGlobal X V 6) ≪≫
    regularComplexOrientationTargetGlobalUnderlying V 6

/-- Applying the unshifted additive orientation to an absolute Betti
class gives the relative Betti class of the complex-linear orientation. -/
theorem regularComplexAdditiveUnshiftedOrientation_betti
    (a : Basic.singularCohomology k Z 4) :
    (relativeBettiToAdditiveNormalTarget X V).hom
      ((complexRegularOrientationToRelativeGlobal i hi V hV N θ hθ 4).hom a) =
    (TΓ X 6).map (regularComplexAdditiveUnshiftedOrientation i hi V hV N θ hθ).hom
      ((absoluteBettiToAdditiveNormalSource i hi).hom a) := by
  let c := closedComplexModuleConstantBettiIso i hi 4
  let e := complexRelativeBettiToSupportedGlobal X V 6
  let h := regularComplexAdditiveUnshiftedOrientation_global i hi V hV N θ hθ 6
  let t := regularComplexOrientationTargetGlobalUnderlying V 6
  have hu := ConcreteCategory.congr_hom h (c.inv a)
  change t.hom (e.hom (e.inv _)) = _
  rw [Iso.inv_hom_id_apply]
  exact hu

#print axioms regularComplexAdditiveUnshiftedOrientation_betti

end
end MumfordUpstream.ComplexRegularSupportLine
