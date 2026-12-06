import MumfordUpstream.ClosedComplexModulePushforward
import MumfordUpstream.ComplexRelativeGlobalSections
import MumfordUpstream.SingularResolutionGlobalSections
import MumfordUpstream.DerivedCompositeShift

/-! The normal orientation on a complex smooth divisor acts on the
literal relative Betti groups by a complex-linear isomorphism. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.FieldConstantSheafOrientation MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.ClosedComplexModulePushforward
open MumfordUpstream.SingularResolutionGlobalSections
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev C := ModuleCat.{0} ℂ
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev Γ (X : TopCat.{0}) : S X ⥤ C := Sheaf.Γ (Opens.grothendieckTopology X) C

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γ X).rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift (Γ X)
local instance {D X : TopCat.{0}} (i : D ⟶ X) : (TopCat.Sheaf.pushforward C i).Additive :=
  ⟨by intros; rfl⟩

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor C n
private abbrev G (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev one {X : TopCat.{0}} (B : S X) (n : ℤ) : CochainComplex.Plus (S X) :=
  ⟨(CochainComplex.singleFunctor (S X) n).obj B,⟨n,inferInstance⟩⟩

variable {D X : TopCat.{0}} [MetrizableSpace X] [MetrizableSpace D]
  [StronglyLocallyContractibleSpace D] (i : D ⟶ X) (hi : Topology.IsClosedEmbedding i)

private abbrev P := TopCat.Sheaf.pushforward C i
private abbrev L := fieldConstantSheaf ℂ D

/-- The degree-two closed constant sheaf is read in the usual absolute
cohomology of the divisor. -/
def closedComplexModuleConstantBettiIso (n : ℕ) :
    (G X (2+(n : ℤ))).obj ((DerivedCategory.Plus.singleFunctor (S X) 2).obj ((P i).obj L)) ≅
      Basic.singularCohomology k D n := by
  let t : (P i).mapCochainComplexPlus.obj (one (L (D := D)) 2) ≅ one ((P i).obj L) 2 :=
    (CochainComplex.Plus.fullyFaithfulι (S X)).preimageIso
      ((singleMapHomologicalComplex (P i) (.up ℤ) 2).app L)
  let e := closedComplexModulePushforwardHypercohomologyIso i hi (one (L (D := D)) 2)
  let z := (Q D).obj (one (L (D := D)) 0)
  let R := (Γ D).rightDerivedFunctorPlus
  let s := ((DerivedCategory.Plus.singleFunctors (S D)).shiftIso (-2 : ℤ) 2 0 (by norm_num)).app (L (D := D))
  let v := ((R.commShiftIso (-2 : ℤ)).app z)
  let j := ((H 0).shiftIso (-2 : ℤ) (2+(n : ℤ)) (n : ℤ) (by omega)).app (R.obj z)
  exact (G X (2+(n : ℤ))).mapIso ((Q X).mapIso t.symm) ≪≫
    (H (2+(n : ℤ))).mapIso (e ≪≫ R.mapIso s.symm ≪≫ v) ≪≫ j ≪≫
    singularGlobalComparison (T := D) n

variable (U : Opens X) (hU : (U : Set X) = (Set.range i)ᶜ)
  (N : ∀ x : D, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
    Nonempty (ImmersionNormalPair E ℂ i x))
  (θ : (relativeCohomologyPresheaf k X (U : Set X) 2).obj (op ⊤))
  (hθ : ∀ y : D, (relativeCohomologyPresheaf k X (U : Set X) 2).germ ⊤ (i y)
    (by trivial) θ ≠ 0)

/-- The actual Thom map determined by the given positive normal germs,
from the ordinary divisor cohomology into the literal supported pair. -/
def complexRegularOrientationToRelativeGlobal (n : ℕ) :
    Basic.singularCohomology k D n ≅
      relativeSingularCohomology k (TopCat.of (⊤ : Opens X))
        (relativeOpenSubspace (U : Set X) (⊤ : Opens X)) (2+n) :=
  (closedComplexModuleConstantBettiIso i hi n).symm ≪≫
    (G X (2+(n : ℤ))).mapIso (regularComplexModuleSupportOrientation i U hU N hi θ hθ) ≪≫
    (complexRelativeBettiToSupportedGlobal X U (2+n)).symm

#print axioms closedComplexModuleConstantBettiIso
#print axioms complexRegularOrientationToRelativeGlobal

end
end MumfordUpstream.ComplexRegularSupportLine
