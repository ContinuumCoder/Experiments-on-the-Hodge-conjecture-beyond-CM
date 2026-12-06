import MumfordUpstream.CurveFamilyDerivedAction
import OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass

/-! # The derived cover action of a genuine algebraic surface cycle -/

namespace MumfordUpstream.CurveFamilySchemeAction

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.GradedAbsoluteClass.BundleCycles
open _root_.AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev points (E : CS) := Betti.Scheme.schemePointSpace E
private abbrev dim {E : _root_.AlgebraicGeometry.Scheme} [IsIntegral E]
    (f : E ⟶ Foundations.Scheme.ProjectiveSpace.complexBase) :=
  Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension f
private abbrev Graded {E : CS} (d : ℕ) :=
  Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles.SchemeDimensionCyclePoint E.hom d →₀ ℚ

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

variable (E : CS) [IsIntegral E.left] [Smooth E.hom] [AlgebraicGeometry.IsNoetherian E.left]
  [MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints E)]
  (d : ℕ) (hd : d + 2 = dim E.hom)

/-- Choose a singular cocycle representing the native class of the actual
rational algebraic cycle on the smooth relative family. -/
def surfaceRepresentative (z : Graded (E := E) d) : cochainCocycles (K (points E)) 4 :=
  Classical.choose ((cochainClass_surjective (K (points E)) 4)
    (schemeGradedAbsoluteCycleClass E d 2 hd z))

theorem surfaceRepresentative_class (z : Graded (E := E) d) :
    cochainClass (K (points E)) 4 (surfaceRepresentative E d hd z) =
      schemeGradedAbsoluteCycleClass E d 2 hd z :=
  Classical.choose_spec ((cochainClass_surjective (K (points E)) 4)
    (schemeGradedAbsoluteCycleClass E d 2 hd z))

private theorem surfaceRepresentative_closed (z : Graded (E := E) d) :
    (K (points E)).d 4 5 (surfaceRepresentative E d hd z).val = 0 :=
  (mem_cochainCocycles_iff (K (points E)) 4 _).mp (surfaceRepresentative E d hd z).property

variable {X C S : TopCat.{0}} [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C]
  [MetrizableSpace C] [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]

/-- The morphism of native derived direct images arising from the
geometric cycle on the smooth relative family. -/
def algebraicSurfaceAction (z : Graded (E := E) d) {p : points E ⟶ X} (P : FiniteCover p)
    (f : X ⟶ S) (q : points E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
    (IC : InjectiveResolution (constantRationalSheaf C))
    (IX : InjectiveResolution (constantRationalSheaf X)) :
    (directImageConstant g)⟦(-4 : ℤ)⟧ ⟶ directImageConstant f :=
  actionDerived P f q g h (surfaceRepresentative E d hd z).val
    (surfaceRepresentative_closed E d hd z) IC IX

#print axioms surfaceRepresentative_class
#print axioms algebraicSurfaceAction

end

end MumfordUpstream.CurveFamilySchemeAction
