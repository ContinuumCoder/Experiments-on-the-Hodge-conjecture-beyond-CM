import MumfordUpstream.RelativeConnectingCup
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Rational-to-complex coefficients on the native relative singular
cohomology of a pair. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products
open OAI.AlgebraicTopology.Duality.Poincare.ConnectingRepresentatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev G := restrictToRational.mapHomologicalComplex (ComplexShape.up ℕ)

theorem rationalToComplexCochain_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Functor.singularPullback Q f ≫ rationalToComplexCochain X =
      rationalToComplexCochain Y ≫ G.map (Functor.singularPullback C f) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (rationalToComplexCochain X).f n ((Functor.singularPullback Q f).f n a) =
    (Functor.singularPullback C f).f n ((rationalToComplexCochain Y).f n a)
  apply Cup.cochain_ext (TopCat.toSSet.obj X) C
  intro t
  rw [rationalToComplexCochain_evaluation]
  change _ = Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) C t
    ((Functor.simplicialPullback C (TopCat.toSSet.map f)).f n ((rationalToComplexCochain Y).f n a))
  rw [Formulas.evaluation_pullback_apply, rationalToComplexCochain_evaluation]
  congr 1
  exact Formulas.evaluation_pullback_apply Q (TopCat.toSSet.map f) a t

/-- The ordinary coefficient inclusion commutes with restriction to the
subspace, so it maps the actual relative kernel. -/
def rationalToComplexRelativeCochains (X : TopCat.{0}) (A : Set X) :
    RelativeSequence.relativeSingularCochains Q X A ⟶
      restrictComplex (RelativeSequence.relativeSingularCochains C X A) :=
  kernel.map (RelativeSequence.subspaceCochainRestriction Q X A)
      (G.map (RelativeSequence.subspaceCochainRestriction C X A))
      (rationalToComplexCochain X) (rationalToComplexCochain (TopCat.of A))
      (rationalToComplexCochain_pullback _) ≫
    (PreservesKernel.iso G (RelativeSequence.subspaceCochainRestriction C X A)).inv

@[reassoc]
theorem rationalToComplexRelativeCochains_inclusion (X : TopCat.{0}) (A : Set X) :
    rationalToComplexRelativeCochains X A ≫ G.map (RelativeSequence.relativeCochainInclusion C X A) =
      RelativeSequence.relativeCochainInclusion Q X A ≫ rationalToComplexCochain X := by
  rw [rationalToComplexRelativeCochains, Category.assoc,
    PreservesKernel.iso_inv_ι]
  exact kernel.lift_ι _ _ _

/-- The actual change of coefficients from rational to complex
relative singular cohomology. -/
def rationalToComplexRelativeCohomology (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    RelativeSequence.relativeSingularCohomology Q X A n ⟶
      restrictToRational.obj (RelativeSequence.relativeSingularCohomology C X A n) :=
  HomologicalComplex.homologyMap (rationalToComplexRelativeCochains X A) n ≫
    (((RelativeSequence.relativeSingularCochains C X A).sc n).mapHomologyIso restrictToRational).hom

private def relativeComplexCocycleOfRational (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (a : Representatives.cochainCocycles (RelativeSequence.relativeSingularCochains Q X A) n) :
    Representatives.cochainCocycles (RelativeSequence.relativeSingularCochains C X A) n :=
  let b := RepresentativesNaturality.cochainCocycleMap (rationalToComplexRelativeCochains X A) n a
  ⟨b.val,b.property⟩

theorem rationalToComplexRelativeCohomology_class (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (a : Representatives.cochainCocycles (RelativeSequence.relativeSingularCochains Q X A) n) :
    rationalToComplexRelativeCohomology X A n
      (Representatives.cochainClass (RelativeSequence.relativeSingularCochains Q X A) n a) =
      Representatives.cochainClass (RelativeSequence.relativeSingularCochains C X A) n
        (relativeComplexCocycleOfRational X A n a) := by
  unfold rationalToComplexRelativeCohomology
  change (((RelativeSequence.relativeSingularCochains C X A).sc n).mapHomologyIso
    restrictToRational).hom
    (HomologicalComplex.homologyMap (rationalToComplexRelativeCochains X A) n
      (Representatives.cochainClass (RelativeSequence.relativeSingularCochains Q X A) n a)) = _
  rw [RepresentativesNaturality.cochainClass_naturality]
  exact restrictHomology_class _ n (relativeComplexCocycleOfRational X A n a)

/-- The actual relative connecting map commutes with change of
coefficients. The lifts are transported by the native cochain maps. -/
theorem rationalToComplexRelativeCohomology_connecting (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (a : Basic.singularCohomology Q (TopCat.of A) n) :
    rationalToComplexRelativeCohomology X A (n + 1)
      (RelativeSequence.relativeCohomologyConnecting Q X A n a) =
      RelativeSequence.relativeCohomologyConnecting C X A n
        (RationalComplex.rationalToComplexCohomology (TopCat.of A) n a) := by
  obtain ⟨c,rfl⟩ := Representatives.singularClass_surjective Q (TopCat.of A) n a
  let S := RelativeSequence.relativeCochainSequence Q X A
  obtain ⟨b,d,hb,hd,_⟩ := cohomologyConnecting_representatives_exist S
    (RelativeSequence.relativeCochainSequence_shortExact Q X A) n c
  change (RelativeSequence.subspaceCochainRestriction Q X A).f n b = c.val at hb
  change (RelativeSequence.relativeCochainInclusion Q X A).f (n + 1) d.val =
    (Basic.singularCochains Q X).d n (n + 1) b at hd
  have hQ := relativeConnecting_class_of_lift X A n c b d hb hd
  rw [hQ,rationalToComplexRelativeCohomology_class,rationalToComplexCohomology_class]
  let b' := (rationalToComplexCochain X).f n b
  refine (relativeConnecting_class_of_lift X A n (complexCocycleOfRational (TopCat.of A) n c)
    b' (relativeComplexCocycleOfRational X A (n + 1) d) ?_ ?_).symm
  · have hc := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom
        (rationalToComplexCochain_pullback
          (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceInclusion X A)) n) b
    change (rationalToComplexCochain (TopCat.of A)).f n
      ((RelativeSequence.subspaceCochainRestriction Q X A).f n b) =
      (RelativeSequence.subspaceCochainRestriction C X A).f n b' at hc
    rw [hb] at hc
    exact hc.symm
  · have hc := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (rationalToComplexRelativeCochains_inclusion X A) (n + 1)) d.val
    change (RelativeSequence.relativeCochainInclusion C X A).f (n + 1)
        (relativeComplexCocycleOfRational X A (n + 1) d).val =
      (rationalToComplexCochain X).f (n + 1)
        ((RelativeSequence.relativeCochainInclusion Q X A).f (n + 1) d.val) at hc
    rw [hc,hd]
    exact (ConcreteCategory.congr_hom ((rationalToComplexCochain X).comm n (n + 1)) b).symm

theorem rationalToComplexRelativeCochains_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    RelativeSequence.relativeSingularCochainsMap Q f h ≫ rationalToComplexRelativeCochains X A =
      rationalToComplexRelativeCochains Y B ≫ G.map (RelativeSequence.relativeSingularCochainsMap C f h) := by
  have : Mono (G.map (RelativeSequence.relativeCochainInclusion C X A)) := by infer_instance
  apply (cancel_mono (G.map (RelativeSequence.relativeCochainInclusion C X A))).mp
  rw [Category.assoc,Category.assoc,rationalToComplexRelativeCochains_inclusion,
    ← G.map_comp, RelativeSequence.relativeCochainInclusion_naturality,
    G.map_comp, rationalToComplexRelativeCochains_inclusion_assoc,
    RelativeSequence.relativeCochainInclusion_naturality_assoc,
    rationalToComplexCochain_pullback]

/-- Coefficient change commutes with the native maps of topological pairs. -/
theorem rationalToComplexRelativeCohomology_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) (n : ℕ)
    (v : RelativeSequence.relativeSingularCohomology Q Y B n) :
    rationalToComplexRelativeCohomology X A n (RelativeSequence.relativeSingularCohomologyMap Q f h n v) =
      RelativeSequence.relativeSingularCohomologyMap C f h n
        (rationalToComplexRelativeCohomology Y B n v) := by
  obtain ⟨a,rfl⟩ := Representatives.cochainClass_surjective
    (RelativeSequence.relativeSingularCochains Q Y B) n v
  rw [RepresentativesNaturality.cochainClass_naturality,rationalToComplexRelativeCohomology_class,
    rationalToComplexRelativeCohomology_class,RepresentativesNaturality.cochainClass_naturality]
  apply congrArg (Representatives.cochainClass (RelativeSequence.relativeSingularCochains C X A) n)
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (rationalToComplexRelativeCochains_pullback f h) n) a.val

#print axioms rationalToComplexRelativeCohomology_connecting
#print axioms rationalToComplexRelativeCohomology_pullback

end
end MumfordUpstream
