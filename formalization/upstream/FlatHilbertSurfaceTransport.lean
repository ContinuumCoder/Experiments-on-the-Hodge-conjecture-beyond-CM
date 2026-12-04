import MumfordUpstream.CurveHilbertFibreClass
import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.LocalSystemMonodromySection
import MumfordUpstream.ProjectiveFibreInvolution
import MumfordUpstream.RationalDirectImageOpenBaseChange
import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction

/-! Classical parallel transport of the ordinary Betti class of a flat
surface family, expressed on the native degree-four direct image. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev CS := Over (Spec (.of ℂ))
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X S : CS} (f : X ⟶ S) := schemeComplexPointsFunctor.map f

local instance hilbertDerivedSheaf (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

abbrev flatFamilyR4 {X S : TopCat.{0}} (f : X ⟶ S) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4).obj (directImageConstant f)

abbrev relativeFamily {X S : CS} (f : X ⟶ S) := Over.mk f.left

abbrev flatHilbertClassAt {X S T : CS} (f : X ⟶ S) (b : T ⟶ S)
    (Z : Hilbert.Functor.Family (relativeFamily f) (relativeFamily b)) (x : schemeComplexPoints S)
    (t : Over.mk x.left ⟶ relativeFamily b)
    (F : Variety) (e : F.carrier ≅ Hilbert.Functor.ambient (relativeFamily f) (Over.mk x.left))
    (hF : F.complexDimension = 4) : F.rationalCohomology 4 :=
  hilbertFibreSurfaceClass x.left e hF (Hilbert.Functor.pullbackFamily (relativeFamily f) t Z)

/-- Transport is characterized on the usual trivializing opens by
fixing the germs of each local section along a path in that open. -/
def IsLocalSectionTransport {S : TopCat.{0}} {L : RationalSheaves S}
    (T : LocalSystemPathTransport L) : Prop :=
  ∀ (U : Opens S) (_hU : ∀ (s : S) (hs : s ∈ U), IsIso (TopCat.Presheaf.germ L.obj U s hs))
    (s t : U) (η : Path.Homotopic.Quotient s t) (a : L.obj.obj (Opposite.op U)),
    T.along (Path.Homotopic.Quotient.map η U.inclusion'.hom) (TopCat.Presheaf.germ L.obj U s.val s.property a) =
      TopCat.Presheaf.germ L.obj U t.val t.property a

abbrev flatHilbertFibreReadout {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (J : InjectiveResolution (constantRationalSheaf X)) (s : S)
    (F : Variety) (α : F.analyticSpace ≃ₜ fiberSpace f s) :
    directImageStalk f 4 s ⟶ F.rationalCohomology 4 :=
  derivedStalkToFiberBetti f J 4 s ≫
    Functor.singularCohomologyPullback Q (TopCat.isoOfHomeo α).hom 4

def flatHilbertParameterMapOnOpen {T S : CS} (b : T ⟶ S) (V : S.left.Opens) :
    C(schemeAnalyticOpen T (b.left ⁻¹ᵁ V),schemeAnalyticOpen S V) :=
  ⟨fun t => ⟨schemeComplexPoints.map b t.val,t.property⟩,
    ((map b).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Flat algebraic families have locally constant fundamental Betti
classes on the smooth open of a proper projective family. Separate
point-space presentations can be used when they commute with the
structural maps. -/
def ClassicalFlatHilbertSurfaceParallelTransport : Prop :=
  ∀ {X S T : CS} (f : X ⟶ S) (b : T ⟶ S) (V : S.left.Opens),
    Smooth (f.left ∣_ V) → IsProper f.left →
    Nonempty (Has.Core.ProjectivePresentation (relativeFamily f)) →
    (Z : Hilbert.Functor.Family (relativeFamily f) (relativeFamily b)) →
    ∀ {A B : TopCat.{0}} (p : A ⟶ B) (a : A ≃ₜ schemeAnalyticOpen X (f.left ⁻¹ᵁ V))
      (e₀ : B ≃ₜ schemeAnalyticOpen S V)
      (_ : ∀ x, (e₀ (p x)).val = schemeComplexPoints.map f (a x).val)
      [LocallyPathConnectedSpace A] [StronglyLocallyContractibleSpace A] [MetrizableSpace A]
      (J : InjectiveResolution (constantRationalSheaf A))
      (τ : LocalSystemPathTransport (flatFamilyR4 p)), IsLocalSectionTransport τ →
      ∀ (t₀ t₁ : schemeAnalyticOpen T (b.left ⁻¹ᵁ V)) (η : Path.Homotopic.Quotient t₀ t₁)
        (F : Bool → Variety) (d : ∀ i, (F i).complexDimension = 4),
        let t := fun i : Bool => if i then t₁ else t₀
        let i₀ : C(schemeAnalyticOpen S V,B) := ⟨e₀.symm,e₀.symm.continuous⟩
        let j := i₀.comp (flatHilbertParameterMapOnOpen b V)
        let z := fun i => j (t i)
        ∀ (s : Bool → schemeComplexPoints S)
          (p₀ : ∀ i, Over.mk (s i).left ⟶ relativeFamily b)
          (_ : ∀ i, (p₀ i).left = (t i).val.left)
          (e : ∀ i, (F i).carrier ≅ Hilbert.Functor.ambient (relativeFamily f) (Over.mk (s i).left))
          (he : ∀ i, (e i).hom ≫ Hilbert.Functor.ambientProjection (relativeFamily f) (Over.mk (s i).left) =
            (F i).structureMap)
          (α : ∀ i, (F i).analyticSpace ≃ₜ fiberSpace p (z i))
          (_ : ∀ i (x : (F i).analyticSpace),
            (a (fiberInclusion p (z i) (α i x))).val.left =
              x.left ≫ (e i).hom ≫
                (Limits.prod.snd : (Over.mk (s i).left ⨯ relativeFamily f) ⟶ relativeFamily f).left)
          (v : directImageStalk p 4 (z false)),
          (∃ D : DimensionCycleSupport (F false) 2,
            Hilbert.Functor.pullbackFamily (relativeFamily f) (p₀ false) Z =
              hilbertFamilyOfCycleSupport (s false).left (e false) (he false) D) →
          flatHilbertFibreReadout p J (z false) (F false) (α false) v =
            flatHilbertClassAt f b Z (s false) (p₀ false) (F false) (e false) (d false) →
          flatHilbertFibreReadout p J (z true) (F true) (α true)
            (τ.along (Path.Homotopic.Quotient.map η j) v) =
            flatHilbertClassAt f b Z (s true) (p₀ true) (F true) (e true) (d true)

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
