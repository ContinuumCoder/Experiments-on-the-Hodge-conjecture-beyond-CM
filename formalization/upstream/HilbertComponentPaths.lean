import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import MumfordUpstream.CurveProjectiveHilbertFamilies
import MumfordUpstream.ClosedImmersionComplexPointRange
import MumfordUpstream.IntegralComplexAnalyticOpenPaths

/-! A path between two classifying points in a dominating complex
Hilbert component can be taken over a specified algebraic open. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev CS := Over (Spec (.of ℂ))

/-- The analytification of a nonempty algebraic open of an integral
complex variety is path connected. -/
def IntegralComplexAnalyticOpenPathConnected : Prop :=
  ∀ (P : CS) (_ : IsIntegral P.left) (_ : LocallyOfFiniteType P.hom) (V : P.left.Opens),
    Nonempty (schemeAnalyticOpen P V) → Nonempty (PathConnectedSpace (schemeAnalyticOpen P V))

theorem integralComplexAnalyticOpenPathConnected : IntegralComplexAnalyticOpenPathConnected :=
  fun P hI hFT V hV =>
    ⟨IntegralComplexAnalyticOpenPaths.integralComplexAnalyticOpen_pathConnected P hI hFT V hV⟩

/-- Apply analytic path connectedness to the open of the actual
integral component lying over the selected parameter open. -/
theorem exists_hilbertComponentPath_overOpen (connected : IntegralComplexAnalyticOpenPathConnected)
    {P T S : CS} (i : P ⟶ T) (f : T ⟶ S) (hI : IsIntegral P.left) (hFT : LocallyOfFiniteType P.hom)
    (U : S.left.Opens)
    (x y : schemeAnalyticOpen T (f.left ⁻¹ᵁ U))
    (hx : x.val ∈ range (schemeComplexPoints.map i)) (hy : y.val ∈ range (schemeComplexPoints.map i)) :
    Nonempty (Path x y) := by
  let L := schemeAnalyticOpen P (i.left ⁻¹ᵁ (f.left ⁻¹ᵁ U))
  let M := schemeAnalyticOpen T (f.left ⁻¹ᵁ U)
  have hL : L = (Opens.map (schemeComplexPointsFunctor.map i)).obj M := by
    apply Opens.ext
    rw [schemeAnalyticOpen_preimage]
    rfl
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let a' : L := ⟨a,by rw [hL]; change schemeComplexPoints.map i a ∈ M; rw [ha]; exact x.property⟩
  let b' : L := ⟨b,by rw [hL]; change schemeComplexPoints.map i b ∈ M; rw [hb]; exact y.property⟩
  obtain ⟨hPC⟩ := connected P hI hFT (i.left ⁻¹ᵁ (f.left ⁻¹ᵁ U)) ⟨a'⟩
  let : PathConnectedSpace L := hPC
  have hMem (z : L) : schemeComplexPoints.map i z.val ∈ M := by
    let z₀ : schemeComplexPoints P := z.val
    have hz : z₀ ∈ L := z.property
    have he := congrArg (fun U : Opens (schemeComplexPoints P) => z₀ ∈ U) hL
    exact (Iff.of_eq he).mp hz
  let k : C(L,M) :=
    ⟨fun z => ⟨schemeComplexPoints.map i z.val,hMem z⟩,
      ((schemeComplexPointsFunctor.map i).hom.continuous.comp continuous_subtype_val).subtype_mk hMem⟩
  have hx' : k a' = x := Subtype.ext ha
  have hy' : k b' = y := Subtype.ext hb
  exact ⟨(PathConnectedSpace.somePath a' b').map k.continuous |>.cast hx'.symm hy'.symm⟩

#print axioms exists_hilbertComponentPath_overOpen

namespace ProjectiveHilbertFamily

variable {S : CS} {X : Over S.left} {B : Has.Core.ProjectivePresentation X} {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily B P)

abbrev parameterOverComplex : CS := Over.mk (H.parameter.hom ≫ S.hom)

def parameterToBase : H.parameterOverComplex ⟶ S := Over.homMk H.parameter.hom rfl

abbrev componentOverComplex (D : H.Components) : CS := Over.mk (H.componentMap D ≫ S.hom)

def componentInclusion (D : H.Components) : H.componentOverComplex D ⟶ H.parameterOverComplex :=
  Over.homMk (reducedSupportι (H.componentSupport D)) (Category.assoc _ _ _).symm

theorem componentInclusion_pointRange (D : H.Components) :
    range (schemeComplexPoints.map (H.componentInclusion D)) = schemeComplexPoints.underlying ⁻¹' D.val := by
  let : IsClosedImmersion (H.componentInclusion D).left :=
    inferInstanceAs (IsClosedImmersion (reducedSupportι (H.componentSupport D)))
  rw [MumfordUpstream.schemeComplexPoints_range_closedImmersion]
  change _ ⁻¹' range (reducedSupportι (H.componentSupport D)) = _
  rw [range_reducedSupportι]
  rfl

theorem exists_path_between_classifying_points (connected : IntegralComplexAnalyticOpenPathConnected)
    (hS : LocallyOfFiniteType S.hom) (D : H.Components) (U : S.left.Opens)
    (x y : schemeAnalyticOpen H.parameterOverComplex (H.parameterToBase.left ⁻¹ᵁ U))
    (hx : schemeComplexPoints.underlying x.val ∈ D.val)
    (hy : schemeComplexPoints.underlying y.val ∈ D.val) :
    Nonempty (Path x y) := by
  let : LocallyOfFiniteType S.hom := hS
  have hFT : LocallyOfFiniteType (H.componentOverComplex D).hom :=
    inferInstanceAs (LocallyOfFiniteType (H.componentMap D ≫ S.hom))
  have hI : IsIntegral (H.componentOverComplex D).left :=
    inferInstanceAs (IsIntegral (reducedSupportScheme (H.componentSupport D)))
  apply exists_hilbertComponentPath_overOpen connected (H.componentInclusion D) H.parameterToBase hI hFT U x y
  · rwa [H.componentInclusion_pointRange]
  · rwa [H.componentInclusion_pointRange]

#print axioms componentInclusion_pointRange
#print axioms exists_path_between_classifying_points

end ProjectiveHilbertFamily

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
