import MumfordUpstream.RelativeProjectiveScalarFibre
import MumfordUpstream.ProjectiveFubiniStudyRestriction

/-! The scalar fibre ample classes restrict from the same class on
the total space of a fixed relative embedding. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Mumford.Betti OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveScheme.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev Q := ModuleCat.of ℚ ℚ

variable {X S : Scheme.{0}} (f : X ⟶ S) (b : S ⟶ complexBase)
  (n : ℕ) (i : X ⟶ pullback (projectiveSpaceToBase n) b)
  (hi : i ≫ pullback.snd _ _ = f)

def relativeProjectiveAmbientMap : Over.mk (f ≫ b) ⟶ (projectiveSpaceVariety n).toOver :=
  Over.homMk (i ≫ pullback.fst _ _) (by
    change (i ≫ pullback.fst (projectiveSpaceToBase n) b) ≫ projectiveSpaceToBase n = f ≫ b
    rw [Category.assoc,pullback.condition,← Category.assoc,hi])

def relativeProjectiveTotalAmpleClass :
    (schemeBettiFunctor Q 2).obj (Opposite.op (Over.mk (f ≫ b))) :=
  schemeBettiMap Q 2 (relativeProjectiveAmbientMap f b n i hi)
    (fubiniStudyClassQ (projectiveSpaceVariety n))

variable (p : complexBase ⟶ S) (hp : p ≫ b = 𝟙 _)

include hp in
def relativeProjectiveFibreInclusion : Over.mk (pullback.snd f p) ⟶ Over.mk (f ≫ b) :=
  Over.homMk (pullback.fst f p) (by
    change pullback.fst f p ≫ f ≫ b = pullback.snd f p
    rw [← Category.assoc,pullback.condition,Category.assoc,hp,Category.comp_id])

theorem relativeProjectiveTotalAmpleClass_restrict [IsClosedImmersion i]
    (hS : Smooth (pullback.snd f p)) (hI : IsIntegral (pullback f p)) :
    schemeBettiMap Q 2 (relativeProjectiveFibreInclusion f b p hp) (relativeProjectiveTotalAmpleClass f b n i hi) =
      fubiniStudyClassQ (relativeProjectiveScalarVariety f b p hp n i hi hS hI) := by
  let W := relativeProjectiveScalarVariety f b p hp n i hi hS hI
  let P := projectiveSpaceVariety n
  let j := relativeProjectiveFibreInclusion f b p hp
  let k := relativeProjectiveAmbientMap f b n i hi
  have hk : j ≫ k = projectiveEmbeddingMap W := rfl
  have hCoord : projectiveEmbeddingCoordinates W =
      projectiveEmbeddingCoordinates P ∘ schemeComplexPoints.map (projectiveEmbeddingMap W) := by
    have hId : projectiveEmbeddingMap P = 𝟙 P.toOver := rfl
    funext x
    simp only [projectiveEmbeddingCoordinates,Function.comp_apply,hId]
    exact congrArg (fun v => (OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveScheme.projectiveSchemePointHomeomorph
      n).symm v) (schemeComplexPoints.map_id _).symm
  have h := fubiniStudyClassQ_pullback W P (projectiveEmbeddingMap W) rfl hCoord
  change schemeBettiMap Q 2 j (schemeBettiMap Q 2 k (fubiniStudyClassQ P)) = _
  let e := Functor.singularCohomologyPullback_comp Q (schemeComplexPointsFunctor.map j)
    (schemeComplexPointsFunctor.map k) 2
  have he := ConcreteCategory.congr_hom e (fubiniStudyClassQ P)
  rw [← schemeComplexPointsFunctor.map_comp,hk] at he
  exact he.symm.trans h

#print axioms relativeProjectiveTotalAmpleClass_restrict

end
end MumfordUpstream
