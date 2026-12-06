import MumfordUpstream.AnalyticCartierCochainSections
import MumfordUpstream.AnalyticOpenAdjointSections

/-! Sections on the original image of a chart correctly identify the
ordinary complementary cochains and their differentials. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {Y Z W : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : W ⟶ Z) (f : Z ⟶ Y) [IsOpenImmersion j.left] [IsOpenImmersion f.left]

local instance : IsOpenImmersion (j ≫ f).left :=
  inferInstanceAs (IsOpenImmersion (j.left ≫ f.left))

private abbrev C := AddCommGrpCat.{0}
private abbrev T (S : Over complexBase) := schemeComplexPointsFunctor.obj S
private abbrev B := analyticOpenHolomorphicCochains j
private abbrev K := analyticOpenHolomorphicCochains (j ≫ f)
private abbrev P := Opens.map (schemeComplexPointsFunctor.map f)

variable (V : Opens (T Z))

private abbrev U := (openImageFunctor f).obj V
private abbrev VV := (P f).obj (U f V)
private abbrev rr := eqToHom (congrArg op (preimage_openImage f V))

/-- The section comparison from an actual chart image to its original
chart is induced by the canonical equality between these opens. -/
def analyticComplementImageSections (n : ℕ) :
    ((K j f).X n).presheaf.obj (op (U f V)) ≅ ((B j).X n).presheaf.obj (op V) :=
  ((B j).X n).presheaf.mapIso (eqToIso (congrArg op (preimage_openImage f V)))

theorem analyticComplementImageSections_d (n : ℕ) (a : ((K j f).X n).presheaf.obj (op (U f V))) :
    (analyticComplementImageSections j f V (n+1)).hom
      (((K j f).d n (n+1)).hom.app (op (U f V)) a) =
    ((B j).d n (n+1)).hom.app (op V) ((analyticComplementImageSections j f V n).hom a) := by
  let r := rr f V
  let w := (B j).d n (n+1)
  have h := ConcreteCategory.congr_hom (w.hom.naturality r) a
  exact h.symm

#print axioms analyticComplementImageSections_d

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

