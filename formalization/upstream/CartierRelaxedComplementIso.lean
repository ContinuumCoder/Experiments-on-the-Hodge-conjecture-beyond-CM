import MumfordUpstream.AnalyticCartierComplement
import MumfordUpstream.CartierPoleComplementRestriction
import MumfordUpstream.CartierRelaxedDifferentialSheaf

/-! Remove both divisors on the common open. The logarithmic factor
uses the canonical ordinary inclusion and the double pole line uses
the inverse of the literal unit frame. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

local instance relaxedComplementMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) (E G : Z.left.IdealSheafData) (V : Z.left.Opens)
  (hE : ∀ x : E.subscheme, E.subschemeι x ∉ V)
  (hG : ∀ x : G.subscheme, G.subschemeι x ∉ V)
  (he : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule E.subschemeι))
  (hg : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule G.subschemeι))

include hE hG in
def relaxedDoubleComplementIso (q : ℕ) :
    (relaxedDoubleModule (Z := Z) (E := E) (G := G) he q).restrict V.ι ≅
      exteriorModuleSheaf (Over.mk (V.ι ≫ Z.hom)) q :=
  restrictDoubleTensorFrame V.ι (cartierLogModule Z E.subschemeι q he) (poleLine Z G.subschemeι)
    (cartierPoleComplementFrameIso Z G.subschemeι V hG hg) ≪≫
    cartierLogComplementIso (cartierComplementInclusion Z V) E.subschemeι q he (by
      intro x hx
      change E.subschemeι x ∈ V.ι.opensRange at hx
      rw [Scheme.Opens.opensRange_ι] at hx
      exact hE x hx)

include hE hG in
def relaxedDoubleComplementMap (q : ℕ) :
    relaxedDoubleModule (Z := Z) (E := E) (G := G) he q ⟶
      (Scheme.Modules.pushforward V.ι).obj (exteriorModuleSheaf (Over.mk (V.ι ≫ Z.hom)) q) :=
  (Scheme.Modules.restrictAdjunction V.ι).homEquiv _ _ (relaxedDoubleComplementIso Z E G V hE hG he hg q).hom

#print axioms relaxedDoubleComplementIso
#print axioms relaxedDoubleComplementMap

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
