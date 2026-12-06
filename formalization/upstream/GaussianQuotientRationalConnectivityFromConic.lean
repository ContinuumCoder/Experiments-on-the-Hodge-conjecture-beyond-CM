import MumfordUpstream.GaussianNodeConicDominance
import MumfordUpstream.ProjectiveRationalConnectivityFromConic
import MumfordUpstream.GaussianQuotientFamily
import MumfordUpstream.GaussianQuarticPlaneConicGeometry
import Mathlib.AlgebraicGeometry.Noetherian

/-! Direct rational connectedness of the compact Gaussian quotient,
using the marked conic and its explicit interpolating curves. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford Mumford.Betti Mumford.Cubic Mumford.DoubleSolid
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem gaussianQuotientFamily_rationallyConnected_of_conic {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (hp : Function.Injective p) : RationallyConnected Y.W := by
  let A := GaussianNodeConicRing p
  let T := affineSchemeOver ℂ A
  have hFT : Algebra.FiniteType ℂ A := finiteType_localizedRootAlgebra _ _
  let : Algebra.FiniteType ℂ A := hFT
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : NoetherianSpace T.left := inferInstanceAs (NoetherianSpace (Spec (.of A)))
  let : LocallyOfFiniteType T.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr hFT)
  let f : T ⟶ Y.W.toOver := gaussianNodeConicMorphism p hp ≫ Y.openChart
  let : IsIntegral Y.W.toOver.left := Y.W.property
  let : IsOpenImmersion Y.openChart.left := Y.chartOpen
  let : Nonempty (affineSchemeOver ℂ (WeierstrassOpenRing p)).left :=
    inferInstanceAs (Nonempty (Spec (.of (WeierstrassOpenRing p))))
  let : IsDominant Y.openChart.left :=
    ⟨Y.openChart.left.isOpenEmbedding.isOpen_range.dense (range_nonempty _)⟩
  let : IsDominant f.left :=
    inferInstanceAs (IsDominant ((gaussianNodeConicMorphism p hp).left ≫ Y.openChart.left))
  let : Smooth Y.W.toOver.hom := Y.W.presentation.smooth
  let : IsLocallyNoetherian Y.W.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.W.toOver.hom
  let : LocallyOfFiniteType (f.left ≫ Y.W.toOver.hom) := f.w.symm ▸ inferInstanceAs (LocallyOfFiniteType T.hom)
  let : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left Y.W.toOver.hom
  exact rationallyConnected_of_dominantAffineConic
    (gaussianNodeConicQuadratic p) (gaussianNodeConicLinear p) (gaussianNodeConicConstant p)
    (gaussianNodeConicBoundary p) Y.W f (fun χ => by
      simpa only [gaussianNodeConicDiscriminant,quadraticCoefficientDiscriminant,
        map_sub,map_pow,map_mul,map_ofNat] using gaussianNodeConicCharacter_discriminant p χ)

#print axioms gaussianQuotientFamily_rationallyConnected_of_conic

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
