import MumfordUpstream.GaussianNodeConicFixedDominance
import MumfordUpstream.ProjectiveRationalConnectivityFromConicFibre
import MumfordUpstream.GaussianQuarticPlaneConicGeometry
import Mathlib.AlgebraicGeometry.Noetherian

/-! Direct rational connectedness of any projective model of a nonzero
Gaussian parameter fibre. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford Mumford.Betti Mumford.Cubic Mumford.DoubleSolid Mumford.PolynomialParameter
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem gaussianFixedModel_rationallyConnected_of_conic
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) (hc : c ≠ 0)
    (Y : Variety)
    (hOpen : CommonNonemptyOpen Y.toOver (affineSchemeOver ℂ (GaussianFixedNormalizedRing p c))) :
    RationallyConnected Y := by
  let T := GaussianNodeConicRing p
  let S := GaussianNodeConicFibreRing p c
  let A := GaussianFixedNormalizedRing p c
  let : IsDomain A := gaussianFixedNormalizedRing_isDomain p c hc
  let : Algebra.FiniteType ℂ T := finiteType_localizedRootAlgebra _ _
  let hS : Algebra.FiniteType ℂ S := Algebra.FiniteType.of_surjective
    (gaussianNodeConicFibreSpecialization p c) (specialization_surj _ _)
  let : Algebra.FiniteType ℂ S := hS
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  let : Algebra.FiniteType ℂ A := finiteType_localizedRootAlgebra _ _
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let S' := affineSchemeOver ℂ S
  let A' := affineSchemeOver ℂ A
  let : NoetherianSpace S'.left := inferInstanceAs (NoetherianSpace (Spec (.of S)))
  let : IsLocallyNoetherian A'.left := inferInstanceAs (IsLocallyNoetherian (Spec (.of A)))
  let : LocallyOfFiniteType S'.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ S)))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr hS)
  let f : S' ⟶ A' := gaussianNodeConicFibreMorphism p hp c
  let : IsDominant f.left := gaussianNodeConicFibreMorphism_isDominant p hp c hc
  let : QuasiCompact f.left := quasiCompact_of_noetherianSpace_source f.left
  let : LocallyOfFiniteType (f.left ≫ A'.hom) := f.w.symm ▸ inferInstanceAs (LocallyOfFiniteType S'.hom)
  let : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left A'.hom
  exact rationallyConnected_of_dominantSpecializedConic
    (gaussianNodeConicQuadratic p) (gaussianNodeConicLinear p) (gaussianNodeConicConstant p)
    (gaussianNodeConicBoundary p) 0 c Y f (fun χ => by
      simpa only [gaussianNodeConicDiscriminant,quadraticCoefficientDiscriminant,
        map_sub,map_pow,map_mul,map_ofNat] using gaussianNodeConicCharacter_discriminant p χ) hOpen

#print axioms gaussianFixedModel_rationallyConnected_of_conic

end
end MumfordUpstream.GaussianWeierstrassScheme
