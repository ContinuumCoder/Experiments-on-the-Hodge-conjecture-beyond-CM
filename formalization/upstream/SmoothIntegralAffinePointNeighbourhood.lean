import MumfordUpstream.LocalDomainPrincipalNeighbourhood
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothLocalDomains
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReducedAlgebra
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeManifold

/-! A point of a smooth complex scheme has an integral affine neighborhood. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Restricting to an integral affine neighborhood of a chosen character
does not change the character on the original complex scheme. -/
theorem exists_smoothIntegralAffinePointNeighbourhood {Z : Over complexBase} [Smooth Z.hom]
    (x : schemeComplexPoints Z) :
    ∃ (W : Over complexBase) (j : W ⟶ Z) (y : schemeComplexPoints W),
      IsAffine W.left ∧ IsIntegral W.left ∧ IsOpenImmersion j.left ∧ schemeComplexPoints.map j y = x := by
  obtain ⟨U,hU,z,hz⟩ := schemeComplexPoints.exists_affineOpenPoint_lift Z x
  let A := schemeComplexPoints.affineOpenAlgebra Z U
  let a := schemeComplexPoints.affineOpenSchemeMap Z U hU
  let : Algebra.Smooth ℂ A := by
    let : IsOpenImmersion a.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
    have ha : Smooth (affineSchemeOver ℂ A).hom := a.w ▸
      (inferInstance : Smooth (a.left ≫ Z.hom))
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) at ha
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp ha)
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : IsReduced A :=
    OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReducedAlgebra.Construction.isReduced_smooth_algebra_of_field ℂ A
  let p := RingHom.ker z.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime _
  let : IsDomain (Localization.AtPrime p) :=
    OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothLocalDomains.Construction.smooth_field_localization_isDomain ℂ A p
  obtain ⟨r,hr,hB⟩ := exists_domain_principalNeighbourhood p
  let B := Localization.Away r
  let : IsDomain B := hB
  let f := IsScalarTower.toAlgHom ℂ A B
  let c := affineAlgHomOverSpecEquiv ℂ A B f
  let j := c ≫ a
  have hr' : z r ≠ 0 := hr
  let w : B →+* ℂ := IsLocalization.Away.lift (g := z.toRingHom) r (isUnit_iff_ne_zero.mpr hr')
  have hw (u : A) : w (f u) = z u := IsLocalization.Away.lift_eq r _ u
  let v : affineComplexPoints B :=
    { toRingHom := w
      commutes' := fun u => (congrArg w (f.commutes u).symm).trans ((hw _).trans (z.commutes u)) }
  have hv : v.comp f = z := AlgHom.ext hw
  have hc : IsOpenImmersion c.left := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    exact IsOpenImmersion.of_isLocalization r
  let : IsOpenImmersion c.left := hc
  refine ⟨affineSchemeOver ℂ B,j,affineSchemePointHomeomorph B v,?_ ,?_ ,?_ ,?_⟩
  · exact inferInstanceAs (IsAffine (Spec (.of B)))
  · exact inferInstanceAs (IsIntegral (Spec (.of B)))
  · exact inferInstanceAs (IsOpenImmersion (c.left ≫ a.left))
  · have h := schemeComplexPoints.affinePointMap_comap (CommAlgCat.of ℂ A) (CommAlgCat.of ℂ B) f a v
    change schemeComplexPoints.map j (affineSchemePointHomeomorph B v) =
      schemeComplexPoints.affineOpenPointMap Z U hU (v.comp f) at h
    rw [hv] at h
    exact h.trans hz

#print axioms exists_smoothIntegralAffinePointNeighbourhood

end
end MumfordUpstream
