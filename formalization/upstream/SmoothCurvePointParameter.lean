import MumfordUpstream.EtalePolynomialFibreNeighborhood
import OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
import OAI.AlgebraicGeometry.Seshadri.Geometry.EtalePointChart
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Every complex point of a smooth curve has its own affine étale
parameter. The parameter can be chosen independently of a ramified
map from the curve to another line. -/

namespace MumfordUpstream.SmoothCurvePointParameter

open AlgebraicGeometry CategoryTheory Limits
open MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- An actual affine chart around the given complex point and a genuine
étale map on that chart that sends the point to zero. -/
theorem exists_centered_analytic_point_parameter
    (C : Over ProjectiveSpace.complexBase) [IsIntegral C.left] [Smooth C.hom]
    (hd : Betti.AffineDimension.Realization.functionFieldDifferentialDimension C.hom = 1)
    (z : schemeComplexPoints C) :
    ∃ (U : Scheme) (j : U ⟶ C.left) (t : U ⟶ Spec (.of ℂ[X])) (z₀ : Spec (.of ℂ) ⟶ U),
      IsOpenImmersion j ∧ Etale t ∧ z₀ ≫ j = z.left ∧ z₀ ≫ t = evalPoint (0 : ℂ) := by
  obtain ⟨V, hV, hs, ρ, _, _, _, hρ⟩ := exists_standardSmooth_scheme_affine_chart C z
  let A := schemeComplexPoints.affineOpenAlgebra C V
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ A := hd ▸ hs
  obtain ⟨u, hu, hEtale⟩ :=
    OAI.MaximalSeshadri.AlgebraicJets.exists_centered_etale_coordinates 1 ρ
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let p := (MvPolynomial.aeval (R := ℂ) u).toRingHom.comp e.symm.toRingHom
  let T := Spec (.of A)
  let q : T ⟶ Spec (.of ℂ[X]) := Spec.map (CommRingCat.ofHom p)
  let j : T ⟶ C.left := hV.fromSpec
  let z₀ : Spec (.of ℂ) ⟶ T := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  have hq : Etale q :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.Etale.respectsIso.2 (MvPolynomial.aeval (R := ℂ) u).toRingHom e.symm.toRingEquiv hEtale)
  have hcomp : z₀ ≫ j = z.left := congrArg Over.Hom.left hρ
  have h0 : z₀ ≫ q = evalPoint (0 : ℂ) := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Spec.map (CommRingCat.ofHom p) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change ρ ((MvPolynomial.aeval (R := ℂ) u) (e.symm (Polynomial.C a))) =
        Polynomial.eval 0 (Polynomial.C a)
      rw [Polynomial.eval_C]
      have he : e.symm (Polynomial.C a) = MvPolynomial.C a := e.symm.commutes a
      rw [he, MvPolynomial.aeval_C]
      exact ρ.commutes a
    · change ρ ((MvPolynomial.aeval (R := ℂ) u) (e.symm Polynomial.X)) = Polynomial.eval 0 Polynomial.X
      have he : e.symm Polynomial.X = MvPolynomial.X default := Polynomial.eval₂_X _ _
      rw [he, MvPolynomial.aeval_X, Polynomial.eval_X]
      exact hu _
  exact ⟨T, j, q, z₀, inferInstanceAs (IsOpenImmersion hV.fromSpec), hq, hcomp, h0⟩

#print axioms exists_centered_analytic_point_parameter

end
end MumfordUpstream.SmoothCurvePointParameter
