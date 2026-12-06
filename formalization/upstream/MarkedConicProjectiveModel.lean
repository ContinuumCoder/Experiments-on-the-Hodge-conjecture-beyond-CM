import Mumford.ConicAffineRing
import MumfordUpstream.ProjectiveLineRationalConnectivity
import MumfordUpstream.GaussianFixedRationalConnectivity

/-! A nonempty principal open of a nondegenerate affine conic is
integral and has the literal parameter projective line as a smooth
rationally connected model. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open Mumford.DoubleSolid Mumford.QuadraticCover
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem markedConicProjectiveModel_of_ringEquiv
    {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (q d : ℂ[X]) (hd : d ≠ 0) (e : RootAlgebra q ≃ₐ[ℂ] A)
    (j : affineSchemeOver ℂ A ⟶ compactPeriodParameterLine) (hj : IsOpenImmersion j.left) :
    IsDomain (LocalizedRootAlgebra q d) ∧
      CommonNonemptyOpen parameterLineVariety.toOver (affineSchemeOver ℂ (LocalizedRootAlgebra q d)) := by
  let _ : IsDomain (RootAlgebra q) := e.toRingEquiv.toMulEquiv.isDomain A
  have hD : localizedDenominator q d ≠ 0 := by
    have hInj : Function.Injective (AdjoinRoot.of (rootEquation q)) :=
      AdjoinRoot.of.injective_of_degree_ne_zero (by simp [rootEquation, Polynomial.degree_X_pow_sub_C])
    exact fun h => hd (hInj (h.trans (map_zero _).symm))
  let hDom : IsDomain (LocalizedRootAlgebra q d) := Localization.Away.isDomain hD
  let S := affineSchemeOver ℂ (LocalizedRootAlgebra q d)
  let T := affineSchemeOver ℂ (RootAlgebra q)
  let i : S ⟶ T := affineAlgHomOverSpecEquiv ℂ _ _
    (Algebra.algHom ℂ (RootAlgebra q) (LocalizedRootAlgebra q d))
  let _ : IsOpenImmersion i.left := IsOpenImmersion.of_isLocalization (localizedDenominator q d)
  let k := (affineIsoOfAlgEquiv e).hom
  let _ : IsIso k.left := inferInstanceAs (IsIso ((Over.forget _).map k))
  let _ : IsOpenImmersion j.left := hj
  refine ⟨hDom, S, ?_, i ≫ k ≫ j, 𝟙 _, ?_, ?_⟩
  · change Nonempty (PrimeSpectrum (LocalizedRootAlgebra q d))
    exact ⟨⊥⟩
  · exact inferInstanceAs (IsOpenImmersion (i.left ≫ k.left ≫ j.left))
  · exact inferInstanceAs (IsOpenImmersion (𝟙 S.left))

theorem markedConicProjectiveModel (q d : ℂ[X]) (hdeg : q.natDegree ≤ 2)
    (hdisc : quadraticCoefficientDiscriminant q ≠ 0) (hd : d ≠ 0) :
    IsDomain (LocalizedRootAlgebra q d) ∧
      CommonNonemptyOpen parameterLineVariety.toOver (affineSchemeOver ℂ (LocalizedRootAlgebra q d)) := by
  rcases conicAffineRingEquiv q hdeg hdisc with h | h
  · obtain ⟨e⟩ := h
    exact markedConicProjectiveModel_of_ringEquiv q d hd e finiteParameterChartOver
      (OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false)
  · obtain ⟨e⟩ := h
    let _ : IsDomain (Localization.Away (Polynomial.X : ℂ[X])) :=
      Localization.Away.isDomain Polynomial.X_ne_zero
    exact markedConicProjectiveModel_of_ringEquiv q d hd e
      (gaussianPrincipalParameterOpenOver Polynomial.X) inferInstance

#print axioms markedConicProjectiveModel

end
end Mumford.Betti
