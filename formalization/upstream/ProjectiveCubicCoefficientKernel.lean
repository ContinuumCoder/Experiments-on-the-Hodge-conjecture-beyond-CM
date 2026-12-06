import MumfordUpstream.CubicAlgebraicDivisorCharts
import MumfordUpstream.CubicProjectiveBaseTransition
import MumfordUpstream.SchemeImageRegularPrincipal

/-! The equation ideal of a cubic in projective space commutes with coefficient change. -/

namespace MumfordUpstream.CubicAlgebraicDivisorCharts

open AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization MvPolynomial
open CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem cubicChartImmersion_coefficientKernel {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (F : gradedCoordinates A 3) (G : gradedCoordinates B 3)
    (h : MvPolynomial.map f (F : MvPolynomial (Fin 5) A) = G) :
    (cubicChartImmersion F).ker.comap (coefficientProjectiveMap f) = (cubicChartImmersion G).ker := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (cubicCoordinateOpen B)
    (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := B))
  intro i
  let a := coefficientGraded f
  let U := cubicCoordinateOpen A i
  let V := cubicCoordinateOpen B i
  have hV : V.1 ≤ (coefficientProjectiveMap f) ⁻¹ᵁ U.1 := by
    change Proj.basicOpen (gradedCoordinates B) (X i) ≤
      (Proj.map a (coefficientGraded_irrelevant_le f)) ⁻¹ᵁ Proj.basicOpen (gradedCoordinates A) (X i)
    rw [Proj.map_preimage_basicOpen,coefficientGraded_X]
  have hFrac (x : MvPolynomial (Fin 5) B) (hx : a (X i) = x) (hm : x ∈ gradedCoordinates B 1)
      (hX : Proj.basicOpen (gradedCoordinates B) x ≤ (coefficientProjectiveMap f) ⁻¹ᵁ U.1) :
      ((Proj.map a (coefficientGraded_irrelevant_le f)).appLE U.1 (Proj.basicOpen (gradedCoordinates B) x) hX).hom
        ((Proj.awayToSection (gradedCoordinates A) (X i)).hom (cubicChartFraction F i)) =
      (Proj.awayToSection (gradedCoordinates B) x).hom (Away.mk (gradedCoordinates B) hm 3 G G.property) := by
    subst x
    have ha := Proj.awayToSection_comp_appLE a (coefficientGraded_irrelevant_le f)
      (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one A i)
    have hApp := congrArg (fun u => u.hom (cubicChartFraction F i)) ha
    have hf : a F = (G : MvPolynomial (Fin 5) B) := h
    refine hApp.trans ?_
    apply congrArg (Proj.awayToSection (gradedCoordinates B) (a (X i))).hom
    change Away.map a (X i) (cubicChartFraction F i) = _
    rw [cubicChartFraction,Away.map_mk]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk,Away.val_mk,hf]
  have hEq : ((coefficientProjectiveMap f).appLE U.1 V.1 hV).hom (cubicChartEquation F i) = cubicChartEquation G i :=
    hFrac (X i) (coefficientGraded_X f i) (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i) hV
  rw [pullbackIdeal_preimage_affine _ _ U V hV,cubicChartImmersion_kernel,cubicChartImmersion_kernel,
    Ideal.map_span,Set.image_singleton,hEq]

#print axioms cubicChartImmersion_coefficientKernel

end
end MumfordUpstream.CubicAlgebraicDivisorCharts
