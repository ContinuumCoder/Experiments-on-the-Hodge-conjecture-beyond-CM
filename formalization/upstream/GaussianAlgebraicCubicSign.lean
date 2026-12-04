import MumfordUpstream.GaussianAlgebraicCubicChart

/-! The sign on the actual affine cubic and its compatibility with the
Gaussian change of coordinates. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic Mumford.CubicDivisorTransition
open Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 320000

private abbrev R := MvPolynomial (Fin 6) ℂ

private def signCoordinates (j : Fin 6) : R :=
  if j = 4 then -(MvPolynomial.X j) else MvPolynomial.X j

private def affineCubicSign : R →ₐ[ℂ] R := MvPolynomial.aeval signCoordinates

private theorem affineCubicSign_X (j : Fin 6) :
    affineCubicSign (MvPolynomial.X j) = signCoordinates j := MvPolynomial.aeval_X _ _

private theorem affineCubicSign_form (p : IncidenceIndex → ℂ) :
    affineCubicSign (algebraicCubicChartEquation p) = algebraicCubicChartEquation p := by
  unfold algebraicCubicChartEquation
  let f := affineCubicSign
  let A := variableCoefficients p
  have hA₀ : A.map affineCubicSign = A := by
    simp [A, variableCoefficients, CubicCoefficients.map, LinearCoefficients.map,
      affineCubicSign_X, signCoordinates]
  have hA : A.map f.toRingHom = A := hA₀
  have h := map_infinityEquation f.toRingHom A (MvPolynomial.X 0) 1 (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)
  rw [hA] at h
  change affineCubicSign (infinityEquation A _ _ _ _ _ _) = _
  refine h.trans ?_
  change infinityEquation A (affineCubicSign (MvPolynomial.X 0)) (affineCubicSign 1)
    (affineCubicSign (MvPolynomial.X 1)) (affineCubicSign (MvPolynomial.X 2))
    (affineCubicSign (MvPolynomial.X 3)) (affineCubicSign (MvPolynomial.X 4)) = _
  simp [affineCubicSign_X, signCoordinates, infinityEquation]
  rfl

private abbrev I (p : IncidenceIndex → ℂ) := Ideal.span {algebraicCubicChartEquation p}

/-- The affine cubic covering sign fixes the five coordinates other than
the covering coordinate, which it negates. -/
def algebraicCubicChartSignHom (p : IncidenceIndex → ℂ) :
    AlgebraicCubicChartRing p →ₐ[ℂ] AlgebraicCubicChartRing p :=
  Ideal.Quotient.liftₐ (I p) ((Ideal.Quotient.mkₐ ℂ (I p)).comp affineCubicSign) (by
    change I p ≤ RingHom.ker ((Ideal.Quotient.mkₐ ℂ (I p)).comp affineCubicSign).toRingHom
    rw [Ideal.span_singleton_le_iff_mem]
    change Ideal.Quotient.mk (I p) (affineCubicSign (algebraicCubicChartEquation p)) = 0
    rw [affineCubicSign_form]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))

def algebraicCubicChartSign (p : IncidenceIndex → ℂ) :
    affineSchemeOver ℂ (AlgebraicCubicChartRing p) ⟶ affineSchemeOver ℂ (AlgebraicCubicChartRing p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (algebraicCubicChartSignHom p)

private theorem algebraicCubicChartSignHom_coordinate (p : IncidenceIndex → ℂ) (j : Fin 6) :
    algebraicCubicChartSignHom p (Ideal.Quotient.mk (I p) (MvPolynomial.X j)) =
      if j = 4 then -(Ideal.Quotient.mk (I p) (MvPolynomial.X j))
      else (Ideal.Quotient.mk (I p) (MvPolynomial.X j)) := by
  change Ideal.Quotient.mk (I p) (affineCubicSign (MvPolynomial.X j)) = _
  rw [affineCubicSign_X, signCoordinates]
  split <;> simp

theorem algebraicCubicChartSign_coordinate (p : IncidenceIndex → ℂ) (j : Fin 6) :
    algebraicCubicChartSignHom p (Ideal.Quotient.mk (I p) (MvPolynomial.X j)) =
      if j = 4 then -(Ideal.Quotient.mk (I p) (MvPolynomial.X j))
      else Ideal.Quotient.mk (I p) (MvPolynomial.X j) :=
  algebraicCubicChartSignHom_coordinate p j

private theorem cubicChartAlgHom_commutes_sign (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    (gaussianSqrtOddAlgHom p).comp (cubicChartAlgHom p hp h₀ h₁ hdet) =
      (cubicChartAlgHom p hp h₀ h₁ hdet).comp (algebraicCubicChartSignHom p) := by
  let f := gaussianSqrtOddAlgHom p
  let g := cubicChartAlgHom p hp h₀ h₁ hdet
  let b := algebraicCubicChartSignHom p
  let m := Ideal.Quotient.mkₐ ℂ (I p)
  have h : (f.comp g).comp m = (g.comp b).comp m := by
    apply MvPolynomial.algHom_ext
    intro j
    change f (g (Ideal.Quotient.mk (I p) (MvPolynomial.X j))) =
      g (b (Ideal.Quotient.mk (I p) (MvPolynomial.X j)))
    have h₁ := cubicChartAlgHom_coordinate p hp h₀ h₁ hdet j
    change g (Ideal.Quotient.mk (I p) (MvPolynomial.X j)) = affineCubicCoordinates p j at h₁
    have h₂ := algebraicCubicChartSignHom_coordinate p j
    change b (Ideal.Quotient.mk (I p) (MvPolynomial.X j)) = _ at h₂
    rw [h₁, h₂]
    have h₃ := affineCubicCoordinates_odd p j
    change f (affineCubicCoordinates p j) = _ at h₃
    rw [h₃]
    split <;> simp only [map_neg, h₁]
  apply AlgHom.ext
  intro z
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun h u

def gaussianSqrtChartSign (p : IncidenceIndex → ℂ) :
    affineSchemeOver ℂ (GaussianSqrtRing p) ⟶ affineSchemeOver ℂ (GaussianSqrtRing p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (gaussianSqrtOddAlgHom p)

/-- The native Gaussian comparison intertwines the two covering
involutions as actual scheme morphisms. -/
theorem gaussianToAlgebraicCubicChart_equivariant (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0)
    (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0) (hdet : determinantRatio (branchPlaneRows p) ≠ 0) :
    gaussianSqrtChartSign p ≫ gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet =
      gaussianToAlgebraicCubicChart p hp h₀ h₁ hdet ≫ algebraicCubicChartSign p := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, gaussianSqrtChartSign, gaussianToAlgebraicCubicChart, algebraicCubicChartSign,
    affineAlgHomOverSpecEquiv_left]
  let f := gaussianSqrtOddAlgHom p
  let g := cubicChartAlgHom p hp h₀ h₁ hdet
  let b := algebraicCubicChartSignHom p
  calc
    _ = Spec.map (CommRingCat.ofHom (f.comp g).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom f.toRingHom)).symm
    _ = Spec.map (CommRingCat.ofHom (g.comp b).toRingHom) :=
      congrArg (fun k : AlgebraicCubicChartRing p →ₐ[ℂ] GaussianSqrtRing p =>
        Spec.map (CommRingCat.ofHom k.toRingHom)) (cubicChartAlgHom_commutes_sign p hp h₀ h₁ hdet)
    _ = _ := Spec.map_comp (CommRingCat.ofHom b.toRingHom) (CommRingCat.ofHom g.toRingHom)

#print axioms algebraicCubicChartSign
#print axioms gaussianToAlgebraicCubicChart_equivariant

end

end MumfordUpstream.GaussianCompactCubicChart
