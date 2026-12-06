import Mumford.ProjectiveSimplePoleBasis
import MumfordUpstream.CubicProjectiveAbsoluteCharts
import MumfordUpstream.CubicProjectiveContractionEval

/-! # Ordered absolute exterior frames on the affine and Laurent bases -/

namespace MumfordUpstream.CubicProjectiveSimplePoleLocalFrames

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicProjectiveAbsoluteCharts CubicProjectiveContractionEval
open Mumford.ProjectiveSimplePoleBasis Mumford.ProjectiveTopVolume Mumford.ProjectiveExteriorContraction

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private def chartVariables (i : Fin 5) : Fin 4 ≃ chartIndex i :=
  Equiv.ofBijective (chartIndexOrdered i) ⟨(chartIndexOrdered i).injective, chartIndexOrdered_surjective i⟩

private def coordinateOrder (i : Fin 5) : Fin 5 ≃ chartIndex i ⊕ Unit where
  toFun := Fin.cons (.inr ()) (fun j => Sum.inl (chartVariables i j))
  invFun := Sum.elim (fun j => ((chartVariables i).symm j).succ) (fun _ => 0)
  left_inv j := by
    refine Fin.cases ?_ (fun r => ?_) j
    · rfl
    · simp only [Fin.cons_succ, Sum.elim_inl, Equiv.symm_apply_apply]
  right_inv j := by
    rcases j with j | ⟨⟩
    · simp only [Sum.elim_inl, Fin.cons_succ, Equiv.apply_symm_apply]
    · rfl

structure AbsoluteCoordinateFrames (R : Type) [CommRing R] [Algebra ℂ R] where
  baseParameter : R
  basis (i : Fin 5) : Module.Basis (Fin 5) (absoluteChartRing R i) Ω[absoluteChartRing R i⁄ℂ]
  base (i : Fin 5) : basis i 0 = KaehlerDifferential.D ℂ (absoluteChartRing R i)
    (baseValue R (homogeneousChart R i) baseParameter)
  vertical (i : Fin 5) (j : Fin 4) : basis i j.succ = KaehlerDifferential.D ℂ (absoluteChartRing R i)
    (fiberCoordinate R i (i.succAbove j))

def affineFrames : AbsoluteCoordinateFrames chartBase where
  baseParameter := Polynomial.X
  basis i := (affineAmbientAbsoluteBasis i).reindex (coordinateOrder i).symm
  base i := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact affineAmbientAbsoluteBasis_base i
  vertical i j := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact affineAmbientAbsoluteBasis_vertical i (chartVariables i j)

def puncturedFrames : AbsoluteCoordinateFrames overlapBase where
  baseParameter := LaurentPolynomial.T 1
  basis i := (puncturedAmbientAbsoluteBasis i).reindex (coordinateOrder i).symm
  base i := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact puncturedAmbientAbsoluteBasis_base i
  vertical i j := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact puncturedAmbientAbsoluteBasis_vertical i (chartVariables i j)

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- The five local generators of `Ω⁴` are the vertical volume and the
four contractions wedged with the base differential. -/
def volumeFrame (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    Module.Basis (Fin 5) (absoluteChartRing R i) (⋀[absoluteChartRing R i]^4 Ω[absoluteChartRing R i⁄ℂ]) :=
  simplePoleBasis (F.basis i) i

theorem volumeFrame_vertical (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    volumeFrame F i 0 = coordinateTopForm ℂ (fiberCoordinate R i) i :=
  simplePoleBasis_top ℂ (F.basis i) (fiberCoordinate R i) i (F.vertical i)

theorem volumeFrame_horizontal (F : AbsoluteCoordinateFrames R) (i : Fin 5) (j : Fin 4) :
    volumeFrame F i j.succ =
      wedgeBase (KaehlerDifferential.D ℂ (absoluteChartRing R i)
        (baseValue R (homogeneousChart R i) F.baseParameter))
          (coordinateContraction ℂ (fiberCoordinate R i) (Pi.single (i.succAbove j) 1) i) := by
  change simplePoleBasis (F.basis i) i j.succ = _
  rw [simplePoleBasis_other ℂ (F.basis i) (fiberCoordinate R i) i (F.vertical i), F.base]

#print axioms affineFrames
#print axioms puncturedFrames
#print axioms volumeFrame_vertical
#print axioms volumeFrame_horizontal

end

end MumfordUpstream.CubicProjectiveSimplePoleLocalFrames
