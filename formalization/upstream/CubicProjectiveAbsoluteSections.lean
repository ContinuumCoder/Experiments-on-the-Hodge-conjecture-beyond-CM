import MumfordUpstream.CubicProjectiveSimplePoleLocalFrames
import MumfordUpstream.CubicProjectiveExteriorSectionsIso
import OAI.AlgebraicGeometry.Comparison.Betti.StandardSmoothBasis

/-! # Native exterior-form sections on the absolute coordinate charts -/

namespace MumfordUpstream.CubicProjectiveAbsoluteSections

open AlgebraicGeometry CategoryTheory Opposite
open CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleLocalFrames
open CubicProjectiveExteriorSections CubicProjectiveExteriorSectionsIso CubicProjectiveFreeSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev chartOpenOver (i : Fin 5) := Open.AffineIsoEvaluation.openOver (chartModelOverComplex R) (homogeneousChart R i)

private abbrev chartOpenTopRing (i : Fin 5) := Affine.ExteriorRestrictions.globalCoordinateAlgebra (chartOpenOver (R := R) i)

private def chartOpenKaehlerBasis (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    Module.Basis (Fin 5) (chartOpenTopRing (R := R) i) Ω[chartOpenTopRing (R := R) i⁄ℂ] :=
  transportKaehlerBasis (A := chartOpenTopRing (R := R) i) (B := absoluteChartRing R i)
    (StandardSmoothBasis.openSectionTopAlgEquiv (chartModelOverComplex R) (homogeneousChart R i)).symm
    (F.basis i)

set_option backward.isDefEq.respectTransparency false in
/-- The native exterior-form sheaf has the indicated free model on
the literal affine open, in every exterior degree. -/
def nativeAbsoluteChartFrame (F : AbsoluteCoordinateFrames R) (i : Fin 5) (n : ℕ) :
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf (chartModelOverComplex R) n).restrict (homogeneousChart R i).ι ≅
      SheafOfModules.free (R := (homogeneousChart R i).toScheme.ringCatSheaf) (Set.powersetCard (Fin 5) n) := by
  let Y := chartModelOverComplex R
  let U := homogeneousChart R i
  let X := chartOpenOver (R := R) i
  let f := Open.AffineIsoEvaluation.openInclusion Y U
  let : IsAffine X.left := MvPolynomialClosure.MvPolynomial.coordinateOpen_isAffineOpen (R := R) i
  exact Exterior.OpenSheaf.exteriorOpenSheafIso f n ≪≫
    (Affine.ExteriorQuasicoherent.affineExteriorFreeIso X (chartOpenKaehlerBasis F i) n).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The raw Kähler exterior module gives all sections of the native
exterior-form sheaf on the actual affine projective coordinate open. -/
theorem nativeAbsoluteChartExteriorSection_bijective (F : AbsoluteCoordinateFrames R) (i : Fin 5) (n : ℕ) :
    Function.Bijective (nativeExteriorSection (chartModelOverComplex R) n (homogeneousChart R i)) := by
  let Y := chartModelOverComplex R
  let Z := homogeneousChart R i
  let X := chartOpenOver (R := R) i
  let f := Open.AffineIsoEvaluation.openInclusion Y Z
  let U : X.left.Opens := ⊤
  let F₀ := sectionEvaluation X.left U
  let E := F₀.mapIso (Exterior.OpenSheaf.exteriorOpenSheafIso f n)
  let g := Open.ExteriorPresheaf.exteriorOpenModuleMap f n (op U)
  let : IsAffine X.left := MvPolynomialClosure.MvPolynomial.coordinateOpen_isAffineOpen (R := R) i
  let : IsIso g := Open.ExteriorPresheaf.exteriorOpenModuleMap_isIso f n (op U)
  have hX := affineNativeExteriorSection_bijective X (chartOpenKaehlerBasis F i) n
  have hImage : f.left ''ᵁ U = Z := Z.ι_image_top
  suffices hs : Function.Bijective (nativeExteriorSection Y n (f.left ''ᵁ U)) by
    exact (congrArg (fun W => Function.Bijective (nativeExteriorSection Y n W)) hImage).mp hs
  let t := nativeExteriorSection Y n (f.left ''ᵁ U)
  have hh : (fun x => E.hom (t x)) = fun x => nativeExteriorSection X n U (g x) :=
    funext (nativeExteriorSection_openImmersion f n U)
  have hcomp : Function.Bijective (fun x => E.hom (t x)) :=
    hh.symm ▸ hX.comp (ConcreteCategory.bijective_of_isIso g)
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact hcomp.1 (congrArg E.hom hab)
  · intro y
    obtain ⟨x, hx⟩ := hcomp.2 (E.hom y)
    exact ⟨x, (ConcreteCategory.bijective_of_isIso E.hom).1 hx⟩

#print axioms nativeAbsoluteChartFrame
#print axioms nativeAbsoluteChartExteriorSection_bijective

end

end MumfordUpstream.CubicProjectiveAbsoluteSections
