import MumfordUpstream.AlgebraicDoublePoleAffineNumerator
import MumfordUpstream.CubicWitnessFiniteDoublePoleEvaluation
import MumfordUpstream.CubicWitnessAffineDivisorRing
import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.AlgebraicAffineCartierSections
import MumfordUpstream.CubicProjectiveForms
import MumfordUpstream.AffineModuleIsoFromSections

/-! The finite witness chart uses the actual native exterior volume
generator and the inverse of its dehomogenized cubic equation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicDivisorTransition
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicCompactAffineChart
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open AlgebraicExteriorModuleSheaf CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000

private abbrev A := NewtonAmbientRing
private abbrev X := cubicAmbientOverComplex
private abbrev V := witnessOriginalFiniteOpen
private abbrev c := cubicDivisorToAmbient witnessCoefficients
private abbrev f₀ := witnessFiniteAffineEmbedding
private abbrev t₀ := witnessFiniteAffineEquation witnessCoefficients
private abbrev T := affineComplexScheme A

def witnessFiniteOverComplex : T ⟶ X := Over.homMk f₀ (by
  change witnessFiniteAffineEmbedding ≫ cubicAmbientToComplex = (T).hom
  rw [cubicAmbient_structure_eq, ← witnessFiniteAmbientAffineIso_embedding]
  exact Over.w witnessFiniteAmbientOpenOver)

theorem witnessFiniteEquation_eval (x : Fin 5 → ℂ) :
    eval x t₀ = finiteEquation witnessCoefficients (x 0) 1 (x 1) (x 2) (x 3) (x 4) := by
  change eval x (witnessFiniteAffineEquation witnessCoefficients) = _
  rw [witnessFiniteAffineEquation_formula,map_finiteEquation]
  have h : (witnessCoefficients.map C).map (eval x) = witnessCoefficients := by
    cases witnessCoefficients
    simp [CubicCoefficients.map,LinearCoefficients.map]
  rw [h]
  simp

theorem witnessFiniteEquation_ne_zero : t₀ ≠ 0 := by
  intro h
  let x : Fin 5 → ℂ := ![0,0,0,0,1]
  have he : eval x t₀ = 1 := by
    rw [witnessFiniteEquation_eval]
    norm_num [x,finiteEquation,finiteLinear,witnessCoefficients]
  rw [h,map_zero] at he
  exact zero_ne_one he

private abbrev V₀ : T.left.affineOpens := ⟨⊤, isAffineOpen_top (Spec (.of A))⟩
private abbrev W : X.left.affineOpens := ⟨f₀ ''ᵁ (⊤ : T.left.Opens), V₀.2.image_of_isOpenImmersion f₀⟩
private abbrev e := (f₀.appIso (⊤ : T.left.Opens)).commRingCatIsoToRingEquiv.trans
  (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
private abbrev t : Γ(X.left,W.1) := e.symm t₀

private theorem witnessFiniteKernel : RingHom.ker (c.app W.1).hom = Ideal.span {t} := by
  let d := (witnessFiniteAffineDivisorInclusion witnessCoefficients).left
  let j := compactCubicAffineOpenAt witnessCoefficients false
  let E := witnessFiniteDivisorRingIso witnessCoefficients
  let d' := affineDivisorSchemeInclusion A t₀
  let H := witnessFiniteAffineDivisorInclusion_isPullback witnessCoefficients
  have hd : E.hom ≫ d' = d := witnessFiniteDivisorRingIso_inclusion witnessCoefficients
  have hd₀ : d.ker = d'.ker := by
    rw [← hd, Scheme.Hom.ker_comp_of_isIso]
  have hI : d.ker.ideal V₀ = Ideal.span {affineTopEquation A t₀} := by
    rw [hd₀, Scheme.Hom.ker_apply]
    exact affineTopConormalIdeal_principal A t₀
  let e₀ := (f₀.appIso (⊤ : T.left.Opens)).commRingCatIsoToRingEquiv
  let I := c.ker.ideal W
  have he : d.ker.ideal V₀ = I.comap e₀.symm := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion c d j f₀ H V₀
  have he' : I = (d.ker.ideal V₀).map e₀.symm :=
    (Ideal.map_comap_of_surjective e₀.symm e₀.symm.surjective I).symm.trans (congrArg (Ideal.map e₀.symm) he.symm)
  refine (Scheme.Hom.ker_apply c W).symm.trans (he'.trans ?_)
  rw [hI, Ideal.map_span, Set.image_singleton]
  rfl

private theorem witnessFiniteRegular : IsRegular t := by
  have h := isRegular_iff_ne_zero.mpr witnessFiniteEquation_ne_zero
  constructor
  · intro y z he
    have H : t₀ * e y = t₀ * e z := by
      simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e he
    exact e.injective (h.left H)
  · intro y z he
    have H : e y * t₀ = e z * t₀ := by
      simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg e he
    exact e.injective (h.right H)

private abbrev R₀ := Affine.ExteriorRestrictions.globalCoordinateAlgebra T

def witnessFiniteKaehlerBasis : Module.Basis (Fin 5) R₀ Ω[R₀⁄ℂ] :=
  CubicProjectiveForms.transportedPolynomialKaehlerBasis (A := R₀) (affineTopSectionAlgEquiv A)

set_option backward.isDefEq.respectTransparency.types true in
def witnessFiniteDoublePoleExteriorNumerator :=
  letI : IsOpenImmersion witnessFiniteOverComplex.left := inferInstanceAs (IsOpenImmersion f₀)
  letI : IsAffine T.left := inferInstanceAs (IsAffine (Spec (.of A)))
  let hb : Function.Bijective (nativeExteriorSection X 5 W.1) :=
    nativeExteriorSection_bijective_of_affine_embedding witnessFiniteOverComplex witnessFiniteKaehlerBasis 5
  (ordinaryDoublePoleSectionEquiv (Z := X) c W t witnessFiniteKernel witnessFiniteRegular 5 hb).symm

#print axioms witnessFiniteEquation_eval
#print axioms witnessFiniteDoublePoleExteriorNumerator

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
