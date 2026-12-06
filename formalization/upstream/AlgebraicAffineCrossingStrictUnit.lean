import MumfordUpstream.AlgebraicAffineResidueSheafExactness
import Mumford.CubicEtaleLogNumeratorLift
import Mumford.CubicHypersurfaceTangentBasis
import Mumford.CubicLogObstructionAlgEquiv

/-! Change of strict equation by an invertible function when a frame for
the new normal differential has been selected. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {A ι κ : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [Fintype κ]
variable (c : AffineCrossingData A ι) (u : Aˣ)

private theorem eqStrictIdeals : Ideal.span ({c.g} : Set A) = Ideal.span {(u : A) * c.g} :=
  (Ideal.span_singleton_mul_left_unit u.isUnit c.g).symm

/-- A unit change of the strict equation preserves the logarithmic
numerator lifts to its quotient. -/
private theorem numeratorLift_changeStrictUnit (q : ℕ) :
    Function.Surjective (logNumeratorRestriction (K := ℂ) (B := hypersurfaceRing ((u : A) * c.g)) q c.t) := by
  let C := c.S
  let T := hypersurfaceRing ((u : A) * c.g)
  let e₀ : C ≃ₐ[A] T := Ideal.quotientEquivAlgOfEq A (eqStrictIdeals c u)
  let e : C ≃ₐ[ℂ] T := e₀.restrictScalars ℂ
  let : Algebra C T := e₀.toRingHom.toAlgebra
  let : IsScalarTower A C T := IsScalarTower.of_algebraMap_eq e₀.commutes
  let : IsScalarTower ℂ C T := IsScalarTower.of_algebraMap_eq e.commutes
  have ht : e c.tStrict = algebraMap A T c.t := e₀.commutes c.t
  let i := logNumeratorEquivOfAlgEquiv e q c.tStrict
  intro z
  let z' : logNumeratorLattice (K := ℂ) q (e c.tStrict) := ⟨z.val,by rw [ht]; exact z.property⟩
  obtain ⟨w,hw⟩ := c.numeratorLift q (i.symm z')
  refine ⟨w,Subtype.ext ?_⟩
  have he : i (logNumeratorRestriction (K := ℂ) (B := C) q c.t w) = z' := by rw [hw,i.apply_symm_apply]
  have hVal := congrArg (fun v : logNumeratorLattice (K := ℂ) q (e c.tStrict) => v.val) he
  change formsMap (CommAlgCat.ofHom e.toAlgHom) q (coefficientExteriorMap ℂ A C q w.val) = z.val at hVal
  have hf : IsScalarTower.toAlgHom ℂ C T = e.toAlgHom := by ext z; rfl
  have hForms := LinearMap.congr_fun (coefficientExteriorMap_restrict C T q)
    (coefficientExteriorMap ℂ A C q w.val)
  change coefficientExteriorMap ℂ C T q (coefficientExteriorMap ℂ A C q w.val) =
    formsMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ C T)) q (coefficientExteriorMap ℂ A C q w.val) at hForms
  rw [hf, coefficientExteriorMap_comp_apply] at hForms
  exact hForms.trans hVal

/-- Replace the strict equation by a unit multiple and use the selected
basis containing its differential. The boundary equation is unchanged. -/
def changeStrictUnit (d : Basis κ A Ω[A⁄ℂ]) (j : κ)
    (hg : D ℂ A ((u : A) * c.g) = d j) : AffineCrossingData A κ := by
  let g := (u : A) * c.g
  let e : c.S ≃ₐ[A] hypersurfaceRing g := Ideal.quotientEquivAlgOfEq A (eqStrictIdeals c u)
  refine {
    g := g
    t := c.t
    normalIndex := j
    frame := d
    normalDerivative := hg
    normalRegular := u.isUnit.isRegular.mul c.normalRegular
    boundaryRegular := c.boundaryRegular
    boundaryRegularOnStrict := ?_
    normalRegularOnBoundary := ?_
    numeratorLift := numeratorLift_changeStrictUnit c u
    tangentFrame := hypersurfaceTangentBasis d j g hg }
  · rw [← e.commutes c.t]
    exact OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      e.toRingEquiv _ c.boundaryRegularOnStrict
  · change IsRegular (algebraMap A (hypersurfaceRing c.t) ((u : A)*c.g))
    rw [map_mul]
    exact (u.isUnit.map _).isRegular.mul c.normalRegularOnBoundary

theorem changeStrictUnit_shortExact [LinearOrder κ] (d : Basis κ A Ω[A⁄ℂ]) (j : κ)
    (hg : D ℂ A ((u : A) * c.g) = d j) (q : ℕ) :
    ((c.changeStrictUnit u d j hg).logResidueShortComplex q).ShortExact :=
  (c.changeStrictUnit u d j hg).logResidueShortComplex_shortExact q

#print axioms changeStrictUnit_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData
