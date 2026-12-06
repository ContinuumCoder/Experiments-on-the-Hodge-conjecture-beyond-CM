import Mumford.CubicLogResidueRestriction
import MumfordUpstream.AffineResidueClosedSection
import MumfordUpstream.CartierLogNumeratorTransport

/-! The residue representative transforms by the inverse boundary
unit when a crossing chart is restricted off its other divisor. -/

namespace Mumford.Cubic

open CategoryTheory KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem logResidueRepresentative_mul_coefficient (q : ℕ) (g r : B)
    (w : ⋀[B]^(q+1) Ω[B⁄ℂ]) (v : ⋀[B]^q Ω[B⁄ℂ])
    (h : logResidueRepresentative q g w v) :
    logResidueRepresentative q g (r • w) (r • v) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨r • z, by rw [hz,map_smul,smul_add,smul_comm r g]⟩

theorem logResidueRepresentative_algEquiv (e : A ≃ₐ[ℂ] B) (q : ℕ) (g : A)
    (w : ⋀[A]^(q+1) Ω[A⁄ℂ]) (v : ⋀[A]^q Ω[A⁄ℂ])
    (h : logResidueRepresentative q g w v) :
    logResidueRepresentative q (e g) (exteriorFormsEquivOfAlgEquiv e (q+1) w)
      (exteriorFormsEquivOfAlgEquiv e q v) := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (e.commutes z).symm)
  have H := logResidueRepresentative_restrict (B := B) q g w v h
  have hw := LinearMap.congr_fun (coefficientExteriorMap_restrict A B (q+1)) w
  have hv := LinearMap.congr_fun (coefficientExteriorMap_restrict A B q) v
  change coefficientExteriorMap ℂ A B (q+1) w = exteriorFormsEquivOfAlgEquiv e (q+1) w at hw
  change coefficientExteriorMap ℂ A B q v = exteriorFormsEquivOfAlgEquiv e q v at hv
  rw [← hw,← hv]
  exact H

theorem logResidueRepresentative_algEquiv_unit (e : A ≃ₐ[ℂ] B) (q : ℕ) (g : A)
    (u : Bˣ) (w : ⋀[A]^(q+1) Ω[A⁄ℂ]) (v : ⋀[A]^q Ω[A⁄ℂ])
    (h : logResidueRepresentative q g w v) :
    logResidueRepresentative q (e g)
      (((u⁻¹ : Bˣ) : B) • exteriorFormsEquivOfAlgEquiv e (q+1) w)
      (((u⁻¹ : Bˣ) : B) • exteriorFormsEquivOfAlgEquiv e q v) :=
  logResidueRepresentative_mul_coefficient q (e g) ((u⁻¹ : Bˣ) : B) _ _
    (logResidueRepresentative_algEquiv e q g w v h)

/-- Dividing by the boundary unit commutes with the two actual ways
of passing from ambient forms to forms on a closed affine open. -/
theorem logResidue_closedSquare_unit {C D : Type} [CommRing C] [CommRing D] [Algebra ℂ C] [Algebra ℂ D]
    (a : A →ₐ[ℂ] B) (b : C →ₐ[ℂ] D) (p : A →ₐ[ℂ] C) (p' : B →ₐ[ℂ] D)
    (h : p'.comp a = b.comp p) (q : ℕ) (u : Aˣ) (v : ⋀[A]^q Ω[A⁄ℂ]) :
    formsMap (CommAlgCat.ofHom p') q
        (a (↑(u⁻¹) : A) • formsMap (CommAlgCat.ofHom a) q v) =
      formsMap (CommAlgCat.ofHom b) q
        (p (↑(u⁻¹) : A) • formsMap (CommAlgCat.ofHom p) q v) := by
  rw [formsMap_smul,formsMap_smul,← formsMap_comp,← formsMap_comp]
  have hu := congrArg (fun F : A →ₐ[ℂ] D => F (↑(u⁻¹) : A)) h
  have hv := congrArg (fun F => formsMap (CommAlgCat.ofHom F) q v) h
  exact congrArg₂ (· • ·) hu hv

#print axioms logResidueRepresentative_algEquiv_unit
#print axioms logResidue_closedSquare_unit

end
end Mumford.Cubic
