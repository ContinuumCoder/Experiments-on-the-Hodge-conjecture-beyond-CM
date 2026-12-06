import MumfordUpstream.AlgebraicAffineLogResidue
import MumfordUpstream.AlgebraicAffineLogSheafificationUnit

/-! The affine coordinate residue sequence on all sections of the
actual Cartier logarithmic module sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]
variable (c : AffineCrossingData A ι)

abbrev boundarySections (q : ℕ) := affineLogTopSections A q c.t c.boundaryRegular
abbrev crossingSections (q : ℕ) := affineLogTopSections A q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
abbrev strictSections (q : ℕ) := affineLogTopSections c.S q c.tStrict c.boundaryRegularOnStrict

def boundarySectionEquiv (q : ℕ) :
    (logNumeratorLattice (K := ℂ) q c.t).restrictScalars ℂ ≃ₗ[ℂ] c.boundarySections q := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  exact affineLogNumeratorSectionEquiv A q c.t c.boundaryRegular

def crossingSectionEquiv (q : ℕ) :
    (logNumeratorLattice (K := ℂ) q (c.g*c.t)).restrictScalars ℂ ≃ₗ[ℂ] c.crossingSections q := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  exact affineLogNumeratorSectionEquiv A q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)

def strictSectionEquiv (q : ℕ) :
    (logNumeratorLattice (K := ℂ) q c.tStrict).restrictScalars ℂ ≃ₗ[ℂ] c.strictSections q := by
  let : Module.Free c.S Ω[c.S⁄ℂ] := Module.Free.of_basis c.tangentFrame
  exact affineLogNumeratorSectionEquiv c.S q c.tStrict c.boundaryRegularOnStrict

private abbrev inclusion (q : ℕ) := crossingRegularNumerator c.frame q c.g c.t
  c.boundaryRegularOnStrict c.normalRegularOnBoundary

private abbrev residue (q : ℕ) := crossingLogResidue c.frame c.normalIndex q c.g c.t c.normalDerivative
  c.boundaryRegularOnStrict c.normalRegularOnBoundary

def sectionsInclusion (q : ℕ) : c.boundarySections (q+1) →ₗ[ℂ] c.crossingSections (q+1) :=
  ((c.crossingSectionEquiv (q+1)).toLinearMap.comp ((c.inclusion q).restrictScalars ℂ)).comp
    (c.boundarySectionEquiv (q+1)).symm.toLinearMap

def sectionsResidue (q : ℕ) : c.crossingSections (q+1) →ₗ[ℂ] c.strictSections q :=
  ((c.strictSectionEquiv q).toLinearMap.comp ((c.residue q).restrictScalars ℂ)).comp
    (c.crossingSectionEquiv (q+1)).symm.toLinearMap

def sectionsCrossingDifferential (q : ℕ) : c.crossingSections q →ₗ[ℂ] c.crossingSections (q+1) :=
  ((c.crossingSectionEquiv (q+1)).toLinearMap.comp
    (nativeLogDifferential c.frame q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular))).comp
      (c.crossingSectionEquiv q).symm.toLinearMap

def sectionsStrictDifferential (q : ℕ) : c.strictSections q →ₗ[ℂ] c.strictSections (q+1) :=
  ((c.strictSectionEquiv (q+1)).toLinearMap.comp
    (nativeLogDifferential c.tangentFrame q c.tStrict c.boundaryRegularOnStrict)).comp
      (c.strictSectionEquiv q).symm.toLinearMap

theorem sectionsResidue_differential (q : ℕ) (w : c.crossingSections (q+1)) :
    c.sectionsResidue (q+1) (c.sectionsCrossingDifferential (q+1) w) =
      -c.sectionsStrictDifferential q (c.sectionsResidue q w) := by
  let u := (c.crossingSectionEquiv (q+1)).symm w
  change (c.strictSectionEquiv (q+1)) (c.residue (q+1)
    ((c.crossingSectionEquiv (q+2)).symm ((c.crossingSectionEquiv (q+2))
      (nativeLogDifferential c.frame (q+1) (c.g*c.t) (c.normalRegular.mul c.boundaryRegular) u)))) =
    -(c.strictSectionEquiv (q+1)) (nativeLogDifferential c.tangentFrame q c.tStrict c.boundaryRegularOnStrict
      ((c.strictSectionEquiv q).symm ((c.strictSectionEquiv q) (c.residue q u))))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    crossingLogResidue_differential c.frame c.normalIndex q c.g c.t c.tangentFrame c.normalDerivative
      c.normalRegular c.boundaryRegular c.normalRegularOnBoundary c.boundaryRegularOnStrict]
  exact map_neg (c.strictSectionEquiv (q+1)).toLinearMap
    (nativeLogDifferential c.tangentFrame q c.tStrict c.boundaryRegularOnStrict (c.residue q u))

theorem sectionsResidue_shortExact (q : ℕ) :
    Function.Injective (c.sectionsInclusion q) ∧
      Function.Exact (c.sectionsInclusion q) (c.sectionsResidue q) ∧ Function.Surjective (c.sectionsResidue q) := by
  have hI := crossingRegularNumerator_injective c.frame q c.g c.t
    c.boundaryRegularOnStrict c.normalRegularOnBoundary c.normalRegular
  have hK := crossingLogResidue_exact c.frame c.normalIndex q c.g c.t c.normalDerivative
    c.boundaryRegularOnStrict c.normalRegularOnBoundary
  have hS := crossingLogResidue_surjective_of_numeratorLift c.frame c.normalIndex q c.g c.t c.normalDerivative
    c.boundaryRegularOnStrict c.normalRegularOnBoundary (c.numeratorLift q)
  refine ⟨(c.crossingSectionEquiv (q+1)).injective.comp (hI.comp (c.boundarySectionEquiv (q+1)).symm.injective),
    ?_, (c.strictSectionEquiv q).surjective.comp (hS.comp (c.crossingSectionEquiv (q+1)).symm.surjective)⟩
  intro w
  let v := (c.crossingSectionEquiv (q+1)).symm w
  constructor
  · intro hw
    have hv : c.residue q v = 0 := (c.strictSectionEquiv q).injective (hw.trans (map_zero (c.strictSectionEquiv q)).symm)
    obtain ⟨u,hu⟩ := (hK v).mp hv
    refine ⟨c.boundarySectionEquiv (q+1) u,?_⟩
    change (c.crossingSectionEquiv (q+1)) (c.inclusion q ((c.boundarySectionEquiv (q+1)).symm
      ((c.boundarySectionEquiv (q+1)) u))) = _
    rw [LinearEquiv.symm_apply_apply, hu]
    exact (c.crossingSectionEquiv (q+1)).apply_symm_apply w
  · rintro ⟨u,rfl⟩
    let z := (c.boundarySectionEquiv (q+1)).symm u
    change (c.strictSectionEquiv q) (c.residue q ((c.crossingSectionEquiv (q+1)).symm
      ((c.crossingSectionEquiv (q+1)) (c.inclusion q z)))) = 0
    rw [LinearEquiv.symm_apply_apply, (hK (c.inclusion q z)).mpr ⟨z,rfl⟩]
    exact map_zero (c.strictSectionEquiv q).toLinearMap

#print axioms sectionsResidue_differential
#print axioms sectionsResidue_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData
