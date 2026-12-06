import MumfordUpstream.AlgebraicConormalKernelSections
import Mumford.CubicNativeResidueDifferential

/-! Transport of the principal crossing residue and its differential
to the conormal kernels presenting the actual affine logarithmic sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory Opposite KaehlerDifferential Module
open Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]

structure AffineCrossingData (A ι : Type) [CommRing A] [Algebra ℂ A] [Fintype ι] where
  g : A
  t : A
  normalIndex : ι
  frame : Basis ι A Ω[A⁄ℂ]
  normalDerivative : D ℂ A g = frame normalIndex
  normalRegular : IsRegular g
  boundaryRegular : IsRegular t
  boundaryRegularOnStrict : IsRegular (algebraMap A (hypersurfaceRing g) t)
  normalRegularOnBoundary : IsRegular (algebraMap A (hypersurfaceRing t) g)
  numeratorLift : ∀ q, Function.Surjective (logNumeratorRestriction (K := ℂ) (B := hypersurfaceRing g) q t)
  tangentFrame : Basis (TangentVariables normalIndex) (hypersurfaceRing g) Ω[hypersurfaceRing g⁄ℂ]

namespace AffineCrossingData

variable (c : AffineCrossingData A ι)

abbrev S := hypersurfaceRing c.g
abbrev tStrict := algebraMap A c.S c.t

abbrev boundaryKernel (q : ℕ) :=
  conormalKernelAt (affineComplexScheme A) (affineDivisorSchemeInclusion A c.t) q (op ⊤)

abbrev crossingKernel (q : ℕ) :=
  conormalKernelAt (affineComplexScheme A) (affineDivisorSchemeInclusion A (c.g*c.t)) q (op ⊤)

abbrev strictKernel (q : ℕ) :=
  conormalKernelAt (affineComplexScheme c.S) (affineDivisorSchemeInclusion c.S c.tStrict) q (op ⊤)

private abbrev boundaryEquiv (q : ℕ) := affineConormalKernelTopEquiv A q c.t c.boundaryRegular
private abbrev crossingEquiv (q : ℕ) :=
  affineConormalKernelTopEquiv A q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
private abbrev strictEquiv (q : ℕ) :=
  affineConormalKernelTopEquiv c.S q c.tStrict c.boundaryRegularOnStrict

private abbrev inclusion (q : ℕ) := crossingRegularNumerator c.frame q c.g c.t
  c.boundaryRegularOnStrict c.normalRegularOnBoundary

private abbrev residue (q : ℕ) := crossingLogResidue c.frame c.normalIndex q c.g c.t c.normalDerivative
  c.boundaryRegularOnStrict c.normalRegularOnBoundary

private abbrev crossingDifferential (q : ℕ) := nativeLogDifferential c.frame q (c.g*c.t)
  (c.normalRegular.mul c.boundaryRegular)

private abbrev strictDifferential (q : ℕ) :=
  nativeLogDifferential c.tangentFrame q c.tStrict c.boundaryRegularOnStrict

def affineKernelInclusion (q : ℕ) : boundaryKernel c (q+1) →ₗ[ℂ] crossingKernel c (q+1) :=
  ((crossingEquiv c (q+1)).toLinearMap.comp ((c.inclusion q).restrictScalars ℂ)).comp
    (boundaryEquiv c (q+1)).symm.toLinearMap

def affineKernelResidue (q : ℕ) : crossingKernel c (q+1) →ₗ[ℂ] strictKernel c q :=
  ((strictEquiv c q).toLinearMap.comp ((c.residue q).restrictScalars ℂ)).comp
    (crossingEquiv c (q+1)).symm.toLinearMap

def affineCrossingDifferential (q : ℕ) : crossingKernel c q →ₗ[ℂ] crossingKernel c (q+1) :=
  ((crossingEquiv c (q+1)).toLinearMap.comp (c.crossingDifferential q)).comp
    (crossingEquiv c q).symm.toLinearMap

def affineStrictDifferential (q : ℕ) : strictKernel c q →ₗ[ℂ] strictKernel c (q+1) :=
  ((strictEquiv c (q+1)).toLinearMap.comp (c.strictDifferential q)).comp
    (strictEquiv c q).symm.toLinearMap

theorem affineKernelResidue_differential (q : ℕ) (w : crossingKernel c (q+1)) :
    affineKernelResidue c (q+1) (affineCrossingDifferential c (q+1) w) =
      -affineStrictDifferential c q (affineKernelResidue c q w) := by
  let z := (crossingEquiv c (q+1)).symm w
  change strictEquiv c (q+1) (c.residue (q+1)
      ((crossingEquiv c (q+2)).symm (crossingEquiv c (q+2) (c.crossingDifferential (q+1) z)))) =
    -strictEquiv c (q+1) (c.strictDifferential q ((strictEquiv c q).symm (strictEquiv c q (c.residue q z))))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    crossingLogResidue_differential c.frame c.normalIndex q c.g c.t c.tangentFrame c.normalDerivative
      c.normalRegular c.boundaryRegular c.normalRegularOnBoundary c.boundaryRegularOnStrict]
  exact map_neg (strictEquiv c (q+1)).toLinearMap (c.strictDifferential q (c.residue q z))

theorem affineKernelResidue_shortExact (q : ℕ) :
    Function.Injective (affineKernelInclusion c q) ∧
      Function.Exact (affineKernelInclusion c q) (affineKernelResidue c q) ∧
      Function.Surjective (affineKernelResidue c q) := by
  have hinj := crossingRegularNumerator_injective c.frame q c.g c.t
    c.boundaryRegularOnStrict c.normalRegularOnBoundary c.normalRegular
  have hex := crossingLogResidue_exact c.frame c.normalIndex q c.g c.t c.normalDerivative
    c.boundaryRegularOnStrict c.normalRegularOnBoundary
  have hsurj := crossingLogResidue_surjective_of_numeratorLift c.frame c.normalIndex q c.g c.t c.normalDerivative
    c.boundaryRegularOnStrict c.normalRegularOnBoundary (c.numeratorLift q)
  refine ⟨(crossingEquiv c (q+1)).injective.comp (hinj.comp (boundaryEquiv c (q+1)).symm.injective),
    ?_, (strictEquiv c q).surjective.comp (hsurj.comp (crossingEquiv c (q+1)).symm.surjective)⟩
  intro w
  let z := (crossingEquiv c (q+1)).symm w
  constructor
  · intro hw
    have hz : c.residue q z = 0 :=
      (strictEquiv c q).injective (hw.trans (map_zero (strictEquiv c q).toLinearMap).symm)
    obtain ⟨v,hv⟩ := (hex z).mp hz
    refine ⟨boundaryEquiv c (q+1) v, ?_⟩
    change crossingEquiv c (q+1) (c.inclusion q ((boundaryEquiv c (q+1)).symm
      (boundaryEquiv c (q+1) v))) = _
    rw [LinearEquiv.symm_apply_apply, hv]
    exact (crossingEquiv c (q+1)).apply_symm_apply w
  · rintro ⟨w,rfl⟩
    let v := (boundaryEquiv c (q+1)).symm w
    change strictEquiv c q (c.residue q ((crossingEquiv c (q+1)).symm
      (crossingEquiv c (q+1) (c.inclusion q v)))) = 0
    rw [LinearEquiv.symm_apply_apply, (hex (c.inclusion q v)).mpr ⟨v,rfl⟩]
    exact map_zero (strictEquiv c q).toLinearMap

#print axioms affineKernelResidue_differential
#print axioms affineKernelResidue_shortExact

end AffineCrossingData
end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
