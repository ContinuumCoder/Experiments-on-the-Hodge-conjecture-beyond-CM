import MumfordUpstream.AlgebraicAffineLogResidue
import MumfordUpstream.LogarithmicMixedSymbolRealization
import Mumford.CubicLogDifferentialRestriction
import Mumford.CubicEtaleLogNumeratorLift
import Mumford.CubicLogInclusionDifferential

/-! Inclusion of native affine logarithmic forms into the actual
algebraic and smooth de Rham complexes of the complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory Opposite KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

private abbrev C := ModuleCat.{0} ℂ

variable {A B ι : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Fintype ι] [LinearOrder ι]

/-- The cochain complex of the genuine logarithmic numerator lattices
for a principal divisor. Its differential is the derivative of the
form represented by the numerator over the chosen equation. -/
def nativePrincipalLogComplex (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t) :
    CochainComplex C ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℂ (logNumeratorLattice (K := ℂ) q t))
    (fun q => ModuleCat.ofHom (nativeLogDifferential b q t ht))
    (fun q => ModuleCat.hom_ext (LinearMap.ext (nativeLogDifferential_square b q t ht)))

/-- The rational form given by a logarithmic numerator, evaluated in
an algebra where its equation is a unit. -/
def nativeLogFraction (q : ℕ) (t : A) (u : Bˣ) :
    logNumeratorLattice (K := ℂ) q t →ₗ[ℂ] (⋀[B]^q Ω[B⁄ℂ]) :=
  (((LinearMap.lsmul B (⋀[B]^q Ω[B⁄ℂ]) (↑u⁻¹ : B)).restrictScalars ℂ).comp
    ((coefficientExteriorMap ℂ A B q).restrictScalars ℂ)).comp
      ((logNumeratorLattice (K := ℂ) q t).subtype.restrictScalars ℂ)

/-- The actual fraction is unchanged by restriction of its numerator
and multiplication of the local equation by a unit. -/
theorem nativeLogFraction_restrict_changeEquation {D : Type} [CommRing D] [Algebra ℂ D]
    [Algebra A D] [Algebra B D] [IsScalarTower ℂ A D] [IsScalarTower ℂ B D]
    [IsScalarTower A B D] (q : ℕ) (t : A) (u : Dˣ) (e : Bˣ)
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogFraction (A := B) q ((e : B) * algebraMap A B t)
        (Units.map (algebraMap B D).toMonoidHom e * u)
        (changeNumeratorEquation q (algebraMap A B t) e (logNumeratorRestriction q t w)) =
      nativeLogFraction (A := A) q t u w := by
  let e' := Units.map (algebraMap B D).toMonoidHom e
  change (↑(e' * u)⁻¹ : D) • coefficientExteriorMap ℂ B D q
      ((e : B) • coefficientExteriorMap ℂ A B q w.val) =
    (↑u⁻¹ : D) • coefficientExteriorMap ℂ A D q w.val
  rw [map_smul, coefficientExteriorMap_comp_apply]
  change (↑(e' * u)⁻¹ : D) • (algebraMap B D (e : B)) •
      coefficientExteriorMap ℂ A D q w.val = _
  rw [smul_smul]
  have h : (↑(e' * u)⁻¹ : D) * algebraMap B D (e : B) = (↑u⁻¹ : D) := by
    change (↑((e' * u)⁻¹ * e') : D) = (↑u⁻¹ : D)
    congr 1
    group
  rw [h]

/-- The inclusion of logarithmic forms through appending a divisor,
in the numerator coordinates of the actual local sheaves. -/
def nativePrincipalLogInclude (b : Basis ι A Ω[A⁄ℂ]) (g t : A)
    (ht : IsRegular t) (hgt : IsRegular (g*t)) :
    nativePrincipalLogComplex b t ht ⟶ nativePrincipalLogComplex b (g*t) hgt :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom ((includeLogNumerator q g t).restrictScalars ℂ))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      simp only [ModuleCat.hom_comp, nativePrincipalLogComplex, CochainComplex.of_d,
        LinearMap.comp_apply, ModuleCat.hom_ofHom]
      exact nativeLogDifferential_includeNumerator b q g t ht hgt w)

/-- Multiplying the numerator by the newly allowed normal equation
leaves the underlying form on the common punctured chart unchanged. -/
theorem nativeLogFraction_includeLogNumerator (q : ℕ) (g t : A)
    (u e : Bˣ) (he : (e : B) = algebraMap A B g)
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogFraction q (g*t) (e*u) (includeLogNumerator q g t w) = nativeLogFraction q t u w := by
  change (↑(e * u)⁻¹ : B) • coefficientExteriorMap ℂ A B q (g • w.val) =
    (↑u⁻¹ : B) • coefficientExteriorMap ℂ A B q w.val
  rw [map_smul]
  change (↑(e * u)⁻¹ : B) • (algebraMap A B g) • coefficientExteriorMap ℂ A B q w.val = _
  rw [← he, smul_smul]
  have h : (↑(e * u)⁻¹ : B) * (e : B) = (↑u⁻¹ : B) := by
    change (↑((e * u)⁻¹ * e) : B) = (↑u⁻¹ : B)
    congr 1
    group
  rw [h]

/-- The cochain map sending an actual logarithmic numerator to its
fraction in the algebraic de Rham complex of the complement. -/
def nativeLogToAlgebraicComplement (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t)
    (u : Bˣ) (hu : (u : B) = algebraMap A B t) :
    nativePrincipalLogComplex b t ht ⟶ Algebraic.Forms.algebraicDeRhamComplex B :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom
    ((Exterior.Forms.exteriorFormsEquiv B q).symm.toLinearMap.comp (nativeLogFraction q t u)))
      (fun q => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro w
        apply (Exterior.Forms.exteriorFormsEquiv B (q + 1)).injective
        simp only [ModuleCat.hom_comp, Algebraic.Forms.algebraicDeRhamComplex_d,
          nativePrincipalLogComplex, CochainComplex.of_d, LinearMap.comp_apply, ModuleCat.hom_ofHom]
        change nativeExteriorDerivative B q ((↑u⁻¹ : B) • coefficientExteriorMap ℂ A B q w.val) =
          (Exterior.Forms.exteriorFormsEquiv B (q+1))
            ((Exterior.Forms.exteriorFormsEquiv B (q+1)).symm
              ((↑u⁻¹ : B) • coefficientExteriorMap ℂ A B (q + 1)
                (nativeLogDifferential b q t ht w).val))
        rw [LinearEquiv.apply_symm_apply, nativeLogDifferential_on_complement b q t ht u hu w])

/-- Exact regular-to-crossing cochain square, evaluated on the actual
common complement where the two local equations are invertible. -/
theorem nativePrincipalLogInclude_algebraicSquare (b : Basis ι A Ω[A⁄ℂ])
    (g t : A) (ht : IsRegular t) (hgt : IsRegular (g*t))
    (u e : Bˣ) (hu : (u : B) = algebraMap A B t) (he : (e : B) = algebraMap A B g) :
    nativePrincipalLogInclude b g t ht hgt ≫
      nativeLogToAlgebraicComplement b (g*t) hgt (e*u)
        (by rw [Units.val_mul, hu, he, map_mul]) =
      nativeLogToAlgebraicComplement b t ht u hu := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (Exterior.Forms.exteriorFormsEquiv B q).symm
      (nativeLogFraction q (g*t) (e*u) (includeLogNumerator q g t w)) =
    (Exterior.Forms.exteriorFormsEquiv B q).symm (nativeLogFraction q t u w)
  rw [nativeLogFraction_includeLogNumerator q g t u e he w]

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Inclusion followed by the genuine smooth realization of the
algebraic de Rham cochain. -/
def nativeLogToSmoothComplement (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t)
    (u : Bˣ) (hu : (u : B) = algebraMap A B t)
    (φ : B →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) :
    nativePrincipalLogComplex b t ht ⟶ ManifoldDeRham.manifoldDeRhamComplex E M :=
  nativeLogToAlgebraicComplement b t ht u hu ≫ Smooth.CochainMap.smoothCochainMap φ hφ

@[simp] theorem nativeLogToSmoothComplement_apply (b : Basis ι A Ω[A⁄ℂ]) (t : A) (ht : IsRegular t)
    (u : Bˣ) (hu : (u : B) = algebraMap A B t)
    (φ : B →ₐ[ℂ] C(M,ℂ)) (hφ : ∀ a : B, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (q : ℕ) (w : logNumeratorLattice (K := ℂ) q t) :
    (nativeLogToSmoothComplement b t ht u hu φ hφ).f q w =
      Smooth.CochainMap.smoothFormMap φ hφ q ((Exterior.Forms.exteriorFormsEquiv B q).symm
        ((↑u⁻¹ : B) • coefficientExteriorMap ℂ A B q w.val)) := rfl

#print axioms nativeLogToAlgebraicComplement
#print axioms nativeLogToSmoothComplement_apply
#print axioms nativeLogFraction_restrict_changeEquation
#print axioms nativePrincipalLogInclude_algebraicSquare

namespace AffineCrossingData

variable (c : AffineCrossingData A ι)

private abbrev numeratorEquiv (q : ℕ) :=
  affineConormalKernelTopEquiv A q (c.g * c.t) (c.normalRegular.mul c.boundaryRegular)

/-- The actual affine crossing terms from the conormal-kernel
presentation, with their verified exterior differential. -/
def affineCrossingComplex : CochainComplex C ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℂ (c.crossingKernel q))
    (fun q => ModuleCat.ofHom (c.affineCrossingDifferential q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply]
      let u := (c.numeratorEquiv q).symm w
      change (c.numeratorEquiv (q+2))
        (nativeLogDifferential c.frame (q+1) (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
          ((c.numeratorEquiv (q+1)).symm
            (c.numeratorEquiv (q+1)
              (nativeLogDifferential c.frame q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular) u)))) = 0
      rw [LinearEquiv.symm_apply_apply, nativeLogDifferential_square]
      exact map_zero (c.numeratorEquiv (q+2)).toLinearMap)

/-- The conormal-kernel complex uses the actual native numerators on
the affine chart. -/
def affineCrossingToNative :
    c.affineCrossingComplex ⟶ nativePrincipalLogComplex c.frame (c.g*c.t)
      (c.normalRegular.mul c.boundaryRegular) :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (c.numeratorEquiv q).symm.toLinearMap)
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      simp only [ModuleCat.hom_comp, affineCrossingComplex, nativePrincipalLogComplex,
        CochainComplex.of_d, ModuleCat.hom_ofHom, LinearMap.comp_apply]
      change nativeLogDifferential c.frame q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
          ((c.numeratorEquiv q).symm w) =
        (c.numeratorEquiv (q+1)).symm
          (c.numeratorEquiv (q+1)
            (nativeLogDifferential c.frame q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
              ((c.numeratorEquiv q).symm w)))
      rw [LinearEquiv.symm_apply_apply])

/-- The algebraic coordinate ring of the actual punctured crossing chart. -/
abbrev crossingOpenRing := Localization.Away (c.g*c.t)

private abbrev crossingProductUnit : c.crossingOpenRingˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := c.crossingOpenRing) (c.g*c.t)).unit

/-- Literal cochain realization from the conormal kernel of the actual
affine crossing sheaf to the algebraic de Rham complement. -/
def affineCrossingToAlgebraicComplement :
    c.affineCrossingComplex ⟶ Algebraic.Forms.algebraicDeRhamComplex c.crossingOpenRing :=
  c.affineCrossingToNative ≫
    nativeLogToAlgebraicComplement c.frame (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
      c.crossingProductUnit (IsLocalization.Away.algebraMap_isUnit
        (S := c.crossingOpenRing) (c.g*c.t)).unit_spec

/-- Literal smooth realization of the affine crossing complex
under evaluation on the actual complement. -/
def affineCrossingToSmoothComplement (φ : c.crossingOpenRing →ₐ[ℂ] C(M,ℂ))
    (hφ : ∀ a : c.crossingOpenRing, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) :
    c.affineCrossingComplex ⟶ ManifoldDeRham.manifoldDeRhamComplex E M :=
  c.affineCrossingToAlgebraicComplement ≫ Smooth.CochainMap.smoothCochainMap φ hφ

theorem affineCrossingToSmoothComplement_apply (φ : c.crossingOpenRing →ₐ[ℂ] C(M,ℂ))
    (hφ : ∀ a : c.crossingOpenRing, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (q : ℕ) (w : c.crossingKernel q) :
    (c.affineCrossingToSmoothComplement φ hφ).f q w =
      Smooth.CochainMap.smoothFormMap φ hφ q
        ((Exterior.Forms.exteriorFormsEquiv c.crossingOpenRing q).symm
          ((↑c.crossingProductUnit⁻¹ : c.crossingOpenRing) •
            coefficientExteriorMap ℂ A c.crossingOpenRing q ((c.numeratorEquiv q).symm w).val)) := rfl

#print axioms affineCrossingToAlgebraicComplement
#print axioms affineCrossingToSmoothComplement_apply

end AffineCrossingData

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
