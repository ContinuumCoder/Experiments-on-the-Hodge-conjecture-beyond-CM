import MumfordUpstream.AlgebraicAffineLogComplementRealization

/-! The overlap square for a native logarithmic cochain and its
realizations on the two punctured charts. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {A B R S : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R] [Algebra ℂ S]
  [Algebra A B] [Algebra A R] [Algebra A S] [Algebra B S] [Algebra R S]
  [IsScalarTower ℂ A B] [IsScalarTower ℂ A R] [IsScalarTower ℂ A S]
  [IsScalarTower ℂ B S] [IsScalarTower ℂ R S] [IsScalarTower A R S] [IsScalarTower A B S]

private abbrev overlapMap := IsScalarTower.toAlgHom ℂ R S

/-- The literal affine fraction commutes with restriction on the
common complement. The overlap can use any unit multiple of the
restricted local equation. -/
theorem nativeLogFraction_pullbackOverlap (q : ℕ) (t : A) (u : Rˣ) (e : Bˣ)
    (w : logNumeratorLattice (K := ℂ) q t) :
    formsMap (CommAlgCat.ofHom (overlapMap (R := R) (S := S))) q (nativeLogFraction q t u w) =
      nativeLogFraction (A := B) q ((e : B) * algebraMap A B t)
        (Units.map (algebraMap B S).toMonoidHom e * Units.map (algebraMap R S).toMonoidHom u)
        (changeNumeratorEquation q (algebraMap A B t) e (logNumeratorRestriction q t w)) := by
  rw [nativeLogFraction_restrict_changeEquation]
  have hw := LinearMap.congr_fun (coefficientExteriorMap_restrict R S q).symm
    (coefficientExteriorMap ℂ A R q w.val)
  change formsMap (CommAlgCat.ofHom (overlapMap (R := R) (S := S))) q
      ((↑u⁻¹ : R) • coefficientExteriorMap ℂ A R q w.val) =
    (↑(Units.map (algebraMap R S).toMonoidHom u)⁻¹ : S) • coefficientExteriorMap ℂ A S q w.val
  rw [formsMap_smul, hw]
  change algebraMap R S (↑u⁻¹ : R) • coefficientExteriorMap ℂ R S q
      (coefficientExteriorMap ℂ A R q w.val) =
    (↑(Units.map (algebraMap R S).toMonoidHom u)⁻¹ : S) • coefficientExteriorMap ℂ A S q w.val
  rw [coefficientExteriorMap_comp_apply]
  rfl

variable {E F X Y ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- The actual smooth realizations on an overlap agree with smooth
pullback. Ordinary coordinate evaluation is the only analytic square
required, including for the degree-four and degree-five components. -/
theorem nativeLogToSmoothComplement_pullbackOverlap
    (b : Basis ι A Ω[A⁄ℂ]) (b' : Basis κ B Ω[B⁄ℂ]) (t : A) (ht : IsRegular t)
    (u : Rˣ) (hu : (u : R) = algebraMap A R t) (e : Bˣ)
    (ht' : IsRegular ((e : B) * algebraMap A B t))
    (φ : R →ₐ[ℂ] C(X,ℂ)) (hφ : ∀ a : R, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : S →ₐ[ℂ] C(Y,ℂ)) (hψ : ∀ a : S, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ a))
    (f : Y → X) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (hEval : ∀ a y, ψ (algebraMap R S a) y = φ a (f y))
    (q : ℕ) (w : logNumeratorLattice (K := ℂ) q t) :
    let t' := (e : B) * algebraMap A B t
    let u' := Units.map (algebraMap B S).toMonoidHom e * Units.map (algebraMap R S).toMonoidHom u
    let hu' : (u' : S) = algebraMap B S t' := by
      change algebraMap B S (e : B) * algebraMap R S (u : R) =
        algebraMap B S ((e : B) * algebraMap A B t)
      rw [hu, map_mul, ← IsScalarTower.algebraMap_apply A R S,
        ← IsScalarTower.algebraMap_apply A B S]
    let w' := changeNumeratorEquation q (algebraMap A B t) e (logNumeratorRestriction q t w)
    (nativeLogToSmoothComplement b' t' ht' u' hu' ψ hψ).f q w' =
      Algebra.SmoothManifoldForm.pullback f hf ((nativeLogToSmoothComplement b t ht u hu φ hφ).f q w) := by
  intro t' u' hu' w'
  rw [nativeLogToSmoothComplement_apply, nativeLogToSmoothComplement_apply]
  change Smooth.CochainMap.smoothFormMap ψ hψ q
      ((Exterior.Forms.exteriorFormsEquiv S q).symm (nativeLogFraction q t' u' w')) =
    Algebra.SmoothManifoldForm.pullback f hf (Smooth.CochainMap.smoothFormMap φ hφ q
      ((Exterior.Forms.exteriorFormsEquiv R q).symm (nativeLogFraction q t u w)))
  rw [show nativeLogFraction q t' u' w' =
      formsMap (CommAlgCat.ofHom (overlapMap (R := R) (S := S))) q (nativeLogFraction q t u w)
      from (nativeLogFraction_pullbackOverlap q t u e w).symm]
  exact MumfordUpstream.LogarithmicMeridian.smoothFormMap_kaehlerExterior_naturality
    ψ hψ φ hφ overlapMap f hf hEval q (nativeLogFraction q t u w)

#print axioms nativeLogFraction_pullbackOverlap
#print axioms nativeLogToSmoothComplement_pullbackOverlap

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
