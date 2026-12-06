import MumfordUpstream.AlgebraicAffineResidueOnSections
import MumfordUpstream.CubicWitnessNativeCrossingCochains
import MumfordUpstream.ManifoldSupportedDeRhamComparison
import MumfordUpstream.HolomorphicAffineLogComplementRealization
import OAI.Analysis.DifferentialForms.Manifold.IntrinsicOpenDeRham

/-! The logarithmic cochains on the pointed Newton charts are the
sections of the actual Cartier log sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory KaehlerDifferential Module Opposite TopologicalSpace
open Mumford.Cubic
open MumfordUpstream.CubicAmbientTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.Analysis.DifferentialForms.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000

private abbrev Coeff := ModuleCat.{0} ℂ
private abbrev V := Fin 5 → ℂ

section Transport

variable {G H : ℕ → Type}
    [∀ q, AddCommGroup (G q)] [∀ q, Module ℂ (G q)]
    [∀ q, AddCommGroup (H q)] [∀ q, Module ℂ (H q)]
    (e : ∀ q, G q ≃ₗ[ℂ] H q) (d : ∀ q, G q →ₗ[ℂ] G (q+1))

private def transportedD (q : ℕ) : H q →ₗ[ℂ] H (q+1) :=
  ((e (q+1)).toLinearMap.comp (d q)).comp (e q).symm.toLinearMap

private theorem transportedD_square
    (hSq : ∀ q (v : G q), d (q+1) (d q v) = 0) (q : ℕ) (w : H q) :
    transportedD e d (q+1) (transportedD e d q w) = 0 := by
  change e (q+2) (d (q+1) ((e (q+1)).symm (e (q+1) (d q ((e q).symm w))))) = 0
  rw [LinearEquiv.symm_apply_apply, hSq, map_zero]

private theorem transportedD_apply_symm (q : ℕ) (w : H q) :
    (e (q+1)).symm (transportedD e d q w) = d q ((e q).symm w) := by
  exact (e (q+1)).symm_apply_apply _

end Transport

namespace AffineCrossingData

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]
    (c : AffineCrossingData A ι)

private abbrev regularCrossing := c.normalRegular.mul c.boundaryRegular
private abbrev nativeSections (r : ℕ) :=
  ↥((logNumeratorLattice (K := ℂ) r (c.g*c.t)).restrictScalars ℂ)

private def nativeSectionsD (r : ℕ) : nativeSections c r →ₗ[ℂ] nativeSections c (r+1) :=
  nativeLogDifferential c.frame r (c.g*c.t) (regularCrossing c)

private theorem nativeSectionsD_square (r : ℕ) (v : nativeSections c r) :
    nativeSectionsD c (r+1) (nativeSectionsD c r v) = 0 :=
  nativeLogDifferential_square c.frame r (c.g*c.t) (regularCrossing c) v

/-- The intrinsic differential on sections of the actual affine
Cartier logarithmic sheaf. -/
def crossingSectionsComplex : CochainComplex Coeff ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℂ (c.crossingSections q))
    (fun q => ModuleCat.ofHom (c.sectionsCrossingDifferential q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      exact transportedD_square
        (G := nativeSections c) (H := c.crossingSections) c.crossingSectionEquiv
        (nativeSectionsD c) (nativeSectionsD_square c) q w)

/-- Recover the native exterior representatives from the actual
affine Cartier log sections. -/
def crossingSectionsToNative :
    c.crossingSectionsComplex ⟶ nativePrincipalLogComplex c.frame (c.g*c.t) (regularCrossing c) :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (c.crossingSectionEquiv q).symm.toLinearMap)
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      simp only [ModuleCat.hom_comp, crossingSectionsComplex, nativePrincipalLogComplex,
        CochainComplex.of_d, ModuleCat.hom_ofHom]
      exact (transportedD_apply_symm
        (G := nativeSections c) (H := c.crossingSections) c.crossingSectionEquiv
        (nativeSectionsD c) q w).symm)

end AffineCrossingData

section Newton

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (p : ChartPolynomials) (f : Localization.Away p)
    (c : AffineCrossingData (Localization.Away f) ι)

private abbrev regularCrossing := c.normalRegular.mul c.boundaryRegular

/-- The actual affine Cartier log sheaf on the pointed Newton chart
maps to the smooth de Rham complex of the actual complement. -/
def newtonCrossingSheafRealization :
    c.crossingSectionsComplex ⟶
      ManifoldDeRham.manifoldDeRhamComplex (Fin 5 → ℂ) (newtonCrossingPuncturedOpen p f c) :=
  c.crossingSectionsToNative ≫
    nativeLogToSmoothComplement (B := c.crossingOpenRing) (E := Fin 5 → ℂ) c.frame
      (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
      (IsLocalization.Away.algebraMap_isUnit (S := c.crossingOpenRing) (c.g*c.t)).unit
      (IsLocalization.Away.algebraMap_isUnit (S := c.crossingOpenRing) (c.g*c.t)).unit_spec
      (newtonCrossingEvaluation p f c) (newtonCrossingEvaluation_contMDiff p f c)

/-- The holomorphic realization of Cartier logarithmic cochains
preserves the degree on the actual punctured chart. -/
def newtonCrossingSheafHolomorphicRealization :
    c.crossingSectionsComplex ⟶ Holomorphic.DeRhamComplex.complex V (newtonCrossingPuncturedOpen p f c) :=
  c.crossingSectionsToNative ≫
    nativeLogToHolomorphicComplement (B := c.crossingOpenRing) (E := V) c.frame
      (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
      (IsLocalization.Away.algebraMap_isUnit (S := c.crossingOpenRing) (c.g*c.t)).unit
      (IsLocalization.Away.algebraMap_isUnit (S := c.crossingOpenRing) (c.g*c.t)).unit_spec
      (newtonCrossingEvaluation p f c) (newtonCrossingEvaluation_contMDiff p f c)
      (newtonCrossingEvaluation_contMDiff_complex p f c)

theorem newtonCrossingSheafHolomorphicRealization_factorization :
    newtonCrossingSheafHolomorphicRealization p f c ≫
      Holomorphic.DeRhamComplex.inclusionCochainMap V (newtonCrossingPuncturedOpen p f c) =
      newtonCrossingSheafRealization p f c := by
  simp only [newtonCrossingSheafHolomorphicRealization, newtonCrossingSheafRealization, Category.assoc,
    nativeLogToHolomorphicComplement_factorization]

private abbrev extend := ComplexShape.embeddingUpNat.extendFunctor Coeff

/-- The localization of the degree-five affine log cochain maps to
the genuine de Rham restriction cone on every ambient open of the
pointed Newton chart. -/
def newtonCrossingSheafToSupportCone (U : Opens (newtonSecondaryBasicOpen p f)) :
    extend.obj c.crossingSectionsComplex ⟶
      (RelativeOpenDeRhamCone.manifoldDeRhamConePresheaf V (newtonSecondaryBasicOpen p f)
        (newtonCrossingPuncturedOpen p f c)).obj (op U) :=
  extend.map (newtonCrossingSheafRealization p f c ≫
    (IntrinsicOpenDeRham.intrinsicOpenDeRhamIso V (newtonCrossingPuncturedOpen p f c)).inv ≫
    OpenDeRham.openManifoldDeRhamRestrict V
      (inf_le_right : U ⊓ newtonCrossingPuncturedOpen p f c ≤ newtonCrossingPuncturedOpen p f c)) ≫
    CochainComplex.mappingCone.inr (extend.map
      (OpenDeRham.openManifoldDeRhamRestrict V
        (inf_le_left : U ⊓ newtonCrossingPuncturedOpen p f c ≤ U)))

#print axioms AffineCrossingData.crossingSectionsComplex
#print axioms AffineCrossingData.crossingSectionsToNative
#print axioms newtonCrossingSheafRealization
#print axioms newtonCrossingSheafHolomorphicRealization_factorization
#print axioms newtonCrossingSheafToSupportCone

end Newton
end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
