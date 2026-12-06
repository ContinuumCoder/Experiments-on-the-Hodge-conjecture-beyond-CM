import MumfordUpstream.AffineResidueClosedSection
import MumfordUpstream.CartierLogSectionLinearity

/-! Residue on a principal crossing as a linear map to the sections of
the actual closed pushforward. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (E : Y.left.IdealSheafData) (U : Y.left.affineOpens) {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData Γ(Y.left,U.1) ι)
  (hg : conormalIdeal Y i (op U.1) = Ideal.span {c.g}) (ht : E.ideal U = Ideal.span {c.t})

private abbrev A := Γ(Y.left,U.1)
private abbrev D₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev V : D.affineOpens := ⟨i ⁻¹ᵁ U.1,U.2.preimage i⟩
private abbrev S := Γ((D₀ Y i).left,(V Y i U).1)
private abbrev p := closedSectionAlgebraMap Y i U.1
private abbrev a := closedCartierSectionEquiv Y i U c.g hg c.tStrict
private abbrev I := (E.comap i).subschemeι
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule (I Y i E))

private def normalizedResidueLinear (q : ℕ) :
    letI : Algebra (A Y U) (S Y i U) := (p Y i U).toRingHom.toAlgebra
    logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t) →ₗ[A Y U]
      (logNumeratorLattice (K := ℂ) q (a Y i U c hg)).restrictScalars (A Y U) := by
  let B := hypersurfaceRing c.g
  let e := closedCartierSectionEquiv Y i U c.g hg
  let A₀ := A Y U
  let S₀ := S Y i U
  let : Algebra A₀ S₀ := (p Y i U).toRingHom.toAlgebra
  let : Algebra B S₀ := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ A₀ S₀ := IsScalarTower.of_algebraMap_eq (fun z => ((p Y i U).commutes z).symm)
  let : IsScalarTower ℂ B S₀ := IsScalarTower.of_algebraMap_eq (fun z => (e.commutes z).symm)
  let : IsScalarTower A₀ B S₀ := IsScalarTower.of_algebraMap_eq (fun z =>
    (closedCartierSectionEquiv_mk Y i U c.g hg z).symm)
  let r := crossingLogResidue c.frame c.normalIndex q c.g c.t c.normalDerivative
    c.boundaryRegularOnStrict c.normalRegularOnBoundary
  let f := coefficientExteriorMap ℂ B S₀ q
  let F := ((f.restrictScalars A₀).comp ((logNumeratorLattice (K := ℂ) q c.tStrict).subtype.restrictScalars A₀)).comp r
  refine F.codRestrict ((logNumeratorLattice (K := ℂ) q (e c.tStrict)).restrictScalars A₀) ?_
  intro w
  have he (v : ⋀[B]^q Ω[B⁄ℂ]) : f v = exteriorFormsEquivOfAlgEquiv e q v :=
    LinearMap.congr_fun (coefficientExteriorMap_restrict B S₀ q) v
  change f (r w).val ∈ logNumeratorLattice (K := ℂ) q (e c.tStrict)
  rw [he]
  exact (affineClosedResidueNumerator Y i U c hg q w).property

theorem normalizedResidueLinear_apply (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    letI : Algebra (A Y U) (S Y i U) := (p Y i U).toRingHom.toAlgebra
    normalizedResidueLinear Y i U c hg q w = affineClosedResidueNumerator Y i U c hg q w := by
  let e := closedCartierSectionEquiv Y i U c.g hg
  let : Algebra (hypersurfaceRing c.g) (S Y i U) := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ (hypersurfaceRing c.g) (S Y i U) :=
    IsScalarTower.of_algebraMap_eq (fun z => (e.commutes z).symm)
  apply Subtype.ext
  simp [normalizedResidueLinear, affineClosedResidueNumerator]
  exact LinearMap.congr_fun (coefficientExteriorMap_restrict (hypersurfaceRing c.g) (S Y i U) q) _

def affineResidueToClosedLogSections (q : ℕ) (h : H Y i E) :
    logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t) →ₗ[A Y U]
      ((Scheme.Modules.pushforward i).obj (cartierLogModule (D₀ Y i) (I Y i E) q h)).val.obj (op U.1) := by
  let : Algebra (A Y U) (S Y i U) := (p Y i U).toRingHom.toAlgebra
  let L := cartierLogModule (D₀ Y i) (I Y i E) q h
  let W := V Y i U
  let Q := L.val.obj (op W.1)
  let : Module (A Y U) Q := Module.compHom Q (p Y i U).toRingHom
  let : IsScalarTower (A Y U) (S Y i U) Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e := cartierLogAffineSectionFromNumeratorLinear (D₀ Y i) (I Y i E) q W (a Y i U c hg)
    (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg) h
  exact (e.restrictScalars (A Y U)).comp (normalizedResidueLinear Y i U c hg q)

theorem affineResidueToClosedLogSections_apply (q : ℕ) (h : H Y i E)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    affineResidueToClosedLogSections Y i E U c hg ht q h w =
      affineClosedResidueSection Y i U c hg E ht h q w := by
  change cartierLogAffineSectionFromNumerator (D₀ Y i) (I Y i E) q (V Y i U) (a Y i U c hg)
      (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg) h
      (normalizedResidueLinear Y i U c hg q w) = _
  rw [normalizedResidueLinear_apply]
  rfl

#print axioms affineResidueToClosedLogSections

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
