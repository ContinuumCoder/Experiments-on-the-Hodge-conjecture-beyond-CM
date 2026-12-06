import MumfordUpstream.CartierLogUnitFraction
import MumfordUpstream.AffineResidueClosedSection

/-! On an affine crossing chart avoiding the auxiliary boundary, the
actual residue is the ordinary restriction of the normalized numerator
divided by the remaining unit on the divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
set_option maxRecDepth 13000

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {X : Scheme.{0}} (i : X ⟶ Y.left) [IsClosedImmersion i]
  (U : Y.left.affineOpens) {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData Γ(Y.left,U.1) ι)
  (hg : conormalIdeal Y i (op U.1) = Ideal.span {c.g})
  (E : Y.left.IdealSheafData) (ht : E.ideal U = Ideal.span {c.t})

private abbrev X₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev I := (E.comap i).subschemeι
private abbrev W : X.affineOpens := ⟨i ⁻¹ᵁ U.1,U.2.preimage i⟩
private abbrev A := Γ(Y.left,U.1)
private abbrev B := Γ(X,(W Y i U).1)
local instance closedResidueUnitAlgebra : Algebra ℂ (B Y i U) :=
  specSectionScalarAlgebra (i ≫ Y.hom) (W Y i U).1
private abbrev p := closedSectionAlgebraMap Y i U.1
private abbrev e := closedCartierSectionEquiv Y i U c.g hg

variable (hE : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule (I Y i E)))

theorem affineClosedResidueSection_unit (q : ℕ)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t))
    (u : (B Y i U)ˣ) (hu : p Y i U c.t = (u : B Y i U)) :
    affineClosedResidueSection Y i U c hg E ht hE q w =
      (regularToCartierLogModule (X₀ Y i) (I Y i E) q hE).val.app (op (W Y i U).1)
        (nativeExteriorSection (X₀ Y i) q (W Y i U).1
          (((u⁻¹ : (B Y i U)ˣ) : B Y i U) • (affineClosedResidueNumerator Y i U c hg q w).val)) := by
  let t := e Y i U c hg c.tStrict
  let a := affineClosedResidueNumerator Y i U c hg q w
  have ht' : t = (u : B Y i U) := (closedCartierSectionEquiv_mk Y i U c.g hg c.t).trans hu
  change cartierLogAffineSectionFromNumerator (X₀ Y i) (I Y i E) q (W Y i U) t
      (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg) hE a = _
  exact cartierLogAffineSectionFromNumerator_unit_of_eq (X₀ Y i) (I Y i E) q (W Y i U) t u ht'
    (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg) hE a

theorem affineClosedResidueSection_unit_of_rep (q : ℕ)
    (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t))
    (v : ⋀[A Y U]^q Ω[A Y U⁄ℂ]) (hv : logResidueRepresentative q c.g w.val v)
    (u : (B Y i U)ˣ) (hu : p Y i U c.t = (u : B Y i U)) :
    letI : Algebra (A Y U) (B Y i U) := (p Y i U).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (A Y U) (B Y i U) := IsScalarTower.of_algebraMap_eq (fun z => ((p Y i U).commutes z).symm)
    affineClosedResidueSection Y i U c hg E ht hE q w =
      (regularToCartierLogModule (X₀ Y i) (I Y i E) q hE).val.app (op (W Y i U).1)
        (nativeExteriorSection (X₀ Y i) q (W Y i U).1
          (((u⁻¹ : (B Y i U)ˣ) : B Y i U) • coefficientExteriorMap ℂ (A Y U) (B Y i U) q v)) := by
  let : Algebra (A Y U) (B Y i U) := (p Y i U).toRingHom.toAlgebra
  let : IsScalarTower ℂ (A Y U) (B Y i U) := IsScalarTower.of_algebraMap_eq (fun z => ((p Y i U).commutes z).symm)
  let t := e Y i U c hg c.tStrict
  let a := affineClosedResidueNumerator Y i U c hg q w
  have ht' : t = (u : B Y i U) := (closedCartierSectionEquiv_mk Y i U c.g hg c.t).trans hu
  have ha := affineClosedResidueNumerator_of_rep Y i U c hg q w v hv
  change a.val = coefficientExteriorMap ℂ (A Y U) (B Y i U) q v at ha
  change cartierLogAffineSectionFromNumerator (X₀ Y i) (I Y i E) q (W Y i U) t
      (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg) hE a = _
  rw [← ha]
  exact cartierLogAffineSectionFromNumerator_unit_of_eq (X₀ Y i) (I Y i E) q (W Y i U) t u ht'
    (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg) hE a

#print axioms affineClosedResidueSection_unit
#print axioms affineClosedResidueSection_unit_of_rep

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
