import MumfordUpstream.ClosedCartierSectionQuotient
import MumfordUpstream.CartierLogAffineRestriction
import MumfordUpstream.AlgebraicAffineLogResidue
import Mumford.CubicLogObstructionAlgEquiv

/-! The residue numerator on the strict quotient defines a section of
the actual strict-boundary Cartier log sheaf over the strict preimage. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (E : Y.left.IdealSheafData)

private abbrev D₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev K := (E.comap i).subschemeι
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule (K Y i E))
private abbrev D_U (U : Y.left.affineOpens) : D.affineOpens := ⟨i ⁻¹ᵁ U.1,U.2.preimage i⟩

variable (U : Y.left.affineOpens) {ι : Type} [Fintype ι]
  (c : AffineCrossingData Γ(Y.left,U.1) ι)
  (hg : conormalIdeal Y i (op U.1) = Ideal.span {c.g})
  (ht : E.ideal U = Ideal.span {c.t})

private abbrev quotientEquiv := closedCartierSectionEquiv Y i U c.g hg

include ht in
theorem strictBoundarySection_principal :
    conormalIdeal (D₀ Y i) (K Y i E) (op (D_U Y i U).1) =
      Ideal.span {quotientEquiv Y i U c hg c.tStrict} := by
  unfold conormalIdeal
  rw [← Scheme.Hom.ker_apply (K Y i E) (D_U Y i U)]
  change (E.comap i).subschemeι.ker.ideal (D_U Y i U) = _
  rw [Scheme.IdealSheafData.ker_subschemeι,closedAffineOpen_ideal_comap Y i E U,ht,
    Ideal.map_span,Set.image_singleton]
  exact congrArg (fun x : Γ(D, i ⁻¹ᵁ U.1) => Ideal.span {x})
    (closedCartierSectionEquiv_mk Y i U c.g hg c.t).symm

theorem strictBoundarySection_isRegular : IsRegular (quotientEquiv Y i U c hg c.tStrict) :=
  RegularRingEquiv.BundleCycles.regular_ringEquiv (quotientEquiv Y i U c hg).toRingEquiv _
    c.boundaryRegularOnStrict

/-- The target normalization for a local residue, using the ordinary
ambient-to-strict quotient on the actual affine open. -/
def strictCartierSectionFromNumerator (q : ℕ) (h : H Y i E)
    (w : logNumeratorLattice (K := ℂ) q c.tStrict) :
    (cartierLogModule (D₀ Y i) (K Y i E) q h).val.obj (op (D_U Y i U).1) :=
  let e := quotientEquiv Y i U c hg
  cartierLogAffineSectionFromNumerator (D₀ Y i) (K Y i E) q (D_U Y i U) (e c.tStrict)
    (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg) h
    (logNumeratorEquivOfAlgEquiv e q c.tStrict w)

#print axioms strictBoundarySection_principal
#print axioms strictCartierSectionFromNumerator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
