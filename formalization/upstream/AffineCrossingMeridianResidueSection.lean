import MumfordUpstream.AffineCrossingMeridianResidue
import MumfordUpstream.CartierResidueUnitClosedSection

/-! For an ordinary strict divisor, the logarithmic meridian has
the unit as its actual Cartier residue section. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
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

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (U : Y.left.affineOpens) {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData Γ(Y.left,U.1) ι)
  (hg : conormalIdeal Y i (op U.1) = Ideal.span {c.g})
  (E : Y.left.IdealSheafData) (ht : E.ideal U = Ideal.span {c.t})

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev B := Γ((X Y i).left,i ⁻¹ᵁ U.1)
private abbrev I := (E.comap i).subschemeι
private abbrev p := closedSectionAlgebraMap Y i U.1
local instance meridianResidueAlgebra : Algebra ℂ (B Y i U) :=
  specSectionScalarAlgebra (i ≫ Y.hom) (i ⁻¹ᵁ U.1)

def closedMeridianUnit :
    (Exterior.ModuleSheaf.exteriorFormsModulePresheaf (X Y i) 0).obj (op (i ⁻¹ᵁ U.1)) := by
  change ⋀[B Y i U]^0 Ω[B Y i U⁄ℂ]
  exact exteriorPower.ιMulti (B Y i U) 0 (fun j => Fin.elim0 j)

theorem affineClosedResidueSection_meridian_of_isUnit
    (hE : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule (I Y i E)))
    (u : (B Y i U)ˣ) (hu : p Y i U c.t = (u : B Y i U)) :
    affineClosedResidueSection Y i U c hg E ht hE 0 (nativeLogMeridian (c.g*c.t)) =
      (regularToCartierLogModule (X Y i) (I Y i E) 0 hE).val.app (op (i ⁻¹ᵁ U.1))
        (nativeExteriorSection (X Y i) 0 (i ⁻¹ᵁ U.1) (closedMeridianUnit Y i U)) := by
  rw [affineClosedResidueSection_unit Y i U c hg E ht hE 0 _ u hu,
    affineClosedResidueNumerator_meridian Y i U c hg,hu,smul_smul,Units.inv_mul,one_smul]
  rfl

#print axioms affineClosedResidueSection_meridian_of_isUnit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
