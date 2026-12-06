import MumfordUpstream.CubicWitnessRegularResidueBasis
import MumfordUpstream.CubicWitnessRegularLogAnalyticGeometry
import MumfordUpstream.CubicAmbientIntegral
import MumfordUpstream.CartierRegularOffDivisor
import MumfordUpstream.CartierLogOpenTargetIdeal

/-! The analytified residue sequence on the regular witness uses the
same actual Cartier log module as the complement realization. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev I := i.ker
private abbrev c := I.subschemeι
private abbrev Inv (X : Scheme.{0}) (J : X.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

theorem regularToCartierLogModule_unit_isIso (Z : Over complexBase) (q : ℕ)
    (hI : Inv Z.left (⊤ : Z.left.IdealSheafData)) :
    IsIso (regularToCartierLogModule Z (⊤ : Z.left.IdealSheafData).subschemeι q hI) := by
  let c := (⊤ : Z.left.IdealSheafData).subschemeι
  let m := regularToCartierLogModule Z c q hI
  let f := 𝟙 Z.left
  let G := Scheme.Modules.restrictFunctor f
  have hEmpty (x : (⊤ : Z.left.IdealSheafData).subscheme) : c x ∉ f.opensRange := by
    have hx : c x ∈ (c.ker.support : Set Z.left) := by
      rw [Scheme.Hom.support_ker]
      exact subset_closure (Set.mem_range_self x)
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.support_top] at hx
    exact hx.elim
  let : IsIso (G.map m) := regularToCartierLogModule_restrict_isIso Z c f q hI hEmpty
  let u := Scheme.Modules.restrictFunctorId (X := Z.left)
  let a := u.hom.app (exteriorModuleSheaf Z q)
  let b := u.hom.app (cartierLogModule Z c q hI)
  have h : G.map m ≫ b = a ≫ m := u.hom.naturality m
  let : IsIso (a ≫ m) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left a m

open CubicAlgebraicAmbient in
local instance residueAmbientIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance residueRegularAmbientNonempty : Nonempty Y.left := Nonempty.map i
  (inferInstance : Nonempty D.left)
local instance residueRegularAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
private abbrev F := StructureMorphism.algebraicModuleHolomorphicAnalytification Y

private def logIdealIso (q : ℕ) {J J' : Y.left.IdealSheafData}
    (h : J = J') (hJ : Inv Y.left J) (hJ' : Inv Y.left J') :
    cartierLogModule Y J.subschemeι q hJ ≅ cartierLogModule Y J'.subschemeι q hJ' := by
  subst J'
  exact Iso.refl _

def witnessRegularResidueLogCoefficientIso (q : ℕ) :
    (witnessRegularAnalyticResidueTerm q).X₂ ≅
      F.obj (cartierLogModule Y c (q+1) witnessRegularCartier_isInvertible) := by
  let eqI : I * ⊤ = I := Scheme.IdealSheafData.mul_top _
  exact F.mapIso (logIdealIso (q+1) eqI _ witnessRegularCartier_isInvertible)

private theorem logIdealIso_inv_eq (q : ℕ) {J J' : Y.left.IdealSheafData}
    (h : J = J') (hJ : Inv Y.left J) (hJ' : Inv Y.left J') :
    (logIdealIso q h hJ hJ').inv = (cartierLogTargetIdealIso hJ' hJ h.symm q).hom := by
  subst J'
  rfl

theorem witnessRegularResidueLogCoefficientIso_inv (q : ℕ) :
    (witnessRegularResidueLogCoefficientIso q).inv =
      F.map (cartierLogTargetIdealIso witnessRegularCartier_isInvertible witnessRegularResidueTotal_isInvertible
        (Scheme.IdealSheafData.mul_top I).symm (q+1)).hom := by
  change F.map (logIdealIso (q+1) (Scheme.IdealSheafData.mul_top I) _ witnessRegularCartier_isInvertible).inv = _
  exact congrArg F.map (logIdealIso_inv_eq (q+1) (Scheme.IdealSheafData.mul_top I) _ witnessRegularCartier_isInvertible)

#print axioms witnessRegularResidueLogCoefficientIso
#print axioms witnessRegularResidueLogCoefficientIso_inv
#print axioms regularToCartierLogModule_unit_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
