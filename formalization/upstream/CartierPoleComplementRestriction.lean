import MumfordUpstream.AnalyticPoleComplementMap
import MumfordUpstream.CartierComplementAffineFrame
import MumfordUpstream.CartierComplementPureTensor
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.OpenSheaf

/-! The inverse Cartier line is canonically trivial on the
complement of its divisor, using the literal ideal inclusion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local instance poleComplementMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)

private abbrev I {X E : Scheme.{0}} (f : E ⟶ X) [QuasiCompact f] :=
  SchemeIdealModule.BundleCycles.schemeIdealModule f
private abbrev P {X E : Scheme.{0}} (f : E ⟶ X) [QuasiCompact f] :=
  Dual.Scheme.Modules.dualObj (I f)

include hV in
/-- Inverse Cartier line restricted to the complement, in the frame
dual to the actual ideal generator (1). -/
def cartierPoleComplementIso (hI : Invertible.Scheme.Modules.IsInvertible (I c)) :
    (P c).restrict V.ι ≅ 𝟙_ V.toScheme.Modules :=
  cartierPoleComplementFrameIso Z c V hV hI ≪≫ (TensorSections.monoidalUnitObjIso V.toScheme).symm

private abbrev VZ := Over.mk (V.ι ≫ Z.hom)
def cartierComplementInclusion : VZ Z V ⟶ Z := Over.homMk V.ι rfl

instance cartierComplementInclusion_open : IsOpenImmersion (cartierComplementInclusion Z V).left :=
  inferInstanceAs (IsOpenImmersion V.ι)

private abbrev Q (q : ℕ) := exteriorModuleSheaf Z q ⊗ (P c ⊗ P c)

include hV in
/-- The literal ordinary double-pole coefficient realizes to
ordinary exterior forms over the complement of its defining divisor. -/
def ordinaryDoublePoleComplementIso (hI : Invertible.Scheme.Modules.IsInvertible (I c)) (q : ℕ) :
    (Q Z c q).restrict V.ι ≅ exteriorModuleSheaf (VZ Z V) q := by
  let A := exteriorModuleSheaf Z q
  let P₀ := P c
  let e := cartierPoleComplementFrameIso Z c V hV hI
  let h := Exterior.OpenSheaf.exteriorOpenSheafIso (cartierComplementInclusion Z V) q
  exact restrictDoubleTensorFrame V.ι A P₀ e ≪≫ h

include hV in
def ordinaryDoublePoleAlgebraicComplementMap (hI : Invertible.Scheme.Modules.IsInvertible (I c)) (q : ℕ) :
    Q Z c q ⟶ (Scheme.Modules.pushforward V.ι).obj (exteriorModuleSheaf (VZ Z V) q) :=
  (Scheme.Modules.restrictAdjunction V.ι).homEquiv _ _ (ordinaryDoublePoleComplementIso Z c V hV hI q).hom

variable [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral (VZ Z V).left] [Smooth (VZ Z V).hom]

include hV in
/-- Analytifying the original double-pole coefficient realizes it on the
native analytic complement by the canonical algebraic exterior map. -/
def ordinaryDoublePoleAnalyticComplementMap (hI : Invertible.Scheme.Modules.IsInvertible (I c)) (q : ℕ) :
    (StructureMorphism.algebraicModuleHolomorphicAnalytification Z).obj (Q Z c q) ⟶
      (ModulePushforwardSquare.analyticHolomorphicModulePushforward (cartierComplementInclusion Z V)).obj
        (AnalytifiedForm.analyticHolomorphicFormModuleSheaf (VZ Z V) q) :=
  MumfordUpstream.AnalyticPoleComplementMap.analyticPoleComplementMap (cartierComplementInclusion Z V) _ q
    (ordinaryDoublePoleAlgebraicComplementMap Z c V hV hI q)

#print axioms cartierPoleComplementIso
#print axioms ordinaryDoublePoleAlgebraicComplementMap
#print axioms ordinaryDoublePoleAnalyticComplementMap

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
