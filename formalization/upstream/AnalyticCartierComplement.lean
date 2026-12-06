import MumfordUpstream.AnalyticPoleComplementMap
import MumfordUpstream.CartierRegularOffDivisor
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.OpenSheaf

/-! Realization of the actual Cartier logarithmic module as a module
mapping to holomorphic differential forms on the genuine complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {U Y : Over complexBase} (j : U ⟶ Y) [IsOpenImmersion j.left]
  {D : Scheme.{0}} (i : D ⟶ Y.left) (q : ℕ)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

/-- The canonical identification of the restricted Cartier log sheaf with
ordinary forms on the complement. It inverts the literal inclusion of
ordinary forms. -/
def cartierLogComplementIso :
    (Scheme.Modules.restrictFunctor j.left).obj (cartierLogModule Y i q hI) ≅
    Exterior.ModuleSheaf.exteriorFormsModuleSheaf U q := by
  let r := (Scheme.Modules.restrictFunctor j.left).map (regularToCartierLogModule Y i q hI)
  let : IsIso r := regularToCartierLogModule_restrict_isIso Y i j.left q hI h
  exact (asIso r).symm ≪≫ Exterior.OpenSheaf.exteriorOpenSheafIso j q

/-- The restriction of the actual Cartier log module, expressed as a module
morphism into the algebraic direct image of ordinary forms. -/
def cartierLogAlgebraicComplementMap :
    cartierLogModule Y i q hI ⟶ (Scheme.Modules.pushforward j.left).obj
      (Exterior.ModuleSheaf.exteriorFormsModuleSheaf U q) :=
  (Scheme.Modules.restrictAdjunction j.left).homEquiv _ _ (cartierLogComplementIso j i q hI h).hom

theorem cartierLogAlgebraicComplementMap_comp_regular :
    regularToCartierLogModule Y i q hI ≫ cartierLogAlgebraicComplementMap j i q hI h =
      (Scheme.Modules.restrictAdjunction j.left).homEquiv _ _ (Exterior.OpenSheaf.exteriorOpenSheafIso j q).hom := by
  let r := regularToCartierLogModule Y i q hI
  let R := Scheme.Modules.restrictFunctor j.left
  let A := Scheme.Modules.restrictAdjunction j.left
  let E := Exterior.OpenSheaf.exteriorOpenSheafIso j q
  let : IsIso (R.map r) := regularToCartierLogModule_restrict_isIso Y i j.left q hI h
  exact (A.homEquiv_naturality_left r (cartierLogComplementIso j i q hI h).hom).symm.trans
    (congrArg (A.homEquiv _ _) (IsIso.hom_inv_id_assoc (R.map r) E.hom))

#print axioms cartierLogAlgebraicComplementMap_comp_regular

variable [IsIntegral U.left] [Smooth U.hom] [IsIntegral Y.left] [Smooth Y.hom]

/-- Ordinary holomorphic realization on the complement of the actual
analytified Cartier logarithmic sheaf. -/
def analyticCartierLogComplementMap :
    (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj
      (cartierLogModule Y i q hI) ⟶
    (ModulePushforwardSquare.analyticHolomorphicModulePushforward j).obj
      (AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q) :=
  MumfordUpstream.AnalyticPoleComplementMap.analyticPoleComplementMap j _ q
    (cartierLogAlgebraicComplementMap j i q hI h)

theorem analyticCartierLogComplementMap_comp_regular :
    (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).map (regularToCartierLogModule Y i q hI) ≫
      analyticCartierLogComplementMap j i q hI h =
    MumfordUpstream.AnalyticPoleComplementMap.analyticPoleComplementMap j (exteriorModuleSheaf Y q) q
      ((Scheme.Modules.restrictAdjunction j.left).homEquiv _ _ (Exterior.OpenSheaf.exteriorOpenSheafIso j q).hom) := by
  exact (MumfordUpstream.AnalyticPoleComplementMap.analyticPoleComplementMap_naturality_source j _ q
    (regularToCartierLogModule Y i q hI) (cartierLogAlgebraicComplementMap j i q hI h)).trans
    (congrArg (MumfordUpstream.AnalyticPoleComplementMap.analyticPoleComplementMap j (exteriorModuleSheaf Y q) q)
      (cartierLogAlgebraicComplementMap_comp_regular j i q hI h))

#print axioms analyticCartierLogComplementMap_comp_regular

#print axioms cartierLogComplementIso
#print axioms analyticCartierLogComplementMap

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
