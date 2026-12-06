import MumfordUpstream.AnalyticComplementChartSectionReadout
import MumfordUpstream.AnalyticCartierChartSectionEquivalence

/-! The comparison of charts on the ordinary holomorphic complex,
including the inherited exterior differential. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

variable {Y V Z W : Over complexBase}
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral V.left] [Smooth V.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  [IsOpenImmersion u.left] (hcomm : u ≫ j = j' ≫ f)

local instance chartSectionCompositionOpen {T₁ T₂ T₃ : Over complexBase} (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₃)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left] : IsOpenImmersion (a ≫ b).left :=
  inferInstanceAs (IsOpenImmersion (a.left ≫ b.left))

private abbrev TS (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev B₀ (B : Opens (TS Z)) := (openImageFunctor f).obj B
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  RegularSmoothness.NativeModel X
private abbrev J {A B : Over complexBase} [IsIntegral A.left] [Smooth A.hom] [IsIntegral B.left] [Smooth B.hom]
    (a : A ⟶ B) := ModulePushforwardSquare.analyticHolomorphicModulePushforward a
private abbrev Ω (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (n : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf X n
private abbrev readout {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    (B : Opens (schemeComplexPoints X)) (n : ℕ) :=
  (SheafSections.holomorphicSheafSectionIso (E X) (schemeComplexPoints X) B n).hom

variable {D D' : Scheme.{0}} (i : D ⟶ Y.left) (i' : D' ⟶ Z.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hI' : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i'))
  (h : ∀ x : D, i x ∉ j.left.opensRange) (h' : ∀ x : D', i' x ∉ j'.left.opensRange)

private abbrev r := regularToCartierLogModule Y i
private abbrev r' := regularToCartierLogModule Z i'
private abbrev L {T : Over complexBase} [IsIntegral T.left] [Smooth T.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification T

variable (n : ℕ) (a : (Scheme.Modules.restrictFunctor f.left).obj (cartierLogModule Y i n hI)
  ≅ cartierLogModule Z i' n hI')
  (ha : (Scheme.Modules.restrictFunctor f.left).map (r i n hI) ≫ a.hom =
    (Exterior.OpenSheaf.exteriorOpenSheafIso f n).hom ≫ r' i' n hI')

include ha in
theorem analyticComplementChartOrdinarySectionMap_cartier_comm
    (B : Opens (TS Z))
    (s : (analyticCartierLogAdditiveTerm i hI n).presheaf.obj (op (B₀ f B))) :
    let V := B₀ f B
    let k := analyticComplementChartOrdinarySectionMap j j' f u hcomm B n
    let m := (analyticCartierLogOrdinaryTermMap j i hI h n).hom.app (op V)
    let m' := (analyticCartierLogOrdinaryTermMap j' i' hI' h' n).hom.app (op B)
    let t := analyticCartierOpenChartSectionEquiv f i i' hI hI' n a B s
    k (m s) = m' t := by
  intro V k m m' t
  let w := (analyticCartierLogComplementMap j i n hI h).val.app (op V) s
  let w' := (analyticCartierLogComplementMap j' i' n hI' h').val.app (op B) t
  let y := readout (preimageOpen j V) n
  let y' := readout (preimageOpen j' B) n
  let z := (analyticCartierChartComparisonRaw j j' f u hcomm n).val.app (op V) w
  let e := ((J j').obj (Ω W n)).val.map (eqToHom (congrArg op (preimage_openImage f B)))
  have h₁ : m s = y w := analyticCartierLogOrdinaryTermMap_apply j i hI h V n s
  have h₂ : k (y w) = y' (e z) := analyticComplementChartOrdinarySectionMap_readout j j' f u hcomm B n w
  have h₃ : e z = w' := analyticCartierChartComparisonRaw_apply j j' f u hcomm i i' n hI hI' h h' a ha B s
  have h₄ : m' t = y' w' := analyticCartierLogOrdinaryTermMap_apply j' i' hI' h' B n t
  exact (congrArg k h₁).trans (h₂.trans ((congrArg y' h₃).trans h₄.symm))

#print axioms analyticComplementChartOrdinarySectionMap_cartier_comm

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
