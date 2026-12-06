import MumfordUpstream.AnalyticComplementCartierSections
import MumfordUpstream.HolomorphicSectionDifferentialReadout

/-! The inherited analytic Cartier differential becomes the native
holomorphic derivative on the literal principal chart complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

variable {Y V Z W : Over complexBase}
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral V.left] [Smooth V.hom]
  [IsIntegral Z.left] [Smooth Z.hom] [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  [IsOpenImmersion u.left] (hcomm : u ≫ j = j' ≫ f)

private abbrev T (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev G (B : Opens (T Z)) := (openImageFunctor f).obj B
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev O := @analyticOpenHolomorphicCochains
private abbrev k (B : Opens (T Z)) (n : ℕ) :=
  analyticComplementChartOrdinarySectionMap j j' f u hcomm B n

variable {D D' : Scheme.{0}} (i : D ⟶ Y.left) (i' : D' ⟶ Z.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hI' : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i'))
  (h : ∀ x : D, i x ∉ j.left.opensRange) (h' : ∀ x : D', i' x ∉ j'.left.opensRange)

private abbrev L := analyticCartierLogAdditiveTerm i hI
private abbrev L' := analyticCartierLogAdditiveTerm i' hI'
private abbrev m := analyticCartierLogOrdinaryTermMap j i hI h
private abbrev m' := analyticCartierLogOrdinaryTermMap j' i' hI' h'

variable (a : ∀ n, (Scheme.Modules.restrictFunctor f.left).obj (cartierLogModule Y i n hI) ≅
  cartierLogModule Z i' n hI')
  (ha : ∀ n, (Scheme.Modules.restrictFunctor f.left).map (regularToCartierLogModule Y i n hI) ≫ (a n).hom =
    (Exterior.OpenSheaf.exteriorOpenSheafIso f n).hom ≫ regularToCartierLogModule Z i' n hI')

private abbrev s (B : Opens (T Z)) (n : ℕ) :=
  analyticCartierOpenChartSectionEquiv f i i' hI hI' n (a n) B
private abbrev r (B : Opens (T Z)) (n : ℕ) :=
  SheafSections.holomorphicSheafSectionIso (E W) (schemeComplexPoints W) (preimageOpen j' B) n
private abbrev mForm (B : Opens (T Z)) (n : ℕ) (z : (L' i' hI' n).presheaf.obj (op B)) :
    DeRhamComplex.forms (E W) (preimageOpen j' B) n :=
  (analyticCartierLogComplementMap j' i' n hI' h').val.app (op B) z

include ha u hcomm in
theorem analyticCartierDerivativeOnChart (B : Opens (T Z)) (n : ℕ)
    (x : (L i hI n).presheaf.obj (op (G f B))) (y : (L i hI (n+1)).presheaf.obj (op (G f B)))
    (hd : (m j i hI h (n+1)).hom.app (op (G f B)) y =
      ((O j).d n (n+1)).hom.app (op (G f B)) ((m j i hI h n).hom.app (op (G f B)) x)) :
    mForm j' i' hI' h' B (n+1) (s f i i' hI hI' a B (n+1) y) =
      DeRhamComplex.differential (E W) (preimageOpen j' B) n
        (mForm j' i' hI' h' B n (s f i i' hI hI' a B n x)) := by
  let k₀ := k j j' f u hcomm B n
  let k₁ := k j j' f u hcomm B (n+1)
  let d₀ := ((O j).d n (n+1)).hom.app (op (G f B))
  let d₁ := ((O j').d n (n+1)).hom.app (op B)
  let m₀ := (m j i hI h n).hom.app (op (G f B))
  let m₁ := (m j i hI h (n+1)).hom.app (op (G f B))
  let m₀' := (m' j' i' hI' h' n).hom.app (op B)
  let m₁' := (m' j' i' hI' h' (n+1)).hom.app (op B)
  let z := s f i i' hI hI' a B n x
  let w := s f i i' hI hI' a B (n+1) y
  let p := mForm j' i' hI' h' B n z
  let q := mForm j' i' hI' h' B (n+1) w
  have h₀ : k₀ (m₀ x) = m₀' z :=
    analyticComplementChartOrdinarySectionMap_cartier_comm j j' f u hcomm i i' hI hI' h h' n (a n) (ha n) B x
  have h₁ : k₁ (m₁ y) = m₁' w :=
    analyticComplementChartOrdinarySectionMap_cartier_comm j j' f u hcomm i i' hI hI' h h' (n+1) (a (n+1)) (ha (n+1)) B y
  have hk : k₁ (d₀ (m₀ x)) = d₁ (k₀ (m₀ x)) :=
    analyticComplementChartOrdinarySectionMap_d j j' f u hcomm B n (m₀ x)
  have hr₀ : m₀' z = (r j' B n).hom p :=
    analyticCartierLogOrdinaryTermMap_apply j' i' hI' h' B n z
  have hr₁ : m₁' w = (r j' B (n+1)).hom q :=
    analyticCartierLogOrdinaryTermMap_apply j' i' hI' h' B (n+1) w
  apply (ConcreteCategory.bijective_of_isIso (r j' B (n+1)).hom).injective
  change (r j' B (n+1)).hom q =
    (r j' B (n+1)).hom (DeRhamComplex.differential (E W) (preimageOpen j' B) n p)
  exact hr₁.symm.trans (h₁.symm.trans ((congrArg k₁ hd).trans
    (hk.trans ((congrArg d₁ (h₀.trans hr₀)).trans (analyticOpenHolomorphicCochains_d_readout j' B n p)))))

#print axioms analyticCartierDerivativeOnChart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
