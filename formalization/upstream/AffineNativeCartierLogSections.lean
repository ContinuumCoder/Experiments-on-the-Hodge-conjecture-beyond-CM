import MumfordUpstream.AffineNativeCartierLogCochain

/-! On arbitrarily small adapted neighborhoods the same sections are
injective in ordinary forms and preserved by the exterior derivative. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (hypersurfaceRing g)] [Algebra.Smooth ℂ (hypersurfaceRing g)]

private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev D := affineDivisorSchemeInclusion A g
private abbrev J := affinePrincipalComplementInclusion A g
private abbrev V := affinePrincipalComplementOver A g

variable [IsIntegral (V A g).left] [Smooth (V A g).hom] [IsOpenImmersion (J A g).left]
  [Module.Free A Ω[A⁄ℂ]] {ι : Type} [Fintype ι] [LinearOrder ι]
  (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (hg : IsRegular g) (hNormal : KaehlerDifferential.D ℂ A g = b i)

local instance chartSectionsAmbientIsIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (Y A).left)

local instance chartSectionsAmbientSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (Y A).hom)

local instance chartSectionsDivisorIsIntegral : IsIntegral (affineOver (hypersurfaceRing g)).left :=
  inferInstanceAs (IsIntegral (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).left)

local instance chartSectionsDivisorSmooth : Smooth (affineOver (hypersurfaceRing g)).hom :=
  inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).hom)

private abbrev I := affineDivisorSchemeInclusion_invertible A g hg
private abbrev hCompl : ∀ x, D A g x ∉ (J A g).left.opensRange := affinePrincipalComplement_divisor_disjoint A g
private abbrev L := analyticCartierLogAdditiveTerm (Y := Y A) (D A g) (I A g hg)
private abbrev K := analyticOpenHolomorphicCochains (J A g)
private abbrev m := analyticCartierLogOrdinaryTermMap (J A g) (D A g) (I A g hg) (hCompl A g)

include hNormal in
theorem exists_affineNativeCartierLogSectionNeighborhood
    (O : Opens (schemeComplexPoints (Y A))) (x : schemeComplexPoints (Y A)) (hx : x ∈ O) :
    ∃ W : Opens (schemeComplexPoints (Y A)), x ∈ W ∧ W ≤ O ∧
      (∀ n, Function.Injective ((m A g hg n).hom.app (op W))) ∧
      (∀ (n : ℕ) (a : (L A g hg n).presheaf.obj (op W)),
        ∃ a' : (L A g hg (n+1)).presheaf.obj (op W),
          (m A g hg (n+1)).hom.app (op W) a' =
            ((K A g).d n (n+1)).hom.app (op W) ((m A g hg n).hom.app (op W) a)) := by
  obtain ⟨d,Q,hxQ,hQO,hE,hC,hQ,hQ',hDim⟩ := exists_affinePrincipalNormalChart_in A g b i hNormal O x hx
  let W : Opens (schemeComplexPoints (Y A)) := ⟨Q.source,Q.open_source⟩
  refine ⟨W,hxQ,hQO,?_ ,?_⟩
  · intro n a a' h
    rw [analyticCartierLogOrdinaryTermMap_apply, analyticCartierLogOrdinaryTermMap_apply] at h
    have he := (ConcreteCategory.bijective_of_isIso
      (SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel (V A g))
        (schemeComplexPoints (V A g)) (preimageOpen (J A g) W) n).hom).1 h
    exact affineNativeChartLog_sections_injective A g (J A g) Q hQ hQ' hC hE b i n hg hNormal
      (hCompl A g) he
  · intro n a
    obtain ⟨a',ha⟩ := affineNativeChartLog_differential_mem_range A g (J A g) Q hQ hQ' hC hE hDim
      b i n hg hNormal (hCompl A g) a
    refine ⟨a',?_⟩
    rw [analyticCartierLogOrdinaryTermMap_apply, analyticCartierLogOrdinaryTermMap_apply,
      analyticOpenHolomorphicCochains_d_apply]
    exact congrArg _ ha

#print axioms exists_affineNativeCartierLogSectionNeighborhood

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
