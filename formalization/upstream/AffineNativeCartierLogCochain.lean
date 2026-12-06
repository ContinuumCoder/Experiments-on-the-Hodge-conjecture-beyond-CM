import MumfordUpstream.AffineNativeChartLogDifferential
import MumfordUpstream.AffineNativeChartLogInjective
import MumfordUpstream.AffinePrincipalNormalChartBasis
import MumfordUpstream.AnalyticCartierCochainSections
import MumfordUpstream.AnalyticCartierDerivedOpen

/-! The actual analytified Cartier log sheaves on an adapted affine
pair form a subcomplex of native holomorphic forms on its complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AffineNativeForms
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
set_option maxRecDepth 16000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (hypersurfaceRing g)] [Algebra.Smooth ℂ (hypersurfaceRing g)]

private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev D := affineDivisorSchemeInclusion A g
private abbrev J := affinePrincipalComplementInclusion A g
private abbrev V := affinePrincipalComplementOver A g

variable [IsIntegral (V A g).left] [Smooth (V A g).hom] [IsOpenImmersion (J A g).left]

local instance ambientAffineIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (Y A).left)

local instance ambientAffineSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (Y A).hom)

local instance divisorAffineIntegral : IsIntegral (affineOver (hypersurfaceRing g)).left :=
  inferInstanceAs (IsIntegral (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).left)

local instance divisorAffineSmooth : Smooth (affineOver (hypersurfaceRing g)).hom :=
  inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)).hom)

variable [Module.Free A Ω[A⁄ℂ]] {ι : Type} [Fintype ι] [LinearOrder ι]
  (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (hg : IsRegular g) (hNormal : KaehlerDifferential.D ℂ A g = b i)

private abbrev C := AddCommGrpCat.{0}
private abbrev T := schemeComplexPointsFunctor.obj (Y A)
private abbrev I := affineDivisorSchemeInclusion_invertible A g hg
private abbrev hCompl : ∀ x, D A g x ∉ (J A g).left.opensRange := affinePrincipalComplement_divisor_disjoint A g
private abbrev F (q : ℕ) : (T A).Sheaf C :=
  analyticCartierLogAdditiveTerm (Y := Y A) (D A g) (I A g hg) q
private abbrev K := analyticOpenHolomorphicCochains (J A g)
private abbrev m (q : ℕ) := analyticCartierLogOrdinaryTermMap (J A g) (D A g) (I A g hg) (hCompl A g) q
private abbrev stalk (x : T A) := TopCat.Sheaf.forget C (T A) ⋙ TopCat.Presheaf.stalkFunctor C x

private theorem component_eq_of_restriction {F G : (T A).Sheaf C} (f : F ⟶ G)
    {S W : Opens (T A)} (h : W ≤ S) (a a' : F.presheaf.obj (op S))
    (ha : f.hom.app (op S) a = f.hom.app (op S) a') :
    f.hom.app (op W) (F.presheaf.map (homOfLE h).op a) =
      f.hom.app (op W) (F.presheaf.map (homOfLE h).op a') := by
  let k := (homOfLE h).op
  have hn := f.hom.naturality k
  exact (ConcreteCategory.congr_hom hn a).trans
    ((congrArg (G.presheaf.map k) ha).trans (ConcreteCategory.congr_hom hn a').symm)

include hNormal in
theorem affineNativeCartierLogOrdinaryTermMap_mono (q : ℕ) : Mono (m A g hg q) := by
  let S := F A g hg q
  let f := m A g hg q
  apply (TopCat.Sheaf.forget C (T A)).mono_of_mono_map
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro O
  apply ConcreteCategory.mono_of_injective
  intro a a' ha
  apply TopCat.Presheaf.section_ext S O.unop
  intro x hx
  obtain ⟨d,Q,hxQ,hQV,hE,hC,hQ,hQ',_⟩ := exists_affinePrincipalNormalChart_in A g b i hNormal O.unop x hx
  let W : Opens (T A) := ⟨Q.source,Q.open_source⟩
  let k : W ≤ O.unop := hQV
  have hEq := component_eq_of_restriction A f k a a' ha
  rw [analyticCartierLogOrdinaryTermMap_apply,analyticCartierLogOrdinaryTermMap_apply] at hEq
  have hApp := (ConcreteCategory.bijective_of_isIso
    (SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel (V A g))
      (schemeComplexPoints (V A g)) (preimageOpen (J A g) W) q).hom).1 hEq
  have hRes := affineNativeChartLog_sections_injective A g (J A g) Q hQ hQ' hC hE b i q hg hNormal (hCompl A g) hApp
  calc
    _ = S.presheaf.germ W x hxQ (S.presheaf.map (homOfLE k).op a) := by rw [TopCat.Presheaf.germ_res_apply]
    _ = S.presheaf.germ W x hxQ (S.presheaf.map (homOfLE k).op a') :=
      congrArg (S.presheaf.germ W x hxQ) hRes
    _ = _ := by rw [TopCat.Presheaf.germ_res_apply]

include hNormal in
theorem affineNativeCartierLog_differential_on_stalk (q : ℕ) (x : T A)
    (a : (stalk A x).obj (F A g hg q)) :
    ∃ a' : (stalk A x).obj (F A g hg (q+1)),
      (stalk A x).map (m A g hg (q+1)) a' =
        (stalk A x).map (m A g hg q ≫ (K A g).d q (q+1)) a := by
  let S := F A g hg q
  let S' := F A g hg (q+1)
  obtain ⟨O,hx,u,rfl⟩ := S.presheaf.exists_germ_eq a
  obtain ⟨d,Q,hxQ,hQO,hE,hC,hQ,hQ',hDim⟩ := exists_affinePrincipalNormalChart_in A g b i hNormal O x hx
  let W : Opens (T A) := ⟨Q.source,Q.open_source⟩
  let k : W ≤ O := hQO
  let u₀ := S.presheaf.map (homOfLE k).op u
  have hgerm : S.presheaf.germ W x hxQ u₀ = S.presheaf.germ O x hx u := by
    exact TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE k) x hxQ u
  obtain ⟨u',hu'⟩ := affineNativeChartLog_differential_mem_range A g (J A g) Q hQ hQ' hC hE hDim
    b i q hg hNormal (hCompl A g) u₀
  refine ⟨S'.presheaf.germ W x hxQ u',?_⟩
  rw [← hgerm]
  have h₁ := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxQ (m A g hg (q+1)).hom u'
  have h₂ := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxQ
    (m A g hg q ≫ (K A g).d q (q+1)).hom u₀
  have hs : (m A g hg (q+1)).hom.app (op W) u' =
      ((K A g).d q (q+1)).hom.app (op W) ((m A g hg q).hom.app (op W) u₀) := by
    rw [analyticCartierLogOrdinaryTermMap_apply,analyticCartierLogOrdinaryTermMap_apply,
      analyticOpenHolomorphicCochains_d_apply]
    exact congrArg _ hu'
  exact h₁.trans ((congrArg (((K A g).X (q+1)).presheaf.germ W x hxQ) hs).trans h₂.symm)

/-- The analytified Cartier terms, with their actual exterior
differential and canonical realization into the complement. -/
def affineNativeAnalyticCartierLogComplex : CochainComplex ((T A).Sheaf C) ℕ := by
  let : ∀ q, Mono (m A g hg q) := affineNativeCartierLogOrdinaryTermMap_mono A g b i hg hNormal
  exact analyticCartierLogCochain (J A g) (D A g) (I A g hg) (hCompl A g)
    (affineNativeCartierLog_differential_on_stalk A g b i hg hNormal)

#print axioms affineNativeCartierLogOrdinaryTermMap_mono
#print axioms affineNativeCartierLog_differential_on_stalk
#print axioms affineNativeAnalyticCartierLogComplex

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
