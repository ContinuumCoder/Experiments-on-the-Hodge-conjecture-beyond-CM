import MumfordUpstream.CartierRelaxedPoleModules
import MumfordUpstream.CubicWitnessExceptionalLogDirectImages
import MumfordUpstream.CubicNewtonRelaxedFlatVanishing
import MumfordUpstream.CubicWitnessStrictCartier

/-! The relaxed fourth-form sheaf on the compact modification, and its
coefficient comparison over the two pointed étale charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open AlgebraicExteriorModuleSheaf CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.AffineCoverDirectImageComparison MumfordUpstream.HigherDirectImageFaithfullyFlatLocal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev m := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := (m h₀ h₁ hA hdet D hD).globalModel
private abbrev π := (m h₀ h₁ hA hdet D hD).toBase
private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev N : Over complexBase := Over.mk (witnessNewtonToAmbient ≫
  Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))
private abbrev Gₙ (j : Fin 2) := newtonStrictIdeal (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)

variable (hForm : ∀ j, ∃ κ δ : ℂ, ∃ f : NewtonAxis → Polynomial ℂ, ∃ G : MvPolynomial NewtonVariable ℂ,
  κ ≠ 0 ∧ QuarticFaceTests δ f ∧ (∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i) ∧
  witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)

def witnessRelaxedSimpleFour : (X h₀ h₁ hA hdet D hD).Modules :=
  cartierRelaxedPoleModule (Y h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD)
    (J h₀ h₁ hA hdet D hD).ker (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) 4

def newtonRelaxedSimpleFour (F : MvPolynomial NewtonVariable ℂ) : witnessNewtonScheme.Modules :=
  cartierRelaxedPoleModule N newtonExceptionalIdeal (newtonStrictIdeal F) newtonExceptionalIdeal_isInvertible 4

private abbrev S (j : Fin 2) := newtonRelaxedSimpleFour (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)
private abbrev L := witnessRelaxedSimpleFour h₀ h₁ hA hdet D hD

include hForm in
private theorem witnessStrictIdeal_cartier :
    Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (J h₀ h₁ hA hdet D hD).ker.subschemeι := by
  intro x
  obtain ⟨U,hU,g,hg,hJ⟩ := witnessStrictIdeal_locallyRegularPrincipal h₀ h₁ hA hdet D hD hForm x
  refine ⟨U,hU,g,hg,?_⟩
  rw [← Scheme.Hom.ker_apply,Scheme.IdealSheafData.ker_subschemeι]
  exact hJ

include hForm in
theorem witnessRelaxedSimpleFour_isQuasicoherent : (L h₀ h₁ hA hdet D hD).IsQuasicoherent := by
  let X₀ := Y h₀ h₁ hA hdet D hD
  let E₀ := E h₀ h₁ hA hdet D hD
  let I₀ := (J h₀ h₁ hA hdet D hD).ker
  let : Smooth X₀.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  have hI := cartierIdealModule_isInvertible I₀.subschemeι
    (witnessStrictIdeal_cartier h₀ h₁ hA hdet D hD hForm)
  exact cartierRelaxedPoleModule_isQuasicoherent X₀ E₀ I₀
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) hI 4

include hForm in
theorem witnessRelaxedSimpleFour_comparisonCharts (j : Fin 2) :
    ∃ c : ComparisonChart (π := π h₀ h₁ hA hdet D hD) (π' := witnessNewtonToAmbient)
        (L h₀ h₁ hA hdet D hD) (S h₀ h₁ hA hdet D j),
      witnessFiniteAffineEmbedding (witnessFinitePoint j) ∈ c.imageOpen := by
  obtain ⟨c⟩ := exists_pointedNewtonChart h₀ h₁ hA hdet D hD j
  let A := Y h₀ h₁ hA hdet D hD
  have hBase : c.a ≫ A.hom = c.b ≫ N.hom := by
    change c.a ≫ (π h₀ h₁ hA hdet D hD ≫ cubicAmbientToComplex) = _
    rw [← Category.assoc, c.left.w, Category.assoc, c.base_agrees,
      ← Category.assoc, ← c.right.w, Category.assoc]
    rfl
  let T : Over complexBase := Over.mk (c.a ≫ A.hom)
  let α : T ⟶ A := Over.homMk c.a rfl
  let β : T ⟶ N := Over.homMk c.b hBase.symm
  let : Etale c.g := c.g_etale
  let : Etale c.f := c.f_etale
  let : Etale c.a := MorphismProperty.of_isPullback c.left.flip c.g_etale
  let : Etale α.left := inferInstanceAs (Etale c.a)
  let : Etale β.left := MorphismProperty.of_isPullback c.right.flip c.f_etale
  let : Smooth A.hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : Smooth N.hom := witnessNewtonStructure_smooth
  let : Smooth T.hom := inferInstanceAs (Smooth (c.a ≫ A.hom))
  have hG : Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals (Gₙ h₀ h₁ hA hdet D j).subschemeι := by
    obtain ⟨κ,δ,F,G,hκ,ht,hG,hF⟩ := hForm j
    change Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals
      (newtonStrictIdeal (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)).subschemeι
    rw [hF]
    exact newtonStrictIdeal_cartier κ δ F hκ ht G hG
  obtain ⟨e⟩ := cartierRelaxedPoleModules_sameEtaleDivisors α β (E h₀ h₁ hA hdet D hD)
    (J h₀ h₁ hA hdet D hD).ker newtonExceptionalIdeal (Gₙ h₀ h₁ hA hdet D j)
    (witnessCompactExceptionalHasRegularPrincipalImageIdeals h₀ h₁ hA hdet D hD)
    newtonExceptionalHasRegularPrincipalImageIdeals
    (witnessStrictIdeal_cartier h₀ h₁ hA hdet D hD hForm) hG
    (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) newtonExceptionalIdeal_isInvertible
    c.boundary_agrees (c.strict_agrees (hForm j)) 4
  exact ⟨⟨c.T,c.Y,c.g,c.f,c.a,c.b,c.p,c.affine,inferInstance,inferInstance,c.g.isOpenMap,
    c.left,c.right,e⟩,c.contains_center⟩

#print axioms witnessRelaxedSimpleFour_isQuasicoherent
#print axioms witnessRelaxedSimpleFour_comparisonCharts

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
