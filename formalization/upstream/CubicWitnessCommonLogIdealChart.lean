import MumfordUpstream.CubicWitnessStrictNewtonLocal
import MumfordUpstream.CubicWitnessNewtonBoundaryChart
import MumfordUpstream.CubicWitnessLogIdealCoordinates

/-! The compact strict divisor, reduced exceptional divisor, and the
boundary on the strict divisor have simultaneous equations on an actual
common étale chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev P := MvPolynomial (Fin 5) ℂ

theorem witnessStrictNewtonLocal_logIdeals
    (j : Fin 2) (d : NewtonAmbientRing) {Y : Scheme.{0}}
    (π : Y ⟶ Spec (.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)))
    (a : Y ⟶ (M h₀ h₁ hA hdet D hD).globalModel) (b : Y ⟶ witnessNewtonScheme)
    [Etale a] [Etale b]
    (hIdeal : (witnessAffineCenterUnion h₀ h₁ hA hdet D).map (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d) =
      ampleMonomialIdeal.map (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d))
    (ha : a ≫ (M h₀ h₁ hA hdet D hD).toBase =
      π ≫ (Spec.map (CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)) ≫
        witnessFiniteAffineEmbedding))
    (hb : b ≫ witnessNewtonToAmbient =
      π ≫ Spec.map (CommRingCat.ofHom (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d)))
    (hE : (E h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b)
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (hForm : witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G)
    (w : Y) :
    ∃ (k : Fin 29) (S : CommRingCat.{0}) (e : Spec S ⟶ Y) (v : CommRingCat.of P ⟶ S),
      IsOpenImmersion e ∧ w ∈ Set.range e ∧ Etale (Spec.map v) ∧
      e ≫ b = Spec.map v ≫ witnessNewtonPolynomialChart k ∧
      let g := v.hom (strictPolynomial k (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j))
      let t := v.hom (chartExceptionalEquation k)
      (J h₀ h₁ hA hdet D hD).ker.comap (e ≫ a) = (hypersurfaceInAmbient g).ker ∧
      (E h₀ h₁ hA hdet D hD).comap (e ≫ a) = (hypersurfaceInAmbient t).ker ∧
      (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).comap (e ≫ a) = (hypersurfaceInAmbient (g*t)).ker ∧
      ∃ z : Spec (.of (hypersurfaceRing g)) ⟶ witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD,
        Etale z ∧ IsPullback (hypersurfaceInAmbient g) z (e ≫ a) (J h₀ h₁ hA hdet D hD) ∧
        (witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD).comap z =
          (hypersurfaceInAmbient (algebraMap S (hypersurfaceRing g) t)).ker := by
  obtain ⟨k,S,e,v,hOpen,hContains,hEt,hChart,hStrict⟩ := witnessStrictNewtonLocal h₀ h₁ hA hdet D hD
    j d π a b hIdeal ha hb κ δ f hκ ht G hG hForm w
  let : IsOpenImmersion e := hOpen
  let : Etale (e ≫ a) := inferInstance
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let F := witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j
  let g := v.hom (strictPolynomial k F)
  let t := v.hom (chartExceptionalEquation k)
  have hStrictAmbient : (J h₀ h₁ hA hdet D hD).ker.comap (e ≫ a) = (hypersurfaceInAmbient g).ker := by
    rw [hStrict]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {strictPolynomial k F})))).ker.comap
      (Spec.map (CommRingCat.ofHom (algebraMap P S))) = _
    rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
    rfl
  have h₂ := compactExceptionalIdeal_commonPolynomialChart h₀ h₁ hA hdet D hD a b hE k e v hChart
  rcases witnessCompactLogIdeals_affine h₀ h₁ hA hdet D hD (e ≫ a) g t hStrictAmbient h₂ with ⟨hCross,hBoundary⟩
  exact ⟨k,S,e,v,hOpen,hContains,hEt,hChart,hStrictAmbient,h₂,hCross,hBoundary⟩

#print axioms witnessStrictNewtonLocal_logIdeals

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
