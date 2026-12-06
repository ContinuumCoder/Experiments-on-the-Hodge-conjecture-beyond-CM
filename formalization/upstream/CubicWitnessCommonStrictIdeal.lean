import MumfordUpstream.CubicNewtonStrictIdeal
import MumfordUpstream.IdealSheafEqualityOpenCover

/-! Agreement of the scheme ideals of the strict divisors on the common
étale modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD

theorem witnessStrictNewton_comap_eq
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
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (hForm : witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j = normalizedLocalPolynomial κ δ f + G) :
    (J h₀ h₁ hA hdet D hD).ker.comap a =
      (newtonStrictIdeal (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)).comap b := by
  apply idealSheaf_eq_of_pointed_open_checks
  intro x
  obtain ⟨k,S,e,v,hOpen,hx,_,he,hStrict⟩ :=
    witnessStrictNewtonLocal h₀ h₁ hA hdet D hD j d π a b hIdeal ha hb κ δ f hκ ht G hG hForm x
  refine ⟨Spec S,e,hOpen,hx,?_⟩
  let F := witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j
  have hNewton : (newtonStrictIdeal F).comap (witnessNewtonPolynomialChart k) =
      (hypersurfaceInAmbient (strictPolynomial k F)).ker := by
    change F = _ at hForm
    rw [hForm]
    exact newtonStrictIdeal_comap_chart κ δ f hκ ht G hG k
  calc
    ((J h₀ h₁ hA hdet D hD).ker.comap a).comap e =
        (J h₀ h₁ hA hdet D hD).ker.comap (e ≫ a) := by rw [Scheme.IdealSheafData.comap_comp]
    _ = (hypersurfaceInAmbient (strictPolynomial k F)).ker.comap (Spec.map v) := hStrict
    _ = ((newtonStrictIdeal F).comap (witnessNewtonPolynomialChart k)).comap (Spec.map v) := by rw [hNewton]
    _ = ((newtonStrictIdeal F).comap b).comap e := by
      rw [← Scheme.IdealSheafData.comap_comp, ← he, Scheme.IdealSheafData.comap_comp]

#print axioms witnessStrictNewton_comap_eq

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
