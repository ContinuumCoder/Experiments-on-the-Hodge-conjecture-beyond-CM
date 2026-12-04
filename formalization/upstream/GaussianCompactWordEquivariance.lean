import MumfordUpstream.GaussianNativeAffineProjections
import MumfordUpstream.GaussianWordOpenRestriction

/-! The compact product action induces the rotations used in the
Gaussian quotient on the actual branch-free open. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory
open Mumford.Betti Mumford.Cubic Mumford.AbelianProducts Mumford.QuaternionHodgeStructure
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassPointQuotient
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

private abbrev C (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (compactPeriodVariety .gaussian p hp) gaussianEllipticFactor

private theorem compactCharacterFactorPoint_transport (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (χ : affineComplexPoints (OrderedAffineRing p))
    {i j : Fin 5} (h : i = j) {W : Variety} (e : C p hp i = W) :
    gaussianCompactCharacterFactorPoint p hp χ i ≫
      eqToHom (congrArg (fun X : Variety => X.toOver) e) =
    gaussianCompactCharacterFactorPoint p hp χ j ≫
      eqToHom (congrArg (fun X : Variety => X.toOver) ((congrArg (C p hp) h).symm.trans e)) := by
  subst j
  rfl

private theorem orderedPointOfCharacter_rotation (p : IncidenceIndex → ℂ) (g : OrderedRotations)
    (χ χ' : affineComplexPoints (OrderedAffineRing p))
    (hχ : gaussianRotation p g (affineSchemePointEquiv _ χ) = affineSchemePointEquiv _ χ') :
    orderedPointOfCharacter p χ' = rotatedPoint (orderedPointOfCharacter p χ) g.1 g.2 := by
  have hchart (a : affineComplexPoints (OrderedAffineRing p)) :
      gaussianOrderedTopChart p (affineSchemePointEquiv _ a) = orderedPointOfCharacter p a := by
    unfold gaussianOrderedTopChart
    change orderedCharacterHomeomorph p ((affineSchemePointHomeomorph (OrderedAffineRing p)).symm
      (affineSchemePointHomeomorph (OrderedAffineRing p) a)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have he := congrArg (gaussianOrderedTopChart p) hχ
  unfold gaussianRotation at he
  change (gaussianOrderedTopChart p) ((gaussianOrderedTopChart p).symm
      (rotatedPoint (gaussianOrderedTopChart p (affineSchemePointEquiv _ χ)) g.1 g.2)) =
      gaussianOrderedTopChart p (affineSchemePointEquiv _ χ') at he
  rw [Homeomorph.apply_symm_apply, hchart, hchart] at he
  exact he.symm

private theorem cyclicCharacterProjection_of_rotation (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (χ χ' : affineComplexPoints (OrderedAffineRing p))
    (d : ∀ i, End (gaussianEllipticFactor i).toOver) (r : Fin 4 → ℕ) (a b : Fin 3)
    (e : C p hp (a.castAdd 2) = C p hp (b.castAdd 2))
    (h : let z := positivePrimitiveDeckRoot .gaussian ^ r b.castSucc
         let hz : z ^ Mumford.CyclicPeriodField.CoverType.gaussian.coverDegree = 1 := by
           rw [pow_right_comm, (positivePrimitiveDeckRoot_isPrimitive .gaussian).pow_eq_one, one_pow]
         affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p a)) ≫
           compactPeriodUnbranchedOpenOver .gaussian p hp ≫ (compactPeriodDeckOver .gaussian p hp z hz).hom =
         affineSchemePointEquiv _ (χ'.comp (orderedCurveAffineInclusion p b)) ≫
           compactPeriodUnbranchedOpenOver .gaussian p hp) :
    ((gaussianCompactCharacterFactorPoint p hp χ (a.castAdd 2)) ≫
      eqToHom (congrArg (fun X : Variety => X.toOver) e)) ≫
      matchingRotationMaps p hp d r (b.castAdd 2) =
      gaussianCompactCharacterFactorPoint p hp χ' (b.castAdd 2) := by
  fin_cases a <;> fin_cases b <;>
    change (_ ≫ eqToHom rfl) ≫ _ = _ <;>
    rw [eqToHom_refl, Category.comp_id] <;>
    exact (Category.assoc _ _ _).trans h

theorem gaussianCompactWordAction_compatible (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hChart : (ellipticChartInclusion false).left ≫ t.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫
        (ellipticChartInclusion false).left)
    (s : compactCurve .E_g ≅ compactCurve .E_g)
    (hs : s.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
    (hGeneric : compactAuxiliaryGenericPoint .E_g ≫ s.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫
        compactAuxiliaryGenericPoint .E_g) (g : OrderedRotations) (x : gaussianOrderedTop p) :
    let d := gaussianEllipticMatchingActions t ht s hs
    schemeComplexPoints.map (gaussianCompactBettiOpen p hp) (gaussianRotation p g x) =
      schemeComplexPoints.map (gaussianCompactWordAction p hp d g)
        (schemeComplexPoints.map (gaussianCompactBettiOpen p hp) x) := by
  intro d
  obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv (OrderedAffineRing p)).surjective x
  obtain ⟨χ',hχ⟩ := (affineSchemePointEquiv (OrderedAffineRing p)).surjective
    (gaussianRotation p g (affineSchemePointEquiv _ χ))
  have hpoint := orderedPointOfCharacter_rotation p g χ χ' hχ.symm
  rw [← gaussianNativeAffineOpen_eq_compactBettiOpen, ← hχ]
  symm
  change (affineSchemePointEquiv _ χ ≫ gaussianNativeAffineOpen p hp) ≫ gaussianCompactWordAction p hp d g =
    affineSchemePointEquiv _ χ' ≫ gaussianNativeAffineOpen p hp
  apply curveProduct_hom_ext (C p hp)
  intro i
  simp only [Category.assoc]
  erw [gaussianCompactWordAction_projection p hp d g i]
  erw [gaussianNativeAffineOpen_character_projection_assoc p hp χ (auxiliaryCubePermutation g.1 i)]
  erw [gaussianNativeAffineOpen_character_projection p hp χ' i]
  refine Fin.addCases (m := 3) (n := 2) ?_ ?_ i
  · intro j
    change _ = gaussianCompactCharacterFactorPoint p hp χ' (j.castAdd 2)
    rw [← Category.assoc, compactCharacterFactorPoint_transport p hp χ
      (auxiliaryCubePermutation_castAdd g.1 j)
      (auxiliaryCurvePermutation_preserves_factor (compactPeriodVariety .gaussian p hp)
        gaussianEllipticFactor g.1 (j.castAdd 2))]
    have he : C p hp ((g.1 j).castAdd 2) = C p hp (j.castAdd 2) :=
      (congrArg (C p hp) (auxiliaryCubePermutation_castAdd g.1 j)).symm.trans
        (auxiliaryCurvePermutation_preserves_factor (compactPeriodVariety .gaussian p hp)
          gaussianEllipticFactor g.1 (j.castAdd 2))
    exact cyclicCharacterProjection_of_rotation p hp χ χ' d (fun i => (g.2 i).val)
      (g.1 j) j he (orderedAffineCharacter_cyclic_matchingRotation p χ hp χ' g hpoint j)
  · intro j
    rw [← Category.assoc, compactCharacterFactorPoint_transport p hp χ
      (auxiliaryCubePermutation_natAdd g.1 j)
      (auxiliaryCurvePermutation_preserves_factor (compactPeriodVariety .gaussian p hp)
        gaussianEllipticFactor g.1 (Fin.natAdd 3 j))]
    fin_cases j
    · change (_ ≫ eqToHom rfl) ≫ _ = _
      rw [eqToHom_refl, Category.comp_id]
      exact (Category.assoc _ _ _).trans
        (orderedAffineCharacter_elliptic_matchingRotation p χ χ' g hpoint t ht hChart)
    · change (_ ≫ eqToHom rfl) ≫ _ = _
      rw [eqToHom_refl, Category.comp_id]
      exact (Category.assoc _ _ _).trans
        (orderedAffineCharacter_quartic_matchingRotation p χ χ' g hpoint s hs hGeneric)

#print axioms gaussianCompactWordAction_compatible

end
end MumfordUpstream.GaussianAuxiliaryCurves
