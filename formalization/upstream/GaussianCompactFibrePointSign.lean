import MumfordUpstream.GaussianFixedFibreSign
import MumfordUpstream.GaussianMarkedCubicRegular

/-! At the original Gaussian fibre, the actual marked open of the
fixed compact cubic carries the same covering sign. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.GaussianCubicInfinityChart
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0)
    (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0) (r : RootParameterCharacter)

private abbrev t := rootCubicParameter r

abbrev originalGaussianFibreOver := Over.mk (pullback.snd _ _ : originalGaussianFibre p r ⟶ Spec (.of ℂ))

def originalGaussianFibreSignOver : originalGaussianFibreOver p r ⟶ originalGaussianFibreOver p r :=
  Over.homMk (originalGaussianFibreSign p r) (originalGaussianFibreSign_snd p r)

private abbrev M := Over.mk (pullback.snd _ _ ≫ fixedCubicAffineStructure p (t r) :
  markedCompactAffineChart p (t r) ⟶ Spec (.of ℂ))

def originalGaussianFibreCompactOverIso : originalGaussianFibreOver p r ≅ M p r :=
  Over.isoMk (originalGaussianFibreCompactIso p hp h₀ h₁ hdet r)
    (originalGaussianFibreCompactIso_structure p hp h₀ h₁ hdet r)

private abbrev e := originalGaussianFibreCompactOverIso p hp h₀ h₁ hdet r

private abbrev S := AlgebraicCubicChartRing p
private abbrev σ := originalGaussianFibreSignOver p r

private theorem fixedSign_character (x : schemeComplexPoints (originalGaussianFibreOver p r)) :
    let z := x ≫ (e p hp h₀ h₁ hdet r).hom
    let z' := (x ≫ σ p r) ≫ (e p hp h₀ h₁ hdet r).hom
    let j := markedCompactCubicToVariable p (t r)
    (affineSchemePointHomeomorph (S p)).symm (z' ≫ j) =
      ((affineSchemePointHomeomorph (S p)).symm (z ≫ j)).comp (algebraicCubicChartSignHom p) := by
  intro z z' j
  let h := affineSchemePointHomeomorph (S p)
  apply h.injective
  rw [h.apply_symm_apply]
  change z' ≫ j = affineSchemePointEquiv (S p)
    (affineComplexPoints.comap (algebraicCubicChartSignHom p) (h.symm (z ≫ j)))
  rw [affineSchemePointEquiv_comap, show affineSchemePointEquiv (S p) (h.symm (z ≫ j)) = z ≫ j
    from h.apply_symm_apply _]
  let k := (e p hp h₀ h₁ hdet r).hom
  have hφ : σ p r ≫ (k ≫ j) = (k ≫ j) ≫ algebraicCubicChartSign p := by
    apply Over.OverMorphism.ext
    exact originalGaussianFibreCompactIso_affine_sign p hp h₀ h₁ hdet r
  change ((x ≫ σ p r) ≫ k) ≫ j = (x ≫ k ≫ j) ≫ algebraicCubicChartSign p
  simp only [Category.assoc] at hφ ⊢
  exact congrArg (x ≫ ·) hφ

private theorem fixedSign_coordinates (x : schemeComplexPoints (originalGaussianFibreOver p r)) (i : Fin 5) :
    let z := x ≫ (e p hp h₀ h₁ hdet r).hom
    let z' := (x ≫ σ p r) ≫ (e p hp h₀ h₁ hdet r).hom
    markedCompactCubicCoordinates p (t r) z' i =
      if i = 4 then -markedCompactCubicCoordinates p (t r) z i else markedCompactCubicCoordinates p (t r) z i := by
  intro z z'
  have hf := fixedSign_character p hp h₀ h₁ hdet r x
  change (affineSchemePointHomeomorph (S p)).symm (z' ≫ markedCompactCubicToVariable p (t r)) = _ at hf
  rw [← markedCompactCubicCoordinate_character, hf]
  let χ := (affineSchemePointHomeomorph (S p)).symm (z ≫ markedCompactCubicToVariable p (t r))
  change χ (algebraicCubicChartSignHom p (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))) = _
  rw [algebraicCubicChartSign_coordinate]
  by_cases hi : i = 4
  · subst i
    rw [ite_eq_left (show (4 : Fin 5).castSucc = 4 from rfl), ite_eq_left rfl, map_neg]
    exact congrArg Neg.neg (markedCompactCubicCoordinate_character p (t r) z 4)
  · have hj : i.castSucc ≠ (4 : Fin 6) := by
      change i.castSucc ≠ (4 : Fin 5).castSucc
      exact fun h => hi (Fin.castSucc_injective _ h)
    rw [ite_eq_right hj, ite_eq_right hi]
    exact markedCompactCubicCoordinate_character p (t r) z i

private def signedCoords (v : Fin 5 → ℂ) (i : Fin 5) := if i = 4 then -v i else v i

private theorem signPatch (v : Fin 5 → ℂ) :
    ambientSignHomeomorphism (projectivePatchMap true 0 (witnessToFinitePatch v)) =
      projectivePatchMap true 0 (witnessToFinitePatch (signedCoords v)) := by
  let a : AmbientChartIndex := (true,0)
  let B := modelToPatch (0 : Fin 5)
  let x := B.symm (witnessToFinitePatch v)
  have h := ambientSignHomeomorphism_chart a x
  change ambientSignHomeomorphism (projectivePatchMap true 0 (B x)) =
    projectivePatchMap true 0 (B (B.symm (patchSign 0 (B x)))) at h
  simp only [ContinuousLinearEquiv.apply_symm_apply, x] at h
  refine h.trans (congrArg (projectivePatchMap true 0) ?_)
  funext j
  obtain ⟨j,hj⟩ := j
  fin_cases j
  · change (1 : ℂ) * v 0 = signedCoords v 0
    norm_num [signedCoords]
  · exact False.elim (hj rfl)
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 1) * v 1 = signedCoords v 1
    norm_num [signedCoords, fibreSignCoefficient]
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 2) * v 2 = signedCoords v 2
    norm_num [signedCoords, fibreSignCoefficient]
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 3) * v 3 = signedCoords v 3
    norm_num [signedCoords, fibreSignCoefficient]
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 4) * v 4 = signedCoords v 4
    norm_num [signedCoords, fibreSignCoefficient]

private abbrev A := cubicCoefficientsAt p (t r)

/-- The coordinate comparison intertwines the original Gaussian sign
with the algebraic compact cubic sign, on their literal complex points. -/
theorem originalGaussianFibreCompactPoint_sign (x : schemeComplexPoints (originalGaussianFibreOver p r)) :
    let φ := (e p hp h₀ h₁ hdet r).hom ≫ markedCompactCubicOver p (t r)
    (x ≫ σ p r) ≫ φ = (x ≫ φ) ≫ movingCubicAlgebraicSign (A p r) := by
  intro φ
  let k := (e p hp h₀ h₁ hdet r).hom
  let z := x ≫ k
  let z' := (x ≫ σ p r) ≫ k
  let χ := markedCompactCubicCoordinates p (t r)
  let j := markedCompactCubicOver p (t r)
  let i := cubicFamilyAlgebraicInclusion (A p r)
  let s := movingCubicAlgebraicSign (A p r)
  let sA := cubicAmbientSignOver
  have hz' : χ z' = signedCoords (χ z) := funext (fixedSign_coordinates p hp h₀ h₁ hdet r x)
  have hs : s ≫ i = i ≫ sA := Over.OverMorphism.ext (cubicDivisorSign_inclusion _)
  have h : (z' ≫ j) ≫ i = ((z ≫ j) ≫ s) ≫ i := by
    rw [Category.assoc (z ≫ j), hs, ← Category.assoc, markedCompactCubicPoint_ambient,
      markedCompactCubicPoint_ambient]
    change compactAmbientPointHomeomorph (projectivePatchMap true 0 (witnessToFinitePatch (χ z'))) = _
    rw [hz', ← signPatch]
    exact compactAmbientPointHomeomorph_equivariant _
  apply (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion i).injective
  change (((x ≫ σ p r) ≫ (k ≫ j)) ≫ i) = (x ≫ (k ≫ j) ≫ s) ≫ i
  simp only [Category.assoc] at h ⊢
  exact h

#print axioms originalGaussianFibreCompactPoint_sign

end
end MumfordUpstream.GaussianCompactCubicChart
