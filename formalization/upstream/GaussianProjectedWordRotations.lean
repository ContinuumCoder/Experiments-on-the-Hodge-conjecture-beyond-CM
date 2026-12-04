import MumfordUpstream.NormalizedCurveWordEvaluation
import MumfordUpstream.QuaternionCurveDeckCharacter
import MumfordUpstream.GaussianEllipticCompanionMaps
import MumfordUpstream.CyclicPeriodPositiveBranchRotation

/-! The actual projected middle words on the Gaussian product have
trivial character under all four matching rotations. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.Betti Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.QuaternionHodgeStructure Mumford.QuaternionTriple
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CubicAmbientTopology
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

private abbrev K := PrimitiveDeckField .gaussian
private abbrev γ := primitiveDeckRoot .gaussian
private abbrev ζ := positivePrimitiveDeckRoot .gaussian
private abbrev hζ := (positivePrimitiveDeckRoot_isPrimitive .gaussian).pow_eq_one
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := compactPeriodVariety .gaussian p hp

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev ε := Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ
private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

private def labelIndex (o : Bool) : Fin 2 := if o then 0 else 1
private def character (o : Bool) : ℂ :=
  twoEllipticEmbeddings σ (labelIndex o) γ

private theorem character_fourth (o : Bool) : character o ^ 4 = 1 := by
  have hγ : γ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, gaussian_primitiveDeckRoot_sq]; norm_num
  rw [character, ← map_pow, hγ, map_one]

private theorem character_embedding (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (i : Fin 3) :
    orientedEmbedding τ (o,i) (algebraMap K E γ) = character o := by
  have h := congrArg (fun f : K →ₐ[ℚ] ℂ => f γ) (restrict_orientedEmbedding τ o i)
  cases o <;> exact h

private abbrev compactDeckRotation (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (n : ℕ) :
    End (V p hp).toOver :=
  (compactPeriodDeckOver .gaussian p hp (ζ^n) (by rw [pow_right_comm, hζ, one_pow])).hom

private def rotationExponents (j : Fin 4 → ℕ) : Fin 5 → ℕ :=
  ![j 0, j 1, j 2, 3 * (∑ i, j i), j 3]

private theorem character_prod (o : Bool) (j : Fin 4 → ℕ) :
    (∏ i, character o ^ rotationExponents j i) = 1 := by
  have h := character_fourth o
  have ha : character o ≠ 0 := by intro hz; rw [hz, zero_pow (by decide)] at h; exact zero_ne_one h
  have hinv : character o ^ 3 = (character o)⁻¹ := eq_inv_of_mul_eq_one_left
    (show character o ^ 3 * character o = 1 from h)
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, rotationExponents,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [pow_mul, hinv]
  have ht := gaussian_matching_character_product (character o) ha j
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at ht
  change (character o ^ j 0 * (character o ^ j 1 * (character o ^ j 2 * character o ^ j 3))) *
    (character o)⁻¹ ^ (∑ l, j l) = 1 at ht
  convert ht using 1 <;> ring

private abbrev factors (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (V p hp) gaussianEllipticFactor

/-- The compensating rotation on the first elliptic factor is implemented
by the third power of its chosen inverse rotation. -/
def matchingRotationMaps (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver) (j : Fin 4 → ℕ) (l : Fin 5) :
    End (factors p hp l).toOver := by
  let d₀ : End (gaussianEllipticFactor 0).toOver := d 0 ^ rotationExponents j 3
  let d₁ : End (gaussianEllipticFactor 1).toOver := d 1 ^ j 3
  refine Fin.cases (compactDeckRotation p hp (j 0)) (fun l => ?_) l
  refine Fin.cases (compactDeckRotation p hp (j 1)) (fun l => ?_) l
  refine Fin.cases (compactDeckRotation p hp (j 2)) (fun l => ?_) l
  refine Fin.cases d₀ (fun l => ?_) l
  exact Fin.cases d₁ (fun l => Fin.elim0 l) l

set_option maxHeartbeats 4000000 in
/-- The three compact cyclic rotations and the two compensating elliptic
rotations fix each of the sixteen marked words in degree five. The maps on
the two elliptic curves are their specified generators: inverse ordinary
elliptic rotation on the first and positive covering rotation on the second. -/
theorem pulledGaussianProjectedWord_fixed_by_matching_rotations (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m)) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (f : (V p hp).toOver ⟶ B.abelianVariety.toOver)
    (e : (E × E) ≃ₗ[K] (compactPeriodRationalPrimitiveProjector .gaussian p hp ζ hζ).range) (k : ℚ)
    (hPull : ∀ u, pullback f 1 (B.comparison u) = k • (e u).val)
    (q : ∀ i, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver)
    (hRot : ∀ (i : Fin 2) (u : K), pullback (d i) 1 (pullback (q i) 1 (R.comparison u)) =
      pullback (q i) 1 (R.comparison (γ * u)))
    (j : Fin 4 → ℕ) (i : Bool × Word) :
    let C := auxiliaryCurveFactors (V p hp) gaussianEllipticFactor
    let g := auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q
    let r : ∀ l, End (C l).toOver := matchingRotationMaps p hp d j
    (pullback (curveProductMap C C r) 5).baseChange ℂ (pulledProjectedWord m B R C g τ i) =
      pulledProjectedWord m B R C g τ i := by
  intro C g r
  apply pulledProjectedWord_invariant_under_curveProductMap m B R C g τ r i
    (fun _ l => character i.1 ^ rotationExponents j l) _ (fun _ => character_prod i.1 j)
  intro π l
  have hC (a : Fin 3) :
      let v := (pullback f 1).baseChange ℂ
        (markedSixfoldEigenvector _ B (orientedEmbedding τ (i.1,π.symm a)) (i.2 (π.symm a)))
      (pullback (compactDeckRotation p hp (j (a.castSucc))) 1).baseChange ℂ v =
        character i.1 ^ j (a.castSucc) • v := by
    rw [← character_embedding τ i.1 (π.symm a)]
    exact markedSixfoldCurvePullback_power_character .gaussian p hp ζ hζ m B f e k hPull
      (orientedEmbedding τ (i.1,π.symm a)) (i.2 (π.symm a)) (j (a.castSucc))
  have hE (a : Fin 2) (n : ℕ) :=
    markedGaussianEllipticPullback_power_character σ R (gaussianEllipticFactor a) (q a) (d a)
      (hRot a) (labelIndex i.1) n
  fin_cases l
  · exact hC 0
  · exact hC 1
  · exact hC 2
  · let v := (pullback (q 0) 1).baseChange ℂ (markedEllipticEigenvector ε R σ (labelIndex i.1))
    change (pullback (d 0 ^ rotationExponents j 3) 1).baseChange ℂ v =
      character i.1 ^ rotationExponents j 3 • v
    exact hE 0 (rotationExponents j 3)
  · let v := (pullback (q 1) 1).baseChange ℂ (markedEllipticEigenvector ε R σ (labelIndex i.1))
    change (pullback (d 1 ^ j 3) 1).baseChange ℂ v = character i.1 ^ j 3 • v
    exact hE 1 (j 3)

#print axioms pulledGaussianProjectedWord_fixed_by_matching_rotations

def gaussianSignMaps (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver) :
    ∀ j, End (factors p hp j).toOver :=
  Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (d 0 ^ 2) (fun _ => 𝟙 _))))

private theorem pullback_id_degreeOne (X : Variety) :
    pullback (𝟙 X.toOver) 1 = LinearMap.id := by
  let F := Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 1
  exact congrArg (fun f => f.hom) (F.map_id (Opposite.op X.toOver))

/-- The sign of the original Weierstrass cover acts as minus one on
each normalized word. On the product it is the square of the
ordinary elliptic rotation. -/
theorem pulledGaussianProjectedWord_odd (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m)) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (f : (V p hp).toOver ⟶ B.abelianVariety.toOver)
    (q : ∀ i, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver)
    (hRot : ∀ u, pullback (d 0) 1 (pullback (q 0) 1 (R.comparison u)) =
      pullback (q 0) 1 (R.comparison (γ * u))) (i : Bool × Word) :
    let C := factors p hp
    let g := auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q
    (pullback (curveProductMap C C (gaussianSignMaps p hp d)) 5).baseChange ℂ
      (pulledProjectedWord m B R C g τ i) = -pulledProjectedWord m B R C g τ i := by
  intro C g
  let h (j : Fin 5) : ℂ := if j = 3 then -1 else 1
  have hprod : (∏ j, h j) = -1 := by
    norm_num [h,Fin.prod_univ_succ]
  rw [← neg_one_smul ℂ]
  apply pulledProjectedWord_scalar_under_curveProductMap m B R C g τ
    (gaussianSignMaps p hp d) i (fun _ => h) (-1) _ (fun _ => hprod)
  intro π j
  let a := signedWordFactors m B R C g τ i.1 i.2 π j
  have hh : character i.1 ^ 2 = -1 := by
    rw [character, ← map_pow, gaussian_primitiveDeckRoot_sq, map_neg, map_one]
  have hId (X : Variety) (x : ℂ ⊗[ℚ] X.rationalCohomology 1) :
      (pullback (𝟙 X.toOver) 1).baseChange ℂ x = x := by
    rw [pullback_id_degreeOne, LinearMap.baseChange_id]
    rfl
  fin_cases j
  · exact (hId _ a).trans (one_smul ℂ a).symm
  · exact (hId _ a).trans (one_smul ℂ a).symm
  · exact (hId _ a).trans (one_smul ℂ a).symm
  · let v := (pullback (q 0) 1).baseChange ℂ (markedEllipticEigenvector ε R σ (labelIndex i.1))
    change (pullback (d 0 ^ 2) 1).baseChange ℂ v = (-1 : ℂ) • v
    rw [← hh]
    exact markedGaussianEllipticPullback_power_character σ R (gaussianEllipticFactor 0)
      (q 0) (d 0) hRot (labelIndex i.1) 2
  · exact (hId _ a).trans (one_smul ℂ a).symm

#print axioms pulledGaussianProjectedWord_odd

end
end MumfordUpstream.GaussianAuxiliaryCurves
