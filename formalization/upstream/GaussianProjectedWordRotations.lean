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
    (V p hp).toOver ⟶ (V p hp).toOver :=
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

private abbrev curveSelfMap (C : Fin 5 → Variety) (i : Fin 5) :=
  (C i).toOver ⟶ (C i).toOver

private def auxiliaryFactorSelfMaps
    (C : Variety) (E : Fin 2 → Variety)
    (f₀ f₁ f₂ : C.toOver ⟶ C.toOver)
    (f₃ : (E 0).toOver ⟶ (E 0).toOver) (f₄ : (E 1).toOver ⟶ (E 1).toOver)
    (i : Fin 5) : curveSelfMap (auxiliaryCurveFactors C E) i := by
  let M := curveSelfMap (auxiliaryCurveFactors C E)
  refine Fin.cases (motive := M) f₀ (fun j => ?_) i
  refine Fin.cases (motive := fun k : Fin 4 => M k.succ) f₁ (fun k => ?_) j
  refine Fin.cases (motive := fun l : Fin 3 => M l.succ.succ) f₂ (fun l => ?_) k
  refine Fin.cases (motive := fun m : Fin 2 => M m.succ.succ.succ) f₃ (fun m => ?_) l
  exact Fin.cases (motive := fun n : Fin 1 => M n.succ.succ.succ.succ)
    f₄ (fun n => n.elim0) m

private theorem auxiliaryFactorSelfMaps_firstElliptic
    (C : Variety) (E : Fin 2 → Variety) (f₀ f₁ f₂ : C.toOver ⟶ C.toOver)
    (f₃ : (E 0).toOver ⟶ (E 0).toOver) (f₄ : (E 1).toOver ⟶ (E 1).toOver) :
    auxiliaryFactorSelfMaps C E f₀ f₁ f₂ f₃ f₄ 3 = f₃ := rfl

private theorem auxiliaryFactorSelfMaps_secondElliptic
    (C : Variety) (E : Fin 2 → Variety) (f₀ f₁ f₂ : C.toOver ⟶ C.toOver)
    (f₃ : (E 0).toOver ⟶ (E 0).toOver) (f₄ : (E 1).toOver ⟶ (E 1).toOver) :
    auxiliaryFactorSelfMaps C E f₀ f₁ f₂ f₃ f₄ 4 = f₄ := rfl

/-- The compensating rotation on the first elliptic factor is the third
power of the chosen inverse rotation. -/
def matchingRotationMaps (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver) (j : Fin 4 → ℕ) :=
  auxiliaryFactorSelfMaps (V p hp) gaussianEllipticFactor
    (compactDeckRotation p hp (j 0))
    (compactDeckRotation p hp (j 1))
    (compactDeckRotation p hp (j 2))
    ((d 0) ^ rotationExponents j 3).asHom ((d 1) ^ j 3).asHom

private theorem signedAuxiliaryWord_firstElliptic
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (P : Variety) (G : Fin 2 → Variety) (f : P.toOver ⟶ B.abelianVariety.toOver)
    (q : ∀ j, (G j).toOver ⟶ R.abelianVariety.toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) (π : Equiv.Perm (Fin 3)) :
    signedWordFactors m B R (auxiliaryCurveFactors P G) (auxiliaryCurveMaps m B R P G f q)
        τ o w π 3 =
      (pullback (q 0) 1).baseChange ℂ (markedEllipticEigenvector ε R σ (labelIndex o)) := by
  cases o <;> rfl

private theorem signedAuxiliaryWord_secondElliptic
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (P : Variety) (G : Fin 2 → Variety) (f : P.toOver ⟶ B.abelianVariety.toOver)
    (q : ∀ j, (G j).toOver ⟶ R.abelianVariety.toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) (π : Equiv.Perm (Fin 3)) :
    signedWordFactors m B R (auxiliaryCurveFactors P G) (auxiliaryCurveMaps m B R P G f q)
        τ o w π 4 =
      (pullback (q 1) 1).baseChange ℂ (markedEllipticEigenvector ε R σ (labelIndex o)) := by
  cases o <;> rfl

private abbrev ellipticCompanionVector
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (G : Fin 2 → Variety) (q : ∀ j, (G j).toOver ⟶ R.abelianVariety.toOver)
    (o : Bool) (j : Fin 2) :=
  (pullback (q j) 1).baseChange ℂ (markedEllipticEigenvector ε R σ (labelIndex o))

private theorem signedAuxiliaryWord_firstAction
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (P : Variety) (G : Fin 2 → Variety) (f : P.toOver ⟶ B.abelianVariety.toOver)
    (q : ∀ j, (G j).toOver ⟶ R.abelianVariety.toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) (π : Equiv.Perm (Fin 3))
    (f₀ f₁ f₂ : P.toOver ⟶ P.toOver)
    (f₃ : (G 0).toOver ⟶ (G 0).toOver) (f₄ : (G 1).toOver ⟶ (G 1).toOver)
    (a : ℂ)
    (h : (pullback f₃ 1).baseChange ℂ (ellipticCompanionVector R G q o 0) =
      a • ellipticCompanionVector R G q o 0) :
    let v := signedWordFactors m B R (auxiliaryCurveFactors P G)
      (auxiliaryCurveMaps m B R P G f q) τ o w π 3
    (pullback (auxiliaryFactorSelfMaps P G f₀ f₁ f₂ f₃ f₄ 3) 1).baseChange ℂ v = a • v := by
  dsimp only
  rw [auxiliaryFactorSelfMaps_firstElliptic, signedAuxiliaryWord_firstElliptic]
  exact h

private theorem signedAuxiliaryWord_secondAction
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (P : Variety) (G : Fin 2 → Variety) (f : P.toOver ⟶ B.abelianVariety.toOver)
    (q : ∀ j, (G j).toOver ⟶ R.abelianVariety.toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (o : Bool) (w : Word) (π : Equiv.Perm (Fin 3))
    (f₀ f₁ f₂ : P.toOver ⟶ P.toOver)
    (f₃ : (G 0).toOver ⟶ (G 0).toOver) (f₄ : (G 1).toOver ⟶ (G 1).toOver)
    (a : ℂ)
    (h : (pullback f₄ 1).baseChange ℂ (ellipticCompanionVector R G q o 1) =
      a • ellipticCompanionVector R G q o 1) :
    let v := signedWordFactors m B R (auxiliaryCurveFactors P G)
      (auxiliaryCurveMaps m B R P G f q) τ o w π 4
    (pullback (auxiliaryFactorSelfMaps P G f₀ f₁ f₂ f₃ f₄ 4) 1).baseChange ℂ v = a • v := by
  dsimp only
  rw [auxiliaryFactorSelfMaps_secondElliptic, signedAuxiliaryWord_secondElliptic]
  exact h

private theorem finFiveCases (P : Fin 5 → Prop)
    (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) (h₄ : P 4) : ∀ j, P j := by
  intro j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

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
    (hRot : ∀ (i : Fin 2) (u : K), pullback (d i).asHom 1 (pullback (q i) 1 (R.comparison u)) =
      pullback (q i) 1 (R.comparison (γ * u)))
    (j : Fin 4 → ℕ) (i : Bool × Word) :
    let C := auxiliaryCurveFactors (V p hp) gaussianEllipticFactor
    let g := auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q
    let r (l : Fin 5) : curveSelfMap C l := matchingRotationMaps p hp d j l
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
  revert l
  apply finFiveCases
  · exact hC 0
  · exact hC 1
  · exact hC 2
  · simp only [r, matchingRotationMaps, C, g]
    exact signedAuxiliaryWord_firstAction m B R (V p hp) gaussianEllipticFactor f q τ i.1 i.2 π
      (compactDeckRotation p hp (j 0)) (compactDeckRotation p hp (j 1))
      (compactDeckRotation p hp (j 2))
      ((d 0) ^ rotationExponents j 3).asHom ((d 1) ^ j 3).asHom
      (character i.1 ^ rotationExponents j 3) (hE 0 (rotationExponents j 3))
  · simp only [r, matchingRotationMaps, C, g]
    exact signedAuxiliaryWord_secondAction m B R (V p hp) gaussianEllipticFactor f q τ i.1 i.2 π
      (compactDeckRotation p hp (j 0)) (compactDeckRotation p hp (j 1))
      (compactDeckRotation p hp (j 2))
      ((d 0) ^ rotationExponents j 3).asHom ((d 1) ^ j 3).asHom
      (character i.1 ^ j 3) (hE 1 (j 3))

#print axioms pulledGaussianProjectedWord_fixed_by_matching_rotations

def gaussianSignMaps (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver) :=
  auxiliaryFactorSelfMaps (V p hp) gaussianEllipticFactor
    (𝟙 _) (𝟙 _) (𝟙 _) ((d 0) ^ 2).asHom (𝟙 _)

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
    (hRot : ∀ u, pullback (d 0).asHom 1 (pullback (q 0) 1 (R.comparison u)) =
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
  have hh : character i.1 ^ 2 = -1 := by
    rw [character, ← map_pow, gaussian_primitiveDeckRoot_sq, map_neg, map_one]
  have hId (X : Variety) (x : ℂ ⊗[ℚ] X.rationalCohomology 1) :
      (pullback (𝟙 X.toOver) 1).baseChange ℂ x = x := by
    rw [pullback_id_degreeOne, LinearMap.baseChange_id]
    rfl
  revert j
  apply finFiveCases
  · exact (hId _ _).trans (one_smul ℂ _).symm
  · exact (hId _ _).trans (one_smul ℂ _).symm
  · exact (hId _ _).trans (one_smul ℂ _).symm
  · simp only [gaussianSignMaps, h, if_pos rfl, C, g]
    rw [← hh]
    exact signedAuxiliaryWord_firstAction m B R (V p hp) gaussianEllipticFactor f q τ i.1 i.2 π
      (𝟙 _) (𝟙 _) (𝟙 _) ((d 0) ^ 2).asHom (𝟙 _) (character i.1 ^ 2)
      (markedGaussianEllipticPullback_power_character σ R (gaussianEllipticFactor 0)
        (q 0) (d 0) hRot (labelIndex i.1) 2)
  · simp only [gaussianSignMaps, h, if_neg (by decide : (4 : Fin 5) ≠ 3), C, g]
    exact signedAuxiliaryWord_secondAction m B R (V p hp) gaussianEllipticFactor f q τ i.1 i.2 π
      (𝟙 _) (𝟙 _) (𝟙 _) ((d 0) ^ 2).asHom (𝟙 _) 1 ((hId _ _).trans (one_smul ℂ _).symm)

#print axioms pulledGaussianProjectedWord_odd

end
end MumfordUpstream.GaussianAuxiliaryCurves
