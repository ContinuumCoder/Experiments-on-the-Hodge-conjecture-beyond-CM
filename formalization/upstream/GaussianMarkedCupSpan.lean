import MumfordUpstream.MarkedWordCupSpan
import MumfordUpstream.GaussianCurveGraphProduct
import MumfordUpstream.GaussianNativeCurveProduct

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.Betti Mumford.QuaternionHodgeStructure
open Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev L (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (compactPeriodVariety .gaussian p hp) gaussianEllipticFactor

private abbrev factorEq (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : Fin 5) :
    gaussianCompactFactor p hp i = L p hp i :=
  gaussianCompactFactors_eq_auxiliary p hp i

theorem gaussianCompactFactorProjection_eq_curveFactorProjection
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : Fin 5) :
    gaussianCompactFactorProjection p hp i ≫
      eqToHom (congrArg (fun W : Variety => W.toOver) (factorEq p hp i)) =
    curveFactorProjection (L p hp) i :=
  gaussianCompactFactorProjection_eq_curveFactorProjection' p hp i

private theorem fiveFactorCup_span_eq_of_factorIso {P : Variety}
    (C D : Fin 5 → Variety)
    (p : ∀ i, P.toOver ⟶ (C i).toOver) (q : ∀ i, P.toOver ⟶ (D i).toOver)
    (e : ∀ i, (D i).toOver ≅ (C i).toOver)
    (hp : ∀ i, q i ≫ (e i).hom = p i) :
    Submodule.span ℚ (Set.range (fiveFactorCup D q)) =
      Submodule.span ℚ (Set.range (fiveFactorCup C p)) := by
  have hq (i : Fin 5) : p i ≫ (e i).inv = q i := by
    rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hId (x : P.rationalCohomology 5) : pullback (𝟙 P.toOver) 5 x = x := by
    let F := Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) 5
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.map_id (Opposite.op P.toOver))) x
  have hRange : Set.range (fiveFactorCup D q) = Set.range (fiveFactorCup C p) := by
    ext a
    constructor
    · rintro ⟨z,rfl⟩
      have h := fiveFactorCup_pullback C D p q (𝟙 P.toOver) (fun i => (e i).inv)
        (fun i => (Category.id_comp (q i)).trans (hq i).symm) z
      exact ⟨_,h.symm.trans (hId _)⟩
    · rintro ⟨z,rfl⟩
      have h := fiveFactorCup_pullback D C q p (𝟙 P.toOver) (fun i => (e i).hom)
        (fun i => (Category.id_comp (p i)).trans (hp i).symm) z
      exact ⟨_,h.symm.trans (hId _)⟩
  exact congrArg (Submodule.span ℚ) hRange

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

theorem gaussianMarkedWordRange_le_cupSpan
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    {ε : TypeHodgeStructure.CMEmbeddingType K} (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (g : ∀ i, (L p hp i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    {S : Type} [AddCommGroup S] [Module ℚ S]
    (T : S →ₗ[ℚ] (gaussianCompactBettiProduct p hp).rationalCohomology 5)
    (hspan : (T.baseChange ℂ).range =
      Submodule.span ℂ (Set.range (pulledProjectedWord m B R (L p hp) g τ))) :
    T.range ≤ Submodule.span ℚ (Set.range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))) := by
  let g' (i : Fin 5) := eqToHom (congrArg (fun W : Variety => W.toOver) (factorEq p hp i)) ≫ g i
  apply markedWordRange_le_fiveFactorCupSpan m B R (L p hp) g τ _
    (gaussianCompactFactorProjection p hp) g' _ T hspan
  intro i
  rw [auxiliaryComparison_proj, ← gaussianCompactFactorProjection_eq_curveFactorProjection p hp i]
  exact Category.assoc _ _ _

#print axioms gaussianMarkedWordRange_le_cupSpan

theorem gaussianPulledProjectedWord_cupSpan_mkQ_eq_zero
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    {ε : TypeHodgeStructure.CMEmbeddingType K} (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (g : ∀ i, (L p hp i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (i : Bool × Mumford.QuaternionTriple.Word) :
    ((Submodule.span ℚ (Set.range (fiveFactorCup (gaussianCompactFactor p hp)
      (gaussianCompactFactorProjection p hp)))).mkQ.baseChange ℂ)
      (pulledProjectedWord m B R (L p hp) g τ i) = 0 := by
  let g' (j : Fin 5) := eqToHom (congrArg (fun W : Variety => W.toOver) (factorEq p hp j)) ≫ g j
  apply pulledProjectedWord_fiveFactorCupSpan_mkQ_eq_zero m B R (L p hp) g τ _
    (gaussianCompactFactorProjection p hp) g' _ i
  intro j
  rw [auxiliaryComparison_proj, ← gaussianCompactFactorProjection_eq_curveFactorProjection p hp j]
  exact Category.assoc _ _ _

#print axioms gaussianPulledProjectedWord_cupSpan_mkQ_eq_zero

/-- The rational cup subspace is the same in the compact graph and in
the canonical ordered curve product. -/
theorem gaussianCompactCupSpan_eq_curveCupSpan
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Submodule.span ℚ (Set.range (fiveFactorCup (gaussianCompactFactor p hp)
      (gaussianCompactFactorProjection p hp))) =
      Submodule.span ℚ (Set.range (fiveFactorCup (L p hp) (curveFactorProjection (L p hp)))) := by
  exact fiveFactorCup_span_eq_of_factorIso (L p hp) (gaussianCompactFactor p hp)
    (curveFactorProjection (L p hp)) (gaussianCompactFactorProjection p hp)
    (fun i => eqToIso (congrArg (fun W : Variety => W.toOver) (factorEq p hp i)))
    (gaussianCompactFactorProjection_eq_curveFactorProjection p hp)

#print axioms gaussianCompactCupSpan_eq_curveCupSpan

end
end MumfordUpstream.GaussianAuxiliaryCurves
