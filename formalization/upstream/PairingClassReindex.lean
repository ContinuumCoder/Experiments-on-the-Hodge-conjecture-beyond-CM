import MumfordUpstream.PairingSourceReindex

/-! # Reindexing the actual product of the five labelled divisors per slot -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Cohomology.Singular Products.CupCohomology Products.CupCohomologyAlgebra
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev ratBetti (n : ℕ) := Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) n

private theorem evenPullback_comp {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (p : ℕ) : evenPullback (f ≫ g) p = (evenPullback f p).comp (evenPullback g p) := by
  have h := (ratBetti (p + p)).map_comp g.op f.op
  exact congrArg ModuleCat.Hom.hom h

theorem coefficientEvenPullback_comp (K : Type*) [Field K] [Algebra ℚ K] {X Y Z : Variety}
    (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver) (p : ℕ) :
    (evenPullback (f ≫ g) p).baseChange K = ((evenPullback f p).baseChange K).comp ((evenPullback g p).baseChange K) := by
  rw [evenPullback_comp, LinearMap.baseChange_comp]

private theorem pullback_degreeCast {X Y : Variety} (f : X.toOver ⟶ Y.toOver) {i j : ℕ} (h : i = j)
    (a : Y.rationalCohomology i) :
    (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) j f).hom (degreeCast Y h a) =
      degreeCast X h ((Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) i f).hom a) := by
  subst j
  rfl

private theorem evenPullback_evenCup {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (p q : ℕ)
    (a : Y.rationalCohomology (p + p)) (b : Y.rationalCohomology (q + q)) :
    evenPullback f (p + q) (evenCup Y p q a b) = evenCup X p q (evenPullback f p a) (evenPullback f q b) := by
  let PS := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor
  simp only [evenCup, LinearMap.compr₂_apply, evenPullback, pullback_degreeCast]
  exact congrArg (degreeCast X (add_add_add_comm p p q q))
    (Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback
      (PS.map f) (p + p) (q + q) a b)

private theorem singularCupUnit_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) f 0 (singularCohomologyCupUnit Y) =
      singularCohomologyCupUnit X := by
  let C := ModuleCat.of ℚ ℚ
  change Functor.singularCohomologyPullback C f 0
      (Representatives.singularClass C Y 0 (cocycleCupUnit (TopCat.toSSet.obj Y))) =
    Representatives.singularClass C X 0 (cocycleCupUnit (TopCat.toSSet.obj X))
  rw [RepresentativesNaturality.singularCohomologyPullback_class]
  apply congrArg (Representatives.singularClass C X 0)
  apply Subtype.ext
  apply Products.Cup.cochain_ext (TopCat.toSSet.obj X) C
  intro u
  change Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) C u
      ((Functor.simplicialPullback C (TopCat.toSSet.map f)).f 0 (Products.Cup.cupUnit (TopCat.toSSet.obj Y))) =
    Coefficients.simplicialEvaluation (TopCat.toSSet.obj X) C u (Products.Cup.cupUnit (TopCat.toSSet.obj X))
  rw [Formulas.evaluation_pullback_apply, Products.Cup.evaluation_cupUnit, Products.Cup.evaluation_cupUnit]

private theorem coefficientCup_pullback (K : Type*) [Field K] [Algebra ℚ K] {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (p q : ℕ)
    (a : K ⊗[ℚ] Y.rationalCohomology (p + p)) (b : K ⊗[ℚ] Y.rationalCohomology (q + q)) :
    ((evenPullback f (p + q)).baseChange K) (coefficientCup K Y p q a b) =
      coefficientCup K X p q (((evenPullback f p).baseChange K) a) (((evenPullback f q).baseChange K) b) := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul s a =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul t b => simp only [coefficientCup_tmul, LinearMap.baseChange_tmul, evenPullback_evenCup]

/-- Pullback of an ordered product is the product of the pulled-back
actual divisor classes, in any splitting-field coefficients. -/
theorem divisorCup_pullback (K : Type*) [Field K] [Algebra ℚ K] {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (n : ℕ) (D : Fin n → K ⊗[ℚ] Y.rationalCohomology 2) :
    ((evenPullback f n).baseChange K) (divisorCup K Y n D) =
      divisorCup K X n (fun j => (evenPullback f 1).baseChange K (D j)) := by
  induction n with
  | zero =>
    simp only [divisorCup, LinearMap.baseChange_tmul]
    exact congrArg (fun v : X.rationalCohomology 0 => (1 : K) ⊗ₜ[ℚ] v)
      (singularCupUnit_pullback (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map f))
  | succ n ih =>
    simp only [divisorCup, coefficientCup_pullback, ih]
    rfl

#print axioms divisorCup_pullback

end

end Mumford.GeometricCorrespondences

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction Mumford.SlotInvariants
open scoped TensorProduct

/-- The entire crossed product of pair divisors is the pullback of the
unpermuted product by the actual labelwise automorphism. -/
theorem pairingClass_reindex (K : Type*) [Field K] [Algebra ℚ K] (B E : AbelianVariety)
    (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    ((evenPullback (pairingSourceReindex B E n σ).hom (5 * (n + 1))).baseChange K)
      (pairingClass K B E n (fun _ => Equiv.refl _) D) = pairingClass K B E n σ D := by
  unfold pairingClass
  rw [divisorCup_pullback]
  congr 1
  funext i
  rcases pairingIndices n i with ⟨j, k⟩
  simp only
  rw [← LinearMap.comp_apply, ← coefficientEvenPullback_comp, pairingSourceReindex_selectedPair]

#print axioms pairingClass_reindex

end Mumford.AllPowersPairings
