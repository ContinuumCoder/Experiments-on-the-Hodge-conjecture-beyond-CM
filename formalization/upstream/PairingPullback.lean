import MumfordUpstream.AllPowersPairings
import MumfordUpstream.ExternalCupKoszul
import MumfordUpstream.PairingEndomorphismTwists

/-! # Pulling back the individual contractions

The divisor on a square comes from a mixed degree-one tensor. Its pullback
under each geometric pair selection has the two degree-one components in
the positions specified by the independent matchings.
-/

namespace Mumford.AllPowersPairings

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.GeometricCorrespondences Mumford.ExternalCupKoszul
open Mumford.PairingEndomorphismTwists (mixedExternal)
open scoped TensorProduct

variable (B E : AbelianVariety) (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1))) (j : Fin 5) (k : Fin (n + 1))

private def factor (i : Fin (n + 1)) : (halfProduct B E n).toOver ⟶ (auxiliaryFactor B E j).toOver :=
  factorProjection n (fun _ => auxiliaryProduct B E) i ≫ factorProjection 4 (auxiliaryFactor B E) j

def selectedExternal :
    (auxiliaryFactor B E j).variety.rationalCohomology 1 ⊗[ℚ]
      (auxiliaryFactor B E j).variety.rationalCohomology 1 →ₗ[ℚ]
        (pairingSource B E n).variety.rationalCohomology 2 :=
  externalCup (schemeComplexPointsFunctor.map (fst _ _ ≫ factor B E n j k))
    (schemeComplexPointsFunctor.map (snd _ _ ≫ factor B E n j (secondIndex σ j k))) 1 1

set_option backward.isDefEq.respectTransparency false in
/-- Pullback on the actual auxiliary product follows the specified
matching at each of the five factors. -/
theorem selectedPair_mixedExternal :
    (evenPullback (selectedPair B E n σ j k) 1).comp
      (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)) =
        selectedExternal B E n σ j k := by
  apply LinearMap.ext
  intro z
  let A := auxiliaryFactor B E j
  let f := selectedPair B E n σ j k
  let F := schemeComplexPointsFunctor
  let p : (Albanese.Construction.SegreClosed.abelianProduct A A).toOver ⟶ A.toOver := fst _ _
  let q : (Albanese.Construction.SegreClosed.abelianProduct A A).toOver ⟶ A.toOver := snd _ _
  change OAI.AlgebraicTopology.Cohomology.Singular.Functor.singularCohomologyPullback
    (ModuleCat.of ℚ ℚ) (F.map f) 2 (externalCup (F.map p) (F.map q) 1 1 z) = _
  have h := externalCup_pullback (F.map p) (F.map q) (F.map f) 1 1 z
  rw [← F.map_comp, ← F.map_comp] at h
  rw [h]
  have hf : f ≫ p = fst _ _ ≫ factor B E n j k := lift_fst _ _
  have hg : f ≫ q = snd _ _ ≫ factor B E n j (secondIndex σ j k) := lift_snd _ _
  rw [hf, hg]
  rfl

theorem selectedPair_mixedExternal_baseChange (K : Type*) [Field K] [Algebra ℚ K]
    (z : K ⊗[ℚ] ((auxiliaryFactor B E j).variety.rationalCohomology 1 ⊗[ℚ]
      (auxiliaryFactor B E j).variety.rationalCohomology 1)) :
    ((evenPullback (selectedPair B E n σ j k) 1).baseChange K)
      ((mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K z) =
        (selectedExternal B E n σ j k).baseChange K z := by
  have h := congrArg (LinearMap.baseChange K) (selectedPair_mixedExternal B E n σ j k)
  rw [LinearMap.baseChange_comp] at h
  exact DFunLike.congr_fun h z

#print axioms selectedPair_mixedExternal_baseChange

end

end Mumford.AllPowersPairings
