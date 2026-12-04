import OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomology
import Mumford.ExteriorSquare

/-!
# The exterior square of actual abelian cohomology

The cup-normalized comparison is taken from the OpenAI abelian exterior
cohomology theorem. After scalar extension, the tensor-square matrix of
an endomorphism of `H²` is supported on the alternating summand. The
choice of a split basis of `H¹` is a separate representation-theoretic input.
-/

namespace Mumford.ExteriorSquare

set_option maxRecDepth 2048

noncomputable section

open Module OAI.AlgebraicGeometry
open Mumford.SlotInvariants
open scoped TensorProduct

abbrev AbelianVariety := ComplexMultiplication.CMAbelianVariety.CM.AbelianVariety
abbrev HodgeOne (A : AbelianVariety) :=
  ComplexMultiplication.WeightOne.CM.WeightOneHodgeStructure (A.variety.rationalCohomology 1)
abbrev CupComparison (A : AbelianVariety) (H : HodgeOne A) :=
  ComplexMultiplication.KnownExteriorCohomology.CM.AbelianExteriorComparison A H

/-- The comparison comes from cup product on the actual rational Betti
cohomology of the abelian variety. -/
noncomputable def geometricCupComparison (A : AbelianVariety) (H : HodgeOne A)
    (hh : H.holomorphic = A.h1Holomorphic) (ha : H.antiholomorphic = A.h1Antiholomorphic) :
    CupComparison A H :=
  Classical.choice (OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomology.CM.abelian_exterior_cohomology A H hh ha)

variable {A : AbelianVariety} {H : HodgeOne A} {K ι : Type*}
  [Field K] [Algebra ℚ K] [LinearOrder ι]

noncomputable def abelianH2ScalarExterior (C : CupComparison A H)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) :
    (⋀[K]^2 (K ⊗[ℚ] A.variety.rationalCohomology 1)) ≃ₗ[K]
      K ⊗[ℚ] A.variety.rationalCohomology 2 :=
  (exteriorSquareBaseChange K b).trans ((C.rational 2).baseChange ℚ K _ _)

theorem abelianH2ScalarExterior_wedgeBasis (C : CupComparison A H)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (s : Set.powersetCard ι 2) :
    abelianH2ScalarExterior C b ((b.baseChange K).exteriorPower 2 s) =
      (1 : K) ⊗ₜ[ℚ] A.rationalH1Cup 2 (fun i => b (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  rw [abelianH2ScalarExterior, LinearEquiv.trans_apply, exteriorSquareBaseChange_wedgeBasis,
    LinearEquiv.baseChange_tmul, exteriorPower.basis_apply, exteriorPower.ιMulti_family, C.wedge]
  rfl

/-- The faithful matrix comparison for endomorphisms of actual `H²`,
after extending coefficients. -/
noncomputable def abelianH2EndomorphismMatrix (C : CupComparison A H)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    (split : Basis FactorWord K (K ⊗[ℚ] A.variety.rationalCohomology 1)) :
    Module.End K (K ⊗[ℚ] A.variety.rationalCohomology 2) →ₗ[K] ExteriorInvariants.FourfoldMatrix K :=
  (endomorphismMatrixLinear split).comp ((abelianH2ScalarExterior C b).symm.conj.toLinearMap)

theorem abelianH2EndomorphismMatrix_injective (C : CupComparison A H)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    (split : Basis FactorWord K (K ⊗[ℚ] A.variety.rationalCohomology 1)) :
    Function.Injective (abelianH2EndomorphismMatrix C b split) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  exact (endomorphismMatrix_injective split).comp ((abelianH2ScalarExterior C b).symm.conj.injective)

theorem abelianH2EndomorphismMatrix_supported (C : CupComparison A H)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    (split : Basis FactorWord K (K ⊗[ℚ] A.variety.rationalCohomology 1))
    (f : Module.End K (K ⊗[ℚ] A.variety.rationalCohomology 2)) :
    ExteriorInvariants.exteriorProjector * abelianH2EndomorphismMatrix C b split f =
      abelianH2EndomorphismMatrix C b split f := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  exact exteriorProjector_mul_endomorphismMatrix split ((abelianH2ScalarExterior C b).symm.conj f)

/-- Intertwining the exterior action through the actual cup comparison
gives the commutation relation in the split tensor model. -/
theorem abelianH2EndomorphismMatrix_commute (C : CupComparison A H)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    (split : Basis FactorWord K (K ⊗[ℚ] A.variety.rationalCohomology 1))
    (f : Module.End K (K ⊗[ℚ] A.variety.rationalCohomology 2))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h : Commute ((abelianH2ScalarExterior C b).symm.conj f)
      (exteriorPower.map 2 (factorAction split M))) :
    Commute (abelianH2EndomorphismMatrix C b split f) (tensorPower (I := Fin 2) M) :=
  endomorphismMatrix_commute split _ M h

#print axioms geometricCupComparison
#print axioms abelianH2ScalarExterior_wedgeBasis
#print axioms abelianH2EndomorphismMatrix_supported
#print axioms abelianH2EndomorphismMatrix_commute

end

end Mumford.ExteriorSquare
