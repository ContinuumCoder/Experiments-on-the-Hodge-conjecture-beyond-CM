import Mumford.ExteriorTensor
import MumfordUpstream.ActualExteriorSquare

/-! # Tensor lifts in geometric abelian cohomology

For any complex abelian variety, the pinned cup comparison identifies
its rational Betti cohomology with the exterior powers of first
cohomology. Applying the normalized alternating section after scalar
extension gives a tensor lift in every degree used in §4.
-/

namespace Mumford.ExteriorTensor

noncomputable section

open Module OAI.AlgebraicGeometry Mumford.ExteriorSquare
open scoped TensorProduct

variable {A : AbelianVariety} {H : HodgeOne A} {K ι : Type*}
  [Field K] [Algebra ℚ K] [LinearOrder ι]

abbrev extendedH1 (K : Type*) [Field K] [Algebra ℚ K] (A : AbelianVariety) :=
  K ⊗[ℚ] A.variety.rationalCohomology 1

def abelianScalarExterior (C : CupComparison A H) (m : ℕ)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) :
    (⋀[K]^m (extendedH1 K A)) ≃ₗ[K] K ⊗[ℚ] A.variety.rationalCohomology m :=
  (exteriorBaseChange K m b).trans ((C.rational m).baseChange ℚ K _ _)

theorem abelianScalarExterior_wedgeBasis (C : CupComparison A H) (m : ℕ)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (s : Set.powersetCard ι m) :
    abelianScalarExterior (K := K) C m b ((b.baseChange K).exteriorPower m s) =
      (1 : K) ⊗ₜ[ℚ] A.rationalH1Cup m (fun i => b (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  rw [abelianScalarExterior, LinearEquiv.trans_apply, exteriorBaseChange_wedgeBasis,
    LinearEquiv.baseChange_tmul, exteriorPower.basis_apply, exteriorPower.ιMulti_family, C.wedge]
  rfl

def toCohomology (C : CupComparison A H) (m : ℕ)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) :
    ⨂[K]^m (extendedH1 K A) →ₗ[K] K ⊗[ℚ] A.variety.rationalCohomology m :=
  (abelianScalarExterior C m b).toLinearMap.comp (wedge K (extendedH1 K A) m)

def liftCohomology (C : CupComparison A H) (m : ℕ)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) :
    (K ⊗[ℚ] A.variety.rationalCohomology m) →ₗ[K] ⨂[K]^m (extendedH1 K A) :=
  (alternatingSection K (extendedH1 K A) m).comp (abelianScalarExterior C m b).symm.toLinearMap

@[simp] theorem toCohomology_liftCohomology (C : CupComparison A H) (m : ℕ)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (x : K ⊗[ℚ] A.variety.rationalCohomology m) :
    toCohomology C m b (liftCohomology C m b x) = x := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  simp [toCohomology, liftCohomology]

def cohomologyAction (C : CupComparison A H) (m : ℕ)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (T : Module.End K (extendedH1 K A)) :
    Module.End K (K ⊗[ℚ] A.variety.rationalCohomology m) :=
  (abelianScalarExterior C m b).conj (exteriorPower.map m T)

/-- The lift is equivariant for the action induced by an operator on
first cohomology. In particular, fixed classes lift to fixed tensors. -/
theorem liftCohomology_equivariant (C : CupComparison A H) (m : ℕ)
    (b : Basis ι ℚ (A.variety.rationalCohomology 1)) (T : Module.End K (extendedH1 K A))
    (x : K ⊗[ℚ] A.variety.rationalCohomology m) :
    liftCohomology C m b (cohomologyAction C m b T x) =
      PiTensorProduct.map (fun _ : Fin m => T) (liftCohomology C m b x) := by
  simp [cohomologyAction, LinearEquiv.conj_apply, liftCohomology, alternatingSection_natural]

end

#print axioms abelianScalarExterior_wedgeBasis
#print axioms toCohomology_liftCohomology
#print axioms liftCohomology_equivariant

end Mumford.ExteriorTensor
