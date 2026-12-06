import MumfordUpstream.CubicAmbientBettiBridge

/-! # The localization map in the degree used by the pole argument -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open scoped TensorProduct

noncomputable section

abbrev compactComplementTop := (TopologicalSpace.Opens.toTopCat ambientTop).obj ambientComplement

local notation "j" => ambientComplementInclusion
local notation "hj" => ambientComplementInclusion_isOpenEmbedding

/-- The actual connecting homomorphism is injective, since the degree-five
group of the ambient space vanishes. -/
theorem compactWitnessLocalizationConnecting_mono : Mono (connectingCohomology j hj 5) :=
  ((ShortComplex.mk _ _ (restrict_comp_connecting j hj 5)).exact_iff_mono
     (compactAmbientDerivedFive_isZero.eq_zero_of_src _)).mp (exact_restrict_connecting j hj 5)

abbrev ComplexComplementFive :=
  ℂ ⊗[ℚ] rationalSheafCohomology compactComplementTop 5 (constantRationalSheaf compactComplementTop)

abbrev ComplexSupportSix := ℂ ⊗[ℚ] witnessCohomologyWithSupport 6

abbrev complexLocalizationConnecting : ComplexComplementFive →ₗ[ℂ] ComplexSupportSix :=
  (connectingCohomology j hj 5).hom.baseChange ℂ

abbrev complexForgetSupportSix : ComplexSupportSix →ₗ[ℂ]
    ℂ ⊗[ℚ] rationalSheafCohomology ambientTop 6 (constantRationalSheaf ambientTop) :=
  (forgetSupportCohomology j hj 6).hom.baseChange ℂ

/-- The open and support filtration steps agree once the connecting
map is strict on the indicated steps and the ambient image vanishes. -/
def compactWitnessLocalizationFilteredEquiv (Fopen : Submodule ℂ ComplexComplementFive)
    (Fsupport : Submodule ℂ ComplexSupportSix)
    (strict : Fsupport ⊓ complexLocalizationConnecting.range = Fopen.map complexLocalizationConnecting)
    (vanishes : Fsupport.map complexForgetSupportSix ≤ ⊥) : Fopen ≃ₗ[ℂ] Fsupport := by
  have hr : restrictCohomology j hj 5 = 0 := compactAmbientDerivedFive_isZero.eq_zero_of_src _
  apply filteredConnectingEquiv (K := ℂ) j hj 5 ⊥ Fopen Fsupport ⊥ rfl rfl
  · simp [hr]
  · exact strict
  · exact vanishes

#print axioms compactWitnessLocalizationConnecting_mono
#print axioms compactWitnessLocalizationFilteredEquiv

end

end MumfordUpstream.CubicAmbientTopology
