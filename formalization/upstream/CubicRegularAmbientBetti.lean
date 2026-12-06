import MumfordUpstream.CubicAmbientFinitePointPurity
import MumfordUpstream.CubicAmbientScalarCohomology
import MumfordUpstream.CubicRegularAmbient
import MumfordUpstream.RelativeBettiCoefficientExtension
import MumfordUpstream.RelativeTripleCohomology
import OAI.AlgebraicGeometry.CycleClass.Geometric.GlobalSupportPurity

/-! Removing the two actual points preserves the ambient vanishing needed
to identify degree-five classes by their relative boundary. -/

namespace MumfordUpstream.CubicRegularAmbient

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAmbientTopology CubicAmbientPointPurity CubicAmbientSeparation
open RelativeBettiCoefficientExtension
open OAI.AlgebraicGeometry.CycleClass.Geometric.GlobalSupportPurity.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- The native relative cohomology supported at any finite set of ambient
points vanishes in degrees below the real normal dimension ten. -/
theorem ambientFiniteSupportRelative_isZero (S : Set ambientTop) (hS : S.Finite)
    (n : ℕ) (hn : n < 10) : IsZero (relativeSingularCohomology Q ambientTop Sᶜ n) := by
  let : MetrizableSpace ambientTop := compactAmbient_metrizableSpace
  let U := finiteSupportComplement S hS
  change IsZero (relativeSingularCohomology Q ambientTop (U : Set ambientTop) n)
  apply supportCohomology_isZero_of_stalk_on_support ambientTop U 10 _ n hn
  intro x hx k hk
  have hxS : x ∈ S := Classical.not_not.mp hx
  let e := SupportedStalk.supportedStalkRelativeCohomologyIso ℚ ambientTop U x k
  exact (compactAmbientRelativeFiniteSupportStalk_isZero S hS ⟨x, hxS⟩ k (by omega)).of_iso e

/-- The rational finite-support vanishing also holds with scalar
coefficients obtained by extension from the rationals. -/
theorem ambientFiniteSupportScalarRelative_isZero (K : Type) [Field K] [Algebra ℚ K]
    (S : Set ambientTop) (hS : S.Finite) (n : ℕ) (hn : n < 10) :
    IsZero (relativeSingularCohomology (ModuleCat.of K K) ambientTop Sᶜ n) := by
  let U := Sᶜ
  let V := relativeSingularCohomology Q ambientTop U n
  have hQ : IsZero V := ambientFiniteSupportRelative_isZero S hS n hn
  let : Subsingleton V := ModuleCat.subsingleton_of_isZero hQ
  let : Module.Finite ℚ V := Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] V)
    (fun x => ⟨0, Subsingleton.elim _ x⟩)
  let e := relativeCohomologyCoefficientEquiv K ambientTop U n
  exact ModuleCat.isZero_iff_subsingleton.mpr e.symm.injective.subsingleton

/-- Removing the two singular points leaves the fifth ambient Betti group
zero, with any scalar extension of the rational coefficients. -/
theorem ambientRegularBetti_five_isZero (K : Type) [Field K] [Algebra ℚ K] :
    IsZero (Basic.singularCohomology (ModuleCat.of K K) ambientRegularTop 5) := by
  let U := (ambientRegularOpen : Set ambientTop)
  let C := ModuleCat.of K K
  have hK : IsZero (relativeSingularCohomology C ambientTop U 6) :=
    ambientFiniteSupportScalarRelative_isZero K ambientCubicSingularPoints
      ambientCubicSingularPoints_finite 6 (by decide)
  exact (relativeCohomology_exact_subspace C ambientTop U 5).isZero_X₂
    ((compactAmbientScalarBetti_five_isZero K).eq_zero_of_src _)
    (hK.eq_zero_of_tgt _)

/-- The punctured ambient connecting map therefore determines an entire
fifth cohomology class on any open in that ambient space. -/
theorem ambientRegularConnecting_five_injective (K : Type) [Field K] [Algebra ℚ K]
    (V : Set ambientRegularTop) :
    Function.Injective (relativeCohomologyConnecting (ModuleCat.of K K) ambientRegularTop V 5).hom := by
  let C := ModuleCat.of K K
  let δ := relativeCohomologyConnecting C ambientRegularTop V 5
  let : Mono δ := (relativeCohomology_exact_subspace C ambientRegularTop V 5).mono_g
    ((ambientRegularBetti_five_isZero K).eq_zero_of_src _)
  exact (ModuleCat.mono_iff_injective δ).mp inferInstance

/-- Removing the two centres from the cubic support comparison preserves
the actual relative cohomology of the ambient pair through degree eight. -/
theorem ambientCubicRelativeRestriction_isIso (K : Type) [Field K] [Algebra ℚ K]
    (n : ℕ) (hn : n < 9) :
    let V := (ambientComplement : Set ambientTop)
    let j := ambientRegularOpen.inclusion'
    IsIso (relativeSingularCohomologyMap (ModuleCat.of K K) j (A := j ⁻¹' V) (B := V)
      (fun _ hx => hx) n) := by
  let h (x : ambientTop) (hx : x ∈ ambientComplement) : x ∈ ambientRegularOpen :=
    ambientComplement_le_regularOpen hx
  exact RelativeTripleLift.relativeClass_restrict_isIso_of_support_isZero
    (ModuleCat.of K K) ambientTop (fun x hx => h x hx) n
    (ambientFiniteSupportScalarRelative_isZero K ambientCubicSingularPoints
      ambientCubicSingularPoints_finite n (by omega))
    (ambientFiniteSupportScalarRelative_isZero K ambientCubicSingularPoints
      ambientCubicSingularPoints_finite (n + 1) (by omega))

#print axioms ambientFiniteSupportRelative_isZero
#print axioms ambientRegularBetti_five_isZero
#print axioms ambientRegularConnecting_five_injective
#print axioms ambientCubicRelativeRestriction_isIso

end
end MumfordUpstream.CubicRegularAmbient
