import MumfordUpstream.CubicAmbientHomology

/-! # The ambient vanishing with characteristic-zero coefficients -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalScalarExtension.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalSingularChains.Cycles
open scoped TensorProduct ChangeOfRings

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The fifth Betti group of the same compact ambient space vanishes
after any extension of rational coefficients. -/
theorem compactAmbientScalarBetti_five_isZero (K : Type) [Field K] [Algebra ℚ K] :
    IsZero (Basic.singularCohomology (ModuleCat.of K K) ambientTop 5) := by
  let Q := ModuleCat.of ℚ ℚ
  let A := ModuleCat.of K K
  let G := ModuleCat.extendScalars (algebraMap ℚ K)
  have hflat : (algebraMap ℚ K).Flat := RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℚ K)
  let : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  let : PreservesColimits G := inferInstanceAs (PreservesColimits (ModuleCat.extendScalars (algebraMap ℚ K)))
  let I := integralSingularChains ambientTop
  let R := Evaluation.singularScalarChains (R := ℚ) ambientTop
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (.down ℕ) 5
  have hQ : IsZero (R.homology 5) := (rationalizeModules.map_isZero compactAmbientHomology_five_isZero).of_iso
    ((H.mapIso (rationalSingularChainsIso ambientTop)).symm ≪≫ rationalizeHomologyIso I 5)
  let e : G.obj Q ≅ A := by
    letI : Algebra ℚ K := ((algebraMap K K).comp (algebraMap ℚ K)).toAlgebra
    exact (TensorProduct.AlgebraTensorModule.rid ℚ K K).toModuleIso
  let θ := coefficientFunctorChainsIso G Q A e (TopCat.toSSet.obj ambientTop)
  let HK := HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (.down ℕ) 5
  have hK : IsZero ((Evaluation.singularScalarChains (R := K) ambientTop).homology 5) :=
    (G.map_isZero hQ).of_iso ((HK.mapIso θ).symm ≪≫ (R.sc 5).mapHomologyIso G)
  let η := UniversalCoefficient.singularUniversalCoefficientEquiv (F := K) ambientTop 5
  rw [IsZero.iff_id_eq_zero]
  ext a
  change a = 0
  apply η.injective
  ext x
  have hx : x = 0 := congrArg (fun f => f x) (hK.eq_zero_of_src (𝟙 _))
  rw [hx, map_zero, map_zero]

#print axioms compactAmbientScalarBetti_five_isZero

end

end MumfordUpstream.CubicAmbientTopology
