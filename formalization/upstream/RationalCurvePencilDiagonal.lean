import MumfordUpstream.CurveBlochSrinivasConiveau
import MumfordUpstream.ReciprocalPencilDivisor
import OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution
import OAI.AlgebraicGeometry.CycleClass.Geometric.StratumClosure
import OAI.AlgebraicGeometry.CycleClass.Thom.PrincipalDescent
import OAI.AlgebraicGeometry.Cycles.Functoriality.DimensionPreserving
import OAI.AlgebraicGeometry.Cycles.Functoriality.SupportClass

/-! The principal fibres of a rational-curve pencil give the Betti
decomposition of the diagonal once their components over the common
open are identified. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory TopologicalSpace
open Mumford.Coniveau
open Mumford.GeometricCorrespondences
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Divisors.LineBundles.RationalDivisorRestriction.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.RegularDivisor.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance (T : Variety) : AlgebraicGeometry.IsNoetherian T.carrier :=
  T.presentation.projective.isNoetherian

private abbrev supportScheme {T : Variety} (Z : IrreducibleCloseds T.carrier) :=
  CycleClass.Geometric.GenericPoint.reducedSupportScheme Z

private theorem principalDivisorCoefficient_eq_pointPushforward
    (T : Variety) (Z C : IrreducibleCloseds T.carrier) (g : (supportScheme Z).functionField) :
    CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient T.presentation Z g C =
      Finsupp.mapDomain (CycleClass.Geometric.GenericPoint.reducedSupportι Z)
        (rationalPrincipalPointDivisor (supportScheme Z) g)
        (CycleClass.Thom.IntersectionGeometry.supportPoint C) := by
  let κ := CycleClass.Geometric.GenericPoint.reducedSupportι Z
  let x := CycleClass.Thom.IntersectionGeometry.supportPoint C
  by_cases hx : x ∈ Set.range κ
  · obtain ⟨u, hu⟩ := hx
    change CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient T.presentation Z g C =
      Finsupp.mapDomain κ (rationalPrincipalPointDivisor (supportScheme Z) g) x
    rw [← hu, Finsupp.mapDomain_apply_of_injective κ.isClosedEmbedding.injective,
      rationalPrincipalPointDivisor_apply]
    exact CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient_at_image
      T.presentation Z g C u hu
  · have hZ : CycleClass.Thom.IntersectionGeometry.supportPoint C ∉ (Z : Set T.carrier) := by
      rw [← CycleClass.Geometric.GenericPoint.range_reducedSupportι Z]
      exact hx
    change CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient T.presentation Z g C =
      Finsupp.mapDomain κ (rationalPrincipalPointDivisor (supportScheme Z) g) x
    rw [Finsupp.mapDomain_of_notMem_range _ _ hx]
    simp only [CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient, dif_neg hZ]

/-- The finite support of the divisor coefficients comes from the
principal point divisor on the actual reduced support. -/
def principalPencilCycle (T : Variety) (p : ℕ) (Z : IrreducibleCloseds T.carrier)
    (g : (supportScheme Z).functionField) : RationalDimensionCycle T p :=
  Finsupp.comapDomain (DimensionCycleSupport.genericPointEmbedding T p)
    (Finsupp.mapDomain (CycleClass.Geometric.GenericPoint.reducedSupportι Z)
      (rationalPrincipalPointDivisor (supportScheme Z) g))
    (DimensionCycleSupport.genericPointEmbedding T p).injective.injOn

theorem principalPencilCycle_apply (T : Variety) (p : ℕ) (Z : IrreducibleCloseds T.carrier)
    (g : (supportScheme Z).functionField) (C : DimensionCycleSupport T p) :
    principalPencilCycle T p Z g C =
      CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient T.presentation Z g C.val := by
  rw [principalPencilCycle, Finsupp.comapDomain_apply]
  exact (principalDivisorCoefficient_eq_pointPushforward T Z C.val g).symm

/-- The coefficient used by geometric cycle-class descent is the
difference of the two regular divisor cycles on the pencil charts,
after their inclusions into the compact support and the ambient scheme. -/
theorem principalDivisorCoefficient_eq_reciprocalCharts
    (T : Variety) (Z C : IrreducibleCloseds T.carrier) {U V : Scheme.{0}}
    [IsIntegral U] [IsIntegral V] [AlgebraicGeometry.IsNoetherian U]
    [AlgebraicGeometry.IsNoetherian V]
    (i : U ⟶ supportScheme Z) (j : V ⟶ supportScheme Z)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hCover : ∀ x : supportScheme Z, x ∈ Set.range i ∨ x ∈ Set.range j)
    (a : Γ(U, ⊤)) (ha : a ≠ 0) (b : Γ(V, ⊤)) (hb : b ≠ 0)
    (g : (supportScheme Z).functionField)
    (hFinite : openFunctionFieldMap i g = globalFunctionFieldElement U a)
    (hInfinite : openFunctionFieldMap j g⁻¹ = globalFunctionFieldElement V b) :
    CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient T.presentation Z g C =
      Finsupp.mapDomain (CycleClass.Geometric.GenericPoint.reducedSupportι Z)
        (Finsupp.mapDomain i (rationalPrincipalPointDivisor U (globalFunctionFieldElement U a)) -
          Finsupp.mapDomain j (rationalPrincipalPointDivisor V (globalFunctionFieldElement V b)))
        (CycleClass.Thom.IntersectionGeometry.supportPoint C) := by
  rw [principalDivisorCoefficient_eq_pointPushforward,
    principalPointDivisor_eq_reciprocalRegularDivisors i j hCover a ha b hb g hFinite hInfinite]

/-- Proper pushforward of the fundamental cycle of the right graph. -/
def projectiveRightGraphCycle (X : Variety) (f : X.toOver ⟶ X.toOver) :
    RationalDimensionCycle (nativeProduct X X) X.complexDimension :=
  let j : X.toOver ⟶ (nativeProduct X X).toOver := lift f (𝟙 X.toOver)
  UnitCap.cyclePushforward j (projectiveMap_isProper (X := X) (Y := nativeProduct X X) j) 0 X.complexDimension
    (by rw [nativeProduct_dim, Nat.zero_add])
    (Finsupp.single (Cycles.Functoriality.Support.Construction.fullCycleSupport X) 1)

theorem projectiveRightGraphCycle_class (X : Variety) (f : X.toOver ⟶ X.toOver) :
    (nativeProduct X X).rationalCycleClass X.complexDimension (projectiveRightGraphCycle X f) =
      projectiveRightGraphClass X f := by
  let j : X.toOver ⟶ (nativeProduct X X).toOver := lift f (𝟙 X.toOver)
  let hdeg : 0 + (nativeProduct X X).complexDimension = X.complexDimension + X.complexDimension :=
    by rw [nativeProduct_dim, Nat.zero_add]
  unfold projectiveRightGraphCycle
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric,
    DimensionPreserving.Construction.cycleClass_proper_pushforward,
    Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricCycleClassMap_single,
    one_smul, SupportClass.Construction.fullCycleSupport_geometricCycleClass]
  exact DFunLike.congr_fun
    (evenPushforward_eq_native j (projectiveMap_isProper j) 0 X.complexDimension
      (2 * X.complexDimension) hdeg (by omega) (by rw [nativeProduct_dim]; omega))
    (UnitCap.cohomologyUnit X)

/-- For two cycles whose difference is a principal divisor on one
irreducible support, their proper pushforwards have the same Betti class. -/
theorem principalFibre_pushforward_cycleClass_eq {T Y : Variety}
    (f : T.toOver ⟶ Y.toOver) (p q : ℕ)
    (hdeg : p + Y.complexDimension = q + T.complexDimension)
    (Z : IrreducibleCloseds T.carrier) (hZ : dimensionCodimension T Z + 1 = p)
    (g : (CycleClass.Geometric.GenericPoint.reducedSupportScheme Z).functionField) (hg : g ≠ 0)
    (a b : RationalDimensionCycle T p)
    (h : ∀ C, (a - b) C = CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient
      T.presentation Z g C.val) :
    Y.rationalCycleClass q (UnitCap.cyclePushforward f (projectiveMap_isProper f) p q hdeg a) =
      Y.rationalCycleClass q (UnitCap.cyclePushforward f (projectiveMap_isProper f) p q hdeg b) := by
  have he := CycleClass.Thom.PrincipalDescent.Constructions.integralPrincipalDivisor_geometricClass_zero
    T Z p hZ g hg (a - b) h
  rw [map_sub, sub_eq_zero] at he
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric,
    DimensionPreserving.Construction.cycleClass_proper_pushforward,
    DimensionPreserving.Construction.cycleClass_proper_pushforward, he]

/-- A pushforward coefficient over a generic point sees only source
components mapping over that generic point. -/
theorem cyclePushforward_apply_eq_of_generic_agreement {T Y X : Variety}
    (f : T.toOver ⟶ Y.toOver) (r : Y.toOver ⟶ X.toOver) (p q : ℕ)
    (hdeg : p + Y.complexDimension = q + T.complexDimension)
    (a b : RationalDimensionCycle T p) (C : DimensionCycleSupport Y q)
    (hC : r.left C.genericPoint = genericPoint X.carrier)
    (h : ∀ D : DimensionCycleSupport T p, r.left (f.left D.genericPoint) = genericPoint X.carrier →
      a D = b D) :
    UnitCap.cyclePushforward f (projectiveMap_isProper f) p q hdeg a C =
      UnitCap.cyclePushforward f (projectiveMap_isProper f) p q hdeg b C := by
  classical
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub]
  simp only [UnitCap.cyclePushforward, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro D hD
  have hn : r.left (f.left D.genericPoint) ≠ genericPoint X.carrier := by
    intro hGen
    exact Finsupp.mem_support_iff.mp hD (sub_eq_zero.mpr (h D hGen))
  simp only [Finsupp.smul_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  unfold UnitCap.cyclePushforwardGenerator
  split_ifs
  · rw [Finsupp.single_eq_of_ne]
    intro e
    apply hn
    have hp := congrArg (DimensionCycleSupport.genericPoint : DimensionCycleSupport Y q → Y.carrier) e
    change C.genericPoint =
      (irreducibleSetEquivPoints (irreducibleSetEquivPoints.symm (f.left D.genericPoint))) at hp
    let eY : IrreducibleCloseds Y.carrier ≃o Y.carrier := irreducibleSetEquivPoints
    have hPoint := hp.trans (eY.apply_symm_apply (f.left D.genericPoint))
    exact (congrArg r.left hPoint.symm).trans hC
  · rfl

/-- The principal-pencil argument only needs the two graph coefficients
over the generic point in the second factor. The common support of the
remaining cycle is formed by taking the actual images of its components. -/
theorem exists_supported_diagonal_of_generic_pencil {X T : Variety}
    (x : schemeComplexPoints X.toOver)
    (f : T.toOver ⟶ (nativeProduct X X).toOver) (p : ℕ)
    (hdeg : p + (nativeProduct X X).complexDimension = X.complexDimension + T.complexDimension)
    (Z : IrreducibleCloseds T.carrier) (hZ : dimensionCodimension T Z + 1 = p)
    (g : (CycleClass.Geometric.GenericPoint.reducedSupportScheme Z).functionField) (hg : g ≠ 0)
    (a b : RationalDimensionCycle T p)
    (h : ∀ C, (a - b) C = CycleClass.Thom.IntersectionGeometry.principalDivisorCoefficient
      T.presentation Z g C.val)
    (e : ℚ) (he : e ≠ 0)
    (h₀ : ∀ C : DimensionCycleSupport (nativeProduct X X) X.complexDimension,
      (nativeProductSnd X X).left C.genericPoint = genericPoint X.carrier →
      UnitCap.cyclePushforward f (projectiveMap_isProper f) p X.complexDimension hdeg a C =
        e * projectiveRightGraphCycle X (𝟙 X.toOver) C)
    (h₁ : ∀ C : DimensionCycleSupport (nativeProduct X X) X.complexDimension,
      (nativeProductSnd X X).left C.genericPoint = genericPoint X.carrier →
      UnitCap.cyclePushforward f (projectiveMap_isProper f) p X.complexDimension hdeg b C =
        e * projectiveRightGraphCycle X (constantPoint X x) C) :
    ∃ (D : Mumford.Coniveau.Support X 1)
      (z : RationalDimensionCycle (nativeProduct X X) X.complexDimension),
      (∀ C ∈ z.support, Set.MapsTo (pointsMap (nativeProductSnd X X))
        (Set.range C.analyticInclusion) D.points) ∧
      (nativeProduct X X).rationalCycleClass X.complexDimension z =
        projectiveRightGraphClass X (𝟙 X.toOver) - projectiveRightGraphClass X (constantPoint X x) := by
  classical
  let F := UnitCap.cyclePushforward f (projectiveMap_isProper f) p X.complexDimension hdeg
  let R₀ := projectiveRightGraphCycle X (𝟙 X.toOver)
  let R₁ := projectiveRightGraphCycle X (constantPoint X x)
  let z := e⁻¹ • (e • (R₀ - R₁) - (F a - F b))
  have hz (C : DimensionCycleSupport (nativeProduct X X) X.complexDimension)
      (hC : C ∈ z.support) :
      (nativeProductSnd X X).left C.genericPoint ≠ genericPoint X.carrier := by
    intro hDom
    apply (Finsupp.mem_support_iff.mp hC)
    dsimp only [z]
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
      show F a C = e * R₀ C from h₀ C hDom, show F b C = e * R₁ C from h₁ C hDom,
      mul_sub, sub_self, mul_zero]
  obtain ⟨D, hD⟩ := Mumford.Coniveau.exists_support_of_nondominant_cycle
    (nativeProductSnd X X) (projectiveMap_isProper (nativeProductSnd X X)) z hz
  refine ⟨D, z, hD, ?_⟩
  have hsame := principalFibre_pushforward_cycleClass_eq f p X.complexDimension hdeg Z hZ g hg a b h
  change (nativeProduct X X).rationalCycleClass X.complexDimension (F a) =
    (nativeProduct X X).rationalCycleClass X.complexDimension (F b) at hsame
  dsimp only [z]
  rw [map_smul, map_sub, map_smul, map_sub, map_sub, hsame, sub_self, sub_zero,
    smul_smul, inv_mul_cancel₀ he, one_smul]
  exact congrArg₂ (· - ·) (projectiveRightGraphCycle_class X (𝟙 X.toOver))
    (projectiveRightGraphCycle_class X (constantPoint X x))

#print axioms projectiveRightGraphCycle_class
#print axioms principalDivisorCoefficient_eq_reciprocalCharts
#print axioms principalPencilCycle_apply
#print axioms principalFibre_pushforward_cycleClass_eq
#print axioms cyclePushforward_apply_eq_of_generic_agreement
#print axioms exists_supported_diagonal_of_generic_pencil

end
end Mumford.Betti
