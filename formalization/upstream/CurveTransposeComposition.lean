import MumfordUpstream.CurveCorrespondence
import MumfordUpstream.NativeGradedProductKernels

/-! # Composition of a transposed curve kernel with a divisor kernel -/

namespace Mumford.Betti

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory AlgebraicGeometry
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open Products.CupCohomology Products.CupCohomologyAlgebra
open Cohomology.Singular.EvaluationNaturality
open Mumford.GeometricCorrespondences Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev cup (V : Variety) (p q : ℕ) :=
  singularCohomologyCup (R := ℚ) (TopCat.of V.analyticSpace) p q

private abbrev unit (V : Variety) :=
  singularCohomologyCupUnit (R := ℚ) (TopCat.of V.analyticSpace)

/-- Evaluation of the contravariant composition law for native pullback. -/
theorem pullback_comp_eval {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (n : ℕ) (z : Z.rationalCohomology n) : pullback f n (pullback g n z) = pullback (f ≫ g) n z := by
  let F := OAI.AlgebraicGeometry.Betti.Scheme.schemeBettiFunctor (ModuleCat.of ℚ ℚ) n
  exact (ConcreteCategory.congr_hom (F.map_comp g.op f.op) z).symm

private theorem pullback_cup {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (p q : ℕ)
    (a : Y.rationalCohomology p) (b : Y.rationalCohomology q) :
    pullback f (p + q) (cup Y p q a b) = cup X p q (pullback f p a) (pullback f q b) :=
  Kunneth.CupPullbackSingular.Construction.CupPullback.singularCohomologyCup_pullback (pointsMap f) p q a b

/-- Evaluation of the composition law for native proper pushforward. -/
theorem pushforward_comp_eval {X Y Z : Variety} (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (p q r n : ℕ) (hp : p + n = 2 * X.complexDimension) (hq : q + n = 2 * Y.complexDimension)
    (hr : r + n = 2 * Z.complexDimension) (a : X.rationalCohomology p) :
    pushforward g q r n hq hr (pushforward f p q n hp hq a) = pushforward (f ≫ g) p r n hp hr a :=
  DFunLike.congr_fun (pushforward_comp f g p q r n hp hq hr) a

/-- Poincaré pushforward along the identity is the identity on classes. -/
theorem pushforward_id (X : Variety) (p n : ℕ) (h : p + n = 2 * X.complexDimension)
    (a : X.rationalCohomology p) : pushforward (𝟙 X.toOver) p p n h h a = a := by
  apply (ConcreteCategory.bijective_of_isIso (X.poincareDuality p n h).hom).injective
  rw [poincareDuality_pushforward]
  have hh : pointsMap (𝟙 X.toOver) = 𝟙 (TopCat.of X.analyticSpace) := CategoryTheory.Functor.map_id _ _
  rw [hh]
  change simplicialHomologyPushforward (R := ℚ) (TopCat.toSSet.map
    (𝟙 (TopCat.of X.analyticSpace))) n ((X.poincareDuality p n h).hom a) = _
  simp only [CategoryTheory.Functor.map_id, simplicialHomologyPushforward, simplicialScalarChainMap,
    SSet.chainComplexMap, HomologicalComplex.homologyMap_id]
  rfl

private theorem pushforward_eq_complement {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (p q : ℕ)
    {n n' : ℕ} (h : n = n') (hX : p + n = 2 * X.complexDimension) (hY : q + n = 2 * Y.complexDimension)
    (hX' : p + n' = 2 * X.complexDimension) (hY' : q + n' = 2 * Y.complexDimension)
    (a : X.rationalCohomology p) : pushforward f p q n hX hY a = pushforward f p q n' hX' hY' a := by
  cases h
  rfl

private theorem externalCup_unit_right (X Y : Variety) (n : ℕ) (a : X.rationalCohomology n) :
    nativeExternalCup X Y n 0 (a ⊗ₜ[ℚ] unit Y) = pullback (nativeProductFst X Y) n a := by
  change cup (nativeProduct X Y) n 0 (pullback (nativeProductFst X Y) n a)
    (pullback (nativeProductSnd X Y) 0 (unit Y)) = _
  rw [pullback_cupUnit]
  exact cohomologyCup_cupUnit (TopCat.toSSet.obj (TopCat.of (nativeProduct X Y).analyticSpace)) _

private theorem commute_2_odd (V : Variety) (p : ℕ) (a : V.rationalCohomology 2)
    (b : V.rationalCohomology p) :
    cohomologyCast (TopCat.toSSet.obj (TopCat.of V.analyticSpace)) (ModuleCat.of ℚ ℚ) (Nat.add_comm 2 p)
      (cup V 2 p a b) = cup V p 2 b a := by
  have h := Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (TopCat.of V.analyticSpace) b a
  have hSign : (-1 : ℚ) ^ (p * 2) = 1 := by rw [Nat.mul_comm p 2, pow_mul]; norm_num
  rw [hSign, one_smul] at h
  exact h.symm

private theorem cup_62_5_swap (V : Variety) (a : V.rationalCohomology 6)
    (b : V.rationalCohomology 2) (c : V.rationalCohomology 5) :
    cup V 8 5 (cup V 6 2 a b) c = cup V 11 2 (cup V 6 5 a c) b := by
  let T := TopCat.toSSet.obj (TopCat.of V.analyticSpace)
  have h₁ : cup V 8 5 (cup V 6 2 a b) c = cup V 6 7 a (cup V 2 5 b c) :=
    cohomologyCup_assoc T a b c
  have h₂ : cup V 2 5 b c = cup V 5 2 c b := commute_2_odd V 5 b c
  have h₃ : cup V 11 2 (cup V 6 5 a c) b = cup V 6 7 a (cup V 5 2 c b) :=
    cohomologyCup_assoc T a c b
  rw [h₁, h₂, ← h₃]

/-- Maps over the complex base between these projective varieties are proper. -/
theorem projectiveMap_isProper {X Y : Variety} (f : X.toOver ⟶ Y.toOver) : IsProper f.left := by
  have hp : IsProper (f.left ≫ Y.structureMap) := by
    rw [show f.left ≫ Y.structureMap = X.structureMap from f.w]
    exact X.presentation.isProper
  exact @IsProper.of_comp _ _ _ f.left Y.structureMap hp Y.presentation.isProper.toIsSeparated

/-- A true divisor kernel on a curve times the target represents its
degree-one correspondence action. -/
def curveDivisorAction (C A : Variety) (n : ℕ) (hC : C.complexDimension = 1)
    (hA : 1 + n = 2 * A.complexDimension) (D : RationalDimensionCycle (nativeProduct C A) 1) :
    C.rationalCohomology 1 →ₗ[ℚ] A.rationalCohomology 1 :=
  rationalGradedCycleAction (nativeProductFst C A) (nativeProductSnd C A) 1 1 1 n
    (by rw [nativeProduct_dim, hC]; omega) hA D

/-- Standard composition of a transposed curve-to-fivefold cycle with a
divisor kernel. The common-product cup is algebraic and its proper
pushforward supplies the indicated actual cycle on the fivefold times the
target. The single product normalization is absorbed in that cycle. -/
theorem exists_curveTranspose_divisor_kernel {C X A : Variety}
    [PathConnectedSpace C.analyticSpace] [PathConnectedSpace X.analyticSpace] [PathConnectedSpace A.analyticSpace]
    (Z : CurveCorrespondence C X) (n : ℕ) (hA : 1 + n = 2 * A.complexDimension)
    (D : RationalDimensionCycle (nativeProduct C A) 1) :
    ∃ k : RationalDimensionCycle (nativeProduct X A) 3,
      rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim, Z.targetDimension]; omega) hA k =
      (curveDivisorAction C A n Z.curveDimension hA D).comp Z.transpose := by
  let Q := Z.product
  let R := nativeProduct C A
  let S := nativeProduct X A
  let T := nativeProduct Q A
  let f := nativeProductFst Q A
  let g := nativeProductSnd Q A
  let jX : T.toOver ⟶ S.toOver := lift (f ≫ Z.second) g
  let jC : T.toOver ⟶ R.toOver := lift (f ≫ Z.first) g
  have jX₁ : jX ≫ nativeProductFst X A = f ≫ Z.second := lift_fst _ _
  have jX₂ : jX ≫ nativeProductSnd X A = g := lift_snd _ _
  have jC₁ : jC ≫ nativeProductFst C A = f ≫ Z.first := lift_fst _ _
  have jC₂ : jC ≫ nativeProductSnd C A = g := lift_snd _ _
  have hQ : Q.complexDimension = 6 := Z.productDimension
  have hR : R.complexDimension = 1 + A.complexDimension := (nativeProduct_dim C A).trans (by rw [Z.curveDimension])
  have hS : S.complexDimension = 5 + A.complexDimension := (nativeProduct_dim X A).trans (by rw [Z.targetDimension])
  have hR' : (nativeProduct C A).complexDimension = 1 + A.complexDimension := hR
  have hS' : (nativeProduct X A).complexDimension = 5 + A.complexDimension := hS
  have hT : T.complexDimension = 6 + A.complexDimension := (nativeProduct_dim Q A).trans (by rw [hQ])
  let aZ := Q.rationalCycleClass 3 Z.cycle
  let bD := R.rationalCycleClass 1 D
  let γ := cup T 6 2 (pullback f 6 aZ) (pullback jC 2 bD)
  have hZa : aZ ∈ Q.geometricAlgebraicClasses 3 := by
    change Q.rationalCycleClass 3 Z.cycle ∈ _
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact ⟨Z.cycle, rfl⟩
  have hDa : bD ∈ R.geometricAlgebraicClasses 1 := by
    change R.rationalCycleClass 1 D ∈ _
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    exact ⟨D, rfl⟩
  have hγ : γ ∈ T.geometricAlgebraicClasses 4 :=
    evenCup_preserves_algebraic T 3 1 _ _ (evenPullback_preserves_algebraic f 3 aZ hZa)
      (evenPullback_preserves_algebraic jC 1 bD hDa)
  have hjX : 4 + S.complexDimension = 3 + T.complexDimension := by omega
  let pX := Cycles.Functoriality.UnitCap.cohomologyPushforward jX (projectiveMap_isProper jX) 4 3 hjX
  have hAlgebraic : pX γ ∈ S.geometricAlgebraicClasses 3 := by
    apply CycleOperations.CM.Construction.rational_pushforward_algebraic
      Cycles.Functoriality.DimensionPreserving.Construction.cycleClass_proper_pushforward
    exact hγ
  obtain ⟨k, hk⟩ := hAlgebraic
  have hk' : S.rationalCycleClass 3 k = pushforward jX 8 6 (5 + n) (by omega) (by omega) γ := by
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
    have hf := evenPushforward_eq_native jX (projectiveMap_isProper jX) 4 3 (5 + n) hjX (by omega) (by omega)
    exact hk.trans (DFunLike.congr_fun hf γ)
  let : PathConnectedSpace Q.analyticSpace := projectiveProduct_pathConnected Z.first Z.second Z.isProduct
  let : PathConnectedSpace T.analyticSpace := projectiveProduct_pathConnected f g (nativeProductLimit Q A)
  let : PathConnectedSpace R.analyticSpace := projectiveProduct_pathConnected (nativeProductFst C A)
    (nativeProductSnd C A) (nativeProductLimit C A)
  obtain ⟨κ, hκ, hprod⟩ := exists_product_pushforward_factor f g (nativeProductFst C A) (nativeProductSnd C A)
    (nativeProductPointIso Q A) (nativeProductPointIso C A)
    (nativeProductPointIso_fst Q A) (nativeProductPointIso_snd Q A)
    (nativeProductPointIso_fst C A) (nativeProductPointIso_snd C A) (nativeProduct_dim Q A) (nativeProduct_dim C A)
  refine ⟨κ⁻¹ • k, ?_⟩
  apply LinearMap.ext
  intro a
  rw [rationalGradedCycleAction_smul]
  let V := cup Q 6 5 aZ (pullback Z.second 5 a)
  let a' := Z.transpose a
  have hFour : pushforward jC 11 1 (2 + n) (by omega) (by omega) (pullback f 11 V) =
      κ • pullback (nativeProductFst C A) 1 a' := by
    have h := hprod Z.first (𝟙 A.toOver) jC jC₁ (by simpa only [Category.comp_id] using jC₂)
      11 0 1 0 1 (1 + n) (by omega) (by omega) (by simp [Z.curveDimension]) (by omega) V (unit A)
    rw [pushforward_id] at h
    change pushforward jC 11 1 (1 + (1 + n)) (by omega) (by omega)
      (nativeExternalCup Q A 11 0 (V ⊗ₜ[ℚ] unit A)) =
      κ • nativeExternalCup C A 1 0 (a' ⊗ₜ[ℚ] unit A) at h
    rw [externalCup_unit_right, externalCup_unit_right] at h
    refine (pushforward_eq_complement jC 11 1 (show 2 + n = 1 + (1 + n) by omega)
      (by omega) (by omega) (by omega) (by omega) _).trans ?_
    exact h
  have hSwap : cup T 8 5 γ (pullback jX 5 (pullback (nativeProductFst X A) 5 a)) =
      cup T 11 2 (pullback f 11 V) (pullback jC 2 bD) := by
    rw [pullback_comp_eval, jX₁, ← pullback_comp_eval]
    change cup T 8 5 (cup T 6 2 (pullback f 6 aZ) (pullback jC 2 bD))
      (pullback f 5 (pullback Z.second 5 a)) = _
    rw [cup_62_5_swap]
    change cup T 11 2 (cup T 6 5 (pullback f 6 aZ) (pullback f 5 (pullback Z.second 5 a))) _ =
      cup T 11 2 (pullback f 11 (cup Q 6 5 aZ (pullback Z.second 5 a))) _
    exact congrArg (fun z => cup T 11 2 z (pullback jC 2 bD))
      (pullback_cup f 6 5 aZ (pullback Z.second 5 a)).symm
  have hComp : rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
      (by omega) hA k a = κ • curveDivisorAction C A n Z.curveDimension hA D a' := by
    change pushforward (nativeProductSnd X A) 11 1 n (by omega) hA
      (cup S 6 5 (S.rationalCycleClass 3 k) (pullback (nativeProductFst X A) 5 a)) = _
    rw [hk', ← pushforward_cup_pullback jX 8 6 5 n (by omega) (by omega) (by omega) (by omega),
      pushforward_comp_eval, jX₂, hSwap,
      ← jC₂, ← pushforward_comp_eval jC (nativeProductSnd C A) 13 3 1 n (by omega) (by omega) hA,
      pushforward_cup_pullback jC 11 1 2 n (by omega) (by omega) (by omega) (by omega), hFour]
    change pushforward (nativeProductSnd C A) 3 1 n (by omega) hA
      (cup R 1 2 (κ • pullback (nativeProductFst C A) 1 a') bD) =
      κ • pushforward (nativeProductSnd C A) 3 1 n (by omega) hA
        (cup R 2 1 bD (pullback (nativeProductFst C A) 1 a'))
    rw [map_smul, LinearMap.smul_apply, map_smul]
    have hs : cup R 2 1 bD (pullback (nativeProductFst C A) 1 a') =
        cup R 1 2 (pullback (nativeProductFst C A) 1 a') bD := commute_2_odd R 1 _ _
    rw [hs]
  rw [hComp, inv_smul_smul₀ hκ]
  rfl

#print axioms exists_curveTranspose_divisor_kernel

end

end Mumford.Betti
