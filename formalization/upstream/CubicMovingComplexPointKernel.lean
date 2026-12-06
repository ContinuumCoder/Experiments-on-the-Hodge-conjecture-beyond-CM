import MumfordUpstream.CubicMovingAmbientClassNormalization
import MumfordUpstream.CubicFamilyIntrinsicOddComplement

/-! Scalar extension of the native two-point kernel on the moving
compact cubic, using ordinary relative cohomology on neighborhoods. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set Opposite
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev X := ambientTop
private abbrev Z (q : CubicPlaneParameter) := range (cubicFamilyClosedInclusion q)
private abbrev O (q : CubicPlaneParameter) : Set X := (Z q)ᶜ
private abbrev s (q : CubicPlaneParameter) := movingSectionAmbientPoint q.rows q.2
private abbrev P (K : Type) [Field K] (q : CubicPlaneParameter) := relativeCohomologyPresheaf (ModuleCat.of K K) X (O q) 6
private abbrev top (K : Type) [Field K] (q : CubicPlaneParameter) :=
  relativeCohomologyPresheafTopIso (ModuleCat.of K K) X (O q) 6
private abbrev R (K : Type) [Field K] (q : CubicPlaneParameter) := relativeSingularCohomology (ModuleCat.of K K) X (O q) 6

/-- The divisor charts and the intrinsic cubic define the same open
complement in the projective ambient space. -/
theorem movingCubicComplement_eq_cubicFamilyComplement (q : CubicPlaneParameter) :
    movingCubicComplement q = cubicFamilyComplement q := by
  ext x
  change x ∉ cubicAnalyticLocus (coefficients q.rows q.2) ↔ x ∉ Z q
  exact (not_congr (Set.ext_iff.mp (cubicFamilyClosedInclusion_range q) x)).symm

/-- The ordinary complex point germ in the complement used to define
the intrinsic moving intersection cohomology. -/
def cubicFamilyComplexRelativePointGerm (q : CubicPlaneParameter) (j : Fin 2) :
    R ℂ q ⟶ (P ℂ q).stalk (s q j) :=
  (top ℂ q).inv ≫ (P ℂ q).germ ⊤ (s q j) (by trivial)

private theorem rationalRawGerm_zero (q : CubicPlaneParameter) (j : Fin 2)
    (x : R ℚ q) (h : cubicFamilyRelativePointGerm q 6 j x = 0) :
    (P ℚ q).germ ⊤ (s q j) (by trivial) ((top ℚ q).inv x) = 0 := by
  let F := TopCat.Presheaf.stalkFunctor (X := X) (ModuleCat.{0} ℚ) (s q j)
  let a := toSheafify (Opens.grothendieckTopology X) (P ℚ q)
  let t := (top ℚ q).inv x
  have ht := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens X) (s q j) (by trivial) a t
  change F.map a ((P ℚ q).germ ⊤ (s q j) (by trivial) t) = cubicFamilyRelativePointGerm q 6 j x at ht
  let : IsIso (F.map a) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (s q j) (ModuleCat.{0} ℚ) (P ℚ q)
  apply (ConcreteCategory.bijective_of_isIso (F.map a)).injective
  rw [ht,h,map_zero]

private theorem complexGerm_tmul_zero (q : CubicPlaneParameter) (j : Fin 2)
    (c : ℂ) (x : R ℚ q) (h : cubicFamilyRelativePointGerm q 6 j x = 0) :
    cubicFamilyComplexRelativePointGerm q j (relativeCohomologyCoefficientMap ℂ X (O q) 6 (c ⊗ₜ[ℚ] x)) = 0 := by
  let Q := P ℚ q
  let M := P ℂ q
  let t := (top ℚ q).inv x
  let v := (top ℂ q).inv (relativeCohomologyCoefficientMap ℂ X (O q) 6 (c ⊗ₜ[ℚ] x))
  let K (W : Opens X) := relativeCohomologyCoefficientMap ℂ (TopCat.of W) (relativeOpenSubspace (O q) W) 6
  have hq : Q.germ ⊤ (s q j) (by trivial) t = Q.germ ⊤ (s q j) (by trivial) 0 :=
    (rationalRawGerm_zero q j x h).trans (map_zero _).symm
  obtain ⟨W,hW,f,g,hfg⟩ := Q.germ_eq (s q j) (by trivial) (by trivial) t 0 hq
  have hz : Q.map f.op t = 0 := hfg.trans (map_zero _)
  have htop : v = K ⊤ (c ⊗ₜ[ℚ] t) :=
    relativeCohomologyCoefficientMap_naturality ℂ (Opens.inclusionTopIso X).hom (fun _ hx => hx) 6 (c ⊗ₜ[ℚ] x)
  have hres : M.map f.op (K ⊤ (c ⊗ₜ[ℚ] t)) = K W (c ⊗ₜ[ℚ] Q.map f.op t) :=
    relativeCohomologyCoefficientMap_naturality ℂ ((Opens.toTopCat X).map f) (fun _ hx => hx) 6 (c ⊗ₜ[ℚ] t)
  have hzero : M.map f.op v = 0 := by
    calc
      _ = M.map f.op (K ⊤ (c ⊗ₜ[ℚ] t)) := congrArg (M.map f.op) htop
      _ = K W (c ⊗ₜ[ℚ] Q.map f.op t) := hres
      _ = 0 := by rw [hz,TensorProduct.tmul_zero,map_zero]
  exact (M.germ_res_apply f (s q j) hW v).symm.trans ((congrArg (M.germ W (s q j) hW) hzero).trans (map_zero _))

/-- The native inclusion of complex intersection cohomology is killed
by each of the two actual complex relative germs. -/
theorem cubicFamilyComplexIH4ToRelative_point_germ_zero (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (s q))
    (j : Fin 2) (v : ComplexCubicFamilyIH4 q) :
    cubicFamilyComplexRelativePointGerm q j (cubicFamilyComplexIH4ToRelative q hJ v) = 0 := by
  let F : cubicFamilyIntersectionCohomology q 4 →ₗ[ℚ] R ℚ q := (cubicFamilyOrdinaryPointKernel q).subtype.comp
    (cubicFamilyIH4OrdinaryPointKernelDeckEquiv q hJ).toLinearMap
  change cubicFamilyComplexRelativePointGerm q j (relativeCohomologyCoefficientMap ℂ X (O q) 6 (F.baseChange ℂ v)) = 0
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul]
    apply complexGerm_tmul_zero
    have h := (cubicFamilyIH4OrdinaryPointKernelDeckEquiv q hJ x).property
    change F x ∈ (LinearMap.pi fun j => (cubicFamilyRelativePointGerm q 6 j).hom).ker at h
    exact congrFun (LinearMap.mem_ker.mp h) j

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev rel (V : Opens X) := relativeSingularCohomology C X (V : Set X) 6
private abbrev abs (V : Opens X) := Basic.singularCohomology C (TopCat.of ↥V) 5
private abbrev delta (V : Opens X) := relativeCohomologyConnecting C X (V : Set X) 5
private abbrev presheaf (V : Opens X) := relativeCohomologyPresheaf C X (V : Set X) 6

private def rawGerm (V : Opens X) (p : X) : rel V ⟶ (presheaf V).stalk p :=
  (relativeCohomologyPresheafTopIso C X (V : Set X) 6).inv ≫ (presheaf V).germ ⊤ p (by trivial)

private def relativeOpenCongr {V W : Opens X} (h : V = W) : rel W ≅ rel V := eqToIso (congrArg rel h.symm)
private def complementOpenCongr {V W : Opens X} (h : V = W) : abs W ≅ abs V := eqToIso (congrArg abs h.symm)

private theorem relativeOpenCongr_germ_zero {V W : Opens X} (h : V = W) (p : X) (v : rel W)
    (hv : rawGerm W p v = 0) : rawGerm V p ((relativeOpenCongr h).hom v) = 0 := by
  subst W
  exact hv

private theorem relativeOpenCongr_connecting {V W : Opens X} (h : V = W) (v : abs W) :
    delta V ((complementOpenCongr h).hom v) = (relativeOpenCongr h).hom (delta W v) := by
  subst W
  rfl

private abbrev sign : X ⟶ X := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private def signBetti (V : Opens X) (h : MapsTo sign (V : Set X) (V : Set X)) : abs V ⟶ abs V :=
  Functor.singularCohomologyPullback C
    (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap sign h) 5

private theorem complementOpenCongr_sign {V W : Opens X} (h : V = W) (hv : MapsTo sign (V : Set X) (V : Set X))
    (hw : MapsTo sign (W : Set X) (W : Set X)) (v : abs W) :
    signBetti V hv ((complementOpenCongr h).hom v) = (complementOpenCongr h).hom (signBetti W hw v) := by
  subst W
  rfl

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = movingMarks q)

private abbrev e := movingCubicComplement_eq_cubicFamilyComplement q

/-- The native inclusion into relative Betti cohomology of the actual
algebraic moving complement. -/
def movingComplexIH4ToRelative : ComplexCubicFamilyIH4 q →ₗ[ℂ] rel (movingCubicComplement q) :=
  (relativeOpenCongr (e q)).hom.hom.comp (cubicFamilyComplexIH4ToRelative q hJ)

theorem movingComplexIH4ToRelative_injective : Function.Injective (movingComplexIH4ToRelative q hJ) :=
  (ConcreteCategory.bijective_of_isIso (relativeOpenCongr (e q)).hom).injective.comp
    (cubicFamilyComplexIH4ToRelative_injective q hJ)

theorem movingComplexIH4ToRelative_germ_zero (v : ComplexCubicFamilyIH4 q) (j : Fin 2) :
    movingAmbientRelativePointGerm q j (movingComplexIH4ToRelative q hJ v) = 0 :=
  relativeOpenCongr_germ_zero (e q) (s q j) (cubicFamilyComplexIH4ToRelative q hJ v)
    (cubicFamilyComplexIH4ToRelative_point_germ_zero q hJ j v)

/-- The usual odd complement lift of native intersection cohomology
on the same actual complement used for algebraic and pole comparisons. -/
def movingOddIH4ToComplement : cubicFamilyOddIH4 q →ₗ[ℂ] abs (movingCubicComplement q) :=
  (complementOpenCongr (e q)).hom.hom.comp ((Submodule.subtype _).comp (cubicFamilyOddIH4ToComplement q hJ))

theorem movingOddIH4ToComplement_connecting (v : cubicFamilyOddIH4 q) :
    delta (movingCubicComplement q) (movingOddIH4ToComplement q hJ v) = movingComplexIH4ToRelative q hJ v.val := by
  change delta (movingCubicComplement q) ((complementOpenCongr (e q)).hom (cubicFamilyOddIH4ToComplement q hJ v).val) =
    (relativeOpenCongr (e q)).hom (cubicFamilyComplexIH4ToRelative q hJ v.val)
  rw [relativeOpenCongr_connecting]
  exact congrArg (relativeOpenCongr (e q)).hom (cubicFamilyOddIH4ToComplement_connecting q hJ v)

theorem movingOddIH4ToComplement_sign (v : cubicFamilyOddIH4 q) :
    movingComplementBettiSign q (movingOddIH4ToComplement q hJ v) = -movingOddIH4ToComplement q hJ v := by
  let w := cubicFamilyOddIH4ToComplement q hJ v
  let hw := cubicFamilyAmbientDeck_mapsTo_complement q
  have hl : signBetti (cubicFamilyComplement q) hw w.val = -w.val :=
    (MumfordUpstream.CubicOddRelativeCohomology.mem_negativeSubmodule _ _).mp w.property
  change signBetti (movingCubicComplement q) (movingCubicSign_mapsTo q) ((complementOpenCongr (e q)).hom w.val) =
    -((complementOpenCongr (e q)).hom w.val)
  exact (complementOpenCongr_sign (e q) (movingCubicSign_mapsTo q) hw w.val).trans
    ((congrArg (complementOpenCongr (e q)).hom hl).trans (map_neg _ _))

#print axioms cubicFamilyComplexIH4ToRelative_point_germ_zero
#print axioms movingComplexIH4ToRelative_germ_zero
#print axioms movingOddIH4ToComplement_connecting
#print axioms movingOddIH4ToComplement_sign

end
end MumfordUpstream.CubicAmbientTopology
