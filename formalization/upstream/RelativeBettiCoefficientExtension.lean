import Mumford.DualCoefficientExtension
import OAI.AlgebraicGeometry.CycleClass.Geometric.RationalRelativeHomology
import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeUniversalCoefficientNaturality

/-! # Extending rational coefficients in relative singular cohomology -/

namespace MumfordUpstream.RelativeBettiCoefficientExtension

open CategoryTheory CategoryTheory.Limits Set
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalSingularChains.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeUniversalCoefficientNaturality.Cycles
open scoped TensorProduct ChangeOfRings

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (K : Type) [Field K] [Algebra ℚ K]

private abbrev G : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} K := ModuleCat.extendScalars (algebraMap ℚ K)
private abbrev Gc := (G K).mapHomologicalComplex (.down ℕ)

local instance : PreservesFiniteLimits (G K) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℚ K))

local instance : (G K).Additive := Functor.additive_of_preserves_binary_products _

private def scalarUnitIso : (G K).obj (ModuleCat.of ℚ ℚ) ≅ ModuleCat.of K K := by
  letI : Algebra ℚ K := ((algebraMap K K).comp (algebraMap ℚ K)).toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid ℚ K K).toModuleIso

private def absoluteChainsIso (X : TopCat.{0}) :
    (Gc K).obj ((scalarSingularChainFunctor ℚ).obj X) ≅ (scalarSingularChainFunctor K).obj X :=
  coefficientFunctorChainsIso (G K) (ModuleCat.of ℚ ℚ) (ModuleCat.of K K) (scalarUnitIso K) (TopCat.toSSet.obj X)

private theorem absoluteChainsIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Gc K).map ((scalarSingularChainFunctor ℚ).map f) ≫ (absoluteChainsIso K Y).hom =
      (absoluteChainsIso K X).hom ≫ (scalarSingularChainFunctor K).map f :=
  coefficientFunctorChainsIso_hom_naturality (G K) (ModuleCat.of ℚ ℚ) (ModuleCat.of K K)
    (scalarUnitIso K) (TopCat.toSSet.map f)

/-- Extension of scalars commutes with the genuine quotient chain complex of a pair. -/
def relativeChainsIso (X : TopCat.{0}) (U : Set X) :
    (Gc K).obj (relativeScalarChains ℚ X U) ≅ relativeScalarChains K X U :=
  PreservesCokernel.iso (Gc K) (scalarSubspaceChainInclusion ℚ X U) ≪≫
    cokernel.mapIso ((Gc K).map (scalarSubspaceChainInclusion ℚ X U)) (scalarSubspaceChainInclusion K X U)
      (absoluteChainsIso K (TopCat.of U)) (absoluteChainsIso K X)
      (absoluteChainsIso_naturality K (subspaceInclusion X U))

@[reassoc]
theorem relativeChainsIso_projection (X : TopCat.{0}) (U : Set X) :
    (Gc K).map (relativeScalarChainProjection ℚ X U) ≫ (relativeChainsIso K X U).hom =
      (absoluteChainsIso K X).hom ≫ relativeScalarChainProjection K X U := by
  dsimp only [relativeChainsIso, Iso.trans_hom, cokernel.mapIso_hom]
  rw [← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

/-- The comparison of the quotient complexes commutes with maps of actual pairs. -/
@[reassoc]
theorem relativeChainsIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U : Set X} {W : Set Y} (h : Set.MapsTo f U W) :
    (Gc K).map (relativeScalarChainsMap ℚ f h) ≫ (relativeChainsIso K Y W).hom =
      (relativeChainsIso K X U).hom ≫ relativeScalarChainsMap K f h := by
  apply (cancel_epi ((Gc K).map (relativeScalarChainProjection ℚ X U))).mp
  rw [← (Gc K).map_comp_assoc, relativeScalarChainProjection_naturality, (Gc K).map_comp_assoc,
    relativeChainsIso_projection, ← Category.assoc, absoluteChainsIso_naturality, Category.assoc,
    ← relativeScalarChainProjection_naturality, ← Category.assoc, ← relativeChainsIso_projection, Category.assoc]

/-- Relative homology commutes with the same scalar extension. -/
def relativeHomologyIso (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    (G K).obj (relativeScalarHomology ℚ X U n) ≅ relativeScalarHomology K X U n :=
  (((relativeScalarChains ℚ X U).sc n).mapHomologyIso (G K)).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (.down ℕ) n).mapIso (relativeChainsIso K X U)

@[reassoc]
theorem relativeHomologyIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U : Set X} {W : Set Y} (h : Set.MapsTo f U W) (n : ℕ) :
    (G K).map (HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f h) n) ≫
        (relativeHomologyIso K Y W n).hom =
      (relativeHomologyIso K X U n).hom ≫ HomologicalComplex.homologyMap (relativeScalarChainsMap K f h) n := by
  let a := relativeScalarChainsMap ℚ f h
  let b := relativeScalarChainsMap K f h
  let x := ((relativeScalarChains ℚ X U).sc n).mapHomologyIso (G K)
  let y := ((relativeScalarChains ℚ Y W).sc n).mapHomologyIso (G K)
  have he : (G K).map (HomologicalComplex.homologyMap a n) ≫ y.inv =
      x.inv ≫ HomologicalComplex.homologyMap ((Gc K).map a) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (.down ℕ) n).map a) (G K)
  have hf : HomologicalComplex.homologyMap ((Gc K).map a) n ≫
      HomologicalComplex.homologyMap (relativeChainsIso K Y W).hom n =
      HomologicalComplex.homologyMap (relativeChainsIso K X U).hom n ≫ HomologicalComplex.homologyMap b n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun d => HomologicalComplex.homologyMap d n) (relativeChainsIso_naturality K f h)
  change (G K).map (HomologicalComplex.homologyMap a n) ≫
      (y.inv ≫ HomologicalComplex.homologyMap (relativeChainsIso K Y W).hom n) =
    (x.inv ≫ HomologicalComplex.homologyMap (relativeChainsIso K X U).hom n) ≫ HomologicalComplex.homologyMap b n
  rw [← Category.assoc, he, Category.assoc, hf, Category.assoc]

private def tensorFunctor (a : Algebra ℚ K) : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} K := by
  letI : Algebra ℚ K := a
  exact
    { obj := fun M => ModuleCat.of K (K ⊗[ℚ] M)
      map := fun f => ModuleCat.ofHom (f.hom.baseChange K)
      map_id := fun M => by ext x; simp [LinearMap.baseChange_id]
      map_comp := fun f g => by apply ModuleCat.hom_ext; exact LinearMap.baseChange_comp _ _ }

private def scalarTensorNatIso : tensorFunctor K inferInstance ≅ G K := by
  let α : Algebra ℚ K := ((algebraMap K K).comp (algebraMap ℚ K)).toAlgebra
  let e : tensorFunctor K α ≅ G K := Iso.refl _
  exact eqToIso (congrArg (tensorFunctor K) (Subsingleton.elim _ _)) ≪≫ e

private def scalarTensorIso (M : ModuleCat.{0} ℚ) :
    ModuleCat.of K (K ⊗[ℚ] M) ≅ (G K).obj M := (scalarTensorNatIso K).app M

private def tensorRelativeHomologyIso (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    (K ⊗[ℚ] relativeScalarHomology ℚ X U n) ≃ₗ[K] relativeScalarHomology K X U n :=
  (scalarTensorIso K (relativeScalarHomology ℚ X U n) ≪≫ relativeHomologyIso K X U n).toLinearEquiv

private theorem tensorRelativeHomologyIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U : Set X} {W : Set Y} (h : Set.MapsTo f U W) (n : ℕ) :
    (tensorRelativeHomologyIso K Y W n).toLinearMap.comp
        ((HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f h) n).hom.baseChange K) =
      (HomologicalComplex.homologyMap (relativeScalarChainsMap K f h) n).hom.comp
        (tensorRelativeHomologyIso K X U n).toLinearMap := by
  let a := HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f h) n
  let b := HomologicalComplex.homologyMap (relativeScalarChainsMap K f h) n
  have hn : ModuleCat.ofHom (a.hom.baseChange K) ≫
      (scalarTensorIso K (relativeScalarHomology ℚ Y W n)).hom =
    (scalarTensorIso K (relativeScalarHomology ℚ X U n)).hom ≫ (G K).map a :=
    (scalarTensorNatIso K).hom.naturality a
  have hr := relativeHomologyIso_naturality K f h n
  have he : ModuleCat.ofHom (a.hom.baseChange K) ≫
      ((scalarTensorIso K (relativeScalarHomology ℚ Y W n)).hom ≫ (relativeHomologyIso K Y W n).hom) =
    ((scalarTensorIso K (relativeScalarHomology ℚ X U n)).hom ≫ (relativeHomologyIso K X U n).hom) ≫ b := by
    rw [← Category.assoc, hn, Category.assoc, hr, Category.assoc]
  exact congrArg ModuleCat.Hom.hom he

/-- The complexification of rational relative Betti classes embeds into
ordinary relative Betti cohomology with the extended field of coefficients. -/
def relativeCohomologyCoefficientMap (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    K ⊗[ℚ] relativeSingularCohomology (ModuleCat.of ℚ ℚ) X U n →ₗ[K]
      relativeSingularCohomology (ModuleCat.of K K) X U n :=
  let u := relativeUniversalCoefficientEquiv ℚ X U n
  let v := relativeUniversalCoefficientEquiv K X U n
  let e := tensorRelativeHomologyIso K X U n
  v.symm.toLinearMap.comp ((LinearMap.lcomp K K e.symm.toLinearMap).comp
    (Mumford.DualCoefficientExtension.dualCoefficientMap.comp (LinearEquiv.baseChange ℚ K _ _ u).toLinearMap))

private theorem relativeCoefficient_evaluate_tmul (X : TopCat.{0}) (U : Set X) (n : ℕ)
    (a b : K) (c : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X U n)
    (z : relativeScalarHomology ℚ X U n) :
    relativeUniversalCoefficientEquiv K X U n
        (relativeCohomologyCoefficientMap K X U n (a ⊗ₜ[ℚ] c))
        (tensorRelativeHomologyIso K X U n (b ⊗ₜ[ℚ] z)) =
      a * (b * algebraMap ℚ K (relativeUniversalCoefficientEquiv ℚ X U n c z)) := by
  let e := tensorRelativeHomologyIso K X U n
  let v := relativeUniversalCoefficientEquiv K X U n
  let u := relativeUniversalCoefficientEquiv ℚ X U n
  let D := Mumford.DualCoefficientExtension.dualCoefficientMap (K := K) (V := relativeScalarHomology ℚ X U n)
  change (v (v.symm ((D (LinearEquiv.baseChange ℚ K _ _ u (a ⊗ₜ[ℚ] c))).comp e.symm.toLinearMap)))
      (e (b ⊗ₜ[ℚ] z)) = _
  rw [v.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
    LinearEquiv.baseChange_tmul, Mumford.DualCoefficientExtension.dualCoefficientMap_tmul]

/-- Extending the coefficients on actual relative cohomology commutes with arbitrary pair pullbacks. -/
theorem relativeCohomologyCoefficientMap_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    {U : Set X} {W : Set Y} (h : Set.MapsTo f U W) (n : ℕ)
    (c : K ⊗[ℚ] relativeSingularCohomology (ModuleCat.of ℚ ℚ) Y W n) :
    (relativeSingularCohomologyMap (ModuleCat.of K K) f h n)
        (relativeCohomologyCoefficientMap K Y W n c) =
      relativeCohomologyCoefficientMap K X U n
        ((relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) f h n).hom.baseChange K c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | tmul a c =>
    let v := relativeUniversalCoefficientEquiv K X U n
    let e := tensorRelativeHomologyIso K X U n
    let d := HomologicalComplex.homologyMap (relativeScalarChainsMap K f h) n
    let d₀ := HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f h) n
    apply v.injective
    rw [show v = relativeUniversalCoefficientEquiv K X U n from rfl,
      relativeUniversalCoefficientEquiv_naturality, LinearMap.baseChange_tmul]
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := e.surjective z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul b z =>
      have hn := LinearMap.congr_fun (tensorRelativeHomologyIso_naturality K f h n) (b ⊗ₜ[ℚ] z)
      change tensorRelativeHomologyIso K Y W n (d₀.hom.baseChange K (b ⊗ₜ[ℚ] z)) = d (e (b ⊗ₜ[ℚ] z)) at hn
      rw [LinearMap.baseChange_tmul] at hn
      rw [LinearMap.comp_apply, ← hn, relativeCoefficient_evaluate_tmul, relativeCoefficient_evaluate_tmul,
        relativeUniversalCoefficientEquiv_naturality, LinearMap.comp_apply]

theorem relativeCohomologyCoefficientMap_injective (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    Function.Injective (relativeCohomologyCoefficientMap K X U n) := by
  let u := LinearEquiv.baseChange ℚ K _ _ (relativeUniversalCoefficientEquiv ℚ X U n)
  let v := relativeUniversalCoefficientEquiv K X U n
  let e := tensorRelativeHomologyIso K X U n
  let D := Mumford.DualCoefficientExtension.dualCoefficientMap (K := K) (V := relativeScalarHomology ℚ X U n)
  intro a b h
  apply u.injective
  apply Mumford.DualCoefficientExtension.dualCoefficientMap_injective (K := K)
  have h' : (D (u a)).comp e.symm.toLinearMap = (D (u b)).comp e.symm.toLinearMap := v.symm.injective h
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun h' (e x)
  change D (u a) (e.symm (e x)) = D (u b) (e.symm (e x)) at he
  rwa [e.symm_apply_apply] at he

#print axioms relativeHomologyIso

/-- Finite-dimensional rational relative cohomology gives every class of
the same topological pair over the extended field. -/
theorem relativeCohomologyCoefficientMap_surjective (X : TopCat.{0}) (U : Set X) (n : ℕ)
    [Module.Finite ℚ (relativeSingularCohomology (ModuleCat.of ℚ ℚ) X U n)] :
    Function.Surjective (relativeCohomologyCoefficientMap K X U n) := by
  let u := relativeUniversalCoefficientEquiv ℚ X U n
  let v := relativeUniversalCoefficientEquiv K X U n
  let e := tensorRelativeHomologyIso K X U n
  let : Module.Finite ℚ (Module.Dual ℚ (relativeScalarHomology ℚ X U n)) :=
    Module.Finite.of_surjective u.toLinearMap u.surjective
  let : Module.Finite ℚ (relativeScalarHomology ℚ X U n) := (Module.finite_dual_iff ℚ).mp inferInstance
  intro z
  let D := Mumford.DualCoefficientExtension.dualCoefficientMap (K := K) (V := relativeScalarHomology ℚ X U n)
  obtain ⟨a,ha⟩ := Mumford.DualCoefficientExtension.dualCoefficientMap_surjective (K := K)
    ((v z).comp e.toLinearMap)
  let E := LinearEquiv.baseChange ℚ K _ _ u
  refine ⟨E.symm a, v.injective ?_⟩
  change v (v.symm ((D (E (E.symm a))).comp e.symm.toLinearMap)) = v z
  rw [v.apply_symm_apply, E.apply_symm_apply]
  change D a = (v z).comp e.toLinearMap at ha
  rw [ha]
  ext x
  exact congrArg (v z) (e.apply_symm_apply x)

def relativeCohomologyCoefficientEquiv (X : TopCat.{0}) (U : Set X) (n : ℕ)
    [Module.Finite ℚ (relativeSingularCohomology (ModuleCat.of ℚ ℚ) X U n)] :
    (K ⊗[ℚ] relativeSingularCohomology (ModuleCat.of ℚ ℚ) X U n) ≃ₗ[K]
      relativeSingularCohomology (ModuleCat.of K K) X U n :=
  LinearEquiv.ofBijective (relativeCohomologyCoefficientMap K X U n)
    ⟨relativeCohomologyCoefficientMap_injective K X U n,
      relativeCohomologyCoefficientMap_surjective K X U n⟩

#print axioms relativeHomologyIso_naturality
#print axioms relativeCohomologyCoefficientMap_injective
#print axioms relativeCohomologyCoefficientMap_naturality
#print axioms relativeCohomologyCoefficientEquiv

end

end MumfordUpstream.RelativeBettiCoefficientExtension
