import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.TensorModelSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PushforwardModuleComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Scalar.TensorLinearity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Spec.CoefficientCechComparison
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Equalizer

/-! Global sections on an affine frame cover commute with flat affine base change. -/

namespace MumfordUpstream.AffineFlatLineBundleSections

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

private theorem sectionTensor_bijective_of_flat_cover
    {X Y : Scheme} {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Flat R B] (a : Y ⟶ X) (c : R →+* Γ(X, ⊤)) (M : X.Modules)
    (q : B →+* Γ(Y, ⊤)) (hq : q.comp (algebraMap R B) = a.appTop.hom.comp c)
    {ι : Type} [LinearOrder ι] (U : ι → X.Opens) (hU : iSup U = ⊤)
    [QuasiIsoAt (Coefficient.SectionTensorModelCriterion.coefficientCechTensorPushforwardMap
      a c M q hq U) 0] :
    Function.Bijective (Module.SectionTensorComparison.moduleSectionTensorComparisonApp a c M q hq ⊤) := by
  let N := (Scheme.Modules.pushforward a).obj ((Scheme.Modules.pullback a).obj M)
  let D := Ordered.CoefficientCechComplex.orderedCoefficientCechComplex c M U
  let φ : D ⟶ D := 𝟙 D
  let β := Module.SectionTensorComparison.moduleSectionTensorComparisonApp a c M q hq
  let βr := fun (V W : X.Opens) (i : V ⟶ W) b x =>
     Module.SectionTensorNaturality.moduleSectionTensorComparisonApp_natural a c M q hq i.le b x
  let ψ := Cech.TensorModelSections.CechTensorComparison.modelMap B c M N U β βr φ
  have hψ : ψ = Coefficient.SectionTensorModelCriterion.coefficientCechTensorPushforwardMap a c M q hq U := by
    change Module.TensorFunctor.ModuleTensorFunctor.map B (𝟙 D) ≫ _ = _
    simp [Module.TensorFunctor.ModuleTensorFunctor.map,
      Coefficient.SectionTensorModelCriterion.coefficientCechTensorPushforwardMap, β, N]
  have : QuasiIsoAt ψ 0 := hψ.symm ▸ inferInstance
  have : QuasiIsoAt φ 0 := by dsimp [φ]; infer_instance
  let eS := Cech.ModelGlobalSections.CechModelSections.equiv c M U hU φ
  let eT := Cech.ModelGlobalSections.CechModelSections.equiv c N U hU ψ
  let eK := (D.d 0 1).hom.tensorKerEquiv B B
  let E := (TensorProduct.congr (LinearEquiv.refl R B) eS.symm).trans
    ((eK.restrictScalars R).trans eT)
  have hE : β ⊤ = E.toLinearMap := by
    apply TensorProduct.ext'
    intro b x
    let m := eS.symm x
    have hm := Cech.TensorModelSections.CechTensorComparison.modelKernel_tensor_section
      B c M N U β βr φ hU b m
    change eT (Tensor.DifferentialKernels.tensorDifferentialKernelMap B (D.d 0 1)
      (b ⊗ₜ[R] m)) = β ⊤ (b ⊗ₜ[R] eS m) at hm
    rw [LinearEquiv.apply_symm_apply] at hm
    exact hm.symm
  change Function.Bijective (β ⊤)
  rw [hE]
  exact E.bijective

/-- The degree-zero comparison uses the canonical section map and retains
the scalar action of the new affine base. -/
def specFlatLineBundleGlobalSectionsEquiv
    {S X : Scheme} [IsAffine S] [X.IsSeparated] {B : Type} [CommRing B] {P : Scheme}
    {a : P ⟶ X} {b : P ⟶ Spec (.of B)} {f : X ⟶ S} {g : Spec (.of B) ⟶ S}
    [Flat g] (H : IsPullback a b f g) (L : Line.Bundles.LineBundle X)
    {ι : Type} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (hU : iSup U = ⊤) (ha : ∀ i, IsAffineOpen (U i))
    (he : ∀ i, Nonempty ((Scheme.Modules.pullback (U i).ι).obj L.sheaf ≅
      Line.Bundles.structureModule (U i).toScheme)) :
    letI : Algebra Γ(S, ⊤) B := (Spec.CoefficientCechComparison.specBaseCoefficientMap g).toAlgebra
    B ⊗[Γ(S, ⊤)] ((Coefficient.ModulePresheaf.coefficientModulePresheaf f.appTop.hom
      L.sheaf).obj (op ⊤)) ≃ₗ[B]
      (Coefficient.ModulePresheaf.coefficientModulePresheaf
        (Spec.CoefficientCechComparison.specPullbackCoefficientMap (b := b))
        (L.pullback a).sheaf).obj (op ⊤) := by
  let R := Γ(S, ⊤)
  let c := f.appTop.hom
  let q := Spec.CoefficientCechComparison.specPullbackCoefficientMap (b := b)
  letI : Algebra R B := (Spec.CoefficientCechComparison.specBaseCoefficientMap g).toAlgebra
  letI : Module.Flat R B := RingHom.flat_algebraMap_iff.mp
    ((g.flat_appTop).comp (RingHom.Flat.of_bijective
      (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.bijective))
  let hq := Spec.CoefficientCechComparison.specPullbackCoefficient_compatible H
  let D := Ordered.CoefficientCechComplex.orderedCoefficientCechComplex c L.sheaf U
  have hk : QuasiIsoAt (Module.TensorFunctor.ModuleTensorFunctor.map
      (Affine.TensorSectionComparison.morphismGlobalAlgebra g) (𝟙 D)) 0 := by
    simp [Module.TensorFunctor.ModuleTensorFunctor.map]
    infer_instance
  have hc := Spec.CoefficientCechComparison.spec_affineFrame_coefficientCechModel_quasiIsoAt
    (H := H) (U := U) L ha he (𝟙 D) 0
  have : QuasiIsoAt (Coefficient.SectionTensorModelCriterion.coefficientCechTensorPushforwardMap
      a c L.sheaf q hq U) 0 := by
    simpa [Module.TensorFunctor.ModuleTensorFunctor.map, D, c, q, hq] using hc
  let β := Module.SectionTensorComparison.moduleSectionTensorComparisonApp a c L.sheaf q hq ⊤
  let eU : a ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := by simp
  let F := Coefficient.ModulePresheaf.coefficientModulePresheaf q (L.pullback a).sheaf
  let e := F.mapIso (eqToIso (congrArg op eU))
  let l : B ⊗[R] (Coefficient.ModulePresheaf.coefficientModulePresheaf c L.sheaf).obj (op ⊤)
      →ₗ[B] F.obj (op ⊤) := {
    toFun := fun z => e.hom (β z)
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun t z => by
      have hs := Scalar.TensorLinearity.moduleSectionTensorComparisonApp_smul
        a c L.sheaf q hq ⊤ t z
      change e.hom (β (t • z)) = t • e.hom (β z)
      change β (t • z) = t • (show F.obj (op (a ⁻¹ᵁ (⊤ : X.Opens))) from β z) at hs
      rw [hs]
      exact e.hom.hom.map_smul t _ }
  exact LinearEquiv.ofBijective l ((ConcreteCategory.bijective_of_isIso e.hom).comp
    (sectionTensor_bijective_of_flat_cover a c L.sheaf q hq U hU))

#print axioms specFlatLineBundleGlobalSectionsEquiv

end
end MumfordUpstream.AffineFlatLineBundleSections
