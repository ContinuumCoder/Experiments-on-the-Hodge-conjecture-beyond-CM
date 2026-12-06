import Mumford.CubicToricPrincipalProducts
import Mumford.CubicToricLinearCech

/-! The Laurent expansions of honest full face sections are linear
over the original Newton base ring. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles

noncomputable section
set_option maxHeartbeats 8600000
set_option backward.isDefEq.respectTransparency false

abbrev FullFaceSection (k : RayHeight.RayHeight) (S : NewtonFace) :=
  (witnessFaceCoefficientSectionPresheaf k S).obj (op ⊤)

abbrev FullFaceSectionOverFace (k : RayHeight.RayHeight) (S : NewtonFace) :=
  (modulesSpecToSheaf.obj (witnessFaceCoefficientModule k S)).obj.obj (op ⊤)

def fullFaceSectionIso (k : RayHeight.RayHeight) (S : NewtonFace) :
    Γ(witnessFaceCoefficientModule k S, ⊤) ≅
      Γ(RayHeight.witnessToricCoefficientModule k, openFace S) :=
  let M := RayHeight.witnessToricCoefficientModule k
  let f : Spec (newtonFaceRingFunctor.obj (op S)) ⟶ witnessNewtonScheme := witnessNewtonFaceOpen S
  M.restrictAppIso f ⊤ ≪≫ M.presheaf.mapIso (eqToIso f.image_top_eq_opensRange.symm).op

private theorem fullFaceSectionIso_smul (k : RayHeight.RayHeight) (S : NewtonFace)
    (r : NewtonFaceRing S) (x : FullFaceSectionOverFace k S) :
    (fullFaceSectionIso k S).hom (r • x) =
      (faceSectionRingIso S).inv r • (fullFaceSectionIso k S).hom x := by
  let M := RayHeight.witnessToricCoefficientModule k
  let f : Spec (newtonFaceRingFunctor.obj (op S)) ⟶ witnessNewtonScheme := witnessNewtonFaceOpen S
  let e := (eqToIso f.image_top_eq_opensRange.symm).op
  let a := (Scheme.ΓSpecIso (newtonFaceRingFunctor.obj (op S))).inv r
  let x' : Γ(M.restrict f, ⊤) := x
  have h := Scheme.Modules.smul_restrictAppIso_hom_apply M ⊤ a x' (f := f)
  have hS : r • x = a • x' := by
    have hx := Scheme.Modules.smul_Spec_def (M := M.restrict f) (U := ⊤) r x'
    have he : (TopologicalSpace.Opens.leTop (⊤ : (Spec (CommRingCat.of (NewtonFaceRing S))).Opens)).op =
        𝟙 (op ⊤) := Subsingleton.elim _ _
    have hi : (Spec (newtonFaceRingFunctor.obj (op S))).presheaf.map (𝟙 (op ⊤)) a = a := by
      exact ConcreteCategory.congr_hom ((Spec (newtonFaceRingFunctor.obj (op S))).presheaf.map_id (op ⊤)) a
    change _ = ((Spec (newtonFaceRingFunctor.obj (op S))).presheaf.map
      (TopologicalSpace.Opens.leTop ⊤).op a) • x' at hx
    rw [he,hi] at hx
    exact hx
  rw [hS]
  change (M.presheaf.map e.hom) ((M.restrictAppIso f ⊤).hom (a • x')) =
    (show Γ(witnessNewtonScheme, f.opensRange) from
      witnessNewtonScheme.presheaf.map e.hom ((f.appIso ⊤).inv a)) •
      (show Γ(M, f.opensRange) from (M.presheaf.map e.hom) ((M.restrictAppIso f ⊤).hom x'))
  rw [h]
  exact Scheme.Modules.map_smul M e.hom.unop ((f.appIso ⊤).inv a)
    ((M.restrictAppIso f ⊤).hom x')

def fullFaceSectionToLaurent (k : RayHeight.RayHeight) (S : NewtonFace) :
    FullFaceSection k S →ₗ[NewtonAmbientRing] rayHeightLaurentSubmodule k S where
  toFun x :=
    let u := (fullFaceSectionIso k S).hom x
    ⟨AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion k S u),
      (rayHeightLaurentSubmodule_mem k S _).mpr (RayHeight.toricCoefficientSectionExpansion_support k S u)⟩
  map_add' x y := by
    apply Subtype.ext
    apply AddMonoidAlgebra.coeff_injective
    change RayHeight.toricCoefficientSectionExpansion k S ((fullFaceSectionIso k S).hom (x+y)) = _
    simp [map_add]
  map_smul' r x := by
    apply Subtype.ext
    let g := schemeIdealModuleSectionLinear (RayHeight.witnessCoefficientImmersion k) (openFace S)
    let h := (faceSectionRingIso S).hom
    let e := (fullFaceSectionIso k S).hom
    change rayRingToLaurent S (h (g (e (ambientRingToFace S r • (show FullFaceSectionOverFace k S from x))))) =
      ambientToLaurent r * rayRingToLaurent S (h (g (e x)))
    rw [fullFaceSectionIso_smul,map_smul,smul_eq_mul,map_mul,map_mul]
    have hRing : h ((faceSectionRingIso S).inv (ambientRingToFace S r)) = ambientRingToFace S r :=
      ConcreteCategory.congr_hom (faceSectionRingIso S).inv_hom_id _
    rw [hRing]
    exact congrArg (fun a => a * rayRingToLaurent S (h (g (e x))))
      (DFunLike.congr_fun (ambientToLaurent_factor S) r)

theorem fullFaceSectionToLaurent_bijective (k : RayHeight.RayHeight) (S : NewtonFace) :
    Function.Bijective (fullFaceSectionToLaurent k S) := by
  constructor
  · intro x y h
    apply (ConcreteCategory.bijective_of_isIso (fullFaceSectionIso k S).hom).1
    apply RayHeight.toricCoefficientSectionExpansion_injective
    exact congrArg (fun P : rayHeightLaurentSubmodule k S => (P : LaurentRing).coeff) h
  · intro P
    obtain ⟨x,hx⟩ := RayHeight.exists_toricCoefficientSectionExpansion k S (P : LaurentRing).coeff
      ((rayHeightLaurentSubmodule_mem k S _).mp P.property)
    obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso (fullFaceSectionIso k S).hom).2 x
    refine ⟨y,?_⟩
    apply Subtype.ext
    apply AddMonoidAlgebra.coeff_injective
    exact hx

def fullFaceSectionLinearEquiv (k : RayHeight.RayHeight) (S : NewtonFace) :
    FullFaceSection k S ≃ₗ[NewtonAmbientRing] rayHeightLaurentSubmodule k S :=
  LinearEquiv.ofBijective (fullFaceSectionToLaurent k S) (fullFaceSectionToLaurent_bijective k S)

#print axioms fullFaceSectionLinearEquiv

end
end Mumford.Cubic.Toric
