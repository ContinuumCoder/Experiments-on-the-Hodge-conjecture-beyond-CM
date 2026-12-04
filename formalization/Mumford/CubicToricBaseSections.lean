import Mumford.CubicToricPrincipalProducts

/-! Base linearity of sections on every open of the Newton modification. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

def newtonBaseSectionRingMap (U : witnessNewtonScheme.Opens) :
    CommRingCat.of NewtonAmbientRing ⟶ Γ(witnessNewtonScheme, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of NewtonAmbientRing)).inv ≫
    witnessNewtonToAmbient.appLE ⊤ U le_top

theorem newtonBaseSectionRingMap_restrict {U V : witnessNewtonScheme.Opens} (h : U ≤ V) :
    newtonBaseSectionRingMap V ≫ witnessNewtonScheme.presheaf.map (homOfLE h).op =
      newtonBaseSectionRingMap U := by
  rw [newtonBaseSectionRingMap,Category.assoc,Scheme.Hom.appLE_map]
  rfl

abbrev NewtonBaseSection (k : RayHeight.RayHeight) (U : witnessNewtonScheme.Opens) :=
  Γ(RayHeight.witnessToricCoefficientModule k, U)

instance newtonBaseSectionModule (k : RayHeight.RayHeight) (U : witnessNewtonScheme.Opens) :
    Module NewtonAmbientRing (NewtonBaseSection k U) :=
  Module.compHom _ (newtonBaseSectionRingMap U).hom

def newtonBaseSectionRestriction (k : RayHeight.RayHeight) {U V : witnessNewtonScheme.Opens}
    (h : U ≤ V) : NewtonBaseSection k V →ₗ[NewtonAmbientRing] NewtonBaseSection k U where
  toFun := (RayHeight.witnessToricCoefficientModule k).presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' a x := by
    let M := RayHeight.witnessToricCoefficientModule k
    change M.presheaf.map (homOfLE h).op ((newtonBaseSectionRingMap V) a • x) =
      (newtonBaseSectionRingMap U) a • M.presheaf.map (homOfLE h).op x
    rw [Scheme.Modules.map_smul]
    exact congrArg (fun r : Γ(witnessNewtonScheme,U) => r • M.presheaf.map (homOfLE h).op x)
      (ConcreteCategory.congr_hom (newtonBaseSectionRingMap_restrict h) a)

theorem faceSectionRingMap_appIso (S : NewtonFace) (V : (Spec (CommRingCat.of (NewtonFaceRing S))).Opens) :
    newtonBaseSectionRingMap ((witnessNewtonFaceOpen S) ''ᵁ V) ≫
        ((witnessNewtonFaceOpen S).appIso V).hom =
      CommRingCat.ofHom (ambientRingToFace S) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (NewtonFaceRing S))).inv ≫
        (Spec (CommRingCat.of (NewtonFaceRing S))).presheaf.map V.leTop.op := by
  rw [newtonBaseSectionRingMap,Category.assoc,Scheme.Hom.appIso_hom',
    Scheme.Hom.appLE_comp_appLE,witnessNewtonToAmbient_chart,Scheme.Hom.appLE,
    ← Category.assoc]
  let φ := CommRingCat.ofHom (ambientRingToFace S)
  let e := Scheme.ΓSpecIso (CommRingCat.of NewtonAmbientRing)
  let e' := Scheme.ΓSpecIso (CommRingCat.of (NewtonFaceRing S))
  have hn : e.inv ≫ (Spec.map φ).appTop = φ ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (e.inv ≫ (Spec.map φ).appTop) ≫
    (Spec (CommRingCat.of (NewtonFaceRing S))).presheaf.map V.leTop.op =
    φ ≫ e'.inv ≫ (Spec (CommRingCat.of (NewtonFaceRing S))).presheaf.map V.leTop.op
  rw [hn,Category.assoc]

abbrev FaceSection (k : RayHeight.RayHeight) (S : NewtonFace)
    (V : (Spec (CommRingCat.of (NewtonFaceRing S))).Opens) :=
  (witnessFaceCoefficientSectionPresheaf k S).obj (op V)

def faceImageSectionLinearIso (k : RayHeight.RayHeight) (S : NewtonFace)
    (V : (Spec (CommRingCat.of (NewtonFaceRing S))).Opens) :
    FaceSection k S V ≃ₗ[NewtonAmbientRing]
      NewtonBaseSection k ((witnessNewtonFaceOpen S) ''ᵁ V) := by
  let M := RayHeight.witnessToricCoefficientModule k
  let f : Spec (CommRingCat.of (NewtonFaceRing S)) ⟶ witnessNewtonScheme := witnessNewtonFaceOpen S
  let e := M.restrictAppIso f V
  let l : FaceSection k S V →ₗ[NewtonAmbientRing] NewtonBaseSection k (f ''ᵁ V) := by
    refine {
      toFun := fun x => e.hom (show Γ(M.restrict f,V) from x)
      map_add' := ?_
      map_smul' := ?_ }
    · intro x y
      exact (ConcreteCategory.hom e.hom).map_add
        (show Γ(M.restrict f,V) from x) (show Γ(M.restrict f,V) from y)
    · intro a x
      let x' : Γ(M.restrict f,V) := x
      let α := (newtonBaseSectionRingMap (f ''ᵁ V)) a
      have hα := ConcreteCategory.congr_hom (faceSectionRingMap_appIso S V) a
      change (f.appIso V).hom α =
        (Spec (CommRingCat.of (NewtonFaceRing S))).presheaf.map V.leTop.op
          ((Scheme.ΓSpecIso (CommRingCat.of (NewtonFaceRing S))).inv (ambientRingToFace S a)) at hα
      change e.hom (a • x : FaceSection k S V) = α • e.hom x'
      have hsmul : (a • x : FaceSection k S V) = (f.appIso V).hom α • x' := by
        rw [hα]
        exact Scheme.Modules.smul_Spec_def (M := M.restrict f) (U := V) (ambientRingToFace S a) x'
      rw [hsmul,Scheme.Modules.smul_restrictAppIso_hom_apply M V _ x' (f := f)]
      have hInv : (f.appIso V).inv ((f.appIso V).hom α) = α :=
        ConcreteCategory.congr_hom (f.appIso V).hom_inv_id α
      rw [hInv]
  exact LinearEquiv.ofBijective l (ConcreteCategory.bijective_of_isIso e.hom)

theorem faceImageSectionLinearIso_apply (k : RayHeight.RayHeight) (S : NewtonFace)
    (V : (Spec (CommRingCat.of (NewtonFaceRing S))).Opens) (x : FaceSection k S V) :
    faceImageSectionLinearIso k S V x =
      ((RayHeight.witnessToricCoefficientModule k).restrictAppIso (witnessNewtonFaceOpen S) V).hom
        (show Γ(witnessFaceCoefficientModule k S,V) from x) :=
  rfl

#print axioms faceImageSectionLinearIso

end
end Mumford.Cubic.Toric
