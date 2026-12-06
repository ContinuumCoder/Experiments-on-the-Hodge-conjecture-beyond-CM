import MumfordUpstream.ModuleOpenMapIso
import MumfordUpstream.CartierDualOverFrameEvaluation
import MumfordUpstream.CartierIdealDualFrameRestriction
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleFinitePresentation

/-! The dual Cartier line on the actual divisor complement takes the
normalized inverse of a local equation to its reciprocal function. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule.BundleCycles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance complementFrameRing (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left) [QuasiCompact c]
  (V : Z.left.Opens) (hV : ∀ x : E, c x ∉ V)

private abbrev I {X D : Scheme.{0}} (i : D ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule i
private abbrev i {X D : Scheme.{0}} (j : D ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion j
private abbrev P {X D : Scheme.{0}} (j : D ⟶ X) := Dual.Scheme.Modules.dualObj (I j)
private abbrev R := Z.left.ringCatSheaf

include hV in
theorem idealInclusion_restrict_isIso_offDivisor
    (hI : Invertible.Scheme.Modules.IsInvertible (I c)) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map (i c)) := by
  let N := I c
  let : N.IsQuasicoherent := InvertibleFinitePresentation.invertible_quasicoherent hI
  let : (OAI.AlgebraicGeometry.DivisorClass.Chern.Line.Bundles.Construction.structureModule Z.left).IsQuasicoherent :=
    InvertibleFinitePresentation.invertible_quasicoherent Invertible.Scheme.Modules.isInvertible_unit
  apply moduleMap_restrict_isIso_of_affine_neighborhoods (i c) V
  intro x
  obtain ⟨U,hU,hx,hUV⟩ := exists_isAffineOpen_mem_and_subset x.property
  have hKer : RingHom.ker (c.app U).hom = ⊤ := by
    have hz : c ⁻¹ᵁ U = ⊥ := by
      ext y
      exact ⟨fun hy => (hV y (hUV hy)).elim,False.elim⟩
    let : Subsingleton Γ(E,c ⁻¹ᵁ U) := hz.symm ▸ inferInstanceAs (Subsingleton Γ(E,⊥))
    exact Ideal.eq_top_of_isUnit_mem _ (show (1 : Γ(Z.left,U)) ∈ RingHom.ker (c.app U).hom from
      Subsingleton.elim _ _) isUnit_one
  refine ⟨U,hUV,hx,hU,?_⟩
  have hInjective := IdealModule.BundleCycles.schemeIdealModuleSectionLinear_injective c U
  constructor
  · intro a b h
    apply hInjective
    rw [IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply,
      IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply]
    exact h
  · intro y
    let t : Γ(Z.left,U) := y
    have ht : t ∈ RingHom.ker (c.app U).hom := by rw [hKer]; trivial
    refine ⟨(IdealModule.BundleCycles.schemeIdealModuleSectionsIso c U).inv ⟨t,ht⟩,?_⟩
    exact IdealModule.BundleCycles.schemeIdealModuleSectionsIso_inv_apply c U ⟨t,ht⟩

include hV in
/-- The over-site trivialization is the literal inclusion of the Cartier ideal. -/
def cartierIdealOverComplement (hI : Invertible.Scheme.Modules.IsInvertible (I c)) :
    (I c).over V ≅ SheafOfModules.unit ((R Z).over V) := by
  let F := SheafOfModules.overFunctor (R Z) V
  let G := (Scheme.Modules.overEquiv V).functor
  let a := (Scheme.Modules.restrictFunctor V.ι).map (i c)
  let : IsIso a := idealInclusion_restrict_isIso_offDivisor Z c V hV hI
  have h := (Scheme.Modules.overFunctorEquiv V).hom.naturality (i c)
  let e := Scheme.Modules.overFunctorEquiv V
  have he : G.map (F.map (i c)) = e.hom.app (I c) ≫ a ≫ e.inv.app _ := by
    change (F ⋙ G).map (i c) ≫ e.hom.app _ = e.hom.app _ ≫ a at h
    apply (cancel_mono (e.hom.app _)).mp
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
    exact h
  let : IsIso (G.map (F.map (i c))) := he.symm ▸ inferInstance
  let : IsIso (F.map (i c)) := isIso_of_reflects_iso _ G
  exact asIso (F.map (i c))

include hV in
theorem cartierIdealOverComplement_hom_app (hI : Invertible.Scheme.Modules.IsInvertible (I c))
    (W : Over V) (s : Γ(I c,W.left)) :
    (cartierIdealOverComplement Z c V hV hI).hom.val.app (op W) s = (i c).app W.left s := rfl

include hV in
theorem cartierDualOverComplement_affineFrame (hI : Invertible.Scheme.Modules.IsInvertible (I c))
    (U : Z.left.affineOpens) (W : Z.left.Opens) (hWU : W ≤ U.1) (hWV : W ≤ V)
    (t : Γ(Z.left,U.1)) (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)
    (u : Γ(Z.left,W)ˣ) (hu : Z.left.presheaf.map (homOfLE hWU).op t = u.val) :
    let B := Over.mk (homOfLE hWV)
    let a := cartierIdealOverComplement Z c V hV hI
    let d := Dual.SheafOfModules.dualOverIsoOfIso (R Z) (I c) V a
    d.hom.val.app (op B)
      (Dual.SheafOfModules.dualRestrict (R Z) (I c) (homOfLE hWU).op (affineCartierNormalizedDual c U t htI ht)) =
        (u⁻¹ : Γ(Z.left,W)ˣ).val := by
  dsimp only
  let B := Over.mk (homOfLE hWV)
  let a := cartierIdealOverComplement Z c V hV hI
  let d := Dual.SheafOfModules.dualOverIsoOfIso (R Z) (I c) V a
  let β := (homOfLE hWU).op
  let A : (I c).val.obj (op U.1) := affineOpenPrincipalIdealSection c U t htI
  let p := affineCartierNormalizedDual c U t htI ht
  let r := Dual.SheafOfModules.dualRestrict (R Z) (I c) β p
  let w : (I c).val.obj (op W) := (I c).val.map β A
  let g := Dual.SheafOfModules.restrictOverTrivialization (R Z) (I c) V a B
  let F := Evaluation.SheafOfModules.evalSection (R Z) (I c)
  have h₁ : F W r w = (1 : Γ(Z.left,W)) := by
    have h := Evaluation.SheafOfModules.evalSection_naturality (R Z) (I c) β p A
    change F W r w = (R Z).obj.map β (F U.1 p A) at h
    have hA : F U.1 p A = (1 : Γ(Z.left,U.1)) := affineCartierNormalizedDual_evaluation c U t htI ht
    rw [h,hA,map_one]
  have h₂ : F W g.hom w = u.val := by
    change Evaluation.SheafOfModules.evalSection (R Z) (I c) W g.hom w = u.val
    rw [Evaluation.SheafOfModules.evalSection_eq,op_id,(I c).val.map_id]
    change (i c).app W w = u.val
    have h := IdealModule.BundleCycles.schemeIdealModuleInclusion_restrict c hWU A
    have hA := affineOpenPrincipalIdealSection_image c U t htI
    exact h.trans ((congrArg (Z.left.presheaf.map β) hA).trans hu)
  let k : Γ(Z.left,W) := d.hom.val.app (op B) r
  have hfac := InvertibleEvaluation.SheafOfModules.evalSection_factor (R Z) (I c) W g r w
  change F W r w = k * (show Γ(Z.left,W) from F W g.hom w) at hfac
  rw [h₁,h₂] at hfac
  change k = _
  calc
    _ = (k * u.val) * (u⁻¹ : Γ(Z.left,W)ˣ).val := by
      rw [mul_assoc,Units.mul_inv,mul_one]
    _ = _ := by rw [← hfac,one_mul]

include hV in
/-- The inverse Cartier line in its canonical frame on the complement. -/
def cartierPoleComplementFrameIso (hI : Invertible.Scheme.Modules.IsInvertible (I c)) :
    (P c).restrict V.ι ≅ Invertible.Scheme.Modules.unitObj V.toScheme :=
  FrameSections.restrictTrivializationOfOverIso (P c) V
    (Dual.SheafOfModules.dualOverIsoOfIso (R Z) (I c) V (cartierIdealOverComplement Z c V hV hI))

include hV in
theorem cartierPoleComplementFrameIso_hom_normalized (hI : Invertible.Scheme.Modules.IsInvertible (I c))
    (U : Z.left.affineOpens) (B : V.toScheme.Opens) (hBU : V.ι ''ᵁ B ≤ U.1)
    (t : Γ(Z.left,U.1)) (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)
    (u : Γ(Z.left,V.ι ''ᵁ B)ˣ) (hu : Z.left.presheaf.map (homOfLE hBU).op t = u.val) :
    (cartierPoleComplementFrameIso Z c V hV hI).hom.val.app (op B)
      (Dual.SheafOfModules.dualRestrict (R Z) (I c) (homOfLE hBU).op (affineCartierNormalizedDual c U t htI ht)) =
        (V.ι.appIso B).hom (u⁻¹ : Γ(Z.left,V.ι ''ᵁ B)ˣ).val := by
  let W := V.ι ''ᵁ B
  let hWV : W ≤ V := V.opensRange_ι ▸ V.ι.image_le_opensRange B
  let C := Over.mk (homOfLE hWV)
  let d := Dual.SheafOfModules.dualOverIsoOfIso (R Z) (I c) V (cartierIdealOverComplement Z c V hV hI)
  let r := Dual.SheafOfModules.dualRestrict (R Z) (I c) (homOfLE hBU).op (affineCartierNormalizedDual c U t htI ht)
  have h := cartierDualOverComplement_affineFrame Z c V hV hI U W hBU hWV t htI ht u hu
  change d.hom.val.app (op C) r = (u⁻¹ : Γ(Z.left,W)ˣ).val at h
  change (FrameSections.restrictTrivializationOfOverIso (P c) V d).hom.val.app (op B) r = _
  unfold FrameSections.restrictTrivializationOfOverIso
  simp only [Iso.trans_hom]
  erw [SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply,
    SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply]
  rw [V.ι_appIso]
  change d.hom.val.app (op (V.overEquivalence.symm.functor.obj B)) r = _
  exact h

#print axioms cartierDualOverComplement_affineFrame
#print axioms cartierPoleComplementFrameIso_hom_normalized

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
