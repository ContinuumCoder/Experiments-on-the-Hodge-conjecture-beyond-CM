import MumfordUpstream.AlgebraicConormalIdealOpenRestriction
import MumfordUpstream.AlgebraicExteriorOpenRestriction

/-! The submodule of exterior forms divisible by the conormal ideal is
preserved by actual open restriction. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open scoped Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (Z : Over complexBase) {E Y E' : Scheme.{0}}
  (c : E ⟶ Z.left) (f : Y ⟶ Z.left) [IsOpenImmersion f]
  (c' : E' ⟶ Y) (u : E' ⟶ E) (H : IsPullback c' u f c)

local instance quotientOpenRestrictScalar (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

include H in
theorem openExteriorModuleEquiv_mem_idealFormSubmodule (q : ℕ) (U : Y.Opensᵒᵖ)
    (w : exteriorForms Z q (op (f ''ᵁ U.unop))) :
    letI := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
    openExteriorModuleEquiv Z f q U w ∈
      idealFormSubmodule ℂ (conormalIdeal (openOverComplex Z f) c' U) q ↔
    w ∈ idealFormSubmodule ℂ (conormalIdeal Z c (op (f ''ᵁ U.unop))) q := by
  let := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
  let U₀ := op (f ''ᵁ U.unop)
  let Z₁ := openOverComplex Z f
  let I := conormalIdeal Z c U₀
  let J := conormalIdeal Z₁ c' U
  let e := (f.appIso U.unop).commRingCatIsoToRingEquiv
  let E := openExteriorModuleEquiv Z f q U
  let back : exteriorForms Z₁ q U → exteriorForms Z q U₀ := E.symm
  have hJ : J = I.comap e.symm := conormalIdeal_openRestriction Z c f c' u H U.unop
  have hf (a : sectionRing Z U₀) (ha : a ∈ I) : e a ∈ J := by
    rw [hJ, Ideal.mem_comap, RingEquiv.symm_apply_apply]
    exact ha
  have hb (a : sectionRing Z₁ U) (ha : a ∈ J) : e.symm a ∈ I := by
    rwa [hJ, Ideal.mem_comap] at ha
  have hBack (b : sectionRing Z₁ U) (v : exteriorForms Z₁ q U) :
      back (b • v) = e.symm b • back v := by
    apply E.injective
    change E (E.symm (b • v)) = E (e.symm b • back v)
    rw [LinearEquiv.apply_symm_apply, openExteriorModuleEquiv_smul_beforeRestriction]
    change b • v = e (e.symm b) • E (E.symm v)
    rw [e.apply_symm_apply, E.apply_symm_apply]
  constructor
  · intro hw
    have haux (v : exteriorForms Z₁ q U) (hv : v ∈ idealFormSubmodule ℂ J q) :
        back v ∈ idealFormSubmodule ℂ I q := by
      refine Submodule.smul_induction_on hv (fun b hb' p _ => ?_) (fun a b ha hb' => ?_)
      · rw [hBack]
        exact Submodule.smul_mem_smul (hb b hb') Submodule.mem_top
      · change E.symm (_ + _) ∈ _
        rw [map_add]
        exact Submodule.add_mem _ ha hb'
    have h := haux (E w) hw
    change E.symm (E w) ∈ _ at h
    simpa only [E.symm_apply_apply] using h
  · intro hw
    refine Submodule.smul_induction_on hw (fun a ha v _ => ?_) (fun a b ha hb' => ?_)
    · rw [openExteriorModuleEquiv_smul_beforeRestriction]
      exact Submodule.smul_mem_smul (hf a ha) Submodule.mem_top
    · rw [map_add]
      exact Submodule.add_mem _ ha hb'

include H in
def openConormalQuotientEquiv (q : ℕ) (U : Y.Opensᵒᵖ) :
    ((openPresheafModulesRestrict f).obj (conormalQuotientPresheaf Z c q)).obj U ≃ₗ[Γ(Y,U.unop)]
      (conormalQuotientPresheaf (openOverComplex Z f) c' q).obj U := by
  letI := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
  let e := (f.appIso U.unop).commRingCatIsoToRingEquiv
  let U₀ := op (f ''ᵁ U.unop)
  let A := sectionRing Z U₀
  let B := Γ(Y,U.unop)
  let Ω₀ := exteriorForms Z q U₀
  let Ω₁ := exteriorForms (openOverComplex Z f) q U
  let : Algebra B A := e.symm.toRingHom.toAlgebra
  let : Module B Ω₀ := Module.compHom _ (algebraMap B A)
  let : IsScalarTower B A Ω₀ := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let I := idealFormSubmodule ℂ (conormalIdeal Z c U₀) q
  let J := idealFormSubmodule ℂ (conormalIdeal (openOverComplex Z f) c' U) q
  let E : Ω₀ ≃ₗ[B] Ω₁ := openExteriorModuleEquiv Z f q U
  letI : RingHomInvPair (RingHom.id B) (RingHom.id B) := by constructor <;> rfl
  refine Submodule.Quotient.equiv (I.restrictScalars B) J E ?_
  ext w
  rw [Submodule.mem_map_equiv]
  have h := openExteriorModuleEquiv_mem_idealFormSubmodule Z c f c' u H q U (E.symm w)
  change E (E.symm w) ∈ J ↔ E.symm w ∈ I at h
  rw [E.apply_symm_apply] at h
  exact h.symm

include H in
theorem openConormalQuotientEquiv_mk (q : ℕ) (U : Y.Opensᵒᵖ)
    (w : exteriorForms Z q (op (f ''ᵁ U.unop))) :
    letI := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
    openConormalQuotientEquiv Z c f c' u H q U
      ((idealFormSubmodule ℂ (conormalIdeal Z c (op (f ''ᵁ U.unop))) q).mkQ w) =
        (idealFormSubmodule ℂ (conormalIdeal (openOverComplex Z f) c' U) q).mkQ
          (openExteriorModuleEquiv Z f q U w) := rfl

private theorem conormalQuotientPresheaf_map_mk (q : ℕ) {U V : Z.left.Opensᵒᵖ} (i : U ⟶ V)
    (w : exteriorForms Z q U) :
    (conormalQuotientPresheaf Z c q).map i ((idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ w) =
      (idealFormSubmodule ℂ (conormalIdeal Z c V) q).mkQ (sectionCoefficientExterior Z i q w) := by
  rw [sectionCoefficientExterior_eq Z i q]
  rfl

include H in
def conormalQuotientPresheafOpenRestrictionIso (q : ℕ) :
    (openPresheafModulesRestrict f).obj (conormalQuotientPresheaf Z c q) ≅
      conormalQuotientPresheaf (openOverComplex Z f) c' q :=
  PresheafOfModules.isoMk (fun U => (openConormalQuotientEquiv Z c f c' u H q U).toModuleIso) (by
    intro U V i
    apply ConcreteCategory.hom_ext
    intro w
    let U₀ := op (f ''ᵁ U.unop)
    let V₀ := op (f ''ᵁ V.unop)
    let i₀ : U₀ ⟶ V₀ := f.opensFunctor.op.map i
    let Z₁ := openOverComplex Z f
    let := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
    let := specSectionScalarAlgebra (f ≫ Z.hom) V.unop
    change idealFormQuotient ℂ (conormalIdeal Z c U₀) q at w
    obtain ⟨η,rfl⟩ := (idealFormSubmodule ℂ (conormalIdeal Z c U₀) q).mkQ_surjective w
    simp only [ConcreteCategory.comp_apply]
    change openConormalQuotientEquiv Z c f c' u H q V
        ((conormalQuotientPresheaf Z c q).map i₀
          ((idealFormSubmodule ℂ (conormalIdeal Z c U₀) q).mkQ η)) =
      (conormalQuotientPresheaf Z₁ c' q).map i
        (openConormalQuotientEquiv Z c f c' u H q U ((idealFormSubmodule ℂ (conormalIdeal Z c U₀) q).mkQ η))
    let eU := openConormalQuotientEquiv Z c f c' u H q U
    let eV := openConormalQuotientEquiv Z c f c' u H q V
    refine (congrArg eV (conormalQuotientPresheaf_map_mk Z c q i₀ η)).trans ?_
    have hL := openConormalQuotientEquiv_mk Z c f c' u H q V (sectionCoefficientExterior Z i₀ q η)
    have hR := congrArg ((conormalQuotientPresheaf Z₁ c' q).map i)
      (openConormalQuotientEquiv_mk Z c f c' u H q U η)
    refine hL.trans (Eq.trans ?_ hR.symm)
    refine Eq.trans ?_ (conormalQuotientPresheaf_map_mk Z₁ c' q i (openExteriorModuleEquiv Z f q U η)).symm
    apply congrArg ((idealFormSubmodule ℂ (conormalIdeal Z₁ c' V) q).mkQ)
    have h := ConcreteCategory.congr_hom ((exteriorModulePresheafOpenRestrictionIso Z f q).hom.naturality i) η
    simp only [ConcreteCategory.comp_apply] at h
    exact h)

include H in
theorem openConormalWedge_apply (q : ℕ) (U : Y.Opensᵒᵖ)
    (a : conormalIdeal Z c (op (f ''ᵁ U.unop))) (w : exteriorForms Z q (op (f ''ᵁ U.unop))) :
    letI := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
    openConormalQuotientEquiv Z c f c' u H (q+1) U
      (idealQuotientLogWedge (conormalIdeal Z c (op (f ''ᵁ U.unop))) q a w) =
    idealQuotientLogWedge (conormalIdeal (openOverComplex Z f) c' U) q
      ((conormalIdealPresheafOpenRestrictionIso Z c f c' u H).hom.app U a)
      (openExteriorModuleEquiv Z f q U w) := by
  let := specSectionScalarAlgebra (f ≫ Z.hom) U.unop
  let U₀ := op (f ''ᵁ U.unop)
  let Z₁ := openOverComplex Z f
  let I := conormalIdeal Z c U₀
  let J := conormalIdeal Z₁ c' U
  let A := sectionRing Z U₀
  let B := sectionRing Z₁ U
  let e := openSectionAlgEquiv Z f U.unop
  let : Algebra A B := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun a => (e.commutes a).symm)
  let v := ((conormalIdealPresheafOpenRestrictionIso Z c f c' u H).hom.app U a : J)
  have hv : v.val = algebraMap A B a.val := rfl
  let F (r : ℕ) (x : exteriorForms Z r U₀) : exteriorForms Z₁ r U := openExteriorModuleEquiv Z f r U x
  have hF (r : ℕ) (x : exteriorForms Z r U₀) : F r x = coefficientExteriorMap ℂ A B r x :=
    (LinearMap.congr_fun (coefficientExteriorMap_restrict A B r) x).symm
  let Q := openConormalQuotientEquiv Z c f c' u H (q+1) U
  let x : ((openPresheafModulesRestrict f).obj (conormalQuotientPresheaf Z c (q+1))).obj U :=
    (idealFormSubmodule ℂ I (q+1)).mkQ (logNumeratorMap q a.val w)
  change Q (-x) =
    -((idealFormSubmodule ℂ J (q+1)).mkQ (logNumeratorMap q v.val (F q w)))
  refine (map_neg Q.toLinearMap x).trans (congrArg Neg.neg ?_)
  refine (openConormalQuotientEquiv_mk Z c f c' u H (q+1) U (logNumeratorMap q a.val w)).trans ?_
  apply congrArg ((idealFormSubmodule ℂ J (q+1)).mkQ)
  change F (q+1) (logNumeratorMap q a.val w) = logNumeratorMap q v.val (F q w)
  rw [hF, hF, hv]
  exact LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q a.val) w

#print axioms openExteriorModuleEquiv_mem_idealFormSubmodule
#print axioms openConormalQuotientEquiv_mk
#print axioms conormalQuotientPresheafOpenRestrictionIso
#print axioms openConormalWedge_apply

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
