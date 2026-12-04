import MumfordUpstream.CubicProjectiveExteriorSections
import MumfordUpstream.CubicProjectiveFreeSections

/-! # Affine evaluation of exterior-form sheaves -/

namespace MumfordUpstream.CubicProjectiveExteriorSectionsIso

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open CubicProjectiveExteriorSections CubicProjectiveFreeSections
open CubicProjectiveForms CubicProjectiveKoszul CubicProjectiveEulerCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On an affine scheme with a finite free Kähler module, raw exterior
forms on the top open already give all of the sheaf's sections there. -/
theorem affineNativeExteriorSection_bijective
    (X : Over ProjectiveSpace.complexBase) [IsAffine X.left]
    {I : Type} [Fintype I] [LinearOrder I]
    (b : Module.Basis I (Affine.ExteriorRestrictions.globalCoordinateAlgebra X)
      Ω[Affine.ExteriorRestrictions.globalCoordinateAlgebra X⁄ℂ]) (n : ℕ) :
    Function.Bijective (nativeExteriorSection X n ⊤) := by
  let A := Affine.ExteriorRestrictions.globalCoordinateAlgebra X
  let R := Γ(X.left, ⊤)
  let V := ⋀[A]^n Ω[A⁄ℂ]
  let J := Set.powersetCard I n
  let F := sectionEvaluation X.left ⊤
  let P := Exterior.ModuleSheaf.exteriorFormsModulePresheaf X n
  let N := Exterior.ModuleSheaf.exteriorFormsModuleSheaf X n
  let E := Affine.ExteriorQuasicoherent.affineExteriorFreeIso X b n
  let K := F.mapIso E
  let C := finiteFreeSectionsLinearEquiv X.left ⊤ J
  let B : Module.Basis J R V := b.exteriorPower n
  let eq : V ≃ₗ[R] F.obj N := B.equivFun.trans (C.symm.trans K.toLinearEquiv)
  let L : V →ₗ[R] F.obj N :=
    (((PresheafOfModules.sheafificationAdjunction.{0} (R := X.left.ringCatSheaf)
      (𝟙 X.left.ringCatSheaf.obj)).unit.app P).app (op ⊤)).hom
  have hL : L = eq.toLinearMap := by
    apply B.ext
    intro s
    let top : X.left.Opensᵒᵖ := op ⊤
    let w := (SheafOfModules.freeSection (R := X.left.ringCatSheaf) s).val top
    have hw : C.symm (Pi.single s 1) = w := by
      apply C.injective
      exact (C.apply_symm_apply _).trans (finiteFreeSectionsLinearEquiv_generator X.left ⊤ s).symm
    have hEq : eq (B s) = F.map E.hom w := by
      have hB : B.equivFun (B s) = Pi.single s 1 := by
        funext j
        simp [Pi.single_apply, eq_comm]
      exact (congrArg (fun y => K.toLinearEquiv (C.symm y)) hB).trans (congrArg K.toLinearEquiv hw)
    have hEq' : F.map E.hom w = (N.freeHomEquiv E.hom s).val top := by
      exact (congrArg (fun v => v.val top)
        (SheafOfModules.freeHomEquiv_apply (M := N) E.hom s)).symm
    have hGen := affineExteriorFreeIso_generator X b n s (⊤ : X.left.Opens)
    have hId : P.map (homOfLE (le_top : (⊤ : X.left.Opens) ≤ ⊤)).op (B s) = B s := by
      exact ConcreteCategory.congr_hom (P.presheaf.map_id top) (B s)
    have hFinal : (N.freeHomEquiv E.hom s).val top = L (B s) :=
      hGen.trans (congrArg L hId)
    exact (hEq.trans (hEq'.trans hFinal)).symm
  change Function.Bijective L
  rw [hL]
  exact eq.bijective

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On each literal standard open of projective four-space the raw
forms in that chart's complex algebra are all native exterior sections. -/
theorem projectiveChartNativeExteriorSection_bijective (i : Fin 5) (n : ℕ) :
    Function.Bijective (nativeExteriorSection projectiveFourOver n (chart i)) := by
  let X := chartAffineOver i
  let f := affineChartEmbedding i
  let U : X.left.Opens := ⊤
  let F := sectionEvaluation X.left U
  let E := Exterior.OpenSheaf.exteriorOpenSheafIso f n
  let e := F.mapIso E
  let g := Open.ExteriorPresheaf.exteriorOpenModuleMap f n (op U)
  let : IsAffine X.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartPolynomial i))))
  let : IsIso g := Open.ExteriorPresheaf.exteriorOpenModuleMap_isIso f n (op U)
  have hX := affineNativeExteriorSection_bijective X (affineChartKaehlerBasis i) n
  have hImage : f.left ''ᵁ U = chart i := by
    change ((affineChartIso i).hom ≫ (chart i).ι) ''ᵁ ⊤ = _
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_comp_of_isIso, (chart i).opensRange_ι]
  suffices hs : Function.Bijective (nativeExteriorSection projectiveFourOver n (f.left ''ᵁ U)) by
    exact (congrArg (fun W => Function.Bijective (nativeExteriorSection projectiveFourOver n W)) hImage).mp hs
  let t := nativeExteriorSection projectiveFourOver n (f.left ''ᵁ U)
  have hh : (fun x => e.hom (t x)) = fun x => nativeExteriorSection X n U (g x) :=
    funext (nativeExteriorSection_openImmersion f n U)
  have hcomp : Function.Bijective (fun x => e.hom (t x)) :=
    hh.symm ▸ hX.comp (ConcreteCategory.bijective_of_isIso g)
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact hcomp.1 (congrArg e.hom hab)
  · intro y
    obtain ⟨x, hx⟩ := hcomp.2 (e.hom y)
    exact ⟨x, (ConcreteCategory.bijective_of_isIso e.hom).1 hx⟩

#print axioms affineNativeExteriorSection_bijective
#print axioms projectiveChartNativeExteriorSection_bijective

end

end MumfordUpstream.CubicProjectiveExteriorSectionsIso
