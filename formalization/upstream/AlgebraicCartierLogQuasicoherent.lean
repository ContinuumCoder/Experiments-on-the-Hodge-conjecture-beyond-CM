import MumfordUpstream.AlgebraicCartierLogKernel
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleTensorCoherent
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! The conormal quotient is the cokernel of multiplication by the
Cartier ideal. This gives quasicoherence for the intrinsic logarithmic
kernel on smooth schemes. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory BraidedCategory
open Mumford.Cubic
open scoped Pointwise
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left)

local instance cartierLogQcSectionAlgebra (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport.specSectionScalarAlgebra Z.hom U.unop

local instance cartierLogQcMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance cartierLogQcSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private abbrev C := PresheafOfModulesOfCommRing Z.left.presheaf
private abbrev I := conormalIdealPresheaf Z c
private abbrev W (q : ℕ) := exteriorModulePresheaf Z q
private abbrev Q (q : ℕ) := conormalQuotientPresheaf Z c q

private def multiplication (q : ℕ) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (I Z c) (W Z q) ⟶ W Z q where
  app U := ModuleCat.ofHom (TensorProduct.lift ((LinearMap.lsmul (sectionRing Z U) _).comp
    (conormalIdeal Z c U).subtype))
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
      (M₁ := (I Z c).obj U) (M₂ := (W Z q).obj U)
    intro a w
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    change (sectionRestriction Z f a.val) • sectionCoefficientExterior Z f q w =
      sectionCoefficientExterior Z f q (a.val • w)
    exact (sectionCoefficientExterior_smul Z f q a.val w).symm

private def quotient (q : ℕ) : W Z q ⟶ Q Z c q where
  app U := ModuleCat.ofHom (R := sectionRing Z U) (idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ
  naturality {U V} f := by
    apply ConcreteCategory.hom_ext
    intro w
    let : Algebra (sectionRing Z U) (sectionRing Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
    let : IsScalarTower ℂ (sectionRing Z U) (sectionRing Z V) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
    change (idealFormSubmodule ℂ (conormalIdeal Z c V) q).mkQ (sectionCoefficientExterior Z f q w) =
       (idealFormSubmodule ℂ (conormalIdeal Z c V) q).mkQ
         (coefficientExteriorMap ℂ (sectionRing Z U) (sectionRing Z V) q w)
    rw [sectionCoefficientExterior_eq Z f q]

private theorem multiplication_range (q : ℕ) (U : Z.left.Opensᵒᵖ) :
    LinearMap.range ((multiplication Z c q).app U).hom = idealFormSubmodule ℂ (conormalIdeal Z c U) q := by
  let m := ((multiplication Z c q).app U).hom
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => exact Submodule.smul_mem_smul a.property Submodule.mem_top
    | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
  · intro x hx
    refine Submodule.smul_induction_on hx (fun a ha v _ => ?_) (fun x y hx hy => Submodule.add_mem _ hx hy)
    exact ⟨TensorProduct.tmul _ ⟨a,ha⟩ v,rfl⟩

private theorem multiplication_quotient (q : ℕ) : multiplication Z c q ≫ quotient Z c q = 0 := by
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
    (M₁ := (I Z c).obj U) (M₂ := (W Z q).obj U)
  intro a w
  change (idealFormSubmodule ℂ (conormalIdeal Z c U) q).mkQ (a.val • w) = 0
  exact quotientIdealForm_smul (conormalIdeal Z c U) q a w

private def conormalQuotientCokernel (q : ℕ) :
    IsColimit (CokernelCofork.ofπ (quotient Z c q) (multiplication_quotient Z c q)) := by
  let f := multiplication Z c q
  let g := quotient Z c q
  let w := multiplication_quotient Z c q
  apply PresheafOfModules.evaluationJointlyReflectsColimits
  intro U
  let ev := PresheafOfModules.evaluation Z.left.ringCatSheaf.obj U
  refine (isColimitMapCoconeCoforkEquiv' ev w).symm.toFun ?_
  have h : Function.Exact (f.app U).hom (g.app U).hom := LinearMap.exact_iff.mpr (by
    rw [multiplication_range]
    exact Submodule.ker_mkQ (idealFormSubmodule ℂ (conormalIdeal Z c U) q))
  exact ModuleCat.isColimitCokernelCofork _ _ h
    (Submodule.mkQ_surjective (idealFormSubmodule ℂ (conormalIdeal Z c U) q))

private def conormalQuotientSheafIsoCokernel (q : ℕ) :
    conormalQuotientSheaf Z c q ≅
      cokernel ((conormalTensorSheafIso Z c q).hom ≫
        (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).map (multiplication Z c q)) := by
  let F := PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)
  let t := conormalTensorSheafIso Z c q
  let u := F.map (multiplication Z c q)
  exact (CokernelCofork.mapIsColimit _ (conormalQuotientCokernel Z c q) F).coconePointUniqueUpToIso
    (colimit.isColimit _) ≪≫
    (cokernel.mapIso (t.hom ≫ u) u t (Iso.refl _) (by simp)).symm

private theorem conormalQuotientSheaf_isQuasicoherent [Smooth Z.hom] (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)) :
    (conormalQuotientSheaf Z c q).IsQuasicoherent := by
  let I₀ := SchemeIdealModule.BundleCycles.schemeIdealModule c
  let F := exteriorModuleSheaf Z q
  let : F.IsQuasicoherent := OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent Z q
  let qc := Quasicoherent.Scheme.Modules.isQuasicoherent Z.left
  let : (I₀ ⊗ F).IsQuasicoherent := qc.prop_of_iso (β_ F I₀) hI.tensorObj_isQuasicoherent
  let G := PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)
  let : (G.obj (W Z q)).IsQuasicoherent := (inferInstance : F.IsQuasicoherent)
  exact qc.prop_of_iso (conormalQuotientSheafIsoCokernel Z c q).symm
    (Quasicoherent.Scheme.Modules.isQuasicoherent_cokernel
      ((conormalTensorSheafIso Z c q).hom ≫ G.map (multiplication Z c q)))

theorem conormalKernelSheaf_isQuasicoherent [Smooth Z.hom] (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)) :
    ((PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj
      (kernel (conormalWedgePresheaf Z c q))).IsQuasicoherent := by
  let I₀ := SchemeIdealModule.BundleCycles.schemeIdealModule c
  let F := exteriorModuleSheaf Z q
  let : F.IsQuasicoherent := OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent Z q
  let qc := Quasicoherent.Scheme.Modules.isQuasicoherent Z.left
  let G := PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)
  let : (I₀ ⊗ F).IsQuasicoherent := qc.prop_of_iso (β_ F I₀) hI.tensorObj_isQuasicoherent
  let : (conormalQuotientSheaf Z c (q+1)).IsQuasicoherent :=
    conormalQuotientSheaf_isQuasicoherent Z c (q+1) hI
  let w := conormalWedgePresheaf Z c q
  let e := kernel.mapIso (conormalWedgeSheaf Z c q) (G.map w)
    (conormalTensorSheafIso Z c q) (Iso.refl _) (by simp only [conormalWedgeSheaf, w, G,
      Iso.refl_hom, Category.comp_id])
  let k := (PreservesKernel.iso G w) ≪≫ e.symm
  exact qc.prop_of_iso k.symm
    (Quasicoherent.Scheme.Modules.isQuasicoherent_kernel (conormalWedgeSheaf Z c q))

theorem cartierLogModule_isQuasicoherent [Smooth Z.hom] (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)) :
    (cartierLogModule Z c q hI).IsQuasicoherent := by
  let P := poleLine Z c
  let hP : Invertible.Scheme.Modules.IsInvertible P := hI.dual
  let F := exteriorModuleSheaf Z q
  let : F.IsQuasicoherent := OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent Z q
  let Q₀ := conormalQuotientSheaf Z c (q+1)
  let qc := Quasicoherent.Scheme.Modules.isQuasicoherent Z.left
  let : Q₀.IsQuasicoherent := conormalQuotientSheaf_isQuasicoherent Z c (q+1) hI
  let : (F ⊗ P).IsQuasicoherent := hP.tensorObj_isQuasicoherent
  let : (Q₀ ⊗ P).IsQuasicoherent := hP.tensorObj_isQuasicoherent
  let : (Q₀ ⊗ (P ⊗ P)).IsQuasicoherent := qc.prop_of_iso (α_ Q₀ P P) hP.tensorObj_isQuasicoherent
  exact Quasicoherent.Scheme.Modules.isQuasicoherent_kernel (cartierLogObstruction Z c q hI)

#print axioms cartierLogModule_isQuasicoherent
#print axioms conormalKernelSheaf_isQuasicoherent

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
