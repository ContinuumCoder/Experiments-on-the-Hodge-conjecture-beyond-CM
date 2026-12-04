import Mumford.AmbientPointBoundary

/-! # The canonical point kernel of a rational support truncation -/

namespace Mumford.DerivedOpenSupport

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance supportHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance supportSheafHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _

local instance supportModuleHasDerived : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

local instance ΓRightAdjoint (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj _ _).isRightAdjoint

local instance ΓAdditive (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

private abbrev T (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) n

/-- The term in the support complex kept below the specified boundary degree. -/
def rationalSupportTruncation {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) :=
  ((T X).truncLE (n - 1)).obj (rationalSupportSheafComplex j)

/-- The map from the lower truncation to supported cohomology is induced by the
standard truncation inclusion. -/
def supportTruncationInclusion {U X : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (n : ℤ) :
    (rationalHypercohomology X n).obj (rationalSupportTruncation j n) ⟶
      rationalCohomologyWithSupport j hj n :=
  (rationalHypercohomology X n).map (((T X).truncLEι (n - 1)).app (rationalSupportSheafComplex j)) ≫
    (supportHypercohomologyIso j hj n).hom

private def supportTriangle {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) :
    Triangle (DerivedCategory.Plus (RationalSheaves X)) :=
  ((T X).triangleLEGT (n - 1)).obj (rationalSupportSheafComplex j)

private theorem supportTriangle_distinguished {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) :
    supportTriangle j n ∈ distTriang _ :=
  (T X).triangleLEGT_distinguished (n - 1) (rationalSupportSheafComplex j)

private theorem supportTruncationMap_mono {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) :
    Mono ((rationalHypercohomology X n).map (supportTriangle j n).mor₁) := by
  let F := (rationalGlobalSections X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι (C := ModuleCat.{0} ℚ)
  let : F.CommShift ℤ := by dsimp [F]; infer_instance
  let : F.IsTriangulated := by dsimp [F]; infer_instance
  let S := supportTriangle j n
  let S' := F.mapTriangle.obj S
  have hS' : S' ∈ distTriang _ := F.map_distinguished S (supportTriangle_distinguished j n)
  have h₀ : S.obj₃.IsGE n := (T X).isGE_truncGT_obj (rationalSupportSheafComplex j) (n - 1) n (by omega)
  let : ((rationalGlobalSections X).rightDerivedFunctorPlus.obj S.obj₃).IsGE n :=
    rightDerivedFunctorPlus_isGE_of_isGE (rationalGlobalSections X) S.obj₃ n
  have h₁ : IsZero ((rationalHypercohomology X (n - 1)).obj S.obj₃) :=
    DerivedCategory.Plus.isZero_homology_of_isGE ((rationalGlobalSections X).rightDerivedFunctorPlus.obj S.obj₃)
      n (n - 1) (by omega)
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff S' hS' (n - 1) n (by omega)).mpr
    (h₁.eq_of_src _ _)

private def truncationBoundaryComparison {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) :
    (rationalHypercohomology X n).obj (supportTriangle j n).obj₃ ≅
      (rationalGlobalSections X).obj ((H X n).obj (rationalSupportSheafComplex j)) := by
  let A := (supportTriangle j n).obj₃
  let : A.IsGE n := (T X).isGE_truncGT_obj (rationalSupportSheafComplex j) (n - 1) n (by omega)
  exact rightDerivedLowestCohomologyIso (rationalGlobalSections X) A n ≪≫
    (rationalGlobalSections X).mapIso (lowerTruncationCohomologySheafIso X (rationalSupportSheafComplex j) n).symm

private abbrev boundaryGerm {U X : TopCat.{0}} (j : U ⟶ X) (n : ℤ) (x : X) :=
  rationalGlobalSectionsGerm ((H X n).obj (rationalSupportSheafComplex j)) x

/-- The actual support-to-point arrow has kernel equal to the image of the
standard lower truncation, as soon as the boundary sheaf is supported on the listed points. -/
theorem supportTruncationInclusion_range_eq_pointKernel {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (n : ℤ) (hn : 1 < n) {ι : Type} (p : ι → X)
    (hOff : ∀ x : X, x ∉ Set.range p → IsZero (ambientComplementPoint j n x)) :
    (supportTruncationInclusion j hj n).hom.range =
      (LinearMap.pi fun i => (supportCohomologyToAmbientPoint j hj n hn (p i)).hom).ker := by
  let F := rationalHypercohomology X n
  let S := supportTriangle j n
  let e := supportHypercohomologyIso j hj n
  let b := truncationBoundaryComparison j n
  have : F.IsHomological := inferInstanceAs
    (((rationalGlobalSections X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ n).IsHomological)
  have hExact : (F.map S.mor₁).hom.range = (F.map S.mor₂).hom.ker :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (F.map_distinguished_exact S (supportTriangle_distinguished j n))
  have hArrow (x : X) : supportCohomologyToAmbientPoint j hj n hn x =
      e.inv ≫ F.map S.mor₂ ≫ b.hom ≫ boundaryGerm j n x ≫
        ((rationalStalkFunctor x).mapIso (localComplementToSupportIso j n hn)).inv := by
    unfold supportCohomologyToAmbientPoint hypercohomologyToCohomologySheaf
    simp only [b, truncationBoundaryComparison, Category.assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rfl
  have injInv (x : X) : Function.Injective ((rationalStalkFunctor x).mapIso
      (localComplementToSupportIso j n hn)).inv.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have injB : Function.Injective b.hom.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    have hy : (F.map S.mor₂).hom ((F.map S.mor₁).hom y) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [← hExact]
      exact LinearMap.mem_range_self _ y
    change (supportCohomologyToAmbientPoint j hj n hn (p i)).hom
      (e.hom.hom ((F.map S.mor₁).hom y)) = 0
    rw [hArrow, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.hom_inv_id_apply]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    let t := ((rationalStalkFunctor (p i)).mapIso (localComplementToSupportIso j n hn)).inv.hom
    let g := (boundaryGerm j n (p i)).hom
    exact (congrArg (fun w => t (g (b.hom.hom w))) hy).trans (by simp only [map_zero])
  · intro hz
    let z' := e.inv.hom z
    have hG : ∀ x, (boundaryGerm j n x).hom (b.hom.hom ((F.map S.mor₂).hom z')) = 0 := by
      intro x
      by_cases hx : x ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hx
        have hi := congrFun (LinearMap.mem_ker.mp hz) i
        change (supportCohomologyToAmbientPoint j hj n hn (p i)).hom z = 0 at hi
        rw [hArrow] at hi
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
        let a := (rationalStalkFunctor (p i)).mapIso (localComplementToSupportIso j n hn)
        exact injInv (p i) (hi.trans a.inv.hom.map_zero.symm)
      · let a := (rationalStalkFunctor x).mapIso (localComplementToSupportIso j n hn)
        have h := (hOff x hx).of_iso a.symm
        have hg : boundaryGerm j n x = 0 := h.eq_of_tgt _ _
        exact congrArg (fun f => f.hom (b.hom.hom ((F.map S.mor₂).hom z'))) hg
    have hB : b.hom.hom ((F.map S.mor₂).hom z') = 0 := rationalGlobalSections_eq_zero_of_germs_eq_zero _ _ hG
    have hf : (F.map S.mor₂).hom z' = 0 := injB (hB.trans (map_zero _).symm)
    have hz' : z' ∈ (F.map S.mor₁).hom.range := hExact.symm ▸ LinearMap.mem_ker.mpr hf
    obtain ⟨y, hy⟩ := hz'
    exact ⟨y, by
      change e.hom.hom ((F.map S.mor₁).hom y) = z
      rw [hy]
      exact Iso.inv_hom_id_apply e z⟩

/-- The point kernel is represented by hypercohomology of the actual lower
truncation of the native support complex. -/
def supportTruncationPointKernelEquiv {U X : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (n : ℤ) (hn : 1 < n) {ι : Type} (p : ι → X)
    (hOff : ∀ x : X, x ∉ Set.range p → IsZero (ambientComplementPoint j n x)) :
    (rationalHypercohomology X n).obj (rationalSupportTruncation j n) ≃ₗ[ℚ]
      (LinearMap.pi fun i => (supportCohomologyToAmbientPoint j hj n hn (p i)).hom).ker :=
  let f := supportTruncationInclusion j hj n
  let he : Mono f := by
    let i := (rationalHypercohomology X n).map (supportTriangle j n).mor₁
    let h : Mono i := supportTruncationMap_mono j n
    change Mono (i ≫ (supportHypercohomologyIso j hj n).hom)
    exact mono_comp i _
  (LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective f).mp he)).trans
    (LinearEquiv.ofEq _ _ (supportTruncationInclusion_range_eq_pointKernel j hj n hn p hOff))

end

end Mumford.DerivedOpenSupport
