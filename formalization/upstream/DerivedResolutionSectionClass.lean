import MumfordUpstream.DerivedConstantCocycleEvaluation
import OAI.AlgebraicGeometry.Comparison.Betti.NonnegativeResolutionClasses

/-! Evaluation of the derived class of an injective-resolution cocycle. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open AugmentationExtension.Complex ExtendedAcyclicCocycles.Ext

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
  [EnoughInjectives C] [HasDerivedCategory.{w} C] [HasExt.{w} C]

private abbrev E := ComplexShape.embeddingUpIntGE 0

abbrev nonnegativeCochainPlus (L : CochainComplex C ℕ) : CochainComplex.Plus C :=
  ⟨L.extend E,⟨0,inferInstance⟩⟩

def injectiveResolutionAugmentationPlus {Y : C} (I : InjectiveResolution Y) :
    singleZero Y ⟶ nonnegativeCochainPlus I.cocomplex :=
  ⟨extendAugmentation I.ι⟩

private theorem injectiveResolutionExtClass_hom {X Y : C} (I : InjectiveResolution Y)
    (n : ℕ) (z : X ⟶ I.cocomplex.X n) (hz : z ≫ I.cocomplex.d n (n+1) = 0) :
    (I.extMk z (n+1) rfl hz).hom =
      ResolutionCocycleClass.Ext.resolutionCocycleHom (extendAugmentation I.ι)
        (extendedCocycle X I.cocomplex n z) (extendedCocycle_closed X I.cocomplex n z hz) := by
  let i : I.cocomplex ⟶ I.cocomplex := 𝟙 _
  have h := NonnegativeResolutionClasses.Ext.normalizedResolution_extMk_hom I.ι I i
    (Category.comp_id _) n z hz
  have hCongr {v v' : X ⟶ I.cocomplex.X n} (he : v = v')
      (hv : v ≫ I.cocomplex.d n (n+1) = 0) (hv' : v' ≫ I.cocomplex.d n (n+1) = 0) :
      (I.extMk v (n+1) rfl hv).hom = (I.extMk v' (n+1) rfl hv').hom := by
    subst v'
    rfl
  have hId : z ≫ i.f n = z := Category.comp_id _
  exact (hCongr hId _ hz).symm.trans h

theorem injectiveResolutionExtClass_post_augmentation {X Y : C} (I : InjectiveResolution Y)
    (n : ℕ) (z : X ⟶ I.cocomplex.X n) (hz : z ≫ I.cocomplex.d n (n+1) = 0) :
    (I.extMk z (n+1) rfl hz).hom ≫
        (DerivedCategory.Q.map (injectiveResolutionAugmentationPlus I).hom)⟦(n : ℤ)⟧' =
      cochainConstantSectionClass (singleCocyclePlus
        (K := nonnegativeCochainPlus I.cocomplex)
        (extendedCocycle X I.cocomplex n z) (extendedCocycle_closed X I.cocomplex n z hz)) := by
  rw [injectiveResolutionExtClass_hom,cochainConstantSectionClass_fullQuotient,singleCocyclePlus_map_ι]
  let g := DerivedCategory.Q.map (extendAugmentation I.ι)
  let t := shiftFunctor (DerivedCategory C) (n : ℤ)
  let x := ShiftedHom.map (SingleCocycleFunctor.Ext.singleCocycleHom
    (extendedCocycle X I.cocomplex n z) (extendedCocycle_closed X I.cocomplex n z hz)) DerivedCategory.Q
  let : IsIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mpr inferInstance
  change (x ≫ t.map (inv g)) ≫ t.map g = x
  rw [Category.assoc,← t.map_comp,IsIso.inv_hom_id,t.map_id,Category.comp_id]

#print axioms injectiveResolutionExtClass_post_augmentation

end
end MumfordUpstream
