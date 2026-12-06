import MumfordUpstream.RationalOpenCochainComparison
import MumfordUpstream.RationalSingularAugmentationPullback
import MumfordUpstream.ConstantModuleAcyclic

/-! The rational augmentation in the injective Betti readout is the
point-evaluation augmentation of the same locally constant sheaf. -/

namespace MumfordUpstream.AbsoluteRationalAugmentationNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.ConstantModuleAcyclic Mumford.RationalOpenCochainComparison
open MumfordUpstream.RationalSingularAugmentationPullback
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev S (X : TopCat.{0}) := X.Sheaf (ModuleCat.{0} ℚ)

theorem rationalConstantQIso_eq_constantModuleIso (X : TopCat.{0}) :
    (constantQIso X).hom = (constantModuleIso X Q).hom := by
  rfl

theorem openCochainSingularResolution_augmentation_eq_locallyConstant (X : TopCat.{0})
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] :
    (openCochainSingularResolution X).augmentation =
      (constantModuleIso X Q).hom ≫ rationalSingularAugmentation X := by
  rw [openCochainSingularResolution_augmentation,rationalConstantQIso_eq_constantModuleIso]
  rfl

theorem openCochainToInjective_normalization (X : TopCat.{0})
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (I : InjectiveResolution (Mumford.DeligneIntersectionComplex.constantRationalSheaf X)) :
    cochainAugmentation (rationalSingularResolution X) ≫
      toInjective (openCochainSingularResolution X) I =
      (CochainComplex.single₀ (S X)).map (constantModuleIso X Q).inv ≫ I.ι := by
  have h := toInjective_normalization (openCochainSingularResolution X) I
  have hc : cochainAugmentation (openCochainSingularResolution X) =
      (CochainComplex.single₀ (S X)).map (constantModuleIso X Q).hom ≫
        cochainAugmentation (rationalSingularResolution X) := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
      simp only [HomologicalComplex.comp_f, cochainAugmentation,
        CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      rw [openCochainSingularResolution_augmentation_eq_locallyConstant, rationalSingularResolution_augmentation]
      simp [CochainComplex.single₀, CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
        Category.assoc]
    | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ (n+1) (by omega)).eq_of_src _ _
  rw [hc,Category.assoc] at h
  let S₀ := CochainComplex.single₀ (S X)
  have u := congrArg ((S₀.map (constantModuleIso X Q).inv) ≫ ·) h
  rw [← Category.assoc,← S₀.map_comp,(constantModuleIso X Q).inv_hom_id,S₀.map_id,Category.id_comp] at u
  exact u

#print axioms rationalConstantQIso_eq_constantModuleIso
#print axioms openCochainSingularResolution_augmentation_eq_locallyConstant
#print axioms openCochainToInjective_normalization

end
end MumfordUpstream.AbsoluteRationalAugmentationNormalization
