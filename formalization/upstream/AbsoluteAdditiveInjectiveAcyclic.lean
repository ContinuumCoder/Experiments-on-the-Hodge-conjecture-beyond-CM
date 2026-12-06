import MumfordUpstream.AbsoluteAdditiveInjectiveLift
import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.CubicSupportBetti

/-! The actual underlying injective models have flasque terms and their
locally constant augmentations remain quasi-isomorphisms. -/

namespace MumfordUpstream.AbsoluteAdditiveInjectiveAcyclic

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.ConstantModuleAcyclic Mumford.RationalOpenCochainComparison
open MumfordUpstream MumfordUpstream.AbsoluteAdditiveInjectiveLift
open OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev e := ComplexShape.embeddingUpNat
private abbrev N := ComplexShape.up ℕ

theorem absoluteAdditiveLift_quasiIso {X : TopCat.{0}} {S : Type*} [Category S] [Abelian S]
    (F : S ⥤ A X) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {L M : CochainComplex S ℕ} (g : L ⟶ M) [QuasiIso g] :
    QuasiIso (absoluteAdditiveLift F g).hom :=
  (quasiIso_extendMap_iff _ _).mpr inferInstance

theorem extendedAdditiveInjectiveFlasque {X : TopCat.{0}} {S : Type*} [Category S] [Abelian S]
    (F : S ⥤ A X) [F.Additive] [F.PreservesInjectiveObjects] {L : S} (I : InjectiveResolution L)
    (j : ℤ) : ((((F.mapHomologicalComplex N).obj I.cocomplex).extend e).X j).IsFlasque := by
  apply FlasqueExtendNat.TopCat.extendNat_term_isFlasque
  intro n
  let : Injective (I.cocomplex.X n) := I.injective n
  change (F.obj (I.cocomplex.X n)).IsFlasque
  exact InjectiveFlasque.TopCat.injective_isFlasque X _

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]

theorem rationalAdditiveInjectiveAugmentation_quasiIso (I : InjectiveResolution (constantRationalSheaf X)) :
    QuasiIso (rationalAdditiveInjectiveAugmentation X I).hom := by
  let g := toInjective (openCochainSingularResolution X) I
  let : QuasiIso g := toInjective_quasiIso _ _
  let : QuasiIso (rationalAdditiveInjectiveLift X I).hom := absoluteAdditiveLift_quasiIso (rationalSheafForget X) g
  let : QuasiIso (absoluteRationalAugmentation X).hom := absoluteRationalAugmentation_quasiIso X
  have h : (absoluteRationalAugmentation X).hom ≫ (rationalAdditiveInjectiveLift X I).hom =
      (rationalAdditiveInjectiveAugmentation X I).hom :=
    congrArg (fun f => (CochainComplex.Plus.ι (A X)).map f) (rationalAdditiveInjectiveLift_augmentation X I)
  exact h ▸ inferInstanceAs (QuasiIso ((absoluteRationalAugmentation X).hom ≫ (rationalAdditiveInjectiveLift X I).hom))

theorem complexAdditiveInjectiveAugmentation_quasiIso :
    QuasiIso (complexAdditiveInjectiveAugmentation X).hom := by
  let g := singularSheafToInjective X
  let : QuasiIso g := singularSheafToInjective_quasiIso X
  let : QuasiIso (complexAdditiveInjectiveLift X).hom := absoluteAdditiveLift_quasiIso (complexSheafUnderlying X) g
  let : QuasiIso (absoluteComplexAugmentation X).hom := absoluteComplexAugmentation_quasiIso X
  have h : (absoluteComplexAugmentation X).hom ≫ (complexAdditiveInjectiveLift X).hom =
      (complexAdditiveInjectiveAugmentation X).hom :=
    congrArg (fun f => (CochainComplex.Plus.ι (A X)).map f) (complexAdditiveInjectiveLift_augmentation X)
  exact h ▸ inferInstanceAs (QuasiIso ((absoluteComplexAugmentation X).hom ≫ (complexAdditiveInjectiveLift X).hom))

#print axioms rationalAdditiveInjectiveAugmentation_quasiIso
#print axioms complexAdditiveInjectiveAugmentation_quasiIso

end
end MumfordUpstream.AbsoluteAdditiveInjectiveAcyclic
