import Mumford.RationalCoefficientSheaves
import OAI.AlgebraicTopology.Support.SingularFlasqueModel
import OAI.AlgebraicTopology.Cohomology.Singular.ChainDual
import OAI.Algebra.Homology.LinearDual
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # Singular rational cohomology and the native derived constant sheaf -/

namespace MumfordUpstream.AmbientBettiComparison

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Support.SingularFlasqueModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev QCat := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : QCat ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev global (X : TopCat.{0}) :=
  Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev addConst (X : TopCat.{0}) :=
  (constantSheaf (Opens.grothendieckTopology X) Ab).obj (AddCommGrpCat.of ℚ)
private abbrev inj (X : TopCat.{0}) :=
  Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℚ)
private abbrev aug (X : TopCat.{0}) := HomologicalComplex.extendMap (inj X).ι ComplexShape.embeddingUpNat

local instance sheafDerivedQ (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance sheafDerivedAb (X : TopCat.{0}) : HasDerivedCategory (ASh X) :=
  HasDerivedCategory.standard _
local instance categoryDerivedQ : HasDerivedCategory QCat := HasDerivedCategory.standard _
local instance categoryDerivedAb : HasDerivedCategory Ab := HasDerivedCategory.standard _

local instance rationalΓAdditive (X : TopCat.{0}) : (rationalGlobalSections X).Additive := by
  let T := (sheafSections (Opens.grothendieckTopology X) QCat).obj (op (⊤ : Opens X))
  let : T.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm

/-- Forgetting rational scalars commutes with derived global sections. -/
def forgetDerivedGammaIso (X : TopCat.{0}) :
    derivedRationalGlobalSections X ⋙ UQ.rightDerivedFunctorPlus ≅
      (rationalSheafForget X).rightDerivedFunctorPlus ⋙ (global X).rightDerivedFunctorPlus := by
  let U := rationalSheafForget X
  let d := Functor.isoWhiskerRight (rationalGlobalSections_topIso X) UQ
  let e : rationalGlobalSections X ⋙ UQ ≅ U ⋙ global X := d ≪≫ Iso.refl _
  letI : U.PreservesInjectiveObjects := rationalSheafForget_preservesInjectives X
  exact (rightDerivedCompositionIsoOfExact (rationalGlobalSections X) UQ).symm ≪≫
    rightDerivedNatIso e ≪≫ derivedCompositionOfInjectives U (global X)

private def forgetCohomologyIso (K : DerivedCategory.Plus QCat) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Ab n).obj (UQ.rightDerivedFunctorPlus.obj K) ≅
      UQ.obj ((DerivedCategory.Plus.homologyFunctor QCat n).obj K) := by
  let q := DerivedCategory.Plus.Q (C := QCat)
  let q' := DerivedCategory.Plus.Q (C := Ab)
  letI := Localization.essSurj q (CochainComplex.Plus.quasiIso QCat)
  let J := q.objPreimage K
  let L := UQ.mapCochainComplexPlus.obj J
  let e := q.objObjPreimageIso K
  have hs := isIso_rightDerivedUnit_of_exact UQ J
  let f : q'.obj L ≅ UQ.rightDerivedFunctorPlus.obj K :=
    (@asIso _ _ _ _ (UQ.rightDerivedFunctorPlusUnit.app J) hs) ≪≫ UQ.rightDerivedFunctorPlus.mapIso e
  exact (DerivedCategory.Plus.homologyFunctor Ab n).mapIso f.symm ≪≫
    (DerivedCategory.homologyFunctorFactors Ab n).app L.obj ≪≫
    (J.obj.sc n).mapHomologyIso UQ ≪≫ UQ.mapIso
      ((DerivedCategory.homologyFunctorFactors QCat n).symm.app J.obj ≪≫
        (DerivedCategory.Plus.homologyFunctor QCat n).mapIso e)

private def ΓConstantComparison (X : TopCat.{0}) :
    UQ.rightDerivedFunctorPlus.obj (rationalSections X) ≅
      (global X).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (ASh X) 0).obj (addConst X)) :=
  (forgetDerivedGammaIso X).app (constantRationalComplex X) ≪≫
    (global X).rightDerivedFunctorPlus.mapIso
      (rightDerivedSingleTransport (rationalSheafForget X) (rationalSheafForgetConstantIso X) 0)

private def ΓInjectiveComparison (X : TopCat.{0}) :
    (DerivedCategory.Plus.Q (C := Ab)).obj
      ((global X).mapCochainComplexPlus.obj
        ⟨Singular.rationalConstantInjectiveComplex X, ⟨0, inferInstance⟩⟩) ≅
      (global X).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (ASh X) 0).obj (addConst X)) := by
  let I : CochainComplex.Plus (ASh X) := ⟨Singular.rationalConstantInjectiveComplex X, ⟨0, inferInstance⟩⟩
  let K : CochainComplex.Plus (ASh X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj (addConst X), ⟨0, inferInstance⟩⟩
  let F := global X
  let f : K ⟶ I := ⟨(HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (addConst X) 0 0 rfl).inv ≫
    aug X⟩
  let : QuasiIso (inj X).ι := (inj X).quasiIso
  let : QuasiIso (aug X) := (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr inferInstance
  have hf : QuasiIso f.hom := by change QuasiIso (_ ≫ aug X); infer_instance
  let q := DerivedCategory.Plus.Q (C := ASh X)
  have hq : IsIso (q.map f) := Localization.inverts q (CochainComplex.Plus.quasiIso _) f hf
  have hI : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
    let : ∀ n, Injective (I.obj.X n) := Singular.rationalConstantInjectiveComplex_injective X
    simp only [F.rightDerivedFunctorPlusUnit_app]
    infer_instance
  exact (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app I) hI) ≪≫
    F.rightDerivedFunctorPlus.mapIso ((@asIso _ _ _ _ (q.map f) hq).symm)

private def absoluteCochainDualIso (X : TopCat.{0}) :
    Cohomology.Singular.Basic.singularCochains Q X ≅
      OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex
        (Singular.Cohomology.SingularChainComplex ℚ X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (Cohomology.Singular.ChainDual.singularDegreewiseChainDualEquiv Q X n).toModuleIso)
    (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact (Cohomology.Singular.ChainDual.degreewiseChainDualEquiv_d (TopCat.toSSet.obj X) Q i j c).symm)

private def ΓInjectiveBettiIso (X : TopCat.{0}) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (hX : ∀ (x : X) (V : Opens X), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (n : ℕ) :
    (((global X).mapHomologicalComplex (.up ℤ)).obj (Singular.rationalConstantInjectiveComplex X)).homology (n : ℤ) ≅
      UQ.obj (Cohomology.Singular.Basic.singularCohomology Q X n) := by
  let Γ := global X
  let E := ComplexShape.embeddingUpNat
  let H := HomologicalComplex.homologyFunctor Ab (.up ℕ) n
  let C := (inj X).cocomplex
  let f := Singular.singularToConstantInjectiveResolution X hX
  let g := Singular.SheafSubdivisionCochain.topOpenToGlobalSingularCochainSheafComplex ℚ X
  let f0 := (Γ.mapHomologicalComplex (.up ℕ)).map f
  have hf0 : QuasiIso f0 :=
    Sheaf.FlasqueExtendNat.TopCat.globalSectionsNat_map_quasiIso f
      (fun i => Singular.SheafSubdivisionCochain.singularCochainSheaf_isFlasque_of_opens_paracompact (R := ℚ) (X := X) i)
      (fun i => by
        let := (inj X).injective i
        exact Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _)
  let : ParacompactSpace X := (Homeomorph.Set.univ X).paracompactSpace_iff.mp
    ((‹∀ V : Opens X, ParacompactSpace V›) ⊤)
  have hg : QuasiIso g := Singular.SheafSubdivisionCochain.topOpenToGlobalSingularCochainSheafComplex_quasiIso
  let nIso := (Γ.mapHomologicalComplex (.up ℕ)).obj C
  let e0 := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso Γ C E
  let fIso := @asIso _ _ _ _ (H.map f0) ((quasiIsoAt_iff_isIso_homologyMap f0 n).mp (hf0.quasiIsoAt n))
  let gIso := @asIso _ _ _ _ (H.map g) ((quasiIsoAt_iff_isIso_homologyMap g n).mp (hg.quasiIsoAt n))
  let fdual := (UQ.mapHomologicalComplex (.up ℕ)).mapIso
    ((OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualIso
      (Singular.SheafSubdivisionCochain.topOpenSingularChainComplexIso ℚ X)).symm ≪≫
        (absoluteCochainDualIso X).symm)
  exact (HomologicalComplex.homologyFunctor Ab (.up ℤ) (n : ℤ)).mapIso e0 ≪≫
    (nIso.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl) ≪≫
    fIso.symm ≪≫ gIso.symm ≪≫
    H.mapIso (Singular.SheafSubdivisionCochain.globalRawSingularCochainComplexIso ℚ X ≪≫ fdual) ≪≫
    ((Cohomology.Singular.Basic.singularCochains Q X).sc n).mapHomologyIso UQ

/-- For a Hausdorff space with a contractible open basis and paracompact opens,
derived cohomology of the constant rational sheaf agrees with ordinary rational Betti cohomology. -/
def rationalDerivedCohomologyForgetIsoBetti (X : TopCat.{0}) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (hX : ∀ (x : X) (V : Opens X), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (n : ℕ) : UQ.obj (rationalSheafCohomology X (n : ℤ) (constantRationalSheaf X)) ≅
      UQ.obj (Cohomology.Singular.Basic.singularCohomology Q X n) :=
  (forgetCohomologyIso (rationalSections X) (n : ℤ)).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)).mapIso
      (ΓConstantComparison X ≪≫ (ΓInjectiveComparison X).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).app _ ≪≫ ΓInjectiveBettiIso X hX n

/-- An additive isomorphism between rational modules is rational-linear. -/
def rationalIsoOfAdditiveIso {A B : QCat} (e : UQ.obj A ≅ UQ.obj B) : A ≅ B where
  hom := ModuleCat.ofHom (AddMonoidHom.toRatLinearMap (show A →+ B from e.hom.hom))
  inv := ModuleCat.ofHom (AddMonoidHom.toRatLinearMap (show B →+ A from e.inv.hom))
  hom_inv_id := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => ConcreteCategory.congr_hom e.hom_inv_id x)
  inv_hom_id := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x => ConcreteCategory.congr_hom e.inv_hom_id x)

/-- The comparison is rational-linear. Every additive map between rational vector spaces
respects their uniquely divisible scalar structure. -/
def rationalDerivedCohomologyIsoBetti (X : TopCat.{0}) [T2Space X] [∀ V : Opens X, ParacompactSpace V]
    (hX : ∀ (x : X) (V : Opens X), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (n : ℕ) : rationalSheafCohomology X (n : ℤ) (constantRationalSheaf X) ≅
      Cohomology.Singular.Basic.singularCohomology Q X n :=
  rationalIsoOfAdditiveIso (rationalDerivedCohomologyForgetIsoBetti X hX n)

#print axioms rationalDerivedCohomologyIsoBetti

end

end MumfordUpstream.AmbientBettiComparison
