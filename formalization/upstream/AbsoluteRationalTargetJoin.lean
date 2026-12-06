import MumfordUpstream.AbsoluteFromNativeStandardTarget
import MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism
import MumfordUpstream.ClosedGlobalTopNaturality

/-! The actual rational Betti and locally constant models of the same
degree-zero additive coefficient, with the canonical global sections. -/

namespace MumfordUpstream.AbsoluteRationalTargetJoin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.ConstantModuleAcyclic
open Mumford.CurveDerivedPushforward
open MumfordUpstream MumfordUpstream.LocallyConstantAbsoluteTarget
open MumfordUpstream.AbsoluteLocallyConstantModel MumfordUpstream.AbsoluteFromNativeStandardTarget
open MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism MumfordUpstream.ClosedGlobalTopNaturality
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : R ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev F := rationalSheafForget
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P (X : TopCat.{0}) := RationalSheaves X
local instance (X : TopCat.{0}) : HasDerivedCategory (P X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
private abbrev S (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A X) 0
private abbrev D (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev B (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ D n
private abbrev QA (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev one {X : TopCat.{0}} (l : A X) : CochainComplex.Plus (A X) :=
  ⟨(CochainComplex.singleFunctor (A X) 0).obj l,⟨0,inferInstance⟩⟩

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]

private abbrev L := constantRationalSheaf X
private abbrev p := (F X).mapIso (constantModuleIso X Q)
private abbrev E := (QA X).mapIso (extendedOneIso ((F X).obj (coefficientLocallyConstantSheaf Q X))).symm
private abbrev g (n : ℕ) := (D n).map ((derivedGlobalTopIso X).hom.app ((S X).obj ((F X).obj (L X))))
private abbrev r (n : ℕ) := (B X n).mapIso ((S X).mapIso (p X) ≪≫ E X)

private theorem change_target : (rightDerivedSingleTransport (F X) (p X) 0).hom =
    (rationalConstantToAdditiveSingle X).hom ≫ (S X).map (p X).hom := by
  let q := (F X).obj (L X)
  let a := (singleMapHomologicalComplex (F X) (.up ℤ) 0).app (L X)
  let c := (CochainComplex.singleFunctor (A X) 0).mapIso (p X)
  let K : CochainComplex.Plus (P X) :=
    ⟨(CochainComplex.singleFunctor (P X) 0).obj (L X),⟨0,inferInstance⟩⟩
  let e : (F X).mapCochainComplexPlus.obj K ≅ one q :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso a
  let e₀ : (F X).mapCochainComplexPlus.obj K ≅ one q :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
      (a ≪≫ (CochainComplex.singleFunctor (A X) 0).mapIso (Iso.refl q))
  let e' : (F X).mapCochainComplexPlus.obj K ≅ one ((F X).obj (coefficientLocallyConstantSheaf Q X)) :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso (a ≪≫ c)
  let j := (QA X)
  let s : one q ⟶ one ((F X).obj (coefficientLocallyConstantSheaf Q X)) := ⟨c.hom⟩
  let N := (F X).rightDerivedFunctorPlusUnit.app K
  let : IsIso N := isIso_rightDerivedUnit_of_exact (F X) K
  have hs : e'.hom = e.hom ≫ s := rfl
  have he₀ : e₀.hom = e.hom := by
    let J := CochainComplex.Plus.ι (A X)
    let JJ := CochainComplex.Plus.fullyFaithfulι (A X)
    let S₀ := CochainComplex.singleFunctor (A X) 0
    apply J.map_injective
    have h₁ : J.map e₀.hom = a.hom ≫ S₀.map (𝟙 q) := JJ.map_preimage _
    have h₂ : J.map e.hom = a.hom := JJ.map_preimage _
    exact h₁.trans ((congrArg (a.hom ≫ ·) (S₀.map_id q)).trans ((Category.comp_id _).trans h₂.symm))
  have he : (rationalConstantToAdditiveSingle X).hom = inv N ≫ j.map e.hom := by
    change inv N ≫ j.map e₀.hom = inv N ≫ j.map e.hom
    exact congrArg (fun m => inv N ≫ j.map m) he₀
  change inv N ≫ j.map e'.hom = _
  exact (congrArg (fun m => inv N ≫ j.map m) hs).trans
    ((congrArg (inv N ≫ ·) (j.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j.map s) he.symm)))

omit [MetrizableSpace X] in
theorem rationalAbsoluteTargetIso_top (n : ℕ) :
    (rationalAbsoluteTargetIso X n).hom = g X n ≫ (r X n).hom := by
  let a := (S X).map (p X).hom ≫ (E X).hom
  let g₀ := (derivedGlobalTopIso X).hom
  change (D n).map ((Γ₀ X).rightDerivedFunctorPlus.map a ≫ g₀.app _) = _
  rw [g₀.naturality]
  exact (D n).map_comp _ _

theorem rationalAbsoluteFromNative_factor (n : ℕ) :
    (rationalAbsoluteFromNative (𝟙 X) (injectiveResolution (L X)) n).hom =
      (additiveRationalAbsoluteBetti X n).inv ≫ (r X n).hom := by
  have h := congrArg Iso.hom (rationalAbsoluteFromNative_scalar (𝟙 X) (injectiveResolution (L X)) n)
  let k := rationalConstantToAdditiveSingle X
  let s := (S X).mapIso (p X)
  let t := E X
  let r₀ := B X n
  let c := r₀.mapIso k
  have h₀ : r₀.map ((rightDerivedSingleTransport (F X) (p X) 0).hom ≫ t.hom) = c.hom ≫ (r X n).hom := by
    rw [change_target X]
    exact ((congrArg r₀.map (Category.assoc k.hom s.hom t.hom)).trans (r₀.map_comp _ _))
  change _ = _ at h
  exact h.trans (by
    let u := UQ.map (Mumford.CurveFiberStalk.totalBettiSheafIso (𝟙 X) (injectiveResolution (L X)) n).hom
    let w := (MumfordUpstream.RationalAdditivePushforwardGlobal.rationalAdditiveGlobalCohomology X n
      (constantRationalComplex X)).inv
    change u ≫ w ≫ r₀.map ((rightDerivedSingleTransport (F X) (p X) 0).hom ≫ t.hom) =
      (u ≫ w ≫ c.hom) ≫ (r X n).hom
    exact (congrArg (u ≫ w ≫ ·) h₀).trans (by simp only [Category.assoc]))

theorem rationalAbsoluteTargetIso_betti_of (n : ℕ)
    (h : (rationalAbsoluteFromNative (𝟙 X) (injectiveResolution (L X)) n).hom =
      UQ.map (Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n) ≫
        (rationalBettiToLocallyConstant X n).hom) :
    (rationalAbsoluteTargetIso X n).hom = g X n ≫ (additiveRationalAbsoluteBetti X n).hom ≫
      UQ.map (Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n) ≫
        (rationalBettiToLocallyConstant X n).hom := by
  let c := additiveRationalAbsoluteBetti X n
  have h₀ := (rationalAbsoluteFromNative_factor X n).symm.trans h
  have h₁ := (c.hom_inv_id_assoc (r X n).hom).symm.trans (congrArg (c.hom ≫ ·) h₀)
  exact (rationalAbsoluteTargetIso_top X n).trans (congrArg (g X n ≫ ·) h₁)

#print axioms rationalAbsoluteTargetIso_top
#print axioms rationalAbsoluteFromNative_factor
#print axioms rationalAbsoluteTargetIso_betti_of

end
end MumfordUpstream.AbsoluteRationalTargetJoin
