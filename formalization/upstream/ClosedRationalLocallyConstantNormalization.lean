import MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism
import MumfordUpstream.ClosedLocallyConstantBettiReadout
import MumfordUpstream.ClosedGlobalTopNaturality

/-! The rational map on the actual closed normal line agrees with the
locally constant normalization of ordinary Betti cohomology. -/

namespace MumfordUpstream.ClosedRationalLocallyConstantNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism MumfordUpstream.AdditiveClosedSingleReadout
open MumfordUpstream.ClosedLocallyConstantBettiReadout MumfordUpstream.LocallyConstantAbsoluteTarget
open MumfordUpstream.ClosedGlobalTopNaturality MumfordUpstream.AdditiveSingleShiftTransport
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Qm := ModuleCat.{0} ℚ
private abbrev UQ : Qm ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev F := rationalSheafForget
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev P {D X : TopCat.{0}} (f : D ⟶ X) := TopCat.Sheaf.pushforward Ab f
local instance closedRatNormalizationDerivedA (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance closedRatNormalizationDerivedAb : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance closedRatNormalizationΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance closedRatNormalizationΓ₀Add (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive

private abbrev H := DerivedCategory.Plus.homologyFunctor Ab
private abbrev B (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev S (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.singleFunctor (A X) n
private abbrev q (X : TopCat.{0}) := (F X).obj (constantRationalSheaf X)
private abbrev lc (X : TopCat.{0}) := (F X).obj
  (LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf (ModuleCat.of ℚ ℚ) X)

variable {D X : TopCat.{0}} [LocallyPathConnectedSpace D] [StronglyLocallyContractibleSpace D] [MetrizableSpace D]
  (i : D ⟶ X) (hi : Topology.IsClosedEmbedding i)

private abbrev tl := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (Opens.inclusionTopIso D).hom 4
private abbrev g := derivedGlobalTopIso D
private abbrev E := additiveClosedSingleReadout i hi 2 4
private abbrev E₀ := additiveClosedSingleDerivedTopIso i hi 2
private abbrev A₀ := additiveRationalAbsoluteBetti D 4
private abbrev B₀ := rationalBettiToLocallyConstant D 4
private abbrev B₁ := closedRationalLocallyConstantBetti i hi 2 4

def rationalToLocallyConstantLine (D : TopCat.{0}) [LocallyPathConnectedSpace D] : q D ≅ lc D :=
  (F D).mapIso (Mumford.ConstantModuleAcyclic.constantModuleIso D (ModuleCat.of ℚ ℚ))

/-- The absolute comparison for a rational constant line passes through
the same closed degree shift when computed in the locally constant
model. -/
theorem closedRationalLocallyConstantBetti_normalized
    (hAbs : (rationalAbsoluteTargetIso D 4).hom =
      (H 4).map (g.hom.app ((S D 0).obj (q D))) ≫ A₀.hom ≫ UQ.map tl ≫ B₀.hom) :
    (B X 6).map ((S X 2).map ((P i).map (rationalToLocallyConstantLine D).hom)) ≫ (B₁ i hi).inv =
    (H 6).map ((E₀ i hi).hom.app (q D)) ≫ (additiveSingleDeshift D (q D) 2 4).hom ≫
      A₀.hom ≫ UQ.map tl := by
  let e := E i hi
  let a := rationalToLocallyConstantLine D
  let I := additiveAbsoluteTargetIso (Iso.refl (lc D)) 4
  let J₀ := (Γ₀ D).rightDerivedFunctorPlus
  let U := S D 0 ⋙ J₀ ⋙ H 4
  let V := P i ⋙ S X 2 ⋙ B X 6
  have h₁ : V.map a.hom ≫ e.hom.app (lc D) = e.hom.app (q D) ≫ U.map a.hom := e.hom.naturality a.hom
  have h₂ : U.map a.hom ≫ I.hom = (rationalAbsoluteTargetIso D 4).hom := by
    have h := additiveAbsoluteTargetIso_natural a (Iso.refl (lc D)) a.hom (𝟙 (lc D)) rfl 4
    have hi' : extendedSingleMap (𝟙 (lc D)) = 𝟙 _ := by
      apply (CochainComplex.Plus.ι (A D)).map_injective
      change HomologicalComplex.extendMap ((CochainComplex.single₀ (A D)).map (𝟙 (lc D)))
        ComplexShape.embeddingUpNat = 𝟙 _
      rw [(CochainComplex.single₀ (A D)).map_id,HomologicalComplex.extendMap_id]
    let J := B D 4
    let Q := DerivedCategory.Plus.Q (C := A D)
    change U.map a.hom ≫ I.hom = (additiveAbsoluteTargetIso a 4).hom ≫
      J.map (Q.map (extendedSingleMap (𝟙 (lc D)))) at h
    rw [hi',Q.map_id,J.map_id] at h
    exact h.trans (Category.comp_id _)
  have h₃ := additiveClosedSingleReadout_top i hi 2 4 (q D)
  change V.map a.hom ≫ e.hom.app (lc D) ≫ I.hom ≫ B₀.inv = _
  rw [reassoc_of% h₁,reassoc_of% h₂,hAbs]
  simp only [Category.assoc,B₀.hom_inv_id]
  have ht : UQ.map tl ≫ 𝟙 (UQ.obj (Basic.singularCohomology (ModuleCat.of ℚ ℚ)
      (TopCat.of (⊤ : Opens D)) 4)) = UQ.map tl := Category.comp_id _
  rw [ht]
  have hz := congrArg (· ≫ A₀.hom ≫ UQ.map tl) h₃
  simp only [Category.assoc] at hz
  exact hz

#print axioms closedRationalLocallyConstantBetti_normalized

end
end MumfordUpstream.ClosedRationalLocallyConstantNormalization
