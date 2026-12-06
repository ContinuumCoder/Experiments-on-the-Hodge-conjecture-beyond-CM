import MumfordUpstream.AdditiveClosedSingleReadout
import MumfordUpstream.LocallyConstantAbsoluteTarget
import MumfordUpstream.LocallyConstantBettiCoefficient
import MumfordUpstream.ClosedLocallyConstantCoefficientScalar

/-! The ordinary cohomological map on a closed normal line is the same
coefficient extension on singular cochains of the smooth divisor. -/

namespace MumfordUpstream.ClosedLocallyConstantBettiReadout

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open MumfordUpstream.AdditiveClosedSingleReadout MumfordUpstream.LocallyConstantAbsoluteTarget
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {D X : TopCat.{0}} (f : D ⟶ X) := TopCat.Sheaf.pushforward Ab f
private abbrev q (D : TopCat.{0}) := (Mumford.RationalCoefficientSheaves.rationalSheafForget D).obj
  (LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf (ModuleCat.of ℚ ℚ) D)
private abbrev c (D : TopCat.{0}) := (sheafForget D).obj (locallyConstantSheaf D)
local instance closedLCBettiDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance closedLCBettiAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance closedLCBettiΓ₀Add (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance closedLCBettiΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev B (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev S (X : TopCat.{0}) (k : ℤ) := DerivedCategory.Plus.singleFunctor (A X) k
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)

variable {D X : TopCat.{0}} [LocallyPathConnectedSpace D] [StronglyLocallyContractibleSpace D] [MetrizableSpace D]
  (i : D ⟶ X) (hi : Topology.IsClosedEmbedding i) (k : ℤ) (n : ℕ)

private abbrev sq := (S X k).obj ((P i).obj (q D))
private abbrev sc := (S X k).obj ((P i).obj (c D))
private abbrev N := k + (n : ℤ)
private abbrev g := additiveClosedSingleReadout i hi k (n : ℤ)
private abbrev Top (D : TopCat.{0}) := TopCat.of (⊤ : Opens D)

def closedRationalLocallyConstantBetti :
    UQ.obj (Basic.singularCohomology (ModuleCat.of ℚ ℚ) (Top D) n) ≅ (B X (N k n)).obj (sq i k) :=
  rationalBettiToLocallyConstant D n ≪≫ (additiveAbsoluteTargetIso (Iso.refl (q D)) n).symm ≪≫
    ((g i hi k n).app (q D)).symm

def closedComplexLocallyConstantBetti :
    UC.obj (Basic.singularCohomology (ModuleCat.of ℂ ℂ) (Top D) n) ≅ (B X (N k n)).obj (sc i k) :=
  complexBettiToLocallyConstant D n ≪≫ (additiveAbsoluteTargetIso (Iso.refl (c D)) n).symm ≪≫
    ((g i hi k n).app (c D)).symm

theorem closedLocallyConstantBetti_coefficient_scalar (a : ℂ) :
    (closedRationalLocallyConstantBetti i hi k n).hom ≫
      (B X (N k n)).map ((S X k).map (closedLocallyConstantCoefficientScalar i a)) =
    UQ.map (rationalToComplexCohomology (Top D) n) ≫ UC.map (a • 𝟙 _) ≫
      (closedComplexLocallyConstantBetti i hi k n).hom := by
  let w := locallyConstantCoefficientInclusion D
  let s := locallyConstantComplexScalar D a
  let K := B X (N k n)
  let J := B D n
  let e := g i hi k n
  let p := additiveAbsoluteTargetIso (Iso.refl (q D)) n
  let c₀ := additiveAbsoluteTargetIso (Iso.refl (c D)) n
  let ΓQ := rationalBettiToLocallyConstant D n
  let ΓC := complexBettiToLocallyConstant D n
  let j := S D 0 ⋙ (Γ₀ D).rightDerivedFunctorPlus ⋙ H n
  let t := e.app (c D)
  let u := e.app (q D)
  let F := P i ⋙ S X k ⋙ K
  have he : F.map (w ≫ s) ≫ t.hom = u.hom ≫ j.map (w ≫ s) := e.hom.naturality _
  have hp : u.inv ≫ F.map (w ≫ s) = j.map (w ≫ s) ≫ t.inv := by
    apply (cancel_mono t.hom).mp
    rw [Category.assoc,he,u.inv_hom_id_assoc,Category.assoc,t.inv_hom_id,Category.comp_id]
  have hn₁ : j.map w ≫ c₀.hom = p.hom ≫ J.map ((Q D).map (extendedSingleMap w)) :=
    additiveAbsoluteTargetIso_natural (Iso.refl _) (Iso.refl _) w w
      ((Category.comp_id _).trans (Category.id_comp _).symm) n
  have hn₂ : j.map s ≫ c₀.hom = c₀.hom ≫ J.map ((Q D).map (extendedSingleMap s)) :=
    additiveAbsoluteTargetIso_natural (Iso.refl _) (Iso.refl _) s s
      ((Category.comp_id _).trans (Category.id_comp _).symm) n
  have hn : p.inv ≫ j.map (w ≫ s) =
      J.map ((Q D).map (absoluteLocallyConstantCoefficient D)) ≫
      J.map ((Q D).map (absoluteLocallyConstantComplexScalar D a)) ≫ c₀.inv := by
    apply (cancel_mono c₀.hom).mp
    rw [j.map_comp]
    change p.inv ≫ (j.map w ≫ j.map s) ≫ c₀.hom =
      (J.map ((Q D).map (extendedSingleMap w)) ≫
        J.map ((Q D).map (extendedSingleMap s)) ≫ c₀.inv) ≫ c₀.hom
    simp only [Category.assoc,hn₂,reassoc_of% hn₁,p.inv_hom_id_assoc,c₀.inv_hom_id,Category.comp_id]
    exact congrArg (J.map ((Q D).map (extendedSingleMap w)) ≫ ·)
      (Category.comp_id (J.map ((Q D).map (extendedSingleMap s)))).symm
  let v := J.map ((Q D).map (absoluteLocallyConstantCoefficient D))
  let r := J.map ((Q D).map (absoluteLocallyConstantComplexScalar D a))
  let u₀ := UQ.map (rationalToComplexCohomology (Top D) n)
  let s₀ := UC.map (a • 𝟙 (Basic.singularCohomology (ModuleCat.of ℂ ℂ) (Top D) n))
  have hv : ΓQ.hom ≫ v = u₀ ≫ ΓC.hom := locallyConstantBetti_coefficient D n
  have hr : ΓC.hom ≫ r = s₀ ≫ ΓC.hom := locallyConstantBetti_scalar D n a
  rw [closedLocallyConstantCoefficientScalar_eq]
  change (ΓQ.hom ≫ p.inv ≫ u.inv) ≫ F.map (w ≫ s) =
    UQ.map (rationalToComplexCohomology (Top D) n) ≫ UC.map (a • 𝟙 _) ≫
      (ΓC.hom ≫ c₀.inv ≫ t.inv)
  have hk : p.inv ≫ j.map (w ≫ s) ≫ t.inv = v ≫ r ≫ c₀.inv ≫ t.inv := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t.inv) hn).trans (by simp only [Category.assoc,r,v]))
  simp only [Category.assoc,hp,hk]
  rw [reassoc_of% hv,reassoc_of% hr]

#print axioms closedLocallyConstantBetti_coefficient_scalar

theorem closedLocallyConstantBetti_scalar (a : ℂ) :
    (closedComplexLocallyConstantBetti i hi k n).hom ≫
      (B X (N k n)).map ((S X k).map ((P i).map (locallyConstantComplexScalar D a))) =
    UC.map (a • 𝟙 _) ≫ (closedComplexLocallyConstantBetti i hi k n).hom := by
  let s := locallyConstantComplexScalar D a
  let K := B X (N k n)
  let J := B D n
  let e := g i hi k n
  let c₀ := additiveAbsoluteTargetIso (Iso.refl (c D)) n
  let ΓC := complexBettiToLocallyConstant D n
  let j := S D 0 ⋙ (Γ₀ D).rightDerivedFunctorPlus ⋙ H n
  let t := e.app (c D)
  let F := P i ⋙ S X k ⋙ K
  have he : F.map s ≫ t.hom = t.hom ≫ j.map s := e.hom.naturality s
  have ht : t.inv ≫ F.map s = j.map s ≫ t.inv := by
    apply (cancel_mono t.hom).mp
    rw [Category.assoc,he,t.inv_hom_id_assoc,Category.assoc,t.inv_hom_id,Category.comp_id]
  have hn : j.map s ≫ c₀.hom = c₀.hom ≫ J.map ((Q D).map (extendedSingleMap s)) :=
    additiveAbsoluteTargetIso_natural (Iso.refl _) (Iso.refl _) s s
      ((Category.comp_id _).trans (Category.id_comp _).symm) n
  let r := J.map ((Q D).map (absoluteLocallyConstantComplexScalar D a))
  have hc : c₀.inv ≫ j.map s = r ≫ c₀.inv := by
    apply (cancel_mono c₀.hom).mp
    rw [Category.assoc,hn,c₀.inv_hom_id_assoc,Category.assoc,c₀.inv_hom_id]
    exact (Category.comp_id r).symm
  have hr : ΓC.hom ≫ r = UC.map (a • 𝟙 _) ≫ ΓC.hom := locallyConstantBetti_scalar D n a
  change (ΓC.hom ≫ c₀.inv ≫ t.inv) ≫ F.map s =
    UC.map (a • 𝟙 _) ≫ (ΓC.hom ≫ c₀.inv ≫ t.inv)
  simp only [Category.assoc,ht,reassoc_of% hc,reassoc_of% hr]

#print axioms closedLocallyConstantBetti_scalar

end
end MumfordUpstream.ClosedLocallyConstantBettiReadout
