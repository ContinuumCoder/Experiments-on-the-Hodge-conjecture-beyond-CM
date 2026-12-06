import MumfordUpstream.ComplexClosedSingleGlobalComparison
import MumfordUpstream.ComplexAdditiveSingleDeshift

/-! The closed normal degree can be removed before or after the
ordinary complex-to-additive single-sheaf comparison. -/

namespace MumfordUpstream.ComplexClosedSinglePushforward

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexAdditiveSingleDeshift MumfordUpstream.DerivedGlobalScalarShift
open MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev U := complexSheafUnderlying
private abbrev Γc (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev Γa (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B

local instance singleDeshiftComplexSheaf (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance singleDeshiftAdditiveSheaf (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance singleDeshiftComplex : HasDerivedCategory C := HasDerivedCategory.standard _
local instance singleDeshiftAdditive : HasDerivedCategory B := HasDerivedCategory.standard _
local instance singleDeshiftComplexSections (X : TopCat.{0}) : (Γc X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance singleDeshiftAdditiveSections (X : TopCat.{0}) : (Γa X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive

private abbrev Qc (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev Qa (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Ha (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev Ja (X : TopCat.{0}) := (Γa X).rightDerivedFunctorPlus
private abbrev H (X : TopCat.{0}) (n : ℤ) := Ja X ⋙ Ha n
private abbrev s {X : TopCat.{0}} (L : S X) (a : ℤ) :=
  (DerivedCategory.Plus.singleFunctor (S X) a).obj L
private abbrev t {X : TopCat.{0}} (L : S X) (a : ℤ) :=
  rightDerivedSingleTransport (U X) (Iso.refl ((U X).obj L)) a

private theorem singleTransport_hom {X : TopCat.{0}} (L : S X) (n : ℤ) :
    (t L n).hom =
      (@asIso _ _ _ _ ((U X).rightDerivedFunctorPlusUnit.app (boundedSingle L n))
        (isIso_rightDerivedUnit_of_exact _ _)).inv ≫
        (Qa X).map (boundedSingleMapIso (U X) L n).hom := by
  dsimp only [t]
  unfold rightDerivedSingleTransport
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  congr 2
  apply (CochainComplex.Plus.ι (A X)).map_injective
  let j := CochainComplex.Plus.fullyFaithfulι (A X)
  let p := (singleMapHomologicalComplex (U X) (.up ℤ) n).app L
  let e := (CochainComplex.singleFunctor (A X) n).mapIso (Iso.refl ((U X).obj L))
  let I := CochainComplex.Plus.ι (A X)
  let K := (U X).mapCochainComplexPlus.obj (boundedSingle L n)
  let M := boundedSingle ((U X).obj L) n
  change I.map (j.preimage (X := K) (Y := M) (p ≪≫ e).hom) =
    I.map (j.preimage (X := K) (Y := M) p.hom)
  have he : e.hom = 𝟙 _ := (CochainComplex.singleFunctor (A X) n).map_id _
  have hp : (p ≪≫ e).hom = p.hom := (congrArg (p.hom ≫ ·) he).trans (Category.comp_id _)
  exact (j.map_preimage (X := K) (Y := M) (p ≪≫ e).hom).trans
    (hp.trans (j.map_preimage (X := K) (Y := M) p.hom).symm)

theorem complexUnderlyingSingleReadout_hom {X : TopCat.{0}} (L : S X) (n k : ℤ) :
    complexUnderlyingSingleReadout X L n k =
      (complexAdditiveDerivedScalarIso X k (s L n)).inv ≫ (H X k).map (t L n).hom := by
  rw [singleTransport_hom]
  simp only [complexUnderlyingSingleReadout,complexAdditiveDerivedScalarIso,
    scalarGlobalCohomologyIso,complexUnderlyingHypercohomologyIso,
    Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Functor.mapIso_hom,Functor.mapIso_inv,
    Functor.map_comp,Category.assoc]
  rfl

theorem complexUnderlyingSingleReadout_deshift {X : TopCat.{0}} (L : S X) :
    complexUnderlyingSingleReadout X L 2 6 ≫ complexUnderlyingSingleDeshift L =
      UC.map (complexDeshiftSingle L) ≫ complexUnderlyingSingleReadout X L 0 4 := by
  let β := complexAdditiveDerivedScalarIso X 6 (s L 2)
  let γ := complexAdditiveDerivedScalarIso X 4 (s L 0)
  let u := (H X 4).mapIso (t L 0)
  let v := (H X 6).map (t L 2).hom
  let S := complexUnderlyingSingleDeshift L
  let z := UC.map (complexDeshiftSingle L)
  have h := complexAdditiveSingleDeshift L
  rw [complexAdditiveSingleTwoIso_eq_transport] at h
  change v ≫ S ≫ u.inv ≫ γ.hom = β.hom ≫ z at h
  rw [complexUnderlyingSingleReadout_hom,complexUnderlyingSingleReadout_hom]
  change (β.inv ≫ v) ≫ S = z ≫ γ.inv ≫ u.hom
  apply (cancel_epi β.hom).mp
  apply (cancel_mono (u.inv ≫ γ.hom)).mp
  simp only [Category.assoc,β.hom_inv_id_assoc,u.hom_inv_id_assoc,γ.inv_hom_id,Category.comp_id]
  exact h

#print axioms complexUnderlyingSingleReadout_deshift

end
end MumfordUpstream.ComplexClosedSinglePushforward
