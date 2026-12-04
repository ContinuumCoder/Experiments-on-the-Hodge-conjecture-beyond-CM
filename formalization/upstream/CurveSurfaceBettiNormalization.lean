import MumfordUpstream.CurveBettiTotalComparison
import MumfordUpstream.CurveSurfaceDerivedBettiClasses
import MumfordUpstream.RationalBettiOpenRestriction

/-! The comparison used to compute the compact surface action agrees
with the absolute constant-sheaf comparison on the total space. -/

namespace MumfordUpstream.CurveSurfaceBettiNormalization

open CategoryTheory TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.CurveFiberStalk Mumford.RationalOpenCochainComparison
open MumfordUpstream.CurveBettiGlobalComparison MumfordUpstream.CurveBettiTotalComparison
open MumfordUpstream.CurveSurfaceDerivedGlobal MumfordUpstream.CurveSurfaceDerivedBettiClasses
open MumfordUpstream.RationalResolutionDerivedGlobal MumfordUpstream.RationalBettiOpenRestriction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E := ComplexShape.embeddingUpNat
private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (Γ S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) R).isRightAdjoint
local instance (S : TopCat.{0}) : (Γ S).Additive := Functor.additive_of_preserves_binary_products _

private abbrev Qm := DerivedCategory.Plus.Q (C := R)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor R (n : ℤ)
private abbrev UC {X S : TopCat.{0}} (f : X ⟶ S) := (Opens.map f).obj (⊤ : Opens S)
private abbrev K {X S : TopCat.{0}} (f : X ⟶ S) := Basic.singularCochains Q (TopCat.of (UC f))
private abbrev plus (L : CochainComplex R ℕ) : CochainComplex.Plus R := ⟨L.extend E,⟨0,inferInstance⟩⟩
private abbrev τ (L : CochainComplex.Plus R) (n : ℕ) := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app L.obj

variable {X S : TopCat.{0}} (f : X ⟶ S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

/-- The unshifted family comparison, in ordinary singular cohomology
of the inverse image of the whole parameter space. -/
def nativeFamilyBettiIso (n : ℕ) : (K f).homology n ≅
    (rationalHypercohomology S (n : ℤ)).obj (directImageConstant f) :=
  ((K f).extendHomologyIso E (rfl : E.f n = (n : ℤ))).symm ≪≫
    (τ (plus (K f)) n).symm ≪≫ (H n).mapIso (nativeBettiGlobalIso f I)

/-- On actual global cohomology the total-space and family
comparisons agree with the same augmentation. -/
theorem nativeFamilyBettiIso_absolute (n : ℕ) :
    (nativeFamilyBettiIso f I n).hom ≫ (hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)).hom =
      (singularCohomologyPresheafTopIso Q X n).hom ≫ (totalBettiSheafIso f I n).hom := by
  let U : Opens X := ⊤
  let C := rationalSheafSectionsComplex U I.cocomplex
  let v := openToInjective I U
  let z := sectionsExtendIso I.cocomplex
  let d : plus (K f) ⟶ plus C := ⟨extendMap v E⟩
  let G := H n
  let q := (singularCohomologyPresheafTopIso Q X n)
  let L := injectiveResolutionPlus I
  let a := (resolutionDerivedGlobalIso I).hom
  let x := (K f).extendHomologyIso E (rfl : E.f n = (n : ℤ))
  let c := C.extendHomologyIso E (rfl : E.f n = (n : ℤ))
  have hm : totalBettiCochainMap f I = d ≫ z.inv := by
    apply (cancel_mono z.hom).mp
    rw [Category.assoc,z.inv_hom_id]
    exact (totalBettiCochainMap_absolute f I).trans (Category.comp_id d).symm
  have hn : G.map (Qm.map d) ≫ (τ (plus C) n).hom =
      (τ (plus (K f)) n).hom ≫ homologyMap d.hom (n : ℤ) :=
    (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality d.hom
  have hn' : G.map (Qm.map z.inv) ≫ (τ ((Γ X).mapCochainComplexPlus.obj L) n).hom =
      (τ (plus C) n).hom ≫ homologyMap z.inv.hom (n : ℤ) :=
    (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality z.inv.hom
  have hA : (τ (plus (K f)) n).inv ≫ G.map (Qm.map d) =
      homologyMap d.hom (n : ℤ) ≫ (τ (plus C) n).inv := by
    apply (cancel_mono (τ (plus C) n).hom).mp
    rw [Category.assoc,hn,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hB : (τ (plus C) n).inv ≫ G.map (Qm.map z.inv) =
      homologyMap z.inv.hom (n : ℤ) ≫ (τ ((Γ X).mapCochainComplexPlus.obj L) n).inv := by
    apply (cancel_mono (τ ((Γ X).mapCochainComplexPlus.obj L) n).hom).mp
    rw [Category.assoc,hn',Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hE : x.inv ≫ homologyMap d.hom (n : ℤ) = homologyMap v n ≫ c.inv := by
    apply (cancel_mono c.hom).mp
    have h : homologyMap d.hom (n : ℤ) ≫ c.hom = x.hom ≫ homologyMap v n :=
      extendHomologyIso_hom_naturality v E (rfl : E.f n = (n : ℤ))
    rw [Category.assoc,h,x.inv_hom_id_assoc,Category.assoc,c.inv_hom_id,Category.comp_id]
  have hu := nativeBettiGlobalIso_total_model f I
  rw [hm,← injectiveResolutionToSingle_eq_constant I] at hu
  change (x.inv ≫ (τ (plus (K f)) n).inv ≫ G.map (nativeBettiGlobalIso f I).hom) ≫
      G.map ((derivedSections_pushforwardIso f).hom.app (constantRationalComplex X)) = _
  simp only [Category.assoc]
  rw [← G.map_comp,hu]
  change x.inv ≫ (τ (plus (K f)) n).inv ≫ G.map (Qm.map (d ≫ z.inv) ≫ a) = _
  simp only [Functor.map_comp,Category.assoc]
  rw [reassoc_of% hA,reassoc_of% hB,reassoc_of% hE,totalBettiSheafIso_normalized_top,q.hom_inv_id_assoc]
  rfl

/-- The target map used by the compact surface correspondence is the
inverse of the canonical ordinary degree-five comparison. -/
theorem surfaceTargetBettiIso_absolute :
    (surfaceTargetBettiIso f I).hom ≫ (singularCohomologyPresheafTopIso Q X 5).hom ≫ (totalBettiSheafIso f I 5).hom =
      (hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom := by
  rw [← nativeFamilyBettiIso_absolute f I 5]
  change (nativeFamilyBettiIso f I 5).inv ≫ (nativeFamilyBettiIso f I 5).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  rfl

#print axioms nativeFamilyBettiIso_absolute
#print axioms surfaceTargetBettiIso_absolute

end
end MumfordUpstream.CurveSurfaceBettiNormalization
