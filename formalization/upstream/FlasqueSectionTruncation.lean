import MumfordUpstream.CochainTruncationCompatibility
import MumfordUpstream.DerivedHomologicalFunctor
import MumfordUpstream.SectionCohomologyNaturality
import MumfordUpstream.CubicSupportBetti
import OAI.AlgebraicTopology.Sheaf.FlasqueLowestCohomology
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # The kernel of the canonical cohomology-sheaf class map -/

namespace MumfordUpstream.FlasqueSectionTruncation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace HomologicalComplex
open MumfordUpstream.CochainTruncationCompatibility MumfordUpstream.SectionCohomologyNaturality
open MumfordUpstream.CubicSupportBetti
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance sheafDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance additiveDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh X)
private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := ASh X)
private abbrev DΓ (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev B (X : TopCat.{0}) (n : ℤ) := DΓ X ⋙ H n

variable (X : TopCat.{0}) (K : CochainComplex.Plus (ASh X))

/-- The derived global cohomology comparison for a bounded-below flasque model. -/
def sectionComparison (n a : ℤ) [K.obj.IsStrictlyGE a] (hK : ∀ j, (K.obj.X j).IsFlasque) :
    (B X n).obj ((Q X).obj K) ≅ (((Γ X).mapCochainComplexPlus.obj K).obj.homology n) :=
  (H n).mapIso (@asIso _ _ _ _ ((Γ X).rightDerivedFunctorPlusUnit.app K) (globalUnit_isIso_of_flasque K a hK)).symm ≪≫
    (DerivedCategory.homologyFunctorFactors Ab n).app _

/-- The comparison with actual section cohomology retains the cochain
map induced by any morphism of bounded-below flasque models. -/
theorem sectionComparison_naturality (L : CochainComplex.Plus (ASh X)) (f : K ⟶ L)
    (n a b : ℤ) [K.obj.IsStrictlyGE a] [L.obj.IsStrictlyGE b]
    (hK : ∀ j, (K.obj.X j).IsFlasque) (hL : ∀ j, (L.obj.X j).IsFlasque) :
    (B X n).map ((Q X).map f) ≫ (sectionComparison X L n b hL).hom =
      (sectionComparison X K n a hK).hom ≫ homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) n := by
  let p := (Γ X).rightDerivedFunctorPlusUnit.app K
  let r := (Γ X).rightDerivedFunctorPlusUnit.app L
  let : IsIso p := globalUnit_isIso_of_flasque K a hK
  let : IsIso r := globalUnit_isIso_of_flasque L b hL
  let qa := DerivedCategory.Plus.Q (C := Ab)
  let m := (Γ X).mapCochainComplexPlus.map f
  have hn : qa.map m ≫ r = p ≫ (DΓ X).map ((Q X).map f) := (Γ X).rightDerivedFunctorPlusUnit.naturality f
  have h : (DΓ X).map ((Q X).map f) ≫ inv r = inv p ≫ qa.map m := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
  let D := DerivedCategory.homologyFunctorFactors Ab n
  have hD := D.hom.naturality m.hom
  change (H n).map ((DΓ X).map ((Q X).map f)) ≫ (H n).map (inv r) ≫ D.hom.app _ =
    ((H n).map (inv p) ≫ D.hom.app _) ≫ homologyMap m.hom n
  rw [← (H n).map_comp_assoc, h, (H n).map_comp_assoc, Category.assoc]
  exact congrArg ((H n).map (inv p) ≫ ·) hD

/-- On a bounded-below flasque complex, the image of the lower derived truncation
consists of the global cohomology classes whose class in the cohomology sheaf is zero. -/
theorem lowerTruncation_range_iff_sectionClass_zero (n a : ℤ) [K.obj.IsStrictlyGE a]
    (hK : ∀ j, (K.obj.X j).IsFlasque) (x : (B X n).obj ((Q X).obj K)) :
    x ∈ ((B X n).map (((t X).truncLEι (n - 1)).app ((Q X).obj K))).hom.range ↔
      sectionCohomologyToSheafSection X K.obj n ⊤ ((sectionComparison X K n a hK).hom x) = 0 := by
  let L := cochainAbove K n
  let : L.obj.IsStrictlyGE n := by change (K.obj.truncGE n).IsStrictlyGE n; infer_instance
  obtain ⟨J, hJ, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective L n
  let I := (InjectiveObject.ι (ASh X)).mapCochainComplexPlus.obj J
  let : J.obj.IsStrictlyGE n := hJ
  let : I.obj.IsStrictlyGE n := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι (ASh X)).mapHomologicalComplex (.up ℤ)).obj J.obj) n
    infer_instance
  let f : K ⟶ I := cochainAboveπ K n ≫ i
  let q := Q X
  let c := B X n
  let u := c.map (((t X).truncGTπ (n - 1)).app (q.obj K))
  let e := cochainAboveIso K n ≪≫ (@asIso _ _ _ _ (q.map i) (Localization.inverts q (CochainComplex.Plus.quasiIso _) i hi))
  have he : ((t X).truncGTπ (n - 1)).app (q.obj K) ≫ e.hom = q.map f := by
    change _ ≫ (cochainAboveIso K n).hom ≫ q.map i = _
    rw [← Category.assoc, cochainAboveIso_fac, ← q.map_comp]
  have hE : u ≫ (c.mapIso e).hom = c.map (q.map f) := (c.map_comp _ _).symm.trans (congrArg c.map he)
  have hI (j : ℤ) : (I.obj.X j).IsFlasque := by
    let : Injective (I.obj.X j) := (J.obj.X j).property
    exact InjectiveFlasque.TopCat.injective_isFlasque X _
  let z := sectionComparison X K n a hK
  let w := sectionComparison X I n n hI
  let g := homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) n
  have hG : c.map (q.map f) ≫ w.hom = z.hom ≫ g := by
    let p := (Γ X).rightDerivedFunctorPlusUnit.app K
    let r := (Γ X).rightDerivedFunctorPlusUnit.app I
    let : IsIso p := globalUnit_isIso_of_flasque K a hK
    let : IsIso r := globalUnit_isIso_of_flasque I n hI
    let qa := DerivedCategory.Plus.Q (C := Ab)
    let m := (Γ X).mapCochainComplexPlus.map f
    have hn : qa.map m ≫ r = p ≫ (DΓ X).map (q.map f) := (Γ X).rightDerivedFunctorPlusUnit.naturality f
    have h' : (DΓ X).map (q.map f) ≫ inv r = inv p ≫ qa.map m := by
      apply (cancel_epi p).1
      rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
    let D := (DerivedCategory.homologyFunctorFactors Ab n)
    have hD := D.hom.naturality m.hom
    change (H n).map ((DΓ X).map (q.map f)) ≫ (H n).map (inv r) ≫ D.hom.app _ =
      ((H n).map (inv p) ≫ D.hom.app _) ≫ g
    rw [← (H n).map_comp_assoc, h', (H n).map_comp_assoc]
    rw [Category.assoc]
    exact congrArg ((H n).map (inv p) ≫ ·) hD
  let A := sectionCohomologyToSheafSection X K.obj n ⊤
  let A' := sectionCohomologyToSheafSection X I.obj n ⊤
  have hA' : IsIso A' := FlasqueLowestCohomology.TopCat.sectionCohomologyToSheafSection_isIso_lowest X I.obj n n
    (fun j hj => I.obj.isZero_of_isGE n j hj) hI ⊤
  let d := (homologyMap f.hom n).hom.app (Opposite.op (⊤ : Opens X))
  have hF : QuasiIsoAt f.hom n := by
    change QuasiIsoAt (K.obj.πTruncGE n ≫ i.hom) n
    let : QuasiIso i.hom := hi
    infer_instance
  have hd₀ : IsIso (homologyMap f.hom n) := (quasiIsoAt_iff_isIso_homologyMap f.hom n).mp hF
  have hd : IsIso d := by
    let H₀ := DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X (⊤ : Opens X)
    change IsIso (H₀.map (homologyMap f.hom n))
    infer_instance
  have hh : g ≫ A' = A ≫ d := sectionCohomologyToSheafSection_naturality X f.hom n ⊤
  let T := ((t X).triangleLEGT (n - 1)).obj (q.obj K)
  have hT := (t X).triangleLEGT_distinguished (n - 1) (q.obj K)
  let : c.IsHomological := MumfordUpstream.DerivedHomologicalFunctor.rightDerivedHomology_isHomological (Γ X) n
  have he' := (c.map_distinguished_exact T hT).ab_range_eq_ker
  change (c.map T.mor₁).hom.range = u.hom.ker at he'
  change x ∈ (c.map T.mor₁).hom.range ↔ A (z.hom x) = 0
  rw [he']
  have hEq : (c.mapIso e).hom (u x) = c.map (q.map f) x := ConcreteCategory.congr_hom hE x
  have hGx : w.hom (c.map (q.map f) x) = g (z.hom x) := ConcreteCategory.congr_hom hG x
  have hAx : A' (g (z.hom x)) = d (A (z.hom x)) := ConcreteCategory.congr_hom hh (z.hom x)
  change u x = 0 ↔ A (z.hom x) = 0
  calc
    _ ↔ (c.mapIso e).hom (u x) = 0 := by rw [← (c.mapIso e).hom.hom.map_zero]; exact (ConcreteCategory.bijective_of_isIso _).injective.eq_iff.symm
    _ ↔ c.map (q.map f) x = 0 := by rw [hEq]
    _ ↔ w.hom (c.map (q.map f) x) = 0 := by rw [← w.hom.hom.map_zero]; exact (ConcreteCategory.bijective_of_isIso _).injective.eq_iff.symm
    _ ↔ g (z.hom x) = 0 := by rw [hGx]
    _ ↔ A' (g (z.hom x)) = 0 := by rw [← A'.hom.map_zero]; exact (ConcreteCategory.bijective_of_isIso _).injective.eq_iff.symm
    _ ↔ d (A (z.hom x)) = 0 := by rw [hAx]
    _ ↔ _ := by rw [← d.hom.map_zero]; exact (ConcreteCategory.bijective_of_isIso _).injective.eq_iff

#print axioms lowerTruncation_range_iff_sectionClass_zero
#print axioms sectionComparison_naturality

end

end MumfordUpstream.FlasqueSectionTruncation
