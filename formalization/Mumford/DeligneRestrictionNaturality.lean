import Mumford.DeligneIntersectionNaturality

/-! Naturality of the restriction from the truncated Deligne complex to
the regular direct image, before replacing the latter with singular
cohomology. -/

namespace Mumford.DeligneIntersectionComplex

open CategoryTheory CategoryTheory.Limits Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

/-- The open-stratum restriction on complexes is the counit of the
middle-perversity truncation. -/
def deligneToUntruncated {U X : TopCat.{0}} (j : U ⟶ X) (hj : IsOpenEmbedding j) (d : ℕ) :
    deligneComplex j hj d ⟶ untruncatedDeligneComplex j :=
  ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)).truncLEι ((d : ℤ)-1)).app _

theorem deligneToUntruncated_natural {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) (d : ℕ) :
    (deligneComplexHomeomorphismIso j k hj hk u e comm d).hom ≫ deligneToUntruncated k hk d =
      (derivedRationalPushforward e.hom).map (deligneToUntruncated j hj d) ≫
        (untruncatedDeligneComplexHomeomorphismIso j k u e comm).hom := by
  let F := derivedRationalPushforward e.hom
  let a := (untruncatedDeligneComplexHomeomorphismIso j k u e comm).hom
  let A := untruncatedDeligneComplex j
  let B := untruncatedDeligneComplex k
  let t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)
  let m := (d : ℤ)-1
  let c := (derivedRationalPushforwardTruncLEIso e A m).hom
  change (c ≫ (t.truncLE m).map a) ≫ (t.truncLEι m).app B = F.map (deligneToUntruncated j hj d) ≫ a
  rw [Category.assoc, (t.truncLEι m).naturality a, ← Category.assoc]
  exact congrArg (· ≫ a) (derivedRationalPushforwardTruncLEIso_hom_comp_ι e A m)

/-- The ordinary regular-stratum comparison, still given by the full
derived direct image of the regular constant sheaf. -/
def untruncatedDeligneCohomologyHomeomorphismIso {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) (n : ℤ) :
    (rationalHypercohomology X n).obj (untruncatedDeligneComplex j) ≅
      (rationalHypercohomology Y n).obj (untruncatedDeligneComplex k) :=
  (DerivedCategory.Plus.homologyFunctor _ n).mapIso
    (((derivedRationalGlobalSectionsPushforwardIso e).app (untruncatedDeligneComplex j)).symm ≪≫
      (derivedRationalGlobalSections Y).mapIso (untruncatedDeligneComplexHomeomorphismIso j k u e comm))

theorem rationalIH_to_untruncatedCohomology_natural {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) (d : ℕ) (n : ℤ) :
    (rationalIntersectionCohomologyHomeomorphismIso j k hj hk u e comm d n).hom ≫
        (rationalHypercohomology Y n).map (deligneToUntruncated k hk d) =
      (rationalHypercohomology X n).map (deligneToUntruncated j hj d) ≫
        (untruncatedDeligneCohomologyHomeomorphismIso j k u e comm n).hom := by
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) n
  let GX := derivedRationalGlobalSections X
  let GY := derivedRationalGlobalSections Y
  let F := derivedRationalPushforward e.hom
  let B := deligneComplex j hj d
  let A := untruncatedDeligneComplex j
  let p := deligneToUntruncated j hj d
  let p' := deligneToUntruncated k hk d
  let α := (deligneComplexHomeomorphismIso j k hj hk u e comm d).hom
  let β := (untruncatedDeligneComplexHomeomorphismIso j k u e comm).hom
  let ρ := (derivedRationalGlobalSectionsPushforwardIso e).inv
  change H.map (ρ.app B ≫ GY.map α) ≫ H.map (GY.map p') =
    H.map (GX.map p) ≫ H.map (ρ.app A ≫ GY.map β)
  rw [← H.map_comp, ← H.map_comp]
  apply congrArg H.map
  have ha : α ≫ p' = F.map p ≫ β := deligneToUntruncated_natural j k hj hk u e comm d
  have hn : GX.map p ≫ ρ.app A = ρ.app B ≫ GY.map (F.map p) := ρ.naturality p
  simp only [Category.assoc, ← GY.map_comp]
  rw [ha, GY.map_comp, ← Category.assoc, ← hn, Category.assoc]

#print axioms rationalIH_to_untruncatedCohomology_natural

end
end Mumford.DeligneIntersectionComplex

