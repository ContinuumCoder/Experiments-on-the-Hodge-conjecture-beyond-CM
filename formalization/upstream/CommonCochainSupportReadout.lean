import MumfordUpstream.DerivedCochainSheafificationReadout

/-! Two flasque support models compared through the same actual
presheaf of cochains have compatible global relative readouts. -/

namespace MumfordUpstream.DerivedCochainSheafificationReadout

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology.Sheaf
open MumfordUpstream.FlasqueSectionTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
private abbrev G (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

variable {X : TopCat.{0}} {P : (Opens X)ᵒᵖ ⥤ CochainComplex Ab ℤ}
  (s : ℤ) (hP : ∀ W, (P.obj W).IsStrictlyGE s)
  {J K : CochainComplex.Plus (A X)}
  (a : P ⟶ sectionComplexPresheaf J.obj) (b : P ⟶ sectionComplexPresheaf K.obj)
  (ha : ∀ W, QuasiIso (a.app W)) (hb : ∀ W, QuasiIso (b.app W))

/-- Comparison of two realizations that both use the same actual
relative cochains on every open. -/
def commonCochainSupportIso : (DerivedCategory.Plus.Q (C := A X)).obj J ≅
    (DerivedCategory.Plus.Q (C := A X)).obj K :=
  (derivedComparison s hP a ha).symm ≪≫ derivedComparison s hP b hb

/-- In global derived cohomology the comparison sends the original
relative cochain class to the same class in the other resolution. -/
theorem commonCochainSupportIso_readout (n j₀ k₀ : ℤ) [J.obj.IsStrictlyGE j₀] [K.obj.IsStrictlyGE k₀]
    (hJ : ∀ m, (J.obj.X m).IsFlasque) (hK : ∀ m, (K.obj.X m).IsFlasque) :
    homologyMap (a.app (op ⊤)) n ≫ (sectionComparison X J n j₀ hJ).inv ≫
        (G X n).map (commonCochainSupportIso s hP a b ha hb).hom ≫ (sectionComparison X K n k₀ hK).hom =
      homologyMap (b.app (op ⊤)) n := by
  let D := G X n
  let p := derivedComparison s hP a ha
  let q := derivedComparison s hP b hb
  let v := sourceGlobalMap s hP n
  let α := sectionComparison X J n j₀ hJ
  let β := sectionComparison X K n k₀ hK
  have h₀ : v ≫ D.map p.hom ≫ α.hom = homologyMap (a.app (op ⊤)) n :=
    sourceGlobalMap_comparison s hP a n j₀ hJ ha
  have h₁ : v ≫ D.map q.hom ≫ β.hom = homologyMap (b.app (op ⊤)) n :=
    sourceGlobalMap_comparison s hP b n k₀ hK hb
  have hp : D.map p.hom ≫ D.map p.inv = 𝟙 _ := by rw [← D.map_comp,p.hom_inv_id,D.map_id]
  change homologyMap (a.app (op ⊤)) n ≫ α.inv ≫ D.map (p.inv ≫ q.hom) ≫ β.hom = _
  rw [← h₀,Category.assoc,Category.assoc,α.hom_inv_id_assoc,D.map_comp]
  simp only [Category.assoc, reassoc_of% hp, Category.id_comp, h₁]

#print axioms commonCochainSupportIso_readout

end
end MumfordUpstream.DerivedCochainSheafificationReadout
