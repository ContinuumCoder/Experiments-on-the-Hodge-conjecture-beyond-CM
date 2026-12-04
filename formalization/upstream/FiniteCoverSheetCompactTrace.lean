import MumfordUpstream.FiniteCoverRelativeTrace

/-! # Compact stages contained in one sheet have the correctly normalized trace -/

namespace MumfordUpstream.FiniteCoverSheetCompactTrace

open CategoryTheory Limits TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverRelativeTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ

variable {E X : TopCat.{0}} [T2Space X] {p : E ⟶ X} (P : FiniteCover p)
  (j : X ⟶ E) (hj : j ≫ p = 𝟙 X) (hcl : IsClopen (Set.range j))
  (K : Compacts E) (hK : (K : Set E) ⊆ Set.range j)

private abbrev image := Compacts.map p p.hom.continuous K

omit [T2Space X] in
include hj in
private theorem mapsTo_complements :
    Set.MapsTo j (image (p := p) K : Set X)ᶜ (K : Set E)ᶜ := by
  intro x hx hxK
  have h : p (j x) = x := congrArg (fun u : X ⟶ X => u x) hj
  exact hx ⟨j x, hxK, h⟩

include hcl hK in
/-- On a compact support contained in one clopen sheet, the genuine
covering trace agrees with pullback by the inverse of that sheet,
including its actual relative support set. -/
theorem compactStageTrace_eq_sheet :
    compactStageTrace P K =
      relativeSingularCochainsMap Q j (mapsTo_complements j hj K) := by
  let B := compactSupportCochainStageInclusion Q X (image (p := p) K)
  let A := compactSupportCochainStageInclusion Q E K
  let W := ((Set.range j)ᶜ : Set E)
  let e : TopCat.of W ⟶ E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let v : TopCat.of W ⟶ TopCat.of ((K : Set E)ᶜ : Set E) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, fun hx => x.property (hK hx)⟩, continuous_subtype_val.subtype_mk _⟩
  have hev : v ≫ OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceInclusion E
      ((K : Set E)ᶜ) = e := by
    apply TopCat.hom_ext
    rfl
  have hA : A ≫ Functor.singularPullback Q e = 0 := by
    rw [← hev, Functor.singularPullback_comp, ← Category.assoc]
    change (relativeCochainInclusion Q E ((K : Set E)ᶜ) ≫
      subspaceCochainRestriction Q E ((K : Set E)ᶜ)) ≫ Functor.singularPullback Q v = 0
    simp only [relativeCochainInclusion_restriction, zero_comp]
  apply (cancel_mono B).mp
  change compactStageTrace P K ≫ B = relativeSingularCochainsMap Q j (mapsTo_complements j hj K) ≫ B
  rw [compactStageTrace_inclusion,
    show relativeSingularCochainsMap Q j (mapsTo_complements j hj K) ≫ B =
      A ≫ Functor.singularPullback Q j from relativeCochainInclusion_naturality Q j _]
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have hz := ConcreteCategory.congr_hom (congrArg (fun u => u.f n) hA) a
  change (Functor.singularPullback Q e).f n (A.f n a) = 0 at hz
  exact traceDegree_eq_section_of_supported P j hj hcl n (A.f n a) hz

#print axioms compactStageTrace_eq_sheet

end

end MumfordUpstream.FiniteCoverSheetCompactTrace
