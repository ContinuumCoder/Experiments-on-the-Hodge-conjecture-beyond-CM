import MumfordUpstream.RationalRelativeCochainRetraction
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
import OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt

/-! The actual inclusion of rational cochains into complex cochains
preserves nonzero germs of relative cohomology classes. -/

namespace MumfordUpstream.RelativeCochainGerms

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

attribute [local instance] StalkExactnessAt.stalkModulesForgetPreservesFilteredColimits

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev P (K : Type) [Field K] (X : TopCat.{0}) (O : Set X) (n : ℕ) :=
  relativeCohomologyPresheaf (ModuleCat.of K K) X O n

/-- A rational class whose germ is nonzero stays nonzero after literal
cochain coefficient change on the same open pair. -/
theorem rationalToComplexRelativeCohomology_preserves_nonzero_germ
    (X : TopCat.{0}) (O : Set X) (n : ℕ)
    (U : Opens X) (x : X) (hx : x ∈ U) (u : (P ℚ X O n).obj (op U))
    (hu : (P ℚ X O n).germ U x hx u ≠ 0) :
    (P ℂ X O n).germ U x hx
      (rationalToComplexRelativeCohomology (TopCat.of U) (relativeOpenSubspace O U) n u) ≠ 0 := by
  let c := rationalToComplexRelativeCohomology (TopCat.of U) (relativeOpenSubspace O U) n
  intro h
  have h' : (P ℂ X O n).germ U x hx (c u) = (P ℂ X O n).germ U x hx 0 :=
    h.trans ((P ℂ X O n).germ U x hx).hom.map_zero.symm
  obtain ⟨W,hxW,j,k,hEq⟩ := (P ℂ X O n).germ_eq x hx hx (c u) 0 h'
  have he : (P ℂ X O n).map j.op (c u) = 0 :=
    hEq.trans ((P ℂ X O n).map k.op).hom.map_zero
  let f := (Opens.toTopCat X).map j
  let hf : Set.MapsTo f (relativeOpenSubspace O W) (relativeOpenSubspace O U) := fun _ hz => hz
  let r := rationalToComplexRelativeCohomology (TopCat.of W) (relativeOpenSubspace O W) n
  have hn : r ((P ℚ X O n).map j.op u) = (P ℂ X O n).map j.op (c u) :=
    rationalToComplexRelativeCohomology_pullback f hf n u
  have hz : (P ℚ X O n).map j.op u = 0 :=
    rationalToComplexRelativeCohomology_injective (TopCat.of W) (relativeOpenSubspace O W) n
      (hn.trans (he.trans r.hom.map_zero.symm))
  apply hu
  exact ((P ℚ X O n).germ_res_apply j x hxW u).symm.trans
    ((congrArg ((P ℚ X O n).germ W x hxW) hz).trans ((P ℚ X O n).germ W x hxW).hom.map_zero)

#print axioms rationalToComplexRelativeCohomology_preserves_nonzero_germ

end
end MumfordUpstream.RelativeCochainGerms
