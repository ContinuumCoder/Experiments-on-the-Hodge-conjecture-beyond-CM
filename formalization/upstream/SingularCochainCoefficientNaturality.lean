import MumfordUpstream.SingularSheafPullback
import OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
import OAI.AlgebraicTopology.Singular.SheafCochainRestriction

/-! # The two genuine rational singular cochain models use the same geometric pullback -/

namespace MumfordUpstream.SingularCochainCoefficientNaturality

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.SingularSheafPullback MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev P (X : TopCat.{0}) (n : ℕ) := singularCochainDegreePresheaf Q X n
private abbrev PAb (X : TopCat.{0}) (n : ℕ) := SheafCochain.singularCochainPresheaf ℚ X n

private def dualIso {X : TopCat.{0}} (U : (Opens X)ᵒᵖ) (n : ℕ) :
    (P X n ⋙ UQ).obj U ≅ (PAb X n).obj U :=
  UQ.mapIso (ChainDual.singularDegreewiseChainDualEquiv Q (TopCat.of U.unop) n).toModuleIso

private theorem dualIso_restrict {X : TopCat.{0}} (n : ℕ) {U V : (Opens X)ᵒᵖ} (a : U ⟶ V) :
    (P X n ⋙ UQ).map a ≫ (dualIso V n).hom = (dualIso U n).hom ≫ (PAb X n).map a := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro g
  let h := (Opens.toTopCat X).map a.unop
  exact EvaluationNaturality.degreewiseChainDualEquiv_pullback Q (TopCat.toSSet.map h) n g

/-- The module-valued and additive singular cochain presheaves are identified
by the actual chain-duality comparison in each degree. -/
def singularCochainPresheafForgetIso (X : TopCat.{0}) (n : ℕ) : P X n ⋙ UQ ≅ PAb X n :=
  NatIso.ofComponents (fun U => dualIso U n) (dualIso_restrict n)

/-- The degreewise coefficient comparison respects the actual pullback on all
opens, for every continuous map of the underlying spaces. -/
theorem singularCochainPresheafForgetIso_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    Functor.whiskerRight (singularPresheafDegreePullback Q f n) UQ ≫
      Functor.whiskerLeft (Opens.map f).op (singularCochainPresheafForgetIso X n).hom =
    (singularCochainPresheafForgetIso Y n).hom ≫ SheafCochainRestriction.singularRestrictionToRawPushforward ℚ f n := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro g
  let h := inverseImageOpenMap f U.unop
  exact EvaluationNaturality.degreewiseChainDualEquiv_pullback Q (TopCat.toSSet.map h) n g

/-- The same comparison respects the actual singular coboundaries. -/
theorem singularCochainPresheafForgetIso_d (X : TopCat.{0}) (i j : ℕ) :
    Functor.whiskerRight ((singularPresheafComplex Q X).d i j) UQ ≫ (singularCochainPresheafForgetIso X j).hom =
    (singularCochainPresheafForgetIso X i).hom ≫ (SheafCochain.singularCochainPresheafComplex ℚ X).d i j := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro g
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : j = i + 1 := h.symm
    rw [SheafCochain.singularCochainPresheafComplex_d]
    exact ChainDual.degreewiseChainDualEquiv_d (TopCat.toSSet.obj (TopCat.of U.unop)) Q i (i + 1) g
  · have h₁ := (singularPresheafComplex Q X).shape i j h
    have h₂ := (SheafCochain.singularCochainPresheafComplex ℚ X).shape i j h
    simp [h₁, h₂]

#print axioms singularCochainPresheafForgetIso_pullback
#print axioms singularCochainPresheafForgetIso_d

end

end MumfordUpstream.SingularCochainCoefficientNaturality
