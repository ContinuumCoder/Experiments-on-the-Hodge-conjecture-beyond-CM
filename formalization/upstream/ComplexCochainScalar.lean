import OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! Scalar multiplication on complex cochain groups and on complex
locally constant sheaves, before forgetting coefficients. -/

namespace MumfordUpstream.ComplexCochainScalar

open CategoryTheory HomologicalComplex TopologicalSpace Opposite
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℂ
private abbrev S (X : TopCat.{0}) := X.Sheaf C

theorem moduleScalar_comm {U V : C} (f : U ⟶ V) (a : ℂ) :
    f ≫ (a • 𝟙 V) = (a • 𝟙 U) ≫ f := by
  rw [Linear.comp_smul,Linear.smul_comp,Category.id_comp,Category.comp_id]

/-- Scalar multiplication on a sheaf of complex modules is defined on
sections over every open. -/
def complexSheafScalar (X : TopCat.{0}) (L : S X) (a : ℂ) : L ⟶ L :=
  ⟨{
    app U := a • 𝟙 (L.obj.obj U)
    naturality _ _ m := by
      rw [Linear.comp_smul,Linear.smul_comp,Category.id_comp,Category.comp_id] }⟩

theorem complexSheafScalar_naturality {X : TopCat.{0}} {L M : S X} (m : L ⟶ M) (a : ℂ) :
    m ≫ complexSheafScalar X M a = complexSheafScalar X L a ≫ m := by
  apply (TopCat.Sheaf.forget C X).map_injective
  apply NatTrans.ext
  funext U
  change m.hom.app U ≫ (a • 𝟙 _) = (a • 𝟙 _) ≫ m.hom.app U
  rw [Linear.comp_smul,Linear.smul_comp,Category.id_comp,Category.comp_id]

def complexSheafComplexScalar {ι : Type*} {c : ComplexShape ι}
    (X : TopCat.{0}) (L : HomologicalComplex (S X) c) (a : ℂ) : L ⟶ L where
  f n := complexSheafScalar X (L.X n) a
  comm' n m _ := (complexSheafScalar_naturality (L.d n m) a).symm

theorem complexSheafComplexScalar_homology {ι : Type*} {c : ComplexShape ι}
    (X : TopCat.{0}) (L : HomologicalComplex (S X) c) (n : ι) [L.HasHomology n] (a : ℂ) :
    homologyMap (complexSheafComplexScalar X L a) n = complexSheafScalar X (L.homology n) a := by
  let s := complexSheafComplexScalar X L a
  have hc : cyclesMap s n = complexSheafScalar X (L.cycles n) a := by
    apply (cancel_mono (L.iCycles n)).mp
    exact (cyclesMap_i s n).trans (complexSheafScalar_naturality (L.iCycles n) a)
  apply (cancel_epi (L.homologyπ n)).mp
  exact (homologyπ_naturality s n).trans
    ((congrArg (· ≫ L.homologyπ n) hc).trans
      (complexSheafScalar_naturality (L.homologyπ n) a).symm)

theorem complexCochainHomology_scalar {ι : Type*} {c : ComplexShape ι}
    (L : HomologicalComplex C c) (n : ι) (a : ℂ) :
    homologyMap (a • 𝟙 L) n = a • 𝟙 (L.homology n) := by
  let F := shortComplexFunctor C c n
  let I := ShortComplex.homologyFunctor C
  have h : F.map (a • 𝟙 L) = a • 𝟙 (F.obj L) := by
    ext <;> rfl
  change I.map (F.map (a • 𝟙 L)) = _
  rw [h,Functor.map_smul,I.map_id]
  rfl

theorem complexLocallyConstantScalar_apply (X : TopCat.{0}) (a : ℂ)
    (U : (Opens X)ᵒᵖ) (s : LocallyConstant U.unop ℂ) :
    ((complexSheafScalar X (locallyConstantSheaf X) a).hom.app U).hom s = a • s := rfl

#print axioms complexCochainHomology_scalar

end
end MumfordUpstream.ComplexCochainScalar
