import MumfordUpstream.ComplexInjectiveCoefficientScalar

/-! The complex-linear scalar action on singular cochains agrees with
the scalar lifted from the additive coefficient sheaf. -/

namespace MumfordUpstream.ComplexSingularSupportDerived

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexCochainScalar
open MumfordUpstream.ComplexSingularSupportForget
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev F : C ⥤ Ab := forget₂ _ _
private abbrev Cpr (X : TopCat.{0}) : Ab ⥤ (Opens X)ᵒᵖ ⥤ Ab := Functor.const (Opens X)ᵒᵖ
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev K (X : TopCat.{0}) := SheafResolution.singularSheafComplex X
private abbrev e := ComplexShape.embeddingUpNat
private abbrev E (X : TopCat.{0}) := (sheafForget X).mapHomologicalComplex (.up ℕ)

theorem complexSingularConstantIso_scalar (X : TopCat.{0}) (s : ℂ) :
    complexConstantSheafScalar X s ≫ (complexSingularConstantIso X).hom =
      (complexSingularConstantIso X).hom ≫
        (sheafForget X).map (complexSheafScalar X (locallyConstantSheaf X) s) := by
  let a := F.map (s • 𝟙 c)
  let pr := (Cpr X).obj (AddCommGrpCat.of ℂ)
  let u := toSheafify (J X) pr
  let b := (complexSingularConstantIso X).hom.hom
  let d := ((sheafForget X).map (complexSheafScalar X (locallyConstantSheaf X) s)).hom
  let k := Functor.whiskerRight (constantToLocallyConstant X) F
  have h₀ : u ≫ (complexConstantSheafScalar X s).hom = (Cpr X).map a ≫ u :=
    (toSheafify_naturality (J X) ((Cpr X).map a)).symm
  have h₁ : u ≫ b = k := complexSingularConstantIso_unit X
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext
  · exact ((sheafForget X).obj (locallyConstantSheaf X)).property
  change u ≫ (complexConstantSheafScalar X s).hom ≫ b = u ≫ b ≫ d
  rw [← Category.assoc u,h₀,Category.assoc,h₁,← Category.assoc u,h₁]
  apply NatTrans.ext
  funext U
  change F.map (s • 𝟙 c) ≫ F.map ((constantToLocallyConstant X).app U) =
    F.map ((constantToLocallyConstant X).app U) ≫ F.map (s • 𝟙 _)
  let m : c ⟶ (locallyConstantSheaf X).obj.obj U := (constantToLocallyConstant X).app U
  exact (F.map_comp _ m).symm.trans
    ((congrArg F.map (moduleScalar_comm m s).symm).trans (F.map_comp m _))

/-- Multiplication by a complex scalar on the additive singular
resolution, obtained by forgetting its native module structure. -/
def complexSingularNatScalar (X : TopCat.{0}) (s : ℂ) :
    complexSingularAbsoluteNatComplex X ⟶ complexSingularAbsoluteNatComplex X :=
  (E X).map (complexSheafComplexScalar X (K X) s)

theorem complexSingularAugmentationNat_scalar (X : TopCat.{0}) (s : ℂ) :
    complexStandardConstantScalar X s ≫ complexSingularAugmentationNat X =
      complexSingularAugmentationNat X ≫ complexSingularNatScalar X s := by
  let M := locallyConstantSheaf X
  let a := (complexSingularConstantIso X).hom
  let v := SheafResolution.locallyConstantSingularSheafAugmentation X
  let G := sheafForget X
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    simp only [HomologicalComplex.comp_f, complexStandardConstantScalar, CochainComplex.single₀_map_f_zero,
      complexSingularAugmentationNat_f_zero, complexSingularNatScalar, Functor.mapHomologicalComplex_map_f,
      complexSheafComplexScalar]
    change complexConstantSheafScalar X s ≫ a ≫ G.map v =
      (a ≫ G.map v) ≫ G.map (complexSheafScalar X ((K X).X 0) s)
    rw [← Category.assoc,complexSingularConstantIso_scalar X s,Category.assoc,
      ← G.map_comp,Category.assoc,← G.map_comp,complexSheafScalar_naturality v]
  · apply (isZero_single_obj_X (.up ℕ) 0 (complexSupportConstant X) n hn).eq_of_src

#print axioms complexSingularAugmentationNat_scalar

end
end MumfordUpstream.ComplexSingularSupportDerived
