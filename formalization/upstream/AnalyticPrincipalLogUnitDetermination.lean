import MumfordUpstream.AffineAnalyticLogStalkGenerators
import MumfordUpstream.SheafStalkwiseSubcomplex

/-! On an actual adapted affine chart, analytic linear maps out of
the Cartier log module are determined by their algebraic generators. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.SheafStalkwiseSubcomplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineComplexScheme A).left] [Smooth (affineComplexScheme A).hom]

private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf (affineComplexScheme A)
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification (affineComplexScheme A)
private abbrev T := schemeComplexPointsFunctor.obj (affineComplexScheme A)
private abbrev B := AddCommGrpCat.{0}
private abbrev F : SheafOfModules.{0} (H A) ⥤ (T A).Sheaf B := SheafOfModules.toSheaf.{0} (H A)

theorem analyticPrincipalLogMorphisms_eq_of_unitSections {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (q : ℕ) (g : A) (hg : IsRegular g) (hd : D ℂ A g = b i)
    {M : SheafOfModules.{0} (H A)}
    (r s : (L A).obj (affineCartierLogModule A (q+1) g hg) ⟶ M)
    (hUnit : ∀ (V : Opens (T A)) (a : (affineCartierLogModule A (q+1) g hg).val.obj (op ⊤)),
      r.val.app (op V) (analyticUnitSectionOn (affineComplexScheme A) V a) =
        s.val.app (op V) (analyticUnitSectionOn (affineComplexScheme A) V a)) :
    r = s := by
  suffices h : (F A).map r = (F A).map s by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro y
    exact congrArg (fun m => m.hom.app V y) h
  apply sheafModuleMap_ext_stalks (X := T A) (f := (F A).map r) (g := (F A).map s)
  intro x
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨V,hx,c,w,hw⟩ := analyticPrincipalLogStalk_expansion A b i q g hg hd x z
  let a (j : Set.powersetCard ι q ⊕ Set.powersetCard ι (q+1)) :=
    analyticUnitSectionOn (affineComplexScheme A) V
      (affineLogNumeratorSection A (q+1) g hg (principalLogNumeratorGenerators q g (w j)))
  let y := ∑ j, c j • a j
  have hy : r.val.app (op V) y = s.val.app (op V) y := by
    dsimp only [y]
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul,map_smul]
    exact congrArg (c j • ·) (hUnit V _)
  have hr := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx ((F A).map r).hom y
  have hs := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx ((F A).map s).hom y
  rw [← hw]
  exact hr.trans
    ((congrArg (((F A).obj M).presheaf.germ V x hx) hy).trans hs.symm)

#print axioms analyticPrincipalLogMorphisms_eq_of_unitSections

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
