import MumfordUpstream.CubicAmbientFourFormCech
import MumfordUpstream.CubicAmbientFourUntwist
import MumfordUpstream.CubicProjectiveOrdinaryTop
import MumfordUpstream.ZariskiTwoOpenVanishing
import MumfordUpstream.ShiftedDerivedSingleCohomology
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.ModuleForget

/-! Low-degree ordinary-form cohomology on the compact projective bundle. -/

namespace MumfordUpstream.CubicAmbientOrdinaryVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientFourFormCech
open CubicAmbientFourUntwist CubicProjectiveOrdinaryTop CubicProjectiveSimplePoleLocalFrames
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.SheafCohomology
open MumfordUpstream.ZariskiTwoOpenVanishing MumfordUpstream.ShiftedDerivedSingleCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Y := cubicAmbientScheme
private abbrev M (p : ℕ) := Exterior.ModuleSheaf.exteriorFormsModuleSheaf cubicAmbientOverComplex p
private abbrev Sh := TopCat.Sheaf AddCommGrpCat.{0} Y
private abbrev ordinaryTerm (p : ℕ) : Sh := (SheafOfModules.toSheaf Y.ringCatSheaf).obj (M p)

/-- The original algebraic exterior differential on the underlying
additive sheaves of the ordinary exterior forms. -/
def ambientOrdinaryDifferential : ordinaryTerm 4 ⟶ ordinaryTerm 5 :=
  (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso cubicAmbientOverComplex 4).hom ≫
    (sheafCompose (Opens.grothendieckTopology Y) (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat)).map
      ((Algebraic.Sheaves.algebraicDeRhamSheafComplex cubicAmbientOverComplex).d 4 5) ≫
    (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso cubicAmbientOverComplex 5).inv

private theorem globalOfModelVanishing (N : Y.Modules) (n : ℕ)
    (hBase : ∀ j, Subsingleton (AffineH.Projective.H (N.restrict (chartImmersion j)) (n+1)))
    (hOverlap : Subsingleton (AffineH.Projective.H (N.restrict overlapImmersion) n)) :
    Subsingleton (AffineH.Projective.H N (n+1)) := by
  let F := (SheafOfModules.toSheaf Y.ringCatSheaf).obj N
  apply cohomology_succ_subsingleton_of_two_opens F finiteOpen infinityOpen baseOpens_cover n
  · change Subsingleton (AffineH.Projective.H (N.restrict finiteOpen.ι) (n+1))
    apply acyclicOnOpen_of_acyclicOnModel N finiteOpen (chartImmersion false) (baseOpenIso false) _ _ (hBase false)
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  · change Subsingleton (AffineH.Projective.H (N.restrict infinityOpen.ι) (n+1))
    apply acyclicOnOpen_of_acyclicOnModel N infinityOpen (chartImmersion true) (baseOpenIso true) _ _ (hBase true)
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  · change Subsingleton (AffineH.Projective.H (N.restrict (finiteOpen ⊓ infinityOpen).ι) n)
    apply acyclicOnOpen_of_acyclicOnModel N (finiteOpen ⊓ infinityOpen) overlapImmersion overlapOpenIso _ _ hOverlap
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem ambientOmegaFour_H2_subsingleton : Subsingleton (AffineH.Projective.H (M 4) 2) := by
  apply globalOfModelVanishing (M 4) 1
  · intro j
    exact moduleAcyclic_of_iso (absoluteFourForms_affineModelIso j) 2
      (absoluteFourForms_cohomology_subsingleton _ affineFrames 2 (by decide))
  · exact moduleAcyclic_of_iso absoluteFourForms_puncturedModelIso 1
      (absoluteFourForms_cohomology_subsingleton _ puncturedFrames 1 (by decide))

theorem ambientOmegaFive_H1_subsingleton : Subsingleton (AffineH.Projective.H (M 5) 1) := by
  apply globalOfModelVanishing (M 5) 0
  · intro j
    exact moduleAcyclic_of_iso (Exterior.OpenSheaf.exteriorOpenSheafIso (affineModelEmbedding j) 5) 1
      (absoluteTopForms_cohomology_subsingleton affineFrames 1 (by decide))
  · exact moduleAcyclic_of_iso (Exterior.OpenSheaf.exteriorOpenSheafIso puncturedModelEmbedding 5) 0
      (absoluteTopForms_cohomology_subsingleton puncturedFrames 0 (by decide))

private abbrev Γ₀ : Sh ⥤ AddCommGrpCat.{0} := Sheaf.Γ (Opens.grothendieckTopology Y) AddCommGrpCat
local instance : HasDerivedCategory.{1} Sh := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
local instance : Γ₀.Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Y) AddCommGrpCat).right_adjoint_additive

/-- The degree-six hypercohomology of the ordinary ambient complex in
degrees four and five vanishes. It applies to the exterior differential. -/
theorem ambientOrdinary_hypercohomology6_isZero (d : ordinaryTerm 4 ⟶ ordinaryTerm 5) :
    IsZero ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} 6).obj
      (Γ₀.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (Mumford.TwoTermHypercohomology.twoTerm d 5)))) := by
  have H₄ : IsZero ((Γ₀.rightDerived 2).obj (ordinaryTerm 4)) := by
    have h := AddCommGrpCat.isZero_iff_subsingleton.mpr ambientOmegaFour_H2_subsingleton
    exact h.of_iso (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections
      (X := Y.toTopCat) (ordinaryTerm 4) 2).symm.toAddCommGrpIso
  have H₅ : IsZero ((Γ₀.rightDerived 1).obj (ordinaryTerm 5)) := by
    have h := AddCommGrpCat.isZero_iff_subsingleton.mpr ambientOmegaFive_H1_subsingleton
    exact h.of_iso (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections
      (X := Y.toTopCat) (ordinaryTerm 5) 1).symm.toAddCommGrpIso
  apply Mumford.TwoTermHypercohomology.twoTerm_next_isZero Γ₀ d 5
  · exact H₅.of_iso (shiftedSingleDerivedCohomologyIso Γ₀ (ordinaryTerm 5) 5 1)
  · exact H₄.of_iso (shiftedSingleDerivedCohomologyIso Γ₀ (ordinaryTerm 4) 5 2)

theorem ambientOrdinaryDeRham_hypercohomology6_isZero :
    IsZero ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} 6).obj
      (Γ₀.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (Mumford.TwoTermHypercohomology.twoTerm ambientOrdinaryDifferential 5)))) :=
  ambientOrdinary_hypercohomology6_isZero ambientOrdinaryDifferential

#print axioms ambientOmegaFour_H2_subsingleton
#print axioms ambientOmegaFive_H1_subsingleton
#print axioms ambientOrdinary_hypercohomology6_isZero
#print axioms ambientOrdinaryDeRham_hypercohomology6_isZero

end

end MumfordUpstream.CubicAmbientOrdinaryVanishing
