import MumfordUpstream.CubicWitnessRegularResidueOrdinaryTerm
import MumfordUpstream.RingedSpaceUnderlyingAdditiveExactness

/-! Degreewise exactness of the regular analytic residue sequence on
ordinary forms, with the two logarithmic terms canonically normalized. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient AlgebraicExteriorModuleSheaf
open MumfordUpstream.RingedSpaceUnderlyingAdditiveExactness
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev J := i.ker.subschemeι
private abbrev hJ := witnessOriginalRegularLogBoundary_invertible
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev K := witnessRegularAnalyticClosedCochains

local instance regularRowsNonempty : Nonempty Y.left :=
  Nonempty.map i (inferInstance : Nonempty D.left)
local instance regularRowsAmbientIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance regularRowsIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev G := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

private theorem normalizeShortExactRow {C : Type*} [Category C] [HasZeroMorphisms C]
    {S : ShortComplex C} (hS : S.ShortExact)
    {A B E : C} (a : A ≅ S.X₁) (b : S.X₂ ≅ B) (c : S.X₃ ≅ E)
    {f : A ⟶ B} {g : B ⟶ E}
    (hf : a.hom ≫ S.f ≫ b.hom = f) (hg : g = b.inv ≫ S.g ≫ c.hom) :
    ∃ hfg : f ≫ g = 0, (ShortComplex.mk f g hfg).ShortExact := by
  have hfg : f ≫ g = 0 := by
    rw [← hf,hg,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc S.f S.g,S.zero,zero_comp,comp_zero]
  refine ⟨hfg,?_⟩
  apply ShortComplex.shortExact_of_iso (S₁ := S) (S₂ := ShortComplex.mk f g hfg) _ hS
  refine ShortComplex.isoMk a.symm b c ?_ ?_
  · change a.inv ≫ f = S.f ≫ b.hom
    rw [← hf,Iso.inv_hom_id_assoc]
  · change b.hom ≫ g = S.g ≫ c.hom
    rw [hg,Iso.hom_inv_id_assoc]

/-- Exactness carries through the actual analytic left and right
coefficient identifications. -/
theorem witnessRegularAnalyticOrdinaryResidueTerm_shortExact (q : ℕ)
    (c : G.obj (witnessRegularAnalyticResidueTerm q).X₃ ≅ K.X q)
    (r : analyticCartierLogAdditiveTerm J hJ (q+1) ⟶ K.X q)
    (hr : r = G.map (witnessRegularResidueLogCoefficientIso q).inv ≫
      G.map (witnessRegularAnalyticResidueTerm q).g ≫ c.hom) :
    ∃ hZero : analyticCartierOrdinaryInclusionTerm J hJ (q+1) ≫ r = 0,
      (ShortComplex.mk (analyticCartierOrdinaryInclusionTerm J hJ (q+1)) r hZero).ShortExact := by
  letI : PreservesColimits G := preservesColimitsToSheaf W
    (StructureMorphism.analyticHolomorphicStructureSheaf Y)
  have hS := (witnessRegularAnalyticResidueTerm_shortExact q).map_of_exact G
  exact normalizeShortExactRow hS (witnessRegularResidueOrdinaryCoefficientIso q)
    (G.mapIso (witnessRegularResidueLogCoefficientIso q)) c
    (witnessRegularResidueOrdinaryCoefficientIso_comp q) hr

#print axioms witnessRegularAnalyticOrdinaryResidueTerm_shortExact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
