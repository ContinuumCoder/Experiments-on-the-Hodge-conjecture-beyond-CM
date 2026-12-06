import MumfordUpstream.CubicWitnessRegularAnalyticResidueComponents
import MumfordUpstream.CubicWitnessRegularResidueRows
import MumfordUpstream.CubicWitnessRegularResidueMorphisms

/-! The residue annihilates the exterior derivative of a logarithmic
zero-form on the original smooth cubic pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev j := witnessOriginalComplementInRegular
private abbrev i := witnessRegularDivisorInclusion
private abbrev I := i.left.ker
private abbrev J := I.subschemeι
private abbrev hJ := witnessOriginalRegularLogBoundary_invertible
private abbrev hDisjoint := witnessOriginalRegularLog_disjoint

local instance residueDegreeZeroAmbientNonempty : Nonempty Y.left :=
  Nonempty.map i.left (inferInstance : Nonempty D.left)
local instance residueDegreeZeroCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance residueDegreeZeroAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev M (q : ℕ) := analyticCartierLogOrdinaryTermMap j J hJ hDisjoint q
local instance residueDegreeZeroOrdinary_mono (q : ℕ) : Mono (M q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev O := analyticOrdinaryHolomorphicCochains Y
private abbrev L := witnessRegularAnalyticLogCochains hd
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd
private abbrev r := witnessRegularAnalyticResidue
private abbrev G := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
local instance residueDegreeZeroForgetZero : G.PreservesZeroMorphisms := ⟨by intros; rfl⟩

theorem witnessRegularAnalyticResidue_ordinary_zero (q : ℕ) :
    a.f (q+1) ≫ r q = 0 := by
  let e := G.mapIso (witnessRegularResidueLogCoefficientIso q)
  let S := witnessRegularAnalyticResidueTerm q
  let c := (witnessRegularAnalyticResidueTargetIso q).hom
  let h := (witnessRegularResidueOrdinaryCoefficientIso q).hom
  have hf : h ≫ G.map S.f ≫ e.hom = a.f (q+1) :=
    witnessRegularResidueOrdinaryCoefficientIso_comp q
  have hR : r q = e.inv ≫ G.map S.g ≫ c := witnessRegularAnalyticResidue_factors q
  rw [← hf,hR,Category.assoc,Category.assoc,e.hom_inv_id_assoc,← G.map_comp_assoc,S.zero,
    G.map_zero,zero_comp,comp_zero]

theorem witnessRegularAnalyticResidue_d_zero : L.d 0 1 ≫ r 0 = 0 := by
  letI : IsIso (a.f 0) := witnessRegularAnalyticOrdinaryLogInclusion_f_zero_isIso hd
  have h : a.f 0 ≫ L.d 0 1 = O.d 0 1 ≫ a.f 1 := a.comm 0 1
  apply (cancel_epi (a.f 0)).mp
  calc
    _ = (a.f 0 ≫ L.d 0 1) ≫ r 0 := (Category.assoc _ _ _).symm
    _ = (O.d 0 1 ≫ a.f 1) ≫ r 0 := congrArg (· ≫ r 0) h
    _ = O.d 0 1 ≫ (a.f 1 ≫ r 0) := Category.assoc _ _ _
    _ = _ := by rw [witnessRegularAnalyticResidue_ordinary_zero 0,comp_zero,comp_zero]

#print axioms witnessRegularAnalyticResidue_d_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
