import MumfordUpstream.CubicWitnessRegularLogCharts
import MumfordUpstream.AffineCrossingSectionCoordinates
import MumfordUpstream.AnalyticCartierResidueSequence
import MumfordUpstream.CartierPolePullback
import MumfordUpstream.CubicAmbientIntegral
import MumfordUpstream.SmoothSchemeResidueOffBoundary

/-! The original smooth witness pair has the intrinsic Cartier residue
sequence for its one smooth divisor, with unit boundary equation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

attribute [local instance] CartierCrossingSectionChart.finiteIndex

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev E : Y.left.IdealSheafData := ⊤

theorem witnessRegularAdditionalBasis :
    Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)) := by
  apply additionalDivisorChart_isBasis
  intro x
  obtain ⟨U,hU,g,hg,hI⟩ := witnessRegularDivisorInclusion_cartier x
  refine ⟨U,hU,1,g,isRegular_one,hg,?_,(Scheme.Hom.ker_apply i U).trans hI⟩
  exact Ideal.span_singleton_one.symm

private theorem witnessRegularCrossingRaw (W : Y.left.Opens) (x : D.left) (hx : i x ∈ W) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra ℂ A) (ι : Type) (_ : Fintype ι)
      (_ : LinearOrder ι) (c : AffineCrossingData A ι) (j : Spec A ⟶ Y.left),
      IsOpenImmersion j ∧ i x ∈ Set.range j ∧ Set.range j ⊆ W ∧
      j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      i.ker.comap j = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {c.g})))).ker ∧
      E.comap j = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {c.t})))).ker ∧ c.t = 1 := by
  have hxE : i x ∉ E.support := by
    rw [show E = ⊤ from rfl, Scheme.IdealSheafData.support_top]
    exact fun h => h
  let : Smooth (i ≫ Y.hom) := (Over.w witnessRegularDivisorInclusion).symm ▸
    (inferInstance : Smooth D.hom)
  obtain ⟨V,hV,g,hg,hI⟩ := witnessRegularDivisorInclusion_cartier (i x)
  obtain ⟨V',hV',hxV',hsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := V.1 ⊓ W) (show i x ∈ V.1 ⊓ W from ⟨hV,hx⟩)
  let A' : Y.left.affineOpens := ⟨V',hV'⟩
  let hA' : A'.1 ≤ V.1 := hsub.trans inf_le_left
  let g' := Y.left.presheaf.map (homOfLE hA').op g
  obtain ⟨hg',hI'⟩ := regularPrincipal_restrict_affine Y i.ker
    (U := A') hA' g hg ((Scheme.Hom.ker_apply i V).trans hI)
  obtain ⟨A,_,ι,fi,li,z,j,hj,hxJ,hRange,hjC,hjG,hjT,hu,_⟩ :=
    MumfordUpstream.exists_smoothZariskiResidue_offBoundary_within Y i E x hxE A' hxV' g' hg' hI'
  exact ⟨A,inferInstance,ι,fi,li,z,j,hj,hxJ,hRange.trans (hsub.trans inf_le_right),hjC,hjG,hjT,hu⟩

set_option maxHeartbeats 4300000 in
theorem witnessRegularCrossingSectionChart_unit_in (W : Y.left.Opens) (x : D.left) (hx : i x ∈ W) :
    ∃ U : CartierCrossingSectionChart Y i E, i x ∈ U.U.1 ∧ U.U.1 ≤ W ∧ U.c.t = 1 := by
  obtain ⟨A,_,ι,fi,li,z,j,hj,hxJ,hJW,hjC,hjG,hjT,hu⟩ := witnessRegularCrossingRaw W x hx
  let : IsOpenImmersion j := hj
  obtain ⟨U,hU,d,hdg,hdt,hu',_⟩ := zariskiCrossing_in_sectionCoordinates_with_unit Y i.ker E z j hjC hjG hjT
  refine ⟨⟨U,ι,fi,li,d,hdg,hdt⟩,?_,?_,hu' hu⟩
  · change i x ∈ (U.1 : Set Y.left)
    rwa [hU]
  · intro y hy
    have hyU : y ∈ (U.1 : Set Y.left) := hy
    exact hJW (hU ▸ hyU)

theorem witnessRegularCrossingSectionChart_in (W : Y.left.Opens) (x : D.left) (hx : i x ∈ W) :
    ∃ U : CartierCrossingSectionChart Y i E, i x ∈ U.U.1 ∧ U.U.1 ≤ W := by
  obtain ⟨U,hU,hW,_⟩ := witnessRegularCrossingSectionChart_unit_in W x hx
  exact ⟨U,hU,hW⟩

theorem witnessRegularCartierResidueBasis :
    Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))) :=
  cartierResidueChart_isBasis witnessRegularAdditionalBasis witnessRegularCrossingSectionChart_in

private abbrev InvertibleIdeal {Z : Scheme.{0}} (I : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)

theorem unitIdeal_isInvertible (Z : Scheme.{0}) :
    InvertibleIdeal (⊤ : Z.IdealSheafData) := by
  apply cartierIdealModule_isInvertible
  intro z
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : Z.Opens)) (show z ∈ (⊤ : Z.Opens) by trivial)
  let V : Z.affineOpens := ⟨U,hU⟩
  refine ⟨V,hz,1,isRegular_one,?_⟩
  rw [← Scheme.Hom.ker_apply ((⊤ : Z.IdealSheafData).subschemeι) V,
    Scheme.IdealSheafData.ker_subschemeι]
  exact Ideal.span_singleton_one.symm

private theorem witnessRegularTotal_isInvertible : InvertibleIdeal (i.ker * E) := by
  apply cartierIdealModule_isInvertible
  intro y
  have h := (Opens.isBasis_iff_nbhd.mp witnessRegularAdditionalBasis)
    (show y ∈ (⊤ : Y.left.Opens) by trivial)
  obtain ⟨_,⟨U,rfl⟩,hy,_⟩ := h
  let W := U.total
  refine ⟨W.U,hy,W.t,W.regular,?_⟩
  rw [← Scheme.Hom.ker_apply ((i.ker * E).subschemeι) W.U, Scheme.IdealSheafData.ker_subschemeι]
  exact W.principal

private theorem witnessRegularStrictBoundary_isInvertible : InvertibleIdeal (E.comap i) := by
  rw [show E = ⊤ from rfl, Scheme.IdealSheafData.comap_top]
  exact unitIdeal_isInvertible D.left

theorem witnessRegularResidueTotal_isInvertible : InvertibleIdeal (i.ker * E) :=
  witnessRegularTotal_isInvertible

theorem witnessRegularResidueBoundary_isInvertible : InvertibleIdeal (E.comap i) :=
  witnessRegularStrictBoundary_isInvertible

open CubicAlgebraicAmbient in
local instance regularResidueBasisCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral

local instance regularResidueBasisNonempty : Nonempty Y.left :=
  Nonempty.map i (inferInstance : Nonempty D.left)
local instance regularResidueBasisIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance regularResidueBasisSmooth : Smooth (i ≫ Y.hom) := (Over.w witnessRegularDivisorInclusion).symm ▸
  (inferInstance : Smooth D.hom)

/-- The degreewise analytic residue sequence on the original common
regular pair, obtained from the actual Cartier residue of the scheme. -/
def witnessRegularAnalyticResidueTerm (q : ℕ) :=
  analyticCartierResidueSequenceOnStrict (Y := Y) (i := i) (E := E) witnessRegularTotal_isInvertible
    witnessRegularStrictBoundary_isInvertible q witnessRegularCartierResidueBasis
      (unitIdeal_isInvertible Y.left) witnessRegularAdditionalBasis

theorem witnessRegularAnalyticResidueTerm_shortExact (q : ℕ) :
    (witnessRegularAnalyticResidueTerm q).ShortExact :=
  analyticCartierResidueSequenceOnStrict_shortExact _ _ _ _ _ _

def witnessRegularAnalyticResidueClosedTarget (q : ℕ) :=
  analyticCartierResidueClosedTargetIso (Y := Y) (i := i) (E := E) witnessRegularTotal_isInvertible
    witnessRegularStrictBoundary_isInvertible q witnessRegularCartierResidueBasis
      (unitIdeal_isInvertible Y.left) witnessRegularAdditionalBasis

set_option linter.defProp false in
def witnessRegularAnalyticResidueClosedFactor (q : ℕ) :=
  analyticCartierResidueSequenceOnStrict_residue_factor (Y := Y) (i := i) (E := E) witnessRegularTotal_isInvertible
    witnessRegularStrictBoundary_isInvertible q witnessRegularCartierResidueBasis
      (unitIdeal_isInvertible Y.left) witnessRegularAdditionalBasis

#print axioms witnessRegularAdditionalBasis
#print axioms witnessRegularCrossingSectionChart_in
#print axioms witnessRegularCrossingSectionChart_unit_in
#print axioms witnessRegularCartierResidueBasis
#print axioms witnessRegularAnalyticResidueTerm_shortExact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

