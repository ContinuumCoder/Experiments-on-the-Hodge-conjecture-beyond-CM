import MumfordUpstream.CubicWitnessAlgebraicResidueLift
import MumfordUpstream.CubicWitnessStrictFilteredLogRegularIso
import MumfordUpstream.CubicWitnessStrictRegularProjection
import MumfordUpstream.CochainOpenFactorization
import MumfordUpstream.TopologicalCochainPushforward

/-! On the actual regular locus the strict logarithmic and ordinary
algebraic filtered coefficient complexes agree. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.DerivedRestrictionAdjunction
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Sheaf.OpenRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev A := AddCommGrpCat.{0}
private abbrev X := Over.mk (witnessStrictStructure h₀ h₁ hA hdet D hD)
private abbrev T := TopCat.of (X h₀ h₁ hA hdet D hD).left
private abbrev U := witnessStrictRegularOpen h₀ h₁ hA hdet D hD
private abbrev R := (U h₀ h₁ hA hdet D hD).isOpenEmbedding.sheafPullback A
private abbrev P := TopCat.Sheaf.pushforward A (U h₀ h₁ hA hdet D hD).inclusion'
private abbrev m := witnessStrictOrdinaryToLogPlus h₀ h₁ hA hdet D hD hForm
private abbrev hs := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm

private theorem originalRegularStrictOpen_range :
    Set.range (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left =
      Set.range (U h₀ h₁ hA hdet D hD).ι := by
  let j := witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD
  let V := U h₀ h₁ hA hdet D hD
  have h : j.left.opensRange = V := witnessOriginalRegularInStrict_opensRange h₀ h₁ hA hdet D hD
  have h' : V.ι.opensRange = V := V.opensRange_ι
  rw [← Scheme.Hom.coe_opensRange,← Scheme.Hom.coe_opensRange,h,h']

/-- The analytic residue on the original regular divisor uses the same
open subscheme as the restriction from the compact strict transform. -/
def witnessOriginalRegularStrictOpenIso :
    witnessOriginalRegularOver ≅ Over.mk ((U h₀ h₁ hA hdet D hD).ι ≫
      witnessStrictStructure h₀ h₁ hA hdet D hD) := by
  let j := witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD
  let i := (U h₀ h₁ hA hdet D hD).ι
  have h := originalRegularStrictOpen_range h₀ h₁ hA hdet D hD
  let e := IsOpenImmersion.isoOfRangeEq j.left i h
  have he : e.hom ≫ i = j.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h
  exact Over.isoMk e ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫
    witnessStrictStructure h₀ h₁ hA hdet D hD) he).trans j.w))

theorem witnessOriginalRegularStrictOpenIso_inclusion :
    (witnessOriginalRegularStrictOpenIso h₀ h₁ hA hdet D hD).hom.left ≫ (U h₀ h₁ hA hdet D hD).ι =
      (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left := by
  unfold witnessOriginalRegularStrictOpenIso
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (originalRegularStrictOpen_range h₀ h₁ hA hdet D hD)

local instance regularPullbackAdditive :
    (R h₀ h₁ hA hdet D hD).Additive :=
  TopCat.openSheafRestriction_additive (T h₀ h₁ hA hdet D hD) (U h₀ h₁ hA hdet D hD)
local instance regularPushforwardAdditive :
    (P h₀ h₁ hA hdet D hD).Additive := ⟨by intros; rfl⟩

theorem witnessStrictOrdinaryToLog_regular_isIso :
    IsIso ((R h₀ h₁ hA hdet D hD).mapCochainComplexPlus.map (m h₀ h₁ hA hdet D hD hForm)) := by
  let F := R h₀ h₁ hA hdet D hD
  let b := m h₀ h₁ hA hdet D hD hForm
  let q := F.mapCochainComplexPlus.map b
  haveI hf (i : ℤ) : IsIso (q.hom.f i) := by
    by_cases hi : i < 3
    · have hx := F.map_isZero ((complexSheafUnderlying (T h₀ h₁ hA hdet D hD)).map_isZero
          ((CochainComplex.isStrictlyGE_iff _ _).mp
            (AlgebraicTopFiltrationVanishing.truncation_isStrictlyGE (X h₀ h₁ hA hdet D hD) 3) i hi))
      have hy : IsZero ((F.mapCochainComplexPlus.obj
          (witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm)).obj.X i) := by
        apply F.map_isZero
        exact (CochainComplex.isStrictlyGE_iff _ _).mp
          (AlgebraicExteriorModuleSheaf.cartierLogFiltered_isStrictlyGE _ _ 3) i hi
      exact hx.isIso hy (q.hom.f i)
    · have hj : 3 ≤ i.toNat := by omega
      have hi' : (i.toNat : ℤ) = i := by omega
      rw [← hi']
      change IsIso (F.map ((m h₀ h₁ hA hdet D hD hForm).hom.f (i.toNat : ℤ)))
      rw [witnessStrictOrdinaryToLogPlus_hom]
      exact witnessStrictFilteredLogComparison_regular_f_isIso h₀ h₁ hA hdet D hD
        (hs h₀ h₁ hA hdet D hD hForm) i.toNat hj
  letI : IsIso ((CochainComplex.Plus.ι _).map q) := Hom.isIso_of_components q.hom
  exact (CochainComplex.Plus.fullyFaithfulι _).isIso_of_isIso_map q

private abbrev j := (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD).left.base
private abbrev R' := TopCat.Sheaf.pullback A (j h₀ h₁ hA hdet D hD)
local instance originalRegularPullbackAdditive : (R' h₀ h₁ hA hdet D hD).Additive := by
  let h := preservesBinaryBiproducts_of_preservesBinaryCoproducts (R' h₀ h₁ hA hdet D hD)
  exact (R' h₀ h₁ hA hdet D hD).additive_of_preservesBinaryBiproducts

/-- The same cochain isomorphism after pullback to the original
punctured cubic, with its actual immersion into the strict transform. -/
theorem witnessStrictOrdinaryToLog_originalRegular_isIso :
    IsIso ((R' h₀ h₁ hA hdet D hD).mapCochainComplexPlus.map (m h₀ h₁ hA hdet D hD hForm)) := by
  let U₀ := U h₀ h₁ hA hdet D hD
  let T₀ := T h₀ h₁ hA hdet D hD
  let f := (witnessOriginalRegularStrictOpenIso h₀ h₁ hA hdet D hD).hom.left.base
  let i := U₀.inclusion'
  let J := j h₀ h₁ hA hdet D hD
  let F := R h₀ h₁ hA hdet D hD
  let G := TopCat.Sheaf.pullback A f
  have he : f ≫ i = J :=
    congrArg (fun u => u.base) (witnessOriginalRegularStrictOpenIso_inclusion h₀ h₁ hA hdet D hD)
  let a := (TopCat.openSheafRestrictionAdjunction T₀ U₀).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction A f)
  let e := additivePushforwardComposition f i ≪≫ eqToIso (congrArg (TopCat.Sheaf.pushforward A) he)
  let t : F ⋙ G ≅ R' h₀ h₁ hA hdet D hD :=
    (a.ofNatIsoRight e).leftAdjointUniq (TopCat.Sheaf.pullbackPushforwardAdjunction A J)
  let b := m h₀ h₁ hA hdet D hD hForm
  let g := (R' h₀ h₁ hA hdet D hD).mapCochainComplexPlus.map b
  letI : IsIso (F.mapCochainComplexPlus.map b) :=
    witnessStrictOrdinaryToLog_regular_isIso h₀ h₁ hA hdet D hD hForm
  letI : ∀ i : ℤ, IsIso (g.hom.f i) := by
    intro n
    let C := TopCat.Sheaf A ((Opens.toTopCat T₀).obj U₀)
    let E := CochainComplex.Plus.ι C ⋙ HomologicalComplex.eval C (.up ℤ) n
    letI : IsIso (F.map (b.hom.f n)) := E.map_isIso (F.mapCochainComplexPlus.map b)
    letI : IsIso ((F ⋙ G).map (b.hom.f n)) := G.map_isIso (F.map (b.hom.f n))
    have hn := t.hom.naturality (b.hom.f n)
    have hIso : IsIso ((F ⋙ G).map (b.hom.f n) ≫ t.hom.app _) := inferInstance
    change IsIso ((R' h₀ h₁ hA hdet D hD).map (b.hom.f n))
    letI : IsIso (t.hom.app _ ≫ (R' h₀ h₁ hA hdet D hD).map (b.hom.f n)) := hn ▸ hIso
    exact IsIso.of_isIso_comp_left (t.hom.app _) _
  letI : IsIso ((CochainComplex.Plus.ι _).map g) := Hom.isIso_of_components g.hom
  exact (CochainComplex.Plus.fullyFaithfulι _).isIso_of_isIso_map g

#print axioms witnessStrictOrdinaryToLog_regular_isIso
#print axioms witnessStrictOrdinaryToLog_originalRegular_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
