import MumfordUpstream.CubicRelativeCoefficientUnit
import MumfordUpstream.CubicRelativeGermVanishing
import MumfordUpstream.RelativeSectionNormalization
import MumfordUpstream.SectionCohomologyNaturality

/-! # The actual supported injective class and its relative singular section -/

namespace MumfordUpstream.CubicRelativeSectionBridge

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set HomologicalComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.CubicRelativeSupportNormalization MumfordUpstream.CubicRelativeCoefficientUnit
open MumfordUpstream.CubicRelativePointSigns MumfordUpstream.CubicRelativeGermVanishing
open MumfordUpstream.RelativeSectionNormalization MumfordUpstream.SectionCohomologyNaturality
open MumfordUpstream.RelativeCohomologyComparison
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Support OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev X := ambientTop
private abbrev V := ambientComplement
private abbrev Z := Set.range witnessInclusion
private abbrev hZ : IsClosed Z := witnessInclusion_isClosedEmbedding.isClosed_range
private abbrev Ab := AddCommGrpCat.{0}
private abbrev QMod := ModuleCat.{0} ℚ
private abbrev UQ : QMod ⥤ Ab := forget₂ _ _
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev K := ((DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X V).mapHomologicalComplex (.up ℤ)).obj I
private abbrev S := SingularFlasqueModel.Singular.supportedRationalSingularCochainComplex X V
private abbrev E := (supportEvaluation X (⊤ : Opens X)).mapHomologicalComplex (.up ℤ)
private abbrev f := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X compactAmbient_contractibleOpenBasis V
private abbrev W := TopCat.of (⊤ : Opens X)
private abbrev A := RelativeOpenSupport.relativeOpenSubspace (V : Set X) (⊤ : Opens X)

local instance : T2Space X := compactAmbient_t2Space
local instance : ∀ U : Opens X, ParacompactSpace U := compactAmbient_open_paracompact

private abbrev e (n : ℕ) := SingularFlasqueOn.Singular.supportedSingularInjectiveHomologyIso X
  compactAmbient_contractibleOpenBasis V ⊤ (n : ℤ)
private abbrev top (n : ℕ) := (HomologicalComplex.homologyFunctor QMod (.up ℕ) n).mapIso
  (RelativeOpenSupport.relativeCochainPresheafTopIso Q X (V : Set X))
private abbrev dual (n : ℕ) := (HomologicalComplex.homologyFunctor QMod (.up ℕ) n).mapIso
  (OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles.relativeScalarCochainDualIso ℚ W A)

private def singularSectionIso (n : ℕ) : (E.obj S).homology (n : ℤ) ≅ UQ.obj
    (OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (TopPair.ofSubset (X := W) A) n) :=
  (SingularSectionCohomology.Singular.supportedRationalSingularSectionCohomologyEquivSupportComplement X Z hZ ⊤ n).toAddCommGrpIso

/-- The canonical supported injective section comparison in ordinary singular
relative cohomology. It uses the same chosen comparison as the native Betti model. -/
def compactCubicInjectiveSectionBettiIso (n : ℕ) :
    (E.obj K).homology (n : ℤ) ≅ UQ.obj (RelativeSequence.relativeSingularCohomology Q X V n) :=
  (e n).symm ≪≫ singularSectionIso n ≪≫ UQ.mapIso (dual n).symm ≪≫ UQ.mapIso (top n)

/-- The supported section of the cohomology sheaf is the sheafification of the
actual relative singular class. Both sides use the fixed coefficient normalization. -/
theorem compactCubicInjectiveRelativeSection_square (n : ℕ) :
    sectionCohomologyToSheafSection X K n ⊤ ≫ (ambientSupportedCohomologySheafIso n).hom.hom.app (op ⊤) =
      (compactCubicInjectiveSectionBettiIso n).hom ≫ UQ.map (globalRelativeClass n) := by
  let g := (e n).hom
  let v := sectionCohomologyToSheafSection X S n ⊤
  let w := sectionCohomologyToSheafSection X K n ⊤
  let a := (supportedSingularSectionToRelativeSheaf_square X Z hZ n (⊤ : Opens X))
  let d := (SingularCohomologySheafComparison.Singular.supportedSingularCohomologySheafIsoRelative X Z hZ n).hom.hom.app (op ⊤)
  let b := (ambientDivisorCohomologySheafForgetIso n).inv.hom.app (op ⊤)
  let p := (supportRelativePresheafIso X Z n).hom.app (op ⊤)
  let u := UQ.map ((divisorSheafificationUnit n).app (op ⊤))
  let k := (homologyMap f (n : ℤ)).hom.app (op ⊤)
  let r := (toSheafify (Opens.grothendieckTopology X)
    (RelativeCohomologySheaf.Singular.supportRelativeCohomologyPresheaf X Z n)).app (op ⊤)
  have h₀ : g ≫ w = v ≫ k := sectionCohomologyToSheafSection_naturality X f (n : ℤ) ⊤
  have h₁ : v ≫ d = (singularSectionIso n).hom ≫ r := a
  have h₂ : p ≫ r ≫ b = u := by
    let c := (ambientDivisorCohomologySheafForgetIso n).hom.hom.app (op ⊤)
    have hb : c ≫ b = 𝟙 _ := congrArg (fun z => z.hom.app (op (⊤ : Opens X)))
      (ambientDivisorCohomologySheafForgetIso n).hom_inv_id
    calc
      _ = (p ≫ r) ≫ b := (Category.assoc _ _ _).symm
      _ = (u ≫ c) ≫ b := congrArg (· ≫ b) (ambientDivisorCohomologySheafForgetIso_unit n ⊤).symm
      _ = _ := (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hb).trans (Category.comp_id u))
  have h₃ : UQ.map (dual n).inv ≫ p = 𝟙 _ := by
    change UQ.map (dual n).inv ≫ UQ.map (dual n).hom = 𝟙 _
    exact (dual n).map_inv_hom_id UQ
  have h₄ : UQ.map (top n).hom ≫ UQ.map (globalRelativeClass n) = u := by
    change UQ.map (top n).hom ≫ UQ.map ((top n).inv ≫ (divisorSheafificationUnit n).app (op ⊤)) = u
    rw [← UQ.map_comp, Iso.hom_inv_id_assoc]
  let j := (asIso (homologyMap f (n : ℤ))).inv.hom.app (op ⊤)
  have hk : k ≫ j = 𝟙 _ := congrArg (fun z => z.hom.app (op (⊤ : Opens X)))
    (asIso (homologyMap f (n : ℤ))).hom_inv_id
  apply (cancel_epi g).1
  change g ≫ (w ≫ j ≫ d ≫ b) = g ≫ ((e n).inv ≫ (singularSectionIso n).hom ≫
    UQ.map (dual n).inv ≫ UQ.map (top n).hom) ≫ UQ.map (globalRelativeClass n)
  calc
    _ = (g ≫ w) ≫ j ≫ d ≫ b := (Category.assoc _ _ _).symm
    _ = ((v ≫ k) ≫ j) ≫ d ≫ b := by rw [h₀]; simp only [Category.assoc]
    _ = (v ≫ d) ≫ b := by rw [Category.assoc v k, hk, Category.comp_id, Category.assoc]
    _ = (singularSectionIso n).hom ≫ r ≫ b := by rw [h₁, Category.assoc]
    _ = (singularSectionIso n).hom ≫ UQ.map (dual n).inv ≫ (p ≫ r ≫ b) := by
      simp only [← Category.assoc, reassoc_of% h₃]
    _ = (singularSectionIso n).hom ≫ UQ.map (dual n).inv ≫ u := congrArg (fun z => _ ≫ _ ≫ z) h₂
    _ = _ := by simp only [g, Category.assoc, Iso.hom_inv_id_assoc, h₄]

#print axioms compactCubicInjectiveRelativeSection_square

end

end MumfordUpstream.CubicRelativeSectionBridge
