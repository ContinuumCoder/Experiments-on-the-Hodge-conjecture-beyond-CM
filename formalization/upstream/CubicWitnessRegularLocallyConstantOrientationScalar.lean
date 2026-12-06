import MumfordUpstream.CubicWitnessRegularLocallyConstantOrientationBetti
import MumfordUpstream.ComplexSupportCoefficientScalar

/-! Scalar compatibility of the complex orientation of the original pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite HomologicalComplex
open CubicAlgebraicAmbient CubicAmbientSeparation CubicAmbientTopology CubicProjectiveTopology
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexRegularSupportLine
open MumfordUpstream.ClosedLocallyConstantBettiReadout MumfordUpstream.RelativeSheafRationalComplex
open Mumford.SingleDegreeNormalization MumfordUpstream.PureDerivedPullback
open MumfordUpstream.ComplexCochainScalar MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.FieldConstantSheafOrientation MumfordUpstream.ComplexLocalizationPurity
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev V := schemeComplexPointsFunctor.obj D
private abbrev A := T.Sheaf Ab
private abbrev i : V ⟶ T := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev U := witnessRegularLocalizationOpen
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev L := P.obj ((sheafForget V).obj (locallyConstantSheaf V))
private abbrev hI : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion

local instance witnessLCScalarDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance witnessLCScalarGroupsDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance witnessLCScalarAdditive : Γ.Additive := ⟨by intros; rfl⟩
local instance witnessLCScalarIntegralAmbient : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance witnessLCScalarNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D.left)
local instance witnessLCScalarIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance witnessLCScalarMetricAmbient : MetrizableSpace T := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessLCScalarMetricClosed : MetrizableSpace V := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  let : MetrizableSpace CubicRegularAmbient.cubicRegularTop :=
    inferInstanceAs (MetrizableSpace compactWitnessRegularOpen)
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessLCScalarContractibleAmbient : StronglyLocallyContractibleSpace T :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y)
local instance witnessLCScalarContractibleClosed : StronglyLocallyContractibleSpace V :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel D) (schemeComplexPoints D)
local instance witnessLCScalarPathClosed : LocallyPathConnectedSpace V :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel D) (schemeComplexPoints D)

private abbrev G (n : ℤ) := Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n
private abbrev S (n : ℤ) := DerivedCategory.Plus.singleFunctor A n
private abbrev B := witnessRegularComplexThomLocallyConstantOrientation

private abbrev Pc := TopCat.Sheaf.pushforward C i
private abbrev Lc := Pc.obj (locallyConstantSheaf V)
private abbrev Lf := Pc.obj (fieldConstantSheaf ℂ V)
private abbrev p := Pc.map
  (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn V).inv
private abbrev Sg := OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology.supportedSingularSheafComplex c T U
private abbrev o := (regularComplexOrientationLineIso_of_normalCharts i hI U rfl
  witnessRegularComplexThomTopSection exists_witnessRegularNormalPair
  witnessRegularComplexThomTopSection_nonzero_germ).hom
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor A n
private abbrev J (n : ℤ) := singleCohomologyIso A n
private abbrev d := ordinaryLocalizationDegreeOneIso T U
private abbrev k := complexSingularSupportedCohomologyIso T U 2

private theorem witnessRegularLocallyConstantLocalization_normal_homology :
    (J 1).inv.app L ≫ (H 1).map witnessRegularLocallyConstantLocalizationOrientation.hom ≫ d.hom =
      (sheafForget T).map (p ≫ o) ≫ k.hom := by
  let u := (sheafForget T).map p
  let b := witnessRegularComplexThomAdditiveOrientation
  let g := (DerivedCategory.homologyFunctorFactors A 2).hom.app (relativeSupportComplex T U).obj
  have hu : (J 2).inv.app L ≫ (H 2).map ((S 2).map u) =
      u ≫ (J 2).inv.app ((sheafForget T).obj Lf) := ((J 2).inv.naturality u).symm
  have h₀ := ordinaryLocalizationOrientationOfUnshifted_homology U L B
  have h₁ := regularComplexAdditiveUnshiftedOrientation_homology i hI U rfl exists_witnessRegularNormalPair
    witnessRegularComplexThomTopSection witnessRegularComplexThomTopSection_nonzero_germ
  change _ = (J 2).inv.app L ≫ (H 2).map (((S 2).map u) ≫ b.hom) ≫ g at h₀
  change (J 2).inv.app ((sheafForget T).obj Lf) ≫ (H 2).map b.hom ≫ g =
    (sheafForget T).map o ≫ k.hom at h₁
  refine h₀.trans ?_
  rw [(H 2).map_comp,← Category.assoc ((J 2).inv.app L),← Category.assoc ((J 2).inv.app L),hu]
  calc
    _ = u ≫ ((J 2).inv.app ((sheafForget T).obj Lf) ≫ (H 2).map b.hom ≫ g) := by
      simp only [Category.assoc]
    _ = (u ≫ (sheafForget T).map o) ≫ k.hom :=
      (congrArg (u ≫ ·) h₁).trans (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ k.hom) ((sheafForget T).map_comp p o).symm

theorem witnessRegularLocallyConstantLocalizationOrientation_scalar (a : ℂ) :
    (S 1).map (P.map (locallyConstantComplexScalar V a)) ≫
      witnessRegularLocallyConstantLocalizationOrientation.hom =
    witnessRegularLocallyConstantLocalizationOrientation.hom ≫ ordinaryLocalizationSupportScalar T U a := by
  let t := witnessRegularLocallyConstantLocalizationOrientation
  let m := P.map (locallyConstantComplexScalar V a)
  let m₀ := (sheafForget T).map (complexSheafScalar T Lc a)
  let m₁ := (sheafForget T).map (complexSheafScalar T (Sg.homology 2) a)
  let m₂ := homologyMap (relativeSupportComplexScalar T U a).hom 2
  let g := (sheafForget T).map (p ≫ o)
  have hm : m = m₀ := rfl
  have hg : m ≫ g = g ≫ m₁ := by
    rw [hm]
    change (sheafForget T).map _ ≫ (sheafForget T).map (p ≫ o) =
      (sheafForget T).map (p ≫ o) ≫ (sheafForget T).map _
    exact ((sheafForget T).map_comp _ _).symm.trans
      ((congrArg (sheafForget T).map (complexSheafScalar_naturality (p ≫ o) a).symm).trans
        ((sheafForget T).map_comp _ _))
  have hk : m₁ ≫ k.hom = k.hom ≫ m₂ := complexSingularSupportedCohomologyIso_scalar T U 2 a
  have hds : (H 1).map (ordinaryLocalizationSupportScalar T U a) ≫ d.hom = d.hom ≫ m₂ :=
    ordinaryLocalizationDegreeOneIso_scalar T U a
  have hn : (J 1).inv.app L ≫ (H 1).map ((S 1).map m) = m ≫ (J 1).inv.app L :=
    ((J 1).inv.naturality m).symm
  have ht : (J 1).inv.app L ≫ (H 1).map t.hom ≫ d.hom = g ≫ k.hom :=
    witnessRegularLocallyConstantLocalization_normal_homology
  let : witnessRegularLocalizationTriangle.obj₃.IsLE 1 := witnessRegularLocalization_pure.1
  let : witnessRegularLocalizationTriangle.obj₃.IsGE 1 := witnessRegularLocalization_pure.2
  change (S 1).map m ≫ t.hom = t.hom ≫ ordinaryLocalizationSupportScalar T U a
  apply pureDerived_hom_ext 1
  apply (cancel_epi ((J 1).inv.app L)).mp
  apply (cancel_mono d.hom).mp
  let j := (J 1).inv.app L
  let v := (H 1).map t.hom
  let z := d.hom
  let g₀ := k.hom
  let u := (H 1).map ((S 1).map m)
  let u' := (H 1).map (ordinaryLocalizationSupportScalar T U a)
  change (j ≫ (H 1).map ((S 1).map m ≫ t.hom)) ≫ z =
    (j ≫ (H 1).map (t.hom ≫ ordinaryLocalizationSupportScalar T U a)) ≫ z
  rw [(H 1).map_comp,(H 1).map_comp]
  change (j ≫ u ≫ v) ≫ z = (j ≫ v ≫ u') ≫ z
  calc
    _ = (j ≫ u) ≫ (v ≫ z) := by simp only [Category.assoc]
    _ = m ≫ (j ≫ v ≫ z) := (congrArg (· ≫ v ≫ z) hn).trans (Category.assoc _ _ _)
    _ = m ≫ g ≫ g₀ := congrArg (m ≫ ·) ht
    _ = (g ≫ g₀) ≫ m₂ := by
      rw [← Category.assoc m,hg,Category.assoc,hk,Category.assoc]
    _ = (j ≫ v ≫ z) ≫ m₂ := congrArg (· ≫ m₂) ht.symm
    _ = _ := by
      simp only [Category.assoc]
      exact congrArg (fun f => j ≫ v ≫ f) hds.symm

#print axioms witnessRegularLocallyConstantLocalizationOrientation_scalar

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
