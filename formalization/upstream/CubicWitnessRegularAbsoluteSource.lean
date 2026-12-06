import MumfordUpstream.ComplexRegularClosedAbsoluteReadout
import MumfordUpstream.AbsoluteComplexBettiNormalization
import MumfordUpstream.CubicWitnessNormalizedRegularBoundary

/-! The native complex orientation uses the same absolute class as
the locally constant readout on the regular witness divisor. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AbsoluteFromNativeStandardTarget MumfordUpstream.AbsoluteComplexBettiNormalization
open MumfordUpstream.AbsoluteLocallyConstantModel MumfordUpstream.LocallyConstantAbsoluteTarget
open MumfordUpstream.ClosedLocallyConstantBettiReadout MumfordUpstream.AdditiveClosedSingleReadout
open MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev U : C ⥤ B := forget₂ _ _
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B
private abbrev P {D X : TopCat.{0}} (i : D ⟶ X) := TopCat.Sheaf.pushforward B i
private abbrev Pc {D X : TopCat.{0}} (i : D ⟶ X) := TopCat.Sheaf.pushforward C i

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive

private abbrev J (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n
private abbrev J₀ (X : TopCat.{0}) (n : ℤ) := (Γ₀ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n
private abbrev S (X : TopCat.{0}) (a : ℤ) := DerivedCategory.Plus.singleFunctor (A X) a

private theorem closeAbsoluteSquare {C : Type*} [Category C]
    {A B L M T W : C} (s : B ≅ L) (t : M ≅ T) (v : T ≅ W)
    (z : A ⟶ B) (q : B ⟶ M) (q₀ : L ⟶ T) (w : A ⟶ L) (u : A ⟶ W)
    (h₀ : z ≫ s.hom = w) (hn : q ≫ t.hom = s.hom ≫ q₀)
    (h₁ : u = w ≫ q₀ ≫ v.hom) :
    u ≫ v.inv ≫ t.inv = z ≫ q := by
  apply (cancel_mono (t.hom ≫ v.hom)).mp
  rw [Category.assoc u,Category.assoc v.inv,t.inv_hom_id_assoc, v.inv_hom_id,Category.comp_id,h₁]
  rw [Category.assoc z,← Category.assoc q t.hom,hn,Category.assoc s.hom,
    ← Category.assoc z s.hom,h₀]

variable {D X : TopCat.{0}} [MetrizableSpace X] [MetrizableSpace D]
  [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace D] [LocallyPathConnectedSpace D]
  (i : D ⟶ X) (hi : Topology.IsClosedEmbedding i)

private abbrev e := (sheafForget D).mapIso
  (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn D)
theorem absoluteBettiToAdditiveNormalSource_locallyConstant :
    U.map (Functor.singularCohomologyPullback k (Opens.inclusionTopIso D).hom 4) ≫
      (closedComplexLocallyConstantBetti i hi 2 4).hom =
    (absoluteBettiToAdditiveNormalSource i hi).hom ≫
      (J X 6).map ((S X 2).map (((Pc i) ⋙ sheafForget X).map
        (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn D).hom)) := by
  let L := (sheafForget D).obj (fieldConstantSheaf ℂ D)
  let M := (sheafForget D).obj (locallyConstantSheaf D)
  let x := additiveClosedSingleReadout i hi 2 4
  let s := x.app L
  let t := x.app M
  let v := (additiveAbsoluteTargetIso (Iso.refl M) 4)
  let m := (e (D := D)).hom
  let w := (complexAbsoluteStandardFromNative D 4).hom
  let r := (complexBettiToLocallyConstant D 4).hom
  let z := (absoluteBettiToAdditiveNormalSource i hi).hom
  let p := U.map (Functor.singularCohomologyPullback k (Opens.inclusionTopIso D).hom 4)
  let q := (J X 6).map ((S X 2).map ((P i).map m))
  let q₀ := (J₀ D 4).map ((S D 0).map m)
  have hstd : z ≫ s.hom = w := absoluteBettiToAdditiveNormalSource_closedReadout i hi
  have hn : q ≫ t.hom = s.hom ≫ q₀ := x.hom.naturality m
  have hv : q₀ ≫ v.hom = (complexAbsoluteTargetIso D 4).hom := by
    simp only [v,q₀,J₀,complexAbsoluteTargetIso,additiveAbsoluteTargetIso,Iso.trans_hom,Iso.symm_hom,
      Functor.mapIso_hom,Functor.map_comp,Functor.mapIso_refl,Iso.refl_hom,Category.assoc,Category.id_comp]
    rfl
  have ha : p ≫ r = w ≫ (complexAbsoluteTargetIso D 4).hom := by
    have h₁ := complexAbsoluteFromNative_eq D 4
    have h₂ := congrArg Iso.hom (complexAbsoluteFromNative_standard D 4)
    exact h₁.symm.trans h₂
  change p ≫ r ≫ v.inv ≫ t.inv = z ≫ q
  exact (Category.assoc p r (v.inv ≫ t.inv)).symm.trans
    (closeAbsoluteSquare s t v z q q₀ w (p ≫ r) hstd hn (ha.trans (congrArg (w ≫ ·) hv.symm)))

#print axioms absoluteBettiToAdditiveNormalSource_locallyConstant

end
end MumfordUpstream.ComplexRegularSupportLine

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev X := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev Y := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
local instance witnessRegularAbsCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance witnessRegularAbsAmbientNonempty : Nonempty witnessRegularAmbientOver.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance witnessRegularAbsAmbientIntegral : IsIntegral witnessRegularAmbientOver.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance witnessRegularAbsAmbientMetric : MetrizableSpace X := by
  letI : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  letI : MetrizableSpace CubicRegularAmbient.ambientRegularTop :=
    inferInstanceAs (MetrizableSpace ↥CubicRegularAmbient.ambientRegularOpen)
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessRegularAbsDivisorMetric : MetrizableSpace Y := by
  letI : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  letI : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  letI : MetrizableSpace CubicRegularAmbient.cubicRegularTop :=
    inferInstanceAs (MetrizableSpace compactWitnessRegularOpen)
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessRegularAbsAmbientContractible : StronglyLocallyContractibleSpace X :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessRegularAmbientOver)
    (schemeComplexPoints witnessRegularAmbientOver)
local instance witnessRegularAbsDivisorContractible : StronglyLocallyContractibleSpace Y :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)
local instance witnessRegularAbsDivisorPath : LocallyPathConnectedSpace Y :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)

theorem witnessRegularComplexOrdinaryReadout_proved : WitnessRegularComplexOrdinaryReadout :=
  MumfordUpstream.ComplexRegularSupportLine.absoluteBettiToAdditiveNormalSource_locallyConstant
    (schemeComplexPointsFunctor.map witnessRegularDivisorInclusion)
    (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion)

#print axioms witnessRegularComplexOrdinaryReadout_proved

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
