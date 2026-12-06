import MumfordUpstream.AnalyticCartierLogCochain
import MumfordUpstream.PositiveCochainDerivedDirectImage
import MumfordUpstream.HolomorphicConstantCochain
import OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafQuasiIso
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution

/-! The ordinary comparison of analytic Cartier logarithmic cochains
with the derived direct image of complex constants from the complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open MumfordUpstream.PositiveCochainDerivedDirectImage

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev B := AddCommGrpCat.{0}
private abbrev T (Z : Over complexBase) : TopCat.{0} :=
  ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.obj Z
private abbrev A (Z : Over complexBase) := (T Z).Sheaf B
private abbrev F (Z : Over complexBase) := Complex.SheafForget.Flasque.sheafForget (T Z)
private abbrev M (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z

local instance analyticAdditiveDerived (Z : Over complexBase) : HasDerivedCategory (A Z) :=
  HasDerivedCategory.standard _

variable (U : Over complexBase) [IsIntegral U.left] [Smooth U.hom]

private abbrev K := (F U).mapHomologicalComplex (.up ℕ)

private def nativeHolomorphicAdditiveCochain : CochainComplex (A U) ℕ :=
  (K U).obj (Algebraic.HolomorphicSheafMap.analyticHolomorphicSheafComplex U)

/-- The actual constant sheaf of complex numbers placed in degree zero,
viewed as a complex of additive sheaves. -/
def ordinaryComplexConstantCochain : CochainComplex (A U) ℕ :=
  (K U).obj ((CochainComplex.single₀ _).obj (DeRhamResolution.constantComplexSheafOn (T U)))

private def isoFromMappedQuasiIso
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory D] (G : C ⥤ D) [G.Additive] [G.PreservesHomology]
    {O P : CochainComplex C ℕ} (a : O ⟶ P) (ha : QuasiIso a) :
    DerivedCategory.Plus.Q.obj (positiveComplex ((G.mapHomologicalComplex (.up ℕ)).obj O)) ≅
      DerivedCategory.Plus.Q.obj (positiveComplex ((G.mapHomologicalComplex (.up ℕ)).obj P)) := by
  let b := (G.mapHomologicalComplex (.up ℕ)).map a
  have hb : QuasiIso b := by
    letI : QuasiIso a := ha
    infer_instance
  let c := positiveComplexMap b
  have hc : QuasiIso c.hom :=
    (HomologicalComplex.quasiIso_extendMap_iff _ (ComplexShape.embeddingUpIntGE 0)).mpr hb
  have : IsIso (DerivedCategory.Plus.Q.map c) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) c hc
  exact asIso (DerivedCategory.Plus.Q.map c)

/-- The native holomorphic and smooth Poincaré comparisons identify the
derived holomorphic cochains with the literal complex constants. -/
def ordinaryHolomorphicComplexConstantIso :
    DerivedCategory.Plus.Q.obj (positiveComplex (nativeHolomorphicAdditiveCochain U)) ≅
      DerivedCategory.Plus.Q.obj (positiveComplex (ordinaryComplexConstantCochain U)) :=
  isoFromMappedQuasiIso (F U) (SheafComplex.inclusionSheafMap (RegularSmoothness.NativeModel U)
      (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U))
    (SheafQuasiIso.inclusionSheafMap_quasiIso (RegularSmoothness.NativeModel U)
      (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U)) ≪≫
    (isoFromMappedQuasiIso (F U) (DeRhamResolution.manifoldDeRhamSheafAugmentation
      (RegularSmoothness.NativeModel U) (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U))
      (DeRhamResolution.manifoldDeRhamSheafAugmentation_quasiIso (RegularSmoothness.NativeModel U)
        (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U))).symm

/-- The inverse of the derived constant comparison comes from the
native holomorphic augmentation on the actual cochain complex. -/
theorem ordinaryHolomorphicComplexConstantIso_inv :
    (ordinaryHolomorphicComplexConstantIso U).inv =
      (DerivedCategory.Plus.Q (C := A U)).map
        (positiveComplexMap ((K U).map
          (MumfordUpstream.NativeHolomorphicSheafPullback.holomorphicConstantAugmentation
            (RegularSmoothness.NativeModel U)
            (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U)))) := by
  let E := RegularSmoothness.NativeModel U
  let T₀ := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints U
  let a₀ := MumfordUpstream.NativeHolomorphicSheafPullback.holomorphicConstantAugmentation E T₀
  let i₀ := SheafComplex.inclusionSheafMap E T₀
  let s₀ := DeRhamResolution.manifoldDeRhamSheafAugmentation E T₀
  let q := DerivedCategory.Plus.Q (C := A U)
  let a := positiveComplexMap ((K U).map a₀)
  let i := isoFromMappedQuasiIso (F U) i₀ (SheafQuasiIso.inclusionSheafMap_quasiIso E T₀)
  let s := isoFromMappedQuasiIso (F U) s₀ (DeRhamResolution.manifoldDeRhamSheafAugmentation_quasiIso E T₀)
  change s.hom ≫ i.inv = q.map a
  apply (cancel_mono i.hom).mp
  have ha : a ≫ positiveComplexMap ((K U).map i₀) =
      positiveComplexMap ((K U).map s₀) := by
    apply (CochainComplex.Plus.ι (A U)).map_injective
    change HomologicalComplex.extendMap ((K U).map a₀) _ ≫
      HomologicalComplex.extendMap ((K U).map i₀) _ =
      HomologicalComplex.extendMap ((K U).map s₀) _
    rw [← HomologicalComplex.extendMap_comp,← Functor.map_comp,
      MumfordUpstream.NativeHolomorphicSheafPullback.holomorphicConstantAugmentation_inclusion]
  have h : q.map a ≫ i.hom = s.hom :=
    (q.map_comp a (positiveComplexMap ((K U).map i₀))).symm.trans (congrArg q.map ha)
  exact (Category.assoc _ _ _).trans
    ((congrArg (s.hom ≫ ·) i.inv_hom_id).trans ((Category.comp_id _).trans h.symm))

variable {U} {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  (j : U ⟶ Y) [IsOpenImmersion j.left]

private abbrev jAn : T U ⟶ T Y := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map j
private abbrev P := TopCat.Sheaf.pushforward B (jAn j)
local instance openPushAdditive : (P j).Additive := ⟨by intros; rfl⟩

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev stalk (x : T Y) := TopCat.Sheaf.forget B (T Y) ⋙ TopCat.Presheaf.stalkFunctor B x

variable [∀ q, Mono (analyticCartierLogOrdinaryTermMap j i hI h q)]
  (hd : ∀ (q : ℕ) (x : T Y) (a : (stalk x).obj (analyticCartierLogAdditiveTerm i hI q)),
    ∃ b : (stalk x).obj (analyticCartierLogAdditiveTerm i hI (q+1)),
      (stalk x).map (analyticCartierLogOrdinaryTermMap j i hI h (q+1)) b =
        (stalk x).map (analyticCartierLogOrdinaryTermMap j i hI h q ≫
          (analyticOpenHolomorphicCochains j).d q (q+1)) a)

/-- The analytic log cochain-to-ordinary comparison uses the actual
holomorphic realization on the complement and the right-derived unit. -/
def analyticCartierLogToDerivedComplement :
    DerivedCategory.Plus.Q.obj (positiveComplex (analyticCartierLogCochain j i hI h hd)) ⟶
      (P j).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (positiveComplex (ordinaryComplexConstantCochain U))) :=
  positiveCochainToRightDerivedPushforward (P j) _ (nativeHolomorphicAdditiveCochain U)
    (analyticCartierLogCochainInclusion j i hI h hd) ≫
    (P j).rightDerivedFunctorPlus.map (ordinaryHolomorphicComplexConstantIso U).hom

#print axioms ordinaryHolomorphicComplexConstantIso
#print axioms ordinaryHolomorphicComplexConstantIso_inv
#print axioms analyticCartierLogToDerivedComplement

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
