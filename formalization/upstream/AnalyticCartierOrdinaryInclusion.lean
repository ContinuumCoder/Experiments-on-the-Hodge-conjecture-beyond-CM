import MumfordUpstream.AnalyticCartierCochainSections
import MumfordUpstream.AnalyticCartierComplementAdjunction
import MumfordUpstream.TopologicalCochainPushforward

/-! The ordinary holomorphic subcomplex of an analytic Cartier logarithmic
complex uses the original algebraic inclusion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.SheafStalkwiseSubcomplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev T (Z : Over complexBase) := schemeComplexPointsFunctor.obj Z
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z
private abbrev F (Z : Over complexBase) :=
  sheafCompose (Opens.grothendieckTopology (T Z)) (forget₂ C B)

local instance additiveUnderlyingZero (Z : Over complexBase) : (F Z).PreservesZeroMorphisms :=
  ⟨by intros; rfl⟩

variable {V Y : Over complexBase} [IsIntegral V.left] [Smooth V.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]

private abbrev P := TopCat.Sheaf.pushforward B (schemeComplexPointsFunctor.map j)
private abbrev K := analyticOpenHolomorphicCochains j
private abbrev O (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  Algebraic.HolomorphicSheafMap.analyticHolomorphicSheafComplex Z
private abbrev hF := contMDiff_nativeScheme_map j ∞
private abbrev Φ (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev G (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Z)
private abbrev e (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (n : ℕ) :=
  ModuleForget.holomorphicModuleSheafForgetIso (E Z) (schemeComplexPoints Z) n
private abbrev H (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (n : ℕ) :=
  Analytification.Term.analytifiedExteriorHolomorphicIso Z n

def analyticOrdinaryHolomorphicCochains (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  ((F Z).mapHomologicalComplex (.up ℕ)).obj (O Z)

def analyticOrdinaryHolomorphicRestriction :
    analyticOrdinaryHolomorphicCochains Y ⟶ K j :=
  ((F Y).mapHomologicalComplex (.up ℕ)).map
    (holomorphicSheafDirectPullback (schemeComplexPoints.map j) (hF j)) ≫
      (underlyingPushforwardCochain (schemeComplexPointsFunctor.map j) (O V)).hom

private theorem ordinaryRestriction_term (n : ℕ) :
    (analyticOrdinaryHolomorphicRestriction j).f n =
      (e Y n).inv ≫ (G Y).map (holomorphicExteriorToPushforward j n) ≫ (P j).map (e V n).hom := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro x
  let U := A.unop
  let s := SheafSections.holomorphicSheafSectionIso (E Y) (schemeComplexPoints Y) U n
  obtain ⟨a,rfl⟩ := (ConcreteCategory.bijective_of_isIso s.hom).2 x
  let b := e Y n
  have h : b.inv.hom.app (op U) (s.hom a) = a := by
    have ha := ModuleForget.holomorphicModuleSheafForgetIso_apply
      (E Y) (schemeComplexPoints Y) U n a
    have hb := ConcreteCategory.congr_hom (C := B)
      (congrArg (fun t => t.hom.app (op U)) b.hom_inv_id) a
    exact (congrArg (b.inv.hom.app (op U)) ha.symm).trans hb
  let w := HolomorphicPullback.pullback (analyticOpenRestriction j U)
    (analyticOpenRestriction_contMDiff j U) n a
  have hs := holomorphicSheafDirectPullback_app (schemeComplexPoints.map j) (hF j) U n a
  change (((holomorphicSheafDirectPullback (schemeComplexPoints.map j) (hF j)).f n).hom.app (op U)) (s.hom a) =
    (e V n).hom.hom.app (op (preimageOpen j U))
      ((holomorphicExteriorToPushforward j n).val.app (op U) (b.inv.hom.app (op U) (s.hom a)))
  rw [h, holomorphicExteriorToPushforward_apply]
  exact hs.trans (ModuleForget.holomorphicModuleSheafForgetIso_apply (E V) (schemeComplexPoints V)
    (preimageOpen j U) n w).symm

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev L := analyticCartierLogAdditiveTerm i hI
private abbrev m := analyticCartierLogOrdinaryTermMap j i hI h
private abbrev stalk (x : T Y) := TopCat.Sheaf.forget B (T Y) ⋙ TopCat.Presheaf.stalkFunctor B x

def analyticCartierOrdinaryInclusionTerm (n : ℕ) :
    (analyticOrdinaryHolomorphicCochains Y).X n ⟶ L i hI n :=
  (e Y n).inv ≫ (G Y).map
    ((H Y n).inv ≫ (Φ Y).map (regularToCartierLogModule Y i n hI))

theorem analyticCartierOrdinaryInclusionTerm_realization (n : ℕ) :
    analyticCartierOrdinaryInclusionTerm i hI n ≫ m j i hI h n =
      (analyticOrdinaryHolomorphicRestriction j).f n := by
  let r := regularToCartierLogModule Y i n hI
  let p := holomorphicExteriorToPushforward j n
  have he : (H Y n).inv ≫ (Φ Y).map r ≫ analyticCartierLogComplementMap j i n hI h = p := by
    rw [analyticCartierLogComplementMap_comp_ordinary, Iso.inv_hom_id_assoc]
  change ((e Y n).inv ≫ (G Y).map ((H Y n).inv ≫ (Φ Y).map r)) ≫
    (G Y).map (analyticCartierLogComplementMap j i n hI h) ≫ (P j).map (e V n).hom = _
  have hr : ((H Y n).inv ≫ (Φ Y).map r) ≫ analyticCartierLogComplementMap j i n hI h = p :=
    (Category.assoc _ _ _).trans he
  rw [Category.assoc, ← Functor.map_comp_assoc, hr]
  exact (ordinaryRestriction_term j n).symm

variable [∀ n, Mono (m j i hI h n)]
  (hd : ∀ (n : ℕ) (x : T Y) (a : (stalk x).obj (L i hI n)),
    ∃ b : (stalk x).obj (L i hI (n+1)),
      (stalk x).map (m j i hI h (n+1)) b =
        (stalk x).map (m j i hI h n ≫ (K j).d n (n+1)) a)

def analyticCartierOrdinaryInclusion :
    analyticOrdinaryHolomorphicCochains Y ⟶ analyticCartierLogCochain j i hI h hd :=
  mapToRestrictedCochainComplex (K j) _ (m j i hI h) hd _
    (analyticCartierOrdinaryInclusionTerm i hI) (fun n => by
      let f := analyticCartierOrdinaryInclusionTerm i hI
      let d := (K j).d n (n+1)
      let R := analyticOrdinaryHolomorphicRestriction j
      calc
        _ = (analyticOrdinaryHolomorphicCochains Y).d n (n+1) ≫ R.f (n+1) :=
          congrArg ((analyticOrdinaryHolomorphicCochains Y).d n (n+1) ≫ ·)
            (analyticCartierOrdinaryInclusionTerm_realization j i hI h (n+1))
        _ = R.f n ≫ d := (R.comm n (n+1)).symm
        _ = (f n ≫ m j i hI h n) ≫ d :=
          congrArg (· ≫ d) (analyticCartierOrdinaryInclusionTerm_realization j i hI h n).symm
        _ = _ := Category.assoc _ _ _)

theorem analyticCartierOrdinaryInclusion_realization :
    analyticCartierOrdinaryInclusion j i hI h hd ≫ analyticCartierLogCochainInclusion j i hI h hd =
      analyticOrdinaryHolomorphicRestriction j := by
  ext n : 1
  exact analyticCartierOrdinaryInclusionTerm_realization j i hI h n

#print axioms analyticCartierOrdinaryInclusion_realization

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
