import MumfordUpstream.AlgebraicExteriorToPushforward
import MumfordUpstream.HolomorphicExteriorPullbackNaturality
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Term
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.PushforwardUnitGerms

/-! The pullback of the analytified algebraic exterior module sheaf
is the ordinary pullback of native holomorphic forms. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev R (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleDirectImage Z
private abbrev adj (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z
private abbrev K (Z : Over complexBase) (q : ℕ) := exteriorModuleSheaf Z q
private abbrev J := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  Analytification.Term.analytifiedExteriorHolomorphicIso Z q

private theorem unit_comp_exteriorHolomorphic (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :
    (adj Z).unit.app (K Z q) ≫ (R Z).map (E Z q).hom =
      AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Z q :=
  ((adj Z).homEquiv_unit _ _ (E Z q).hom).symm.trans
    (AnalytifiedForm.analytifiedExteriorToHolomorphicModuleMap_adjunction Z q)

private theorem zariski_holomorphicExteriorToPushforward_normalization (q : ℕ) :
    AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Y q ≫ (R Y).map (holomorphicExteriorToPushforward f q) =
      exteriorModuleSheafToPushforward f q ≫
        (moduleAnalytificationPushforwardUnit f).app (K X q) ≫
        (R Y).map ((J f).map (E X q).hom) := by
  let sh := PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)
  let P := exteriorModulePresheaf Y q
  let M := (R Y).obj ((J f).obj (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q))
  apply (sh.homEquiv P M).injective
  rw [sh.homEquiv_unit, sh.homEquiv_unit]
  apply PresheafOfModules.Hom.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  let W := U.unop
  let w := formsMap (CommAlgCat.ofHom (sectionPullback f W)) q a
  let k := ((PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj)).unit.app
    (exteriorModulePresheaf X q)).app (op (f.left ⁻¹ᵁ W)) w
  have hL := congrArg (fun g => g.app U a)
    ((sh.homEquiv_unit P _ (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Y q)).symm.trans
      (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap_normalization Y q))
  have hP := exteriorModuleSheafToPushforward_native f q W a
  have hU := moduleAnalytificationPushforwardUnit_sections f (K X q) W k
  have hR := congrArg (fun g => g.val.app (op (f.left ⁻¹ᵁ W)) k) (unit_comp_exteriorHolomorphic X q)
  let shX := PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj)
  have hX := congrArg (fun g => g.app (op (f.left ⁻¹ᵁ W)) w)
    ((shX.homEquiv_unit _ _ (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q)).symm.trans
      (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap_normalization X q))
  change (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Y q).val.app U ((sh.unit.app P).app U a) =
    AnalytifiedForm.exteriorToHolomorphicModuleApp Y U q a at hL
  change (exteriorModuleSheafToPushforward f q).val.app U ((sh.unit.app P).app U a) = k at hP
  let uX := ((adj X).unit.app (K X q)).val.app (op (f.left ⁻¹ᵁ W)) k
  change ((moduleAnalytificationPushforwardUnit f).app (K X q)).val.app U k = uX at hU
  change (E X q).hom.val.app (op (Open.AffineIsoEvaluation.analyticOpen X (f.left ⁻¹ᵁ W))) uX =
    (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q).val.app (op (f.left ⁻¹ᵁ W)) k at hR
  change (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q).val.app (op (f.left ⁻¹ᵁ W)) k =
    AnalytifiedForm.exteriorToHolomorphicModuleApp X (op (f.left ⁻¹ᵁ W)) q w at hX
  change (holomorphicExteriorToPushforward f q).val.app (op (Open.AffineIsoEvaluation.analyticOpen Y W))
      ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Y q).val.app U ((sh.unit.app P).app U a)) =
    (E X q).hom.val.app (op (Open.AffineIsoEvaluation.analyticOpen X (f.left ⁻¹ᵁ W)))
      (((moduleAnalytificationPushforwardUnit f).app (K X q)).val.app U
        ((exteriorModuleSheafToPushforward f q).val.app U ((sh.unit.app P).app U a)))
  rw [hL,hP,hU]
  exact (exteriorToHolomorphicModuleApp_pullback f W q a).symm.trans (hX.symm.trans hR.symm)

theorem analytifiedExteriorHolomorphicIso_pullback (q : ℕ) :
    (E Y q).hom ≫ holomorphicExteriorToPushforward f q =
      (L Y).map (exteriorModuleSheafToPushforward f q) ≫
        (moduleAnalytificationPushforwardComparison f).app (K X q) ≫
        (J f).map (E X q).hom := by
  apply ((adj Y).homEquiv (K Y q) _).injective
  rw [(adj Y).homEquiv_unit, (adj Y).homEquiv_unit, Functor.map_comp, ← Category.assoc,
    unit_comp_exteriorHolomorphic]
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc]
  let a := exteriorModuleSheafToPushforward f q
  let u := (adj Y).unit.app ((Scheme.Modules.pushforward f.left).obj (K X q))
  let c := (R Y).map ((moduleAnalytificationPushforwardComparison f).app (K X q))
  let d := (R Y).map ((J f).map (E X q).hom)
  have hn : a ≫ u = (adj Y).unit.app (K Y q) ≫ (R Y).map ((L Y).map a) :=
    (adj Y).unit.naturality a
  have hc : u ≫ c = (moduleAnalytificationPushforwardUnit f).app (K X q) :=
    moduleAnalytificationPushforwardComparison_unit f (K X q)
  calc
    _ = a ≫ (moduleAnalytificationPushforwardUnit f).app (K X q) ≫ d :=
      zariski_holomorphicExteriorToPushforward_normalization f q
    _ = a ≫ (u ≫ c) ≫ d := congrArg (fun m => a ≫ m ≫ d) hc.symm
    _ = (a ≫ u) ≫ c ≫ d := by rw [Category.assoc,Category.assoc]
    _ = _ := congrArg (fun m => m ≫ c ≫ d) hn

#print axioms analytifiedExteriorHolomorphicIso_pullback

/-- The realization of an actual exterior sheaf section commutes with
holomorphic pullback on the inverse image of its Zariski open. -/
theorem exteriorToHolomorphicModuleSheafMap_pullback_section (q : ℕ) (U : Y.left.Opens)
    (s : Γ(exteriorModuleSheaf Y q,U)) :
    (holomorphicExteriorToPushforward f q).val.app (op (Open.AffineIsoEvaluation.analyticOpen Y U))
        ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Y q).app U s) =
      (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q).app (f.left ⁻¹ᵁ U)
        ((exteriorModuleSheafToPushforward f q).app U s) := by
  let V := f.left ⁻¹ᵁ U
  let w := (exteriorModuleSheafToPushforward f q).app U s
  let v := (adj X).unit.app (K X q)
  have h := congrArg (fun ψ => ψ.val.app (op U) s) (zariski_holomorphicExteriorToPushforward_normalization f q)
  change (holomorphicExteriorToPushforward f q).val.app (op (Open.AffineIsoEvaluation.analyticOpen Y U))
        ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Y q).app U s) =
      (E X q).hom.val.app (op (Open.AffineIsoEvaluation.analyticOpen X V))
        (((moduleAnalytificationPushforwardUnit f).app (K X q)).val.app (op U) w) at h
  have hv := moduleAnalytificationPushforwardUnit_sections f (K X q) U w
  change ((moduleAnalytificationPushforwardUnit f).app (K X q)).val.app (op U) w =
    v.val.app (op V) w at hv
  have he := congrArg (fun ψ => ψ.val.app (op V) w) (unit_comp_exteriorHolomorphic X q)
  change (E X q).hom.val.app (op (Open.AffineIsoEvaluation.analyticOpen X V)) (v.val.app (op V) w) =
    (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q).app V w at he
  rw [hv] at h
  exact h.trans he

#print axioms exteriorToHolomorphicModuleSheafMap_pullback_section

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
