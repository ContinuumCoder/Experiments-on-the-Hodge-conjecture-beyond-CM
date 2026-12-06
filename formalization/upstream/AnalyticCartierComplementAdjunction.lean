import MumfordUpstream.AnalyticOpenModuleRestriction
import MumfordUpstream.AnalyticOrdinaryComplementMap
import MumfordUpstream.AnalyticCartierComplement
import MumfordUpstream.AlgebraicExteriorOpenPushforward

/-! On an actual open immersion, the analytified fraction map is the
adjoint of the restriction isomorphism into ordinary holomorphic forms. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.AnalyticPoleComplementMap
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]

private abbrev F (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev J := ModulePushforwardSquare.analyticHolomorphicModulePushforward j
private abbrev C := (analytificationRestrictIso j)
private abbrev a := Scheme.Modules.restrictAdjunction j.left
private abbrev d := analyticOpenModuleRestrictionAdjunction j
private abbrev e (q : ℕ) := Analytification.Term.analytifiedExteriorHolomorphicIso U q
private abbrev Ω (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q

theorem analyticPoleComplementMap_openAdjunct (M : Y.left.Modules) (q : ℕ)
    (r : M.restrict j.left ⟶ exteriorModuleSheaf U q) :
    analyticPoleComplementMap j M q ((a j).homEquiv _ _ r) =
      (d j).homEquiv _ _ ((C j).hom.app M ≫ (F U).map r ≫ (e (U := U) q).hom) := by
  let u := (a j).unit.app M
  let s := moduleAnalytificationPushforwardComparison j
  let z := (e (U := U) q).hom
  rw [analyticPoleComplementMap_eq_analytification_mate, (a j).homEquiv_unit]
  rw [(d j).homEquiv_naturality_right, analytificationRestrictIso_hom_adjunct]
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc]
  let T := Scheme.Modules.pushforward j.left
  have h : (F Y).map (T.map r) ≫ s.app (exteriorModuleSheaf U q) =
    s.app (M.restrict j.left) ≫ (J j).map ((F U).map r) := s.naturality r
  change (F Y).map u ≫ (F Y).map (T.map r) ≫ s.app (exteriorModuleSheaf U q) ≫ (J j).map z =
    (F Y).map u ≫ s.app (M.restrict j.left) ≫ (J j).map ((F U).map r) ≫ (J j).map z
  exact congrArg (fun v => (F Y).map u ≫ v) ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun v => v ≫ (J j).map z) h).trans (Category.assoc _ _ _)))

theorem analyticCartierLogComplementMap_comp_ordinary {D : Scheme.{0}} (i : D ⟶ Y.left)
    (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
    (h : ∀ x : D, i x ∉ j.left.opensRange) :
    (F Y).map (regularToCartierLogModule Y i q hI) ≫ analyticCartierLogComplementMap j i q hI h =
      (Analytification.Term.analytifiedExteriorHolomorphicIso Y q).hom ≫ holomorphicExteriorToPushforward j q :=
  (analyticCartierLogComplementMap_comp_regular j i q hI h).trans
    ((congrArg (analyticPoleComplementMap j (exteriorModuleSheaf Y q) q)
      (exteriorModuleSheafToPushforward_eq_openAdjunct j q)).trans
      (analyticPoleComplementMap_ordinary_pullback j q))

theorem analyticModuleMapToOpen_ext_of_precomp {M N : Y.left.Modules}
    (r : M ⟶ N) [IsIso ((Scheme.Modules.restrictFunctor j.left).map r)]
    {P : SheafOfModules.{0} (StructureMorphism.analyticHolomorphicStructureSheaf U)}
    {f g : (F Y).obj N ⟶ (J j).obj P}
    (h : (F Y).map r ≫ f = (F Y).map r ≫ g) : f = g := by
  let L := analyticOpenModuleRestriction j
  let b := (F Y).map r
  let x := (C j).hom.app M
  let y := (C j).hom.app N
  let p := (F U).map ((Scheme.Modules.restrictFunctor j.left).map r)
  have hnat : L.map b ≫ y = x ≫ p := (C j).hom.naturality r
  have hmap : L.map b = x ≫ p ≫ inv y := by
    apply (cancel_mono y).mp
    simpa only [Category.assoc,IsIso.inv_hom_id,Category.comp_id] using hnat
  let : IsIso (L.map b) := hmap.symm ▸ inferInstanceAs (IsIso (x ≫ p ≫ inv y))
  apply ((d j).homEquiv _ _).symm.injective
  apply (cancel_epi (L.map b)).mp
  rw [← (d j).homEquiv_naturality_left_symm, ← (d j).homEquiv_naturality_left_symm]
  exact congrArg ((d j).homEquiv _ _).symm h

#print axioms analyticPoleComplementMap_openAdjunct
#print axioms analyticCartierLogComplementMap_comp_ordinary
#print axioms analyticModuleMapToOpen_ext_of_precomp

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
