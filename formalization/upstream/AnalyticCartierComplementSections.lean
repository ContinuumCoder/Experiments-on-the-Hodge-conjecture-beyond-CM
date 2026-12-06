import MumfordUpstream.AnalyticCartierComplementAdjunction
import MumfordUpstream.AnalyticOpenAdjointSections
import MumfordUpstream.AnalyticCartierCochainSections

/-! Off the divisor, every local holomorphic form has a unique
expression as an analytic Cartier logarithmic section. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]
  {D : Scheme.{0}} (i : D ⟶ Y.left) (q : ℕ)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (h : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev F := analyticOpenModuleRestriction j
private abbrev d := analyticOpenModuleRestrictionAdjunction j
private abbrev N (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q
private abbrev M := (L Y).obj (cartierLogModule Y i q hI)

def analyticCartierLogComplementRestrictionIso : (F j).obj (M i q hI) ≅ N (U := U) q :=
  (analytificationRestrictIso j).app _ ≪≫ (L U).mapIso (cartierLogComplementIso j i q hI h) ≪≫
    Analytification.Term.analytifiedExteriorHolomorphicIso U q

theorem analyticCartierLogComplementMap_eq_mate :
    analyticCartierLogComplementMap j i q hI h =
      (d j).homEquiv _ _ ((analyticCartierLogComplementRestrictionIso j i q hI h).hom) :=
  analyticPoleComplementMap_openAdjunct j (cartierLogModule Y i q hI) q
    (cartierLogComplementIso j i q hI h).hom

theorem analyticCartierLogComplementMap_bijective_image (V : Opens (schemeComplexPoints U)) :
    Function.Bijective
      ((analyticCartierLogComplementMap j i q hI h).val.app (op ((openImageFunctor j).obj V))) := by
  let e := analyticCartierLogComplementRestrictionIso j i q hI h
  let W := (openImageFunctor j).obj V
  let r := eqToHom (congrArg op (preimage_openImage j V))
  let N₀ := N (U := U) q
  let a := (analyticCartierLogComplementMap j i q hI h).val.app (op W)
  let b := e.hom.val.app (op V)
  let c := N₀.val.map r
  let H := (PresheafOfModules.toPresheaf _).obj N₀.val
  have hc : Function.Bijective c := ConcreteCategory.bijective_of_isIso (H.map r)
  have hEq : c ∘ a = b := by
    funext s
    have he := analyticOpenModuleAdjoint_apply_openImage j e.hom V s
    rw [← analyticCartierLogComplementMap_eq_mate j i q hI h] at he
    exact he
  have hb : Function.Bijective b :=
    ConcreteCategory.bijective_of_isIso
      (((SheafOfModules.toSheaf _ ⋙ TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of (schemeComplexPoints U)) ⋙
        (evaluation _ _).obj (op V)).map e.hom))
  constructor
  · exact Function.Injective.of_comp (hEq.symm ▸ hb.1)
  · intro s
    obtain ⟨t,ht⟩ := (hEq.symm ▸ hb.2) (c s)
    exact ⟨t,hc.1 ht⟩

theorem analyticCartierLogOrdinaryTermMap_bijective_image (V : Opens (schemeComplexPoints U)) :
    Function.Bijective
      ((analyticCartierLogOrdinaryTermMap j i hI h q).hom.app (op ((openImageFunctor j).obj V))) := by
  let W := (openImageFunctor j).obj V
  let e := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel U)
    (schemeComplexPoints U)
    (MumfordUpstream.NativeHolomorphicExteriorPullback.preimageOpen j W) q
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e.hom
  let m := analyticCartierLogComplementMap j i q hI h
  have hm := analyticCartierLogComplementMap_bijective_image j i q hI h V
  change Function.Bijective ((analyticCartierLogOrdinaryTermMap j i hI h q).hom.app (op W))
  have hEq : (fun a => (analyticCartierLogOrdinaryTermMap j i hI h q).hom.app (op W) a) =
      fun a => e.hom (m.val.app (op W) a) := by
    funext a
    exact analyticCartierLogOrdinaryTermMap_apply j i hI h W q a
  exact (congrArg Function.Bijective hEq).mpr (he.comp hm)

omit q in
/-- The fraction map is a bijection on sections on arbitrarily small
actual analytic opens around each point of the divisor complement. -/
theorem exists_analyticCartierLogOpen_bijective_offDivisor
    (W : Opens (schemeComplexPoints Y)) (x : schemeComplexPoints Y) (hx : x ∈ W)
    (hxj : x ∈ Set.range (schemeComplexPoints.map j)) :
    ∃ V : Opens (schemeComplexPoints Y), x ∈ V ∧ V ≤ W ∧ ∀ n,
      Function.Bijective ((analyticCartierLogOrdinaryTermMap j i hI h n).hom.app (op V)) := by
  let S := (Opens.map (schemeComplexPointsFunctor.map j)).obj W
  let V := (openImageFunctor j).obj S
  obtain ⟨z,hz⟩ := hxj
  have hzW : schemeComplexPoints.map j z ∈ W := hz.symm ▸ hx
  have hxV : x ∈ V := ⟨z,hzW,hz⟩
  have hVW : V ≤ W := by
    rintro y ⟨w,hw,rfl⟩
    exact hw
  exact ⟨V,hxV,hVW,fun n => analyticCartierLogOrdinaryTermMap_bijective_image j i n hI h S⟩

#print axioms analyticCartierLogComplementMap_eq_mate
#print axioms analyticCartierLogComplementMap_bijective_image
#print axioms analyticCartierLogOrdinaryTermMap_bijective_image
#print axioms exists_analyticCartierLogOpen_bijective_offDivisor

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

