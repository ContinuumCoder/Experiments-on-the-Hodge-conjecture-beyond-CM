import MumfordUpstream.CurveTransposeComposition
import OAI.AlgebraicGeometry.NumericalDimension.CurveOrders
import OAI.AlgebraicGeometry.CycleClass.Thom.Integral.IntrinsicFiniteSurjective
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible

/-! A map of projective curves that is nonzero on first Betti cohomology
has positive generic degree. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

attribute [local instance] specializationOrder

private theorem rationalPointImage_injective {F : Type} [Field F]
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of F)) (o : Spec (CommRingCat.of F)) :
    Function.Injective
      (fun p : {p : Spec (CommRingCat.of F) ⟶ X // p ≫ f = 𝟙 _} => p.val o) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
  apply Subtype.ext
  obtain ⟨⟨x, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField F X).symm.surjective p
  obtain ⟨⟨y, ψ⟩, rfl⟩ := (Scheme.SpecToEquivOfField F X).symm.surjective q
  change (Spec.map φ ≫ X.fromSpecResidueField x) o =
    (Spec.map ψ ≫ X.fromSpecResidueField y) o at hpq
  have hxy : x = y := by simpa only [Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] using hpq
  subst y
  change Spec.map φ ≫ X.fromSpecResidueField x ≫ f = 𝟙 _ at hp
  change Spec.map ψ ≫ X.fromSpecResidueField x ≫ f = 𝟙 _ at hq
  let a : CommRingCat.of F ⟶ X.residueField x :=
    Spec.homEquiv (X.fromSpecResidueField x ≫ f)
  have ha : Spec.map a = X.fromSpecResidueField x ≫ f :=
    Spec.homEquiv.symm_apply_apply _
  have hap : a ≫ φ = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_id, ha]
    exact hp
  have haq : a ≫ ψ = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_id, ha]
    exact hq
  have has : Function.Surjective a.hom := by
    intro z
    refine ⟨φ.hom z, φ.hom.injective ?_⟩
    exact congrArg (fun k : CommRingCat.of F ⟶ CommRingCat.of F => k.hom (φ.hom z)) hap
  have hφψ : φ = ψ := by
    ext z
    obtain ⟨c, rfl⟩ := has z
    exact (congrArg (fun k : CommRingCat.of F ⟶ CommRingCat.of F => k.hom c) hap).trans
      (congrArg (fun k : CommRingCat.of F ⟶ CommRingCat.of F => k.hom c) haq).symm
  exact congrArg (fun k => (Scheme.SpecToEquivOfField F X).symm ⟨x, k⟩) hφψ

private theorem schemePointImage_injective (X : Over Foundations.Scheme.ProjectiveSpace.complexBase) :
    Function.Injective (fun z : schemeComplexPoints X =>
      z.left (genericPoint Foundations.Scheme.ProjectiveSpace.complexBase)) := by
  intro x y hxy
  apply Over.OverMorphism.ext
  let u : {p : Foundations.Scheme.ProjectiveSpace.complexBase ⟶ X.left //
      p ≫ X.hom = 𝟙 _} := ⟨x.left,x.w⟩
  let v : {p : Foundations.Scheme.ProjectiveSpace.complexBase ⟶ X.left //
      p ≫ X.hom = 𝟙 _} := ⟨y.left,y.w⟩
  exact congrArg Subtype.val (rationalPointImage_injective X.hom
    (genericPoint Foundations.Scheme.ProjectiveSpace.complexBase) (a₁ := u) (a₂ := v) hxy)

private theorem curveMap_nonconstant_of_h1 {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (x₀ : schemeComplexPoints X.toOver)
    (h : ∃ v : Y.rationalCohomology 1, pullback f 1 v ≠ 0) :
    ∃ x y : X.carrier, f.left x ≠ f.left y := by
  by_contra! hConstant
  let Z := schemePointSpace X.toOver
  let W := schemePointSpace Y.toOver
  let p : Z ⟶ TopCat.of PUnit := TopCat.ofHom ⟨fun _ => PUnit.unit,continuous_const⟩
  let q : TopCat.of PUnit ⟶ W :=
    TopCat.ofHom ⟨fun _ => schemeComplexPointsFunctor.map f x₀,continuous_const⟩
  have hMap : schemeComplexPointsFunctor.map f = p ≫ q := by
    apply TopCat.ext
    intro x
    change schemeComplexPointsFunctor.map f x = schemeComplexPointsFunctor.map f x₀
    apply schemePointImage_injective
    change f.left (x.left (genericPoint Foundations.Scheme.ProjectiveSpace.complexBase)) =
      f.left (x₀.left (genericPoint Foundations.Scheme.ProjectiveSpace.complexBase))
    exact hConstant _ _
  obtain ⟨v,hv⟩ := h
  change Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (schemeComplexPointsFunctor.map f) 1 v ≠ 0 at hv
  rw [hMap,Functor.singularCohomologyPullback_comp] at hv
  have h₀ := Contractible.singularCohomology_eq_zero_of_contractible (ModuleCat.of ℚ ℚ) (TopCat.of PUnit) 1
    (by decide) (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) q 1 v)
  change (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) p 1)
    (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) q 1 v) ≠ 0 at hv
  rw [h₀,map_zero] at hv
  exact hv rfl

/-- Nonzero degree-one pullback certifies the actual proper map,
generic point and nonzero residue degree needed for curve pairings. -/
theorem projectiveCurveMap_degree_ne_zero_of_h1 {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (hX : X.complexDimension = 1) (hY : Y.complexDimension = 1)
    (x₀ : schemeComplexPoints X.toOver)
    (h : ∃ v : Y.rationalCohomology 1, pullback f 1 v ≠ 0) :
    IsProper f.left ∧ f.left (genericPoint X.carrier) = genericPoint Y.carrier ∧
      f.left.residueDegree (genericPoint X.carrier) ≠ 0 := by
  let : SmoothOfRelativeDimension 1 X.structureMap := hX ▸ X.smoothOfRelativeDimension_complexDimension
  let : SmoothOfRelativeDimension 1 Y.structureMap := hY ▸ Y.smoothOfRelativeDimension_complexDimension
  have hProper := projectiveMap_isProper f
  let : IsProper f.left := hProper
  let : IsIntegral X.carrier := X.property
  let : IsIntegral Y.carrier := Y.property
  have hD (y : Y.carrier) : Order.coheight y ≤ 1 :=
    OAI.NumericalDimensionOneCurveAux.coheight_le_of_smooth_dimension Y.structureMap 1 y
  have hNonconst := curveMap_nonconstant_of_h1 f x₀ h
  have hGen : f.left (genericPoint X.carrier) = genericPoint Y.carrier := by
    by_contra hne
    have hc := OAI.NumericalDimensionOneCurveAux.isClosed_point_of_curve_coheight hD hne
    have he (x : X.carrier) : f.left x = f.left (genericPoint X.carrier) := by
      have hs := (genericPoint_specializes x).map f.left.continuous
      have hm := specializes_iff_mem_closure.mp hs
      rwa [hc.closure_eq,Set.mem_singleton_iff] at hm
    obtain ⟨u,v,huv⟩ := hNonconst
    exact huv ((he u).trans (he v).symm)
  let : IsDominant f.left := by
    constructor
    rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← genericPoint_spec Y.carrier]
    apply closure_mono
    rintro y rfl
    exact ⟨genericPoint X.carrier,hGen⟩
  let : Nontrivial Y.toOver.left := by
    obtain ⟨x,y,hxy⟩ := hNonconst
    exact ⟨⟨f.left x,f.left y,hxy⟩⟩
  let : IsFinite f.left :=
    OAI.NumericalDimensionOneCurveAux.finite_of_proper_dominant_from_smooth_curve X.structureMap f.left
  exact ⟨hProper,hGen,
    (CycleClass.Thom.Integral.IntrinsicFiniteSurjective.Constructions.Intrinsic.genericResidueDegree_pos f hGen).ne'⟩

#print axioms projectiveCurveMap_degree_ne_zero_of_h1

end

end Mumford.Betti
