import MumfordUpstream.GaussianOrderedAffineScheme

/-! The boundary of an integral Gaussian graph with the original generic parameter. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Mumford.Cubic MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase

variable {X : CS} (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (a : X ⟶ gaussianCompactProductScheme p hp)

private abbrev affineChart := affineSchemeOver ℂ (OrderedAffineRing p)
private abbrev openMap := gaussianOrderedAffineChartOpen p hp

/-- The inverse image of the marked product open in the actual graph. -/
def graphAffinePullback : CS :=
  Over.mk (pullback.fst a.left (openMap p hp).left ≫ X.hom)

def graphAffineToGraph : graphAffinePullback p hp a ⟶ X :=
  Over.homMk (pullback.fst a.left (openMap p hp).left) rfl

def graphAffineToChart : graphAffinePullback p hp a ⟶ affineChart p :=
  Over.homMk (pullback.snd a.left (openMap p hp).left) (by
    change pullback.snd a.left (openMap p hp).left ≫ (affineChart p).hom =
      pullback.fst a.left (openMap p hp).left ≫ X.hom
    rw [← (openMap p hp).w, ← a.w, ← Category.assoc, ← Category.assoc, pullback.condition])

instance graphAffineToGraph_isOpenImmersion : IsOpenImmersion (graphAffineToGraph p hp a).left := by
  change IsOpenImmersion (pullback.fst a.left (openMap p hp).left)
  infer_instance

variable [IsIntegral X.left]

private abbrev genericSpec : Scheme := Spec (X.left.presheaf.stalk (genericPoint X.left))
private abbrev genericGraphPoint : genericSpec (X := X) ⟶ X.left := X.left.fromSpecStalk (genericPoint X.left)

/-- A lift of the generic point to the marked affine graph with the
original value of `c` determines the parameter on the entire inverse image. -/
theorem graphParameter_eq_on_markedChart (φ : X ⟶ compactPeriodParameterLine)
    (g : genericSpec (X := X) ⟶ (affineChart p).left)
    (hChart : genericGraphPoint ≫ a.left = g ≫ (openMap p hp).left)
    (hParam : genericGraphPoint ≫ φ.left = g ≫ (gaussianOrderedAffineParameter p).left) :
    graphAffineToGraph p hp a ≫ φ = graphAffineToChart p hp a ≫ gaussianOrderedAffineParameter p := by
  let W := graphAffinePullback p hp a
  let i := graphAffineToGraph p hp a
  let k := graphAffineToChart p hp a
  let s : genericSpec (X := X) ⟶ W.left := pullback.lift genericGraphPoint g hChart
  have hs₁ : s ≫ i.left = genericGraphPoint := pullback.lift_fst _ _ _
  have hs₂ : s ≫ k.left = g := pullback.lift_snd _ _ _
  obtain ⟨x, hx⟩ : genericPoint X.left ∈ range (genericGraphPoint (X := X)) :=
    ⟨_, X.left.fromSpecStalk_closedPoint⟩
  let : Nonempty W.left := ⟨s x⟩
  let : IsOpenImmersion i.left := graphAffineToGraph_isOpenImmersion p hp a
  let : IsIntegral W.left := isIntegral_of_isOpenImmersion i.left
  have hW : s x = genericPoint W.left := by
    apply i.left.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hs₁, hx, genericPoint_eq_of_isOpenImmersion]
  let : IsDominant s := ⟨(dense_iff_closure_eq.mpr (genericPoint_spec W.left)).mono
    (singleton_subset_iff.mpr ⟨x, hW⟩)⟩
  let : IsSeparated (ProjectiveLine.structureMap ℂ) := inferInstance
  apply Over.OverMorphism.ext
  change (i ≫ φ).left = (k ≫ gaussianOrderedAffineParameter p).left
  apply ext_of_isDominant_of_isSeparated (ProjectiveLine.structureMap ℂ)
    ((i ≫ φ).w.trans (k ≫ gaussianOrderedAffineParameter p).w.symm) s
  rw [Over.comp_left, Over.comp_left, ← Category.assoc, ← Category.assoc, hs₁, hs₂]
  exact hParam

/-- For the actual algebraic graph this proves the entire boundary-fibre
containment from its generic parameter identity. The pullback handles
points on singular fibres and points on exceptional divisors alike. -/
theorem graphBoundary_lies_over_marked_factors (φ : X ⟶ compactPeriodParameterLine)
    (g : genericSpec (X := X) ⟶ (affineChart p).left)
    (hChart : genericGraphPoint ≫ a.left = g ≫ (openMap p hp).left)
    (hParam : genericGraphPoint ≫ φ.left = g ≫ (gaussianOrderedAffineParameter p).left)
    (x : schemeComplexPoints X)
    (hx : schemeComplexPoints.map φ x = finiteParameterPoint 0 ∨
      schemeComplexPoints.map φ x = reciprocalParameterPoint 0) :
    gaussianCompactProductPoint p hp (schemeComplexPoints.map a x) ∉ range (compactOrderedInclusion p hp) := by
  intro h
  obtain ⟨z, hz⟩ := (gaussianOrderedAffineChartOpen_pointRange_iff p hp _).mpr h
  change z ≫ openMap p hp = x ≫ a at hz
  let W := graphAffinePullback p hp a
  let i := graphAffineToGraph p hp a
  let k := graphAffineToChart p hp a
  have hc : x.left ≫ a.left = z.left ≫ (openMap p hp).left := congrArg (fun j => j.left) hz.symm
  let w : schemeComplexPoints W := Over.homMk (pullback.lift x.left z.left hc) (by
    change pullback.lift x.left z.left hc ≫ pullback.fst a.left (openMap p hp).left ≫ X.hom = _
    rw [pullback.lift_fst_assoc]
    exact x.w)
  have hi : w ≫ i = x := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  have hk : w ≫ k = z := by
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _
  have heq := graphParameter_eq_on_markedChart p hp a φ g hChart hParam
  have hval : schemeComplexPoints.map φ x = schemeComplexPoints.map (gaussianOrderedAffineParameter p) z := by
    change x ≫ φ = z ≫ gaussianOrderedAffineParameter p
    rw [← hi, ← hk, Category.assoc, Category.assoc]
    exact congrArg (fun h => w ≫ h) heq
  obtain ⟨χ, hχ⟩ := (affineSchemePointEquiv (OrderedAffineRing p)).surjective z
  rw [← hχ] at hval
  obtain ⟨hc, hNZ⟩ := unitParameterMorphism_point (gaussianOrderedAffineParameterUnit p) χ
  change schemeComplexPoints.map φ x =
    schemeComplexPoints.map (unitParameterMorphism (gaussianOrderedAffineParameterUnit p)) (affineSchemePointEquiv _ χ) at hval
  rw [hc] at hval
  rcases hx with hx | hx
  · exact hNZ (nativeFiniteParameterPoint_injective (hval.symm.trans hx))
  · exact nativeFiniteParameterPoint_ne_infinity _ (hval.symm.trans hx)

#print axioms graphParameter_eq_on_markedChart
#print axioms graphBoundary_lies_over_marked_factors

end

end MumfordUpstream.GaussianAuxiliaryCurves
