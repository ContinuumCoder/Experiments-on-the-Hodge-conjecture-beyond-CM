import MumfordUpstream.GaussianAnalyticCompactFibre
import MumfordUpstream.GaussianSmoothFibreMarkedMaps
import MumfordUpstream.CurveDirectImageStalkNaturality

/-! The topological fibre inclusion and involution of the principal
Gaussian family are the corresponding scheme maps on complex points. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace AlgebraicGeometry Polynomial
open Mumford.Betti Mumford.Cubic Mumford.FiberBettiStalk
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveDirectImageStalkNaturality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (c : ℂ)
  (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
  (M : GaussianSmoothFibre Y c)

private abbrev s := finiteParameterPoint c
abbrev gaussianAnalyticFibreParameter : TopCat.of (gaussianPrincipalAnalyticParameter g) :=
  ⟨s c,nativeFibreParameter_mem_principal g (s c) hc⟩

private abbrev t := gaussianAnalyticFibreParameter g c hc
private abbrev i := gaussianPrincipalMarkedInclusion Y g
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev d := gaussianPrincipalRestrictedSign Y g
private abbrev hd := gaussianPrincipalRestrictedSign_over Y g
private abbrev A := actualComplexFibre (Y.openChart ≫ Y.parameter) (s c)
private abbrev X := fiberSpace (f Y g) (t g c hc)
private abbrev U := fiberSpace (i Y g ≫ f Y g) (t g c hc)
private abbrev incl := sourceRestriction_fibreMap (i Y g) (f Y g) (t g c hc)
private abbrev eF : M.F.toOver ≅ actualComplexFibre Y.parameter (s c) := Over.isoMk M.iso M.above
private abbrev v := gaussianSmoothFibreOpen Y c M
private abbrev k := (eF Y c M).hom ≫ complexFibreProjection Y.parameter (s c)
private abbrev j := complexFibreProjection (Y.openChart ≫ Y.parameter) (s c)
private abbrev k₀ := complexFibreProjection Y.parameter (s c)

/-- The actual compact algebraic fibre and the topological fibre over the
same parameter, using their original complex point topologies. -/
abbrev gaussianSmoothFibreAnalyticComparison : M.F.analyticSpace ≃ₜ X Y g c hc :=
  gaussianCompactFibreHomeomorph Y g (s c) hc M.F (eF Y c M)

private abbrev β := gaussianSmoothFibreAnalyticComparison Y g c hc M

private theorem v_compactProjection : v Y c M ≫ k Y c M = j Y c ≫ Y.openChart := by
  unfold v gaussianSmoothFibreOpen k
  change ((complexFibreMap Y.parameter (s c) Y.openChart ≫ (eF Y c M).inv) ≫
    (eF Y c M).hom ≫ k₀ Y c) = _
  rw [Category.assoc,Iso.inv_hom_id_assoc,complexFibreMap_projection]

private theorem v_isOpenImmersion : IsOpenImmersion (v Y c M).left := by
  let : IsOpenImmersion (complexFibreMap Y.parameter (s c) Y.openChart).left :=
    complexFibreMap_isOpenImmersion Y.parameter (s c) Y.openChart Y.chartOpen
  let : IsIso (eF Y c M).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (eF Y c M).inv))
  change IsOpenImmersion ((complexFibreMap Y.parameter (s c) Y.openChart).left ≫ (eF Y c M).inv.left)
  infer_instance

private theorem markedPoint_compact (x : schemeComplexPoints (A Y c)) :
    ((β Y g c hc M) (schemeComplexPoints.map (v Y c M) x)).val.val =
      schemeComplexPoints.map Y.openChart (schemeComplexPoints.map (j Y c) x) := by
  change schemeComplexPoints.map (k Y c M) (schemeComplexPoints.map (v Y c M) x) = _
  rw [← schemeComplexPoints.map_comp,v_compactProjection,schemeComplexPoints.map_comp]

private def markedPointToAnalytic (x : schemeComplexPoints (A Y c)) : U Y g c hc :=
  let y := (β Y g c hc M) (schemeComplexPoints.map (v Y c M) x)
  ⟨⟨y.val,⟨schemeComplexPoints.map (j Y c) x,(markedPoint_compact Y g c hc M x).symm⟩⟩,y.property⟩

private theorem markedPointToAnalytic_continuous :
    Continuous (markedPointToAnalytic Y g c hc M) :=
  ((continuous_subtype_val.comp ((β Y g c hc M).continuous.comp
    (schemeComplexPoints.continuous_map (v Y c M)))).subtype_mk _).subtype_mk _

private theorem markedPointToAnalytic_bijective : Function.Bijective (markedPointToAnalytic Y g c hc M) := by
  let : IsOpenImmersion (v Y c M).left := v_isOpenImmersion Y c M
  have hv := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (v Y c M)).injective
  constructor
  · intro a b h
    apply hv
    apply (β Y g c hc M).injective
    exact congrArg (incl Y g c hc) h
  · intro a
    have ha : a.val.val.val ∈ Set.range (schemeComplexPoints.map Y.openChart) := a.val.property
    obtain ⟨z,hz⟩ := ha
    have ht : schemeComplexPoints.map (Y.openChart ≫ Y.parameter) z = s c := by
      rw [schemeComplexPoints.map_comp]
      rw [hz]
      exact congrArg Subtype.val a.property
    obtain ⟨x,hx⟩ := exists_complexFibrePoint_of_image (Y.openChart ≫ Y.parameter) (s c) z ht
    refine ⟨x,Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    change ((β Y g c hc M) (schemeComplexPoints.map (v Y c M) x)).val.val = _
    rw [markedPoint_compact,hx,hz]

/-- The original algebraic marked fibre identifies with the marked
topological fibre on the chosen principal open. -/
def gaussianMarkedFibreAnalyticComparison : schemeComplexPoints (A Y c) ≃ₜ U Y g c hc := by
  let e := Equiv.ofBijective _ (markedPointToAnalytic_bijective Y g c hc M)
  let : IsOpenImmersion (v Y c M).left := v_isOpenImmersion Y c M
  refine ⟨e,markedPointToAnalytic_continuous Y g c hc M, ?_⟩
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (v Y c M)).isEmbedding.continuous_iff.mpr
  have h : schemeComplexPoints.map (v Y c M) ∘ e.symm = (β Y g c hc M).symm ∘ incl Y g c hc := by
    funext x
    apply (β Y g c hc M).injective
    rw [Function.comp_apply,Function.comp_apply,Homeomorph.apply_symm_apply]
    exact congrArg (incl Y g c hc) (e.apply_symm_apply x)
  exact h ▸ ((β Y g c hc M).symm.continuous.comp (incl Y g c hc).hom.continuous)

theorem gaussianMarkedFibreAnalyticComparison_inclusion :
    (TopCat.isoOfHomeo (gaussianMarkedFibreAnalyticComparison Y g c hc M)).hom ≫ incl Y g c hc =
      schemeComplexPointsFunctor.map (v Y c M) ≫ (TopCat.isoOfHomeo (β Y g c hc M)).hom := by
  apply TopCat.ext
  intro x
  change incl Y g c hc (markedPointToAnalytic Y g c hc M x) =
    (β Y g c hc M) (schemeComplexPoints.map (v Y c M) x)
  apply Subtype.ext
  rfl

private theorem smoothFibreSign_compactProjection :
    gaussianSmoothFibreSign Y c M ≫ k Y c M = k Y c M ≫ Y.sign := by
  let D := complexFibreEnd Y.parameter (s c) Y.sign Y.signParameter
  have hD : D ≫ k₀ Y c = k₀ Y c ≫ Y.sign := by
    apply Over.OverMorphism.ext
    exact complexFibreEnd_fst Y.parameter (s c) Y.sign Y.signParameter
  change ((eF Y c M).hom ≫ D ≫ (eF Y c M).inv) ≫ (eF Y c M).hom ≫ k₀ Y c = _
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,hD,← Category.assoc]

theorem gaussianSmoothFibreAnalyticComparison_sign :
    schemeComplexPointsFunctor.map (gaussianSmoothFibreSign Y c M) ≫ (TopCat.isoOfHomeo (β Y g c hc M)).hom =
      (TopCat.isoOfHomeo (β Y g c hc M)).hom ≫ fibreEndomorphism (f Y g) (d Y g) (hd Y g) (t g c hc) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change schemeComplexPoints.map (k Y c M) (schemeComplexPoints.map (gaussianSmoothFibreSign Y c M) x) =
    schemeComplexPoints.map Y.sign (schemeComplexPoints.map (k Y c M) x)
  rw [← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,smoothFibreSign_compactProjection]

#print axioms gaussianMarkedFibreAnalyticComparison_inclusion
#print axioms gaussianSmoothFibreAnalyticComparison_sign

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
