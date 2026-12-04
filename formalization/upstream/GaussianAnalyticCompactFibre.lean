import MumfordUpstream.GaussianRestrictedSchemePoints
import MumfordUpstream.ProjectiveFibreInvolution
import MumfordUpstream.CurveFiberStalk

/-! The genuine scheme fibre of the compact Gaussian family identifies
with the analytic fibre over the same value on the principal open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev B := compactPeriodParameterLine
private abbrev V (g : ℂ[X]) := gaussianPrincipalAnalyticParameter g
private abbrev U (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
  (s : schemeComplexPoints B) (hs : schemeComplexPoints.underlying s ∈ U g)
  (F : Variety) (e : F.toOver ≅ actualComplexFibre Y.parameter s)

include hs in
theorem nativeFibreParameter_mem_principal : s ∈ V g := by
  change s ∈ gaussianPrincipalAnalyticParameter g
  rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen]
  exact hs

private abbrev t : TopCat.of (V g) := ⟨s,nativeFibreParameter_mem_principal g s hs⟩
private abbrev j := e.hom ≫ complexFibreProjection Y.parameter s
private abbrev P := fiberSpace (gaussianPrincipalRestrictedMap Y g) (t g s hs)
private abbrev T := gaussianPrincipalTotalOpen Y g

private theorem fibrePointImage (x : F.analyticSpace) : gaussianAnalyticParameter Y (pointsMap (j Y s F e) x) = s := by
  change schemeComplexPoints.map Y.parameter (schemeComplexPoints.map (j Y s F e) x) = s
  rw [schemeComplexPoints.map_comp]
  exact complexFibreProjection_image Y.parameter s (schemeComplexPoints.map e.hom x)

private def fibreMap : F.analyticSpace → P Y g s hs := fun x =>
  ⟨⟨pointsMap (j Y s F e) x,by
      change gaussianAnalyticParameter Y (pointsMap (j Y s F e) x) ∈ V g
      rw [fibrePointImage Y s F e x]
      exact nativeFibreParameter_mem_principal g s hs⟩,
    Subtype.ext (fibrePointImage Y s F e x)⟩

private theorem fibreMap_bijective : Function.Bijective (fibreMap Y g s hs F e) := by
  constructor
  · intro x y hxy
    have h : schemeComplexPoints.map (complexFibreProjection Y.parameter s) (schemeComplexPoints.map e.hom x) =
        schemeComplexPoints.map (complexFibreProjection Y.parameter s) (schemeComplexPoints.map e.hom y) := by
      change pointsMap (j Y s F e) x = pointsMap (j Y s F e) y
      exact congrArg (fun z : P Y g s hs => z.val.val) hxy
    have h₁ := complexFibreProjection_points_injective Y.parameter s h
    have h₂ := congrArg (schemeComplexPoints.map e.inv) h₁
    rw [← schemeComplexPoints.map_comp, ← schemeComplexPoints.map_comp,e.hom_inv_id] at h₂
    exact h₂
  · intro x
    have hx : schemeComplexPoints.map Y.parameter x.val.val = s :=
      congrArg Subtype.val x.property
    obtain ⟨z,hz⟩ := exists_complexFibrePoint_of_image Y.parameter s x.val.val hx
    refine ⟨schemeComplexPoints.map e.inv z,Subtype.ext (Subtype.ext ?_)⟩
    change schemeComplexPoints.map (e.hom ≫ complexFibreProjection Y.parameter s)
      (schemeComplexPoints.map e.inv z) = x.val.val
    rw [← schemeComplexPoints.map_comp, e.inv_hom_id_assoc]
    exact hz

/-- Restricting to the principal open keeps the whole selected compact
fibre, with its original scheme topology on complex points. -/
def gaussianCompactFibreHomeomorph : F.analyticSpace ≃ₜ P Y g s hs := by
  letI : CompactSpace F.analyticSpace := inferInstance
  letI : T2Space (schemeComplexPointsFunctor.obj Y.W.toOver) := inferInstanceAs (T2Space Y.W.analyticSpace)
  letI : T2Space (gaussianPrincipalTotalSpace Y g) := (T Y g).isOpenEmbedding.isEmbedding.t2Space
  letI : T2Space (P Y g s hs) := inferInstanceAs
    (T2Space {x : gaussianPrincipalTotalSpace Y g // gaussianPrincipalRestrictedMap Y g x = t g s hs})
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (fibreMap_bijective Y g s hs F e))
  change Continuous (fibreMap Y g s hs F e)
  exact (((pointsMap (j Y s F e)).hom.continuous).subtype_mk _).subtype_mk _

theorem gaussianCompactFibreHomeomorph_inclusion :
    (TopCat.isoOfHomeo (gaussianCompactFibreHomeomorph Y g s hs F e)).hom ≫
      fiberInclusion (gaussianPrincipalRestrictedMap Y g) (t g s hs) ≫ (T Y g).inclusion' =
        pointsMap (j Y s F e) := by
  ext x
  rfl

#print axioms gaussianCompactFibreHomeomorph_inclusion

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
