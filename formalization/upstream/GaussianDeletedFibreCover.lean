import MumfordUpstream.GaussianMarkedBoundaryCover
import MumfordUpstream.GaussianCofiniteProjectiveFibres
import MumfordUpstream.ProjectiveFibreInvolution
import MumfordUpstream.ProjectiveRationalConnectedness

/-! Projective covers of the actual deleted fibres, classified by
whether they meet the marked Gaussian chart. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Cubic Mumford.Betti
open Mumford.Coniveau (geometricConiveau)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianCompactCubicChart
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev B := compactPeriodParameterLine

structure PureCurveFibreComponentCover {X : Variety} (f : X.toOver ⟶ B) (c : schemeComplexPoints B) where
  count : ℕ
  component : Fin count → Variety
  inclusion : ∀ a, (component a).toOver ⟶ actualComplexFibre f c
  covers : (⋃ a, range (schemeComplexPoints.map (inclusion a))) = Set.univ
  dimension : ∀ a, (component a).complexDimension = 4
  birationalOpen : ∀ a {T : CS} (v : T ⟶ actualComplexFibre f c), IsIntegral T.left →
    IsOpenImmersion v.left →
    (range (schemeComplexPoints.map v) ∩ range (schemeComplexPoints.map (inclusion a))).Nonempty →
    CommonNonemptyOpen (component a).toOver T

/-- Projective resolutions of the reduced irreducible components of a
fibre of a dominant morphism from a smooth projective fivefold to a smooth
curve. Each fibre is a Cartier divisor, and any integral open it meets
has an open in common with the corresponding component resolution. -/
def ClassicalProjectiveCurveFibreResolutions : Prop :=
  ∀ (X : Variety) (_ : X.complexDimension = 5) (f : X.toOver ⟶ B) (_ : IsDominant f.left)
    (c : schemeComplexPoints B), Nonempty (PureCurveFibreComponentCover f c)

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev T (c : ℂ) := actualComplexFibre (Y.openChart ≫ Y.parameter) (finiteParameterPoint c)

private abbrev componentToTotal {c : schemeComplexPoints B}
    (D : PureCurveFibreComponentCover Y.parameter c) (a : Fin D.count) :=
  D.inclusion a ≫ complexFibreProjection Y.parameter c

private theorem component_image_over {c : schemeComplexPoints B}
    (D : PureCurveFibreComponentCover Y.parameter c) (a : Fin D.count) (x : (D.component a).analyticSpace) :
    schemeComplexPoints.map Y.parameter (pointsMap (componentToTotal Y D a) x) = c :=
  complexFibreProjection_image Y.parameter c (schemeComplexPoints.map (D.inclusion a) x)

private theorem component_mem_or_coniveau
    (BS : RationalConnectivityConiveauThree)
    (hRC : ∀ c ≠ 0, ∀ X : Variety, CommonNonemptyOpen X.toOver (T Y c) → RationallyConnected X)
    (c : schemeComplexPoints B) (D : PureCurveFibreComponentCover Y.parameter c) (a : Fin D.count) :
    (∀ x, pointsMap (componentToTotal Y D a) x ∉ range (schemeComplexPoints.map Y.openChart)) ∨
      geometricConiveau (D.component a) 1 3 = ⊤ := by
  rcases nativeParameterPoint_finite_or_infinity c with rfl | ⟨c,rfl⟩
  · exact Or.inl fun x => gaussianParameter_special_fibres_avoid_quotientOpen p Y.model Y.openChart Y.chartModel
      (Or.inr (component_image_over Y D a x))
  by_cases hc : c = 0
  · subst c
    exact Or.inl fun x => gaussianParameter_special_fibres_avoid_quotientOpen p Y.model Y.openChart Y.chartModel
      (Or.inl (component_image_over Y D a x))
  by_cases hAway : ∀ x, pointsMap (componentToTotal Y D a) x ∉ range (schemeComplexPoints.map Y.openChart)
  · exact Or.inl hAway
  obtain ⟨x,hx⟩ := not_forall.mp hAway
  obtain ⟨u,hu⟩ := not_not.mp hx
  let t := finiteParameterPoint c
  let v := complexFibreMap Y.parameter t Y.openChart
  let z := schemeComplexPoints.map (D.inclusion a) x
  have hParam : schemeComplexPoints.map (Y.openChart ≫ Y.parameter) u = t := by
    rw [schemeComplexPoints.map_comp,hu]
    exact component_image_over Y D a x
  obtain ⟨y,hy⟩ := exists_complexFibrePoint_of_image (Y.openChart ≫ Y.parameter) t u hParam
  have hMap : schemeComplexPoints.map v y = z := by
    apply complexFibreProjection_points_injective Y.parameter t
    rw [← schemeComplexPoints.map_comp,complexFibreMap_projection,schemeComplexPoints.map_comp,hy,hu]
    rfl
  have hMeet : (range (schemeComplexPoints.map v) ∩ range (schemeComplexPoints.map (D.inclusion a))).Nonempty :=
    ⟨z,⟨y,hMap⟩,⟨x,rfl⟩⟩
  have hT : IsIntegral (T Y c).left := gaussianFibreOpen_isIntegral Y c hc
  have hv : IsOpenImmersion v.left := complexFibreMap_isOpenImmersion Y.parameter t Y.openChart Y.chartOpen
  exact Or.inr (BS _ (hRC c hc _ (D.birationalOpen a v hT hv hMeet)))

/-- Covers are chosen at the finitely many omitted points of the literal
parameter line. Only the components meeting the marked chart require
rational connectedness. -/
theorem exists_gaussianVerticalCover (resolution : ClassicalProjectiveCurveFibreResolutions)
    (BS : RationalConnectivityConiveauThree) (g : ℂ[X]) (hg : g ≠ 0) (hW : Y.W.complexDimension = 5)
    (hRC : ∀ c ≠ 0, ∀ X : Variety, CommonNonemptyOpen X.toOver (T Y c) → RationallyConnected X) :
    Nonempty (GaussianVerticalCover Y g) := by
  classical
  let Z := (gaussianPrincipalAnalyticParameter g : Set (schemeComplexPoints B))ᶜ
  let : Fintype Z := (gaussianPrincipalAnalyticParameter_complement_finite g hg).fintype
  let D (z : Z) := (resolution Y.W hW Y.parameter (gaussianCompactParameter_isDominant Y) z.val).some
  let J := Σ z : Z, Fin (D z).count
  let k := Fintype.card J
  let e : Fin k ≃ J := (Fintype.equivFin J).symm
  let E (i : J) := (D i.1).component i.2
  let j (i : J) := componentToTotal Y (D i.1) i.2
  have h0 (i : J) : IsProper (j i).left := by
    let φ := (j i).left
    have hWc : IsSeparated Y.W.toOver.hom := inferInstanceAs (IsSeparated Y.W.structureMap)
    let : IsProper (φ ≫ Y.W.toOver.hom) := (j i).w.symm ▸ (E i).presentation.isProper
    exact IsProper.of_comp φ Y.W.toOver.hom
  refine ⟨⟨k,E ∘ e,fun i => j (e i),fun i => h0 (e i),fun i => (D (e i).1).dimension (e i).2,?_,?_⟩⟩
  · intro x hx
    let c : Z := ⟨schemeComplexPoints.map Y.parameter x,hx⟩
    obtain ⟨y,hy⟩ := exists_complexFibrePoint_of_image Y.parameter c.val x rfl
    have hyU : y ∈ ⋃ a, range (schemeComplexPoints.map ((D c).inclusion a)) := by rw [(D c).covers]; trivial
    obtain ⟨a,z,hz⟩ := mem_iUnion.mp hyU
    have hRange : x ∈ range (pointsMap (j (⟨c,a⟩ : J))) := by
      refine ⟨z,?_⟩
      change schemeComplexPoints.map ((D c).inclusion a ≫ complexFibreProjection Y.parameter c.val) z = x
      rw [schemeComplexPoints.map_comp,hz,hy]
    have hReindex : x ∈ range (pointsMap (j (e (e.symm ⟨c,a⟩)))) :=
      (e.apply_symm_apply (⟨c,a⟩ : J)).symm ▸ hRange
    exact mem_iUnion.mpr ⟨e.symm ⟨c,a⟩,hReindex⟩
  · intro i
    exact component_mem_or_coniveau Y BS hRC (e i).1.val (D (e i).1) (e i).2

#print axioms exists_gaussianVerticalCover

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
