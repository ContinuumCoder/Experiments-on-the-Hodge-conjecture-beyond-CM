import MumfordUpstream.AffineIdealLocalStratum

/-! The complete list of actual affine strata through a point of a
normal crossings boundary, including their deepest intersection. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti
open MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {A : CS} {W : Variety} {j : A ⟶ W.toOver} (D : CompactSNCBoundary W j)

abbrev CompactSNCBoundary.affineComponentIdeal (U : W.carrier.affineOpens) (a : Fin D.count) :
    Ideal Γ(W.toOver.left,U.1) := (D.inclusion a).left.ker.ideal U

theorem CompactSNCBoundary.intersection_ideal_affine (U : W.carrier.affineOpens)
    (s : Finset (Fin D.count)) :
    (divisorIntersectionIdeal D.component D.inclusion s).ideal U =
      ⨆ a : {a // a ∈ s}, D.affineComponentIdeal U a.1 := by
  rw [divisorIntersectionIdeal, Scheme.IdealSheafData.ideal_iSup, iSup_apply]

private theorem range_component_ker_subscheme (a : Fin D.count) :
    range (D.inclusion a).left.ker.subschemeι = range (D.inclusion a).left := by
  let i : (D.component a).carrier ⟶ W.carrier := (D.inclusion a).left
  let : IsClosedImmersion i := D.closedInclusion a
  exact (Scheme.IdealSheafData.range_subschemeι i.ker).trans
    ((Scheme.Hom.support_ker i).trans i.isClosedEmbedding.isClosed_range.closure_eq)

theorem CompactSNCBoundary.affinePoint_mem_component_iff
    (U : W.carrier.affineOpens) (a : Fin D.count) (x : affineComplexPoints Γ(W.toOver.left,U.1)) :
    (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 x).underlying ∈ range (D.inclusion a).left ↔
      x ∈ range (affineComplexPoints.comap (Ideal.Quotient.mkₐ ℂ (D.affineComponentIdeal U a))) := by
  let U' : W.toOver.left.affineOpens := U
  let I : (W.toOver.left).IdealSheafData := (D.inclusion a).left.ker
  have h := affinePoint_mem_idealSubscheme_iff (X := W.toOver) U' I x
  have hC := range_component_ker_subscheme D a
  exact (Iff.of_eq (congrArg (fun S : Set W.carrier =>
    (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 x).underlying ∈ S) hC.symm)).trans h

theorem CompactSNCBoundary.affineComponent_ringProperties
    (U : W.carrier.affineOpens) (a : Fin D.count) (x : affineComplexPoints Γ(W.toOver.left,U.1))
    (hx : (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 x).underlying ∈
      range (D.inclusion a).left) :
    ∃ (hDomain : IsDomain (Γ(W.toOver.left,U.1) ⧸ D.affineComponentIdeal U a))
      (_ : Algebra.Smooth ℂ (Γ(W.toOver.left,U.1) ⧸ D.affineComponentIdeal U a)),
      letI := hDomain
      genericDifferentialRank ℂ (Γ(W.toOver.left,U.1) ⧸ D.affineComponentIdeal U a) =
        (D.component a).complexDimension := by
  let I := (D.inclusion a).left.ker
  let R := Γ(W.toOver.left,U.1) ⧸ I.ideal U
  let : IsClosedImmersion (D.inclusion a).left := D.closedInclusion a
  obtain ⟨w,hw,h⟩ := exists_closedImmersionAffineOpen_map (D.inclusion a).left U
  let : IsOpenImmersion w := hw
  obtain ⟨y,hy⟩ := (D.affinePoint_mem_component_iff U a x).mp hx
  let : Nonempty (Spec (.of R)) := ⟨y.toPrimeSpectrum⟩
  have hOver := affineQuotient_map_over U I (D.inclusion a) w h
  obtain ⟨hd,hs⟩ := affineVarietyOpen_ringProperties (D.component a) w hOver
  let _ := hd
  let _ := hs
  let w' : affineSchemeOver ℂ R ⟶ (D.component a).toOver := Over.homMk w hOver
  let : IsOpenImmersion w'.left := hw
  exact ⟨hd,hs,affineVarietyOpen_genericDifferentialRank (D.component a) w' y⟩

/-- The affine ring of the deepest intersection through a complex
point is the quotient by the sum of the actual divisor ideals. -/
theorem CompactSNCBoundary.affineIntersection_openImmersion
    (U : W.carrier.affineOpens) (s : Finset (Fin D.count)) (hs : s.Nonempty)
    (k : Fin (D.intersections s hs).count)
    (hRange : (U.1 : Set W.carrier) ∩ range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι ⊆
      range ((D.intersections s hs).inclusion k ≫
        (divisorIntersectionIdeal D.component D.inclusion s).subschemeι)) :
    let L := D.intersections s hs
    let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
      (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion s).subschemeι) (L.overBase k)
    let I := ⨆ a : {a // a ∈ s}, D.affineComponentIdeal U a.1
    ∃ v : affineSchemeOver ℂ (Γ(W.toOver.left,U.1) ⧸ I) ⟶ (L.piece k).toOver,
      IsOpenImmersion v.left ∧ v ≫ π =
        affineAlgHomOverSpecEquiv ℂ Γ(W.toOver.left,U.1) (Γ(W.toOver.left,U.1) ⧸ I)
          (Ideal.Quotient.mkₐ ℂ I) ≫ schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2 := by
  dsimp only
  let I₀ : W.toOver.left.IdealSheafData := divisorIntersectionIdeal D.component D.inclusion s
  let L := D.intersections s hs
  let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk (L.inclusion k ≫ I₀.subschemeι) (L.overBase k)
  let : IsOpenImmersion (L.inclusion k) := L.openInclusion k
  have h : ∃ v : affineSchemeOver ℂ (Γ(W.toOver.left,U.1) ⧸ I₀.ideal U) ⟶ (L.piece k).toOver,
      IsOpenImmersion v.left ∧
      v ≫ π = affineAlgHomOverSpecEquiv ℂ Γ(W.toOver.left,U.1) (Γ(W.toOver.left,U.1) ⧸ I₀.ideal U)
        (Ideal.Quotient.mkₐ ℂ (I₀.ideal U)) ≫ schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2 := by
    obtain ⟨v,hv,hEq⟩ := exists_idealAffineOpenFactor I₀ U (L.inclusion k) hRange
    have h₀ : v ≫ π.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I₀.ideal U))) ≫ U.2.fromSpec := hEq
    let v' : affineSchemeOver ℂ (Γ(W.toOver.left,U.1) ⧸ I₀.ideal U) ⟶ (L.piece k).toOver :=
      Over.homMk v (affineQuotient_map_over U I₀ π v h₀)
    exact ⟨v',hv,Over.OverMorphism.ext h₀⟩
  exact D.intersection_ideal_affine U s ▸ h

theorem CompactSNCBoundary.affineIntersection_ringProperties
    (U : W.carrier.affineOpens) (s : Finset (Fin D.count)) (hs : s.Nonempty)
    (k : Fin (D.intersections s hs).count)
    (hRange : (U.1 : Set W.carrier) ∩ range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι ⊆
      range ((D.intersections s hs).inclusion k ≫
        (divisorIntersectionIdeal D.component D.inclusion s).subschemeι))
    (x : affineComplexPoints Γ(W.toOver.left,U.1))
    (hx : (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 x).underlying ∈
      range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι) :
    let I := ⨆ a : {a // a ∈ s}, D.affineComponentIdeal U a.1
    ∃ (hDomain : IsDomain (Γ(W.toOver.left,U.1) ⧸ I))
      (_ : Algebra.Smooth ℂ (Γ(W.toOver.left,U.1) ⧸ I))
      (y : affineComplexPoints (Γ(W.toOver.left,U.1) ⧸ I)),
      y.comp (Ideal.Quotient.mkₐ ℂ I) = x ∧
      letI := hDomain
      genericDifferentialRank ℂ (Γ(W.toOver.left,U.1) ⧸ I) =
        ((D.intersections s hs).piece k).complexDimension := by
  dsimp only
  let L := D.intersections s hs
  let R := Γ(W.toOver.left,U.1)
  let I := ⨆ a : {a // a ∈ s}, D.affineComponentIdeal U a.1
  let q := Ideal.Quotient.mkₐ ℂ I
  let U' : W.toOver.left.affineOpens := U
  let I₀ : W.toOver.left.IdealSheafData := divisorIntersectionIdeal D.component D.inclusion s
  have hx' : x ∈ range (affineComplexPoints.comap q) := by
    have h := (affinePoint_mem_idealSubscheme_iff (X := W.toOver) U' I₀ x).mp hx
    change x ∈ range (affineComplexPoints.comap
      (Ideal.Quotient.mkₐ ℂ (⨆ a : {a // a ∈ s}, D.affineComponentIdeal U a.1)))
    rwa [← D.intersection_ideal_affine U s]
  obtain ⟨y,hy⟩ := hx'
  obtain ⟨v,hv,_⟩ := D.affineIntersection_openImmersion U s hs k hRange
  let : IsOpenImmersion v.left := hv
  let : Nonempty (Spec (.of (R ⧸ I))) := ⟨y.toPrimeSpectrum⟩
  obtain ⟨hD,hSm⟩ := affineVarietyOpen_ringProperties (L.piece k) (R := CommRingCat.of (R ⧸ I)) v.left v.w
  let _ := hD
  let _ := hSm
  exact ⟨hD,hSm,y,hy,affineVarietyOpen_genericDifferentialRank (L.piece k) v y⟩

#print axioms CompactSNCBoundary.affineComponent_ringProperties
#print axioms CompactSNCBoundary.affineIntersection_openImmersion
#print axioms CompactSNCBoundary.affineIntersection_ringProperties

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
