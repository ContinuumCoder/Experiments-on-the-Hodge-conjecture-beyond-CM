import MumfordUpstream.CompactSNCNativeCoordinates
import MumfordUpstream.NormalCrossingHorizontalLift
import MumfordUpstream.NormalCrossingHorizontalPartition

/-! At every point over the smooth parameter open, the actual affine
normal coordinates provide a smooth horizontal lift of the parameter. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set Filter ChartedSpace TopologicalSpace
open Mumford.Betti
open Mumford.Cubic
open MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev P := MvPolynomial Unit ℂ

variable {A B : CS} {W : Variety} {j : A ⟶ W.toOver} (D : CompactSNCBoundary W j)

def CompactSNCBoundary.analyticComponent (i : Fin D.count) : Set W.analyticSpace :=
  {x | x.underlying ∈ range (D.inclusion i).left}

theorem CompactSNCBoundary.isClosed_analyticComponent (i : Fin D.count) :
    IsClosed (D.analyticComponent i) := by
  let : IsClosedImmersion (D.inclusion i).left := D.closedInclusion i
  exact (D.inclusion i).left.isClosedEmbedding.isClosed_range.preimage
    schemeComplexPoints.continuous_underlying

theorem CompactSNCBoundary.exists_nativeJointChart
    (f : W.toOver ⟶ B) (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left]
    (V : B.left.Opens) (x : W.analyticSpace)
    (hxV : f.left x.underlying ∈ V) (hxb : f.left x.underlying ∈ range b.left)
    (hSmooth : Smooth (f.left ∣_ V))
    (hS : ∀ (hs : (D.activeAt x.underlying).Nonempty)
      (k : Fin (D.intersections (D.activeAt x.underlying) hs).count),
      let L := D.intersections (D.activeAt x.underlying) hs
      let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion
          (D.activeAt x.underlying)).subschemeι) (L.overBase k)
      Smooth ((π ≫ f).left ∣_ V) ∨ Disjoint (range (π ≫ f).left) (V : Set B.left)) :
    let s := D.activeAt x.underlying
    let J := {i // i ∈ s}
    let b₀ := (parameterChartOnComplexPoints b).symm ∘ schemeComplexPoints.map f
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph W.analyticSpace (ℂ × ((J → ℂ) × K))),
      x ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,W.analyticModel) 𝓘(ℝ,ℂ × ((J → ℂ) × K)) ∞ c x ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((J → ℂ) × K)) 𝓘(ℝ,W.analyticModel) ∞ c.symm (c x) ∧
      (∀ᶠ y in 𝓝 x, b₀ y = (c y).1) ∧
      ∀ i : J, ∀ᶠ y in 𝓝 x, y ∈ D.analyticComponent i.1 ↔ (c y).2.1 i = 0 := by
  obtain ⟨U,z,a,hz,ha,_,hd,hs,h⟩ := D.exists_jointAffineChart_at f b V x hxV hxb hSmooth hS
  let _ := hd
  let _ := hs
  have hC := CompactSNCBoundary.HasJointAffineChart.toNative D f b U z a (D.activeAt x.underlying) ha h
  subst x
  exact hC

theorem CompactSNCBoundary.exists_localHorizontalTangent
    (f : W.toOver ⟶ B) (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left]
    (V : B.left.Opens) (x : W.analyticSpace)
    (hxV : f.left x.underlying ∈ V) (hxb : f.left x.underlying ∈ range b.left)
    (hSmooth : Smooth (f.left ∣_ V))
    (hS : ∀ (hs : (D.activeAt x.underlying).Nonempty)
      (k : Fin (D.intersections (D.activeAt x.underlying) hs).count),
      let L := D.intersections (D.activeAt x.underlying) hs
      let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion
          (D.activeAt x.underlying)).subschemeι) (L.overBase k)
      Smooth ((π ≫ f).left ∣_ V) ∨ Disjoint (range (π ≫ f).left) (V : Set B.left))
    (θ : ℂ) :
    let I := 𝓘(ℝ,W.analyticModel)
    let b₀ := (parameterChartOnComplexPoints b).symm ∘ schemeComplexPoints.map f
    ∃ (U : Set W.analyticSpace) (_ : IsOpen U) (_ : x ∈ U) (v : (y : W.analyticSpace) → TangentSpace I y),
      (∀ y ∈ U, ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I W.analyticSpace)) y) ∧
      ∀ y ∈ U, mfderiv I 𝓘(ℝ,ℂ) b₀ y (v y) = θ ∧
        ∀ i, y ∈ D.analyticComponent i → v y ∈ tangentOfVanishingIdeal (I := I) (D.analyticComponent i) y := by
  classical
  let s := D.activeAt x.underlying
  let J := {i // i ∈ s}
  obtain ⟨K,hK,hK',c,hx,hA,hInv,hPar,hEq⟩ := D.exists_nativeJointChart f b V x hxV hxb hSmooth hS
  let _ := hK
  let _ := hK'
  let n (i : Fin D.count) (v : (J → ℂ) × K) : ℂ := if h : i ∈ s then v.1 ⟨i,h⟩ else 1
  have hEach (i : Fin D.count) : ∀ᶠ y in 𝓝 x, y ∈ D.analyticComponent i ↔ n i (c y).2 = 0 := by
    by_cases hi : i ∈ s
    · simpa only [n,dif_pos hi] using hEq ⟨i,hi⟩
    · have hx₀ : x ∉ D.analyticComponent i := fun h => hi ((D.mem_activeAt x.underlying i).mpr h)
      filter_upwards [(D.isClosed_analyticComponent i).isOpen_compl.mem_nhds hx₀] with y hy
      change y ∈ D.analyticComponent i ↔ n i (c y).2 = 0
      simp only [n,dif_neg hi,one_ne_zero,iff_false]
      exact hy
  exact normalChart_exists_localHorizontalTangent c _ D.analyticComponent n θ hx
    (hA.of_le (by simp)) (hInv.of_le (by simp)) hPar (Filter.eventually_all.mpr hEach)

#print axioms CompactSNCBoundary.exists_nativeJointChart
#print axioms CompactSNCBoundary.exists_localHorizontalTangent

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
