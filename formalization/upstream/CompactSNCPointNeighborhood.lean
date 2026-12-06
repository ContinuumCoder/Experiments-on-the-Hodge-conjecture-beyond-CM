import MumfordUpstream.CompactSNCAnalyticCoordinates
import MumfordUpstream.ProjectiveLineAffineParameterChart

/-! At a boundary point, the chosen affine chart may retain the
original parameter and all of the boundary components there. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set Filter ChartedSpace TopologicalSpace
open Mumford.Betti
open MumfordUpstream.RelativeBoundaryCoordinates
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev P := MvPolynomial Unit ℂ
private abbrev R {W : Variety} (U : W.carrier.affineOpens) := Γ(W.toOver.left,U.1)

variable {A B : CS} {W : Variety} {j : A ⟶ W.toOver} (D : CompactSNCBoundary W j)

theorem CompactSNCBoundary.exists_jointAffineChart_at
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
    ∃ (U : W.carrier.affineOpens) (z : affineComplexPoints (R U)) (a : P →ₐ[ℂ] R U),
      schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z = x ∧
      affineAlgHomOverSpecEquiv ℂ P (R U) a ≫ b =
        schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2 ≫ f ∧
      (∀ i ∉ D.activeAt x.underlying, Disjoint (U.1 : Set W.carrier) (range (D.inclusion i).left)) ∧
      ∃ (hD : IsDomain (R U)) (hSm : Algebra.Smooth ℂ (R U)),
        letI := hD
        letI := hSm
        D.HasJointAffineChart U (D.activeAt x.underlying) z (a (MvPolynomial.X ())) := by
  classical
  let O := f.left ⁻¹ᵁ (V ⊓ b.left.opensRange)
  have hx : x.underlying ∈ O := ⟨hxV,hxb⟩
  obtain ⟨U,hxU,hU,hAvoid,hDeep⟩ := D.exists_affineAt hx
  let s := D.activeAt x.underlying
  let c : affineSchemeOver ℂ (R U) ⟶ W.toOver := schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2
  let : IsOpenImmersion c.left := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
  have hxr : x ∈ range (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2) := by
    rw [schemeComplexPoints.range_affineOpenPointMap]
    exact hxU
  obtain ⟨z,hz⟩ := hxr
  have hcV : U.1 ≤ f.left ⁻¹ᵁ V := fun _ hw => (hU hw).1
  have hcB : range (c ≫ f).left ⊆ range b.left := by
    rintro _ ⟨t,rfl⟩
    exact (hU (U.2.range_fromSpec.le (mem_range_self t))).2
  obtain ⟨a,ha⟩ := exists_affineWindow_parameterHom (c ≫ f) b hcB
  let : Nonempty (Spec (R U)) := ⟨z.toPrimeSpectrum⟩
  obtain ⟨hd,hsm⟩ := affineVarietyOpen_ringProperties W (R := R U) c.left c.w
  let _ := hd
  let _ := hsm
  refine ⟨U,z,a,hz,ha,hAvoid,hd,hsm,?_⟩
  by_cases hs : s.Nonempty
  · let I := divisorIntersectionIdeal D.component D.inclusion s
    let L := D.intersections s hs
    obtain ⟨k,hk⟩ := hDeep hs
    let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk (L.inclusion k ≫ I.subschemeι) (L.overBase k)
    have hxI : x.underlying ∈ range I.subschemeι := by
      rw [D.range_intersection]
      exact mem_iInter.mpr (fun i => (D.mem_activeAt x.underlying i.1).mp i.2)
    have hxπ : x.underlying ∈ range π.left := hk ⟨hxU,hxI⟩
    have hSm : Smooth ((π ≫ f).left ∣_ V) := by
      rcases hS hs k with h | h
      · exact h
      · obtain ⟨r,hr⟩ := hxπ
        exact (Set.disjoint_left.mp h (show f.left x.underlying ∈ range (π ≫ f).left from
          ⟨r,congrArg f.left hr⟩) hxV).elim
    have hMem (p : Fin D.count) (hp : p ∈ s) :
        (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z).underlying ∈ range (D.inclusion p).left :=
      hz.symm ▸ (D.mem_activeAt x.underlying p).mp hp
    exact D.exists_jointChart_of_affineWindow f b V U hcV z s hs k hMem hk a ha hSm
  · have hf : Smooth (c ≫ f).left :=
      smooth_comp_open_landing_in_restriction f.left c.left V hSmooth (U.2.range_fromSpec.trans_le hcV)
    have hSm := affineWindow_parameterHom_smooth (c ≫ f) b a ha hf
    have hD := affineSmoothParameter_differential_surjective_of_hom a hSm z ()
    change D.HasJointAffineChart U s z (a (MvPolynomial.X ()))
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact D.hasJointAffineChart_interior U z _ hD

#print axioms CompactSNCBoundary.exists_jointAffineChart_at

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
