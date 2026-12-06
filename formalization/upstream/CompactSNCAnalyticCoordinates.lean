import MumfordUpstream.CompactSNCParameterWindow
import MumfordUpstream.AffineRelativeBoundaryChart

/-! In an actual affine window, the parameter and the boundary
components through the point form part of a single analytic chart. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set Filter ChartedSpace
open Mumford.Betti
open MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev P := MvPolynomial Unit ℂ
private abbrev R {W : Variety} (U : W.carrier.affineOpens) := Γ(W.toOver.left,U.1)
private abbrev E {W : Variety} (U : W.carrier.affineOpens) [IsDomain (R U)] :=
  Fin (genericDifferentialRank ℂ (R U)) → ℂ

variable {A B : CS} {W : Variety} {j : A ⟶ W.toOver} (D : CompactSNCBoundary W j)

/-- A joint affine analytic chart with the actual parameter function
and with a literal local equation for every active component. -/
def CompactSNCBoundary.HasJointAffineChart
    (U : W.carrier.affineOpens) [IsDomain (R U)] [Algebra.Smooth ℂ (R U)]
    (s : Finset (Fin D.count)) (x : affineComplexPoints (R U)) (p : R U) : Prop :=
  let c := chartAt (E U) x
  let J := {i // i ∈ s}
  ∃ d : J → R U,
    (∀ i, d i ∈ D.affineComponentIdeal U i.1) ∧
    (∀ i, ∀ᶠ z in 𝓝 x,
      (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z).underlying ∈
        range (D.inclusion i.1).left ↔ z (d i) = 0) ∧
    let g : E U → ℂ × (J → ℂ) := fun z => ((c.symm z) p, fun i => (c.symm z) (d i))
    ∃ e : OpenPartialHomeomorph (E U) ((ℂ × (J → ℂ)) × (fderiv ℂ g (c x)).ker),
      c x ∈ e.source ∧ (∀ z, (e z).1 = g z) ∧
      AnalyticAt ℂ e (c x) ∧ AnalyticAt ℂ e.symm (e (c x))

theorem CompactSNCBoundary.exists_jointChart_of_affineWindow
    (f : W.toOver ⟶ B) (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left]
    (V : B.left.Opens) (U : W.carrier.affineOpens) [IsDomain (R U)] [Algebra.Smooth ℂ (R U)]
    (hU : U.1 ≤ f.left ⁻¹ᵁ V)
    (x : affineComplexPoints (R U))
    (s : Finset (Fin D.count))
    (hs : s.Nonempty) (k : Fin (D.intersections s hs).count)
    (hx : ∀ a ∈ s, (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 x).underlying ∈
      range (D.inclusion a).left)
    (hRange : (U.1 : Set W.carrier) ∩ range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι ⊆
      range ((D.intersections s hs).inclusion k ≫
        (divisorIntersectionIdeal D.component D.inclusion s).subschemeι))
    (a : P →ₐ[ℂ] R U)
    (ha : affineAlgHomOverSpecEquiv ℂ P (R U) a ≫ b =
      schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2 ≫ f)
    (hS : let L := D.intersections s hs
      let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion s).subschemeι) (L.overBase k)
      Smooth ((π ≫ f).left ∣_ V)) :
    D.HasJointAffineChart U s x (a (MvPolynomial.X ())) := by
  classical
  dsimp only [CompactSNCBoundary.HasJointAffineChart]
  let J := {i // i ∈ s}
  let I (i : J) := D.affineComponentIdeal U i.1
  let q := Ideal.Quotient.mkₐ ℂ (⨆ i, I i)
  let c : affineSchemeOver ℂ (R U) ⟶ W.toOver :=
    schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2
  let : IsOpenImmersion c.left := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
  have hDimA : genericDifferentialRank ℂ (R U) = W.complexDimension :=
    affineVarietyOpen_genericDifferentialRank W (R := R U) c x
  have hEach (i : J) := D.affineComponent_ringProperties U i.1 x (hx i.1 i.2)
  choose hDomain hSmooth hRank using hEach
  have hCodim (i : J) : letI := hDomain i
      genericDifferentialRank ℂ (R U ⧸ I i) + 1 = genericDifferentialRank ℂ (R U) := by
    rw [hRank i,hDimA]
    exact D.codimOne i.1
  have hx' : (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 x).underlying ∈
      range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι := by
    rw [D.range_intersection]
    exact mem_iInter.mpr (fun i => hx i.1 i.2)
  obtain ⟨hD,hSm,y,hy,hRankY⟩ := D.affineIntersection_ringProperties U s hs k hRange x hx'
  let _ := hD
  let _ := hSm
  have hDim : genericDifferentialRank ℂ (R U ⧸ (⨆ i, I i)) + Fintype.card J =
      genericDifferentialRank ℂ (R U) := by
    rw [hRankY,hDimA,Fintype.card_coe]
    exact (D.intersections s hs).dimension k
  have hSmoothBase := D.deepest_affine_parameterHom_smooth f b V U hU s hs k hRange a ha hS
  have hBase := affineSmoothParameter_differential_surjective_of_hom (q.comp a) hSmoothBase y ()
  have hChart := exists_affineRelativeBoundaryChart I hDomain hSmooth hCodim hDim y
    (a (MvPolynomial.X ())) hBase
  rw [hy] at hChart
  obtain ⟨d,hd,hZero,e,he,he',hA,hInv⟩ := hChart
  refine ⟨d,hd,fun i => ?_,e,he,he',hA,hInv⟩
  filter_upwards [hZero i] with z hz
  exact (D.affinePoint_mem_component_iff U i.1 z).trans hz

theorem CompactSNCBoundary.hasJointAffineChart_interior
    (U : W.carrier.affineOpens) [IsDomain (R U)] [Algebra.Smooth ℂ (R U)]
    (x : affineComplexPoints (R U)) (p : R U)
    (hp : Function.Surjective (affineNormalDifferential x p)) :
    D.HasJointAffineChart U ∅ x p := by
  classical
  dsimp only [CompactSNCBoundary.HasJointAffineChart]
  let J : Type := {i : Fin D.count // i ∈ (∅ : Finset (Fin D.count))}
  let c := chartAt (E U) x
  let d : J → R U := fun i => (Finset.notMem_empty i.1 i.2).elim
  let u : E U → ℂ := affineComplexPoints.eval p ∘ c.symm
  let g : E U → ℂ × (J → ℂ) := fun z => (u z,fun i => (c.symm z) (d i))
  have hA : AnalyticAt ℂ u (c x) := by
    apply ContDiffAt.analyticAt
    have h := (SmoothAffineMaps.contMDiff_smoothDomain_eval p ω).contMDiffAt (x := x)
    rw [contMDiffAt_iff] at h
    simpa [writtenInExtChartAt,u,c,extChartAt_coe_symm,extChartAt_coe,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using h.2.contDiffAt (by simp)
  have hg : g = fun z => (u z, (0 : J → ℂ)) := by
    funext z
    apply Prod.ext
    · rfl
    · funext i
      exact (Finset.notMem_empty i.1 i.2).elim
  have hG : AnalyticAt ℂ g (c x) := by rw [hg]; exact hA.prod analyticAt_const
  have hU : fderiv ℂ u (c x) = affineNormalDifferential x p := by
    exact (ImmersionChartDerivative.mfderiv_eq_preferredChartDerivative
      ((SmoothAffineMaps.contMDiff_smoothDomain_eval p ω).mdifferentiableAt
        (x := x) (by decide : (ω : ℕ∞ω) ≠ 0))).symm
  have hD : Function.Surjective (fderiv ℂ g (c x)) := by
    have hD := hA.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const (0 : J → ℂ) (c x))
    rw [hg,hD.fderiv,hU]
    intro z
    obtain ⟨w,hw⟩ := hp z.1
    exact ⟨w,Prod.ext hw (funext (fun i => (Finset.notMem_empty i.1 i.2).elim))⟩
  refine ⟨d,fun i => (Finset.notMem_empty i.1 i.2).elim,fun i => (Finset.notMem_empty i.1 i.2).elim,?_⟩
  exact exists_analyticSubmersionCoordinate g (c x) hG hD

#print axioms CompactSNCBoundary.exists_jointChart_of_affineWindow
#print axioms CompactSNCBoundary.hasJointAffineChart_interior

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
