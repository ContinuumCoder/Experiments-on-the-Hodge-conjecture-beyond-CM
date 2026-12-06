import MumfordUpstream.CurveTestLogCompactification
import MumfordUpstream.GaussianHilbertCoverOpen
import MumfordUpstream.ProjectiveLineGenericSmoothness
import MumfordUpstream.BettiPushforward
import MumfordUpstream.GaussianFiniteParameterMembership

/-! The finitely many compact surface tests acquire one common smooth
parameter open, and log resolution preserves their ranges there. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.CurveConstantExtension
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev B := compactPeriodParameterLine
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev map {X Y : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

/-- Retain exactly the horizontal tests and preserve their total
scheme images over the common good open. -/
theorem exists_commonSmoothLogSurfaceTests {I : Type} [Finite I] {W : Variety}
    (f : W.toOver ⟶ B) (R : I → Variety) (a : ∀ i, (R i).toOver ⟶ W.toOver)
    (hR : ∀ i, (R i).complexDimension = 3)
    (resolve : EquivariantProjectiveLogResolutionForInvolution)
    (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ (g' : ℂ[X]) (_ : g' ≠ 0) (_ : g ∣ g')
      (L : {i // DenseRange (a i ≫ f).left} → Variety) (u : ∀ i, (L i).toOver ⟶ W.toOver),
      (∀ i, (L i).complexDimension = 3 ∧ IsDominant (u i ≫ f).left ∧
        Smooth ((u i ≫ f).left ∣_ S g') ∧
        HasConnectedPreimageBasis ((Opens.map (map (u i ≫ f))).obj (schemeAnalyticOpen B (S g'))).inclusion') ∧
      ∀ z : W.carrier, f.left z ∈ S g' → (∃ i, z ∈ Set.range (a i).left) →
        ∃ i, z ∈ Set.range (u i).left := by
  classical
  let _ : IrreducibleSpace B.left := by
    let j : Spec (.of ℂ[X]) ⟶ B.left := finiteParameterChartOver.left
    have h := (IrreducibleSpace.isIrreducible_univ (Spec (.of ℂ[X]))).image j j.continuous.continuousOn
    rw [Set.image_univ] at h
    have h' := h.closure
    have hj : DenseRange j := finiteParameterChart_isDominant.denseRange
    rw [hj.closure_eq] at h'
    exact (irreducibleSpace_def _).mpr h'
  obtain ⟨k,hk,_,hkData⟩ := exists_commonSmoothProperPrincipalOpen
    genericSmoothnessOverComplexProjectiveLine R (fun i => a i ≫ f)
  let g' := g * k
  have hg' : g' ≠ 0 := mul_ne_zero hg hk
  have hLe : S g' ≤ S k := gaussianPrincipalParameterOpen_le_of_dvd (dvd_mul_left k g)
  obtain ⟨c,hc⟩ := (finite_gaussianPrincipalParameterExcluded g' hg').exists_notMem
  have hNon : (S g' : Set B.left).Nonempty :=
    ⟨_,gaussianPrincipalFinitePoint_underlying_mem g' c hc⟩
  let J := {i // DenseRange (a i ≫ f).left}
  have hData (i : J) := exists_logCompactification_of_smoothParameterOpen resolve (R i.val) (a i.val ≫ f)
    ⟨i.property⟩ (S g') hNon (smooth_restrict_le (a i.val ≫ f).left hLe ((hkData i.val).2.1 i.property))
  choose L q v hq hv hComp hPB hL hDom hSmooth hBasis using hData
  let u (i : J) := q i ≫ a i.val
  refine ⟨g',hg',dvd_mul_right g k,L,u,fun i => ?_,?_⟩
  · change (L i).complexDimension = 3 ∧ IsDominant (u i ≫ f).left ∧ _
    rw [show u i ≫ f = q i ≫ a i.val ≫ f from Category.assoc _ _ _]
    exact ⟨(hL i).trans (hR i.val),hDom i,hSmooth i,hBasis i⟩
  · intro z hz ⟨i,y,hy⟩
    have hp : (a i ≫ f).left y ∈ S g' := by
      change f.left ((a i).left y) ∈ S g'
      rwa [hy]
    have hd : DenseRange (a i ≫ f).left := by
      by_contra hn
      exact Set.disjoint_left.mp ((hkData i).2.2 hn) (Set.mem_range_self y) (hLe hp)
    let j : J := ⟨i,hd⟩
    let y' : (a i ≫ f).left ⁻¹ᵁ S g' := ⟨y,hp⟩
    have hQ : (q j).left ((v j).left y') = y := congrArg
      (fun e => e.left y') (hComp j)
    refine ⟨j,(v j).left y',?_⟩
    change (a i).left ((q j).left ((v j).left y')) = z
    rw [hQ,hy]

#print axioms exists_commonSmoothLogSurfaceTests

/-- After any further principal shrinking, the same horizontal tests
can be compactified over the new open without changing their scheme
images there. -/
theorem exists_logSurfaceTests_after_principalRestriction
    {I : Type} {W : Variety} (f : W.toOver ⟶ B)
    (R : I → Variety) (a : ∀ i, (R i).toOver ⟶ W.toOver)
    (hR : ∀ i, (R i).complexDimension = 3)
    (hDom : ∀ i, IsDominant (a i ≫ f).left)
    (resolve : EquivariantProjectiveLogResolutionForInvolution)
    {d g : ℂ[X]} (hg : g ≠ 0) (h : d ∣ g)
    (hS : ∀ i, Smooth ((a i ≫ f).left ∣_ S d)) :
    ∃ (L : I → Variety) (u : ∀ i, (L i).toOver ⟶ W.toOver),
      (∀ i, (L i).complexDimension = 3 ∧ IsDominant (u i ≫ f).left ∧
        Smooth ((u i ≫ f).left ∣_ S g) ∧
        HasConnectedPreimageBasis ((Opens.map (map (u i ≫ f))).obj (schemeAnalyticOpen B (S g))).inclusion') ∧
      ∀ (i : I) (z : W.carrier), f.left z ∈ S g → z ∈ Set.range (a i).left → z ∈ Set.range (u i).left := by
  obtain ⟨c,hc⟩ := (finite_gaussianPrincipalParameterExcluded g hg).exists_notMem
  have hNon : (S g : Set B.left).Nonempty :=
    ⟨_,gaussianPrincipalFinitePoint_underlying_mem g c hc⟩
  have hLe : S g ≤ S d := gaussianPrincipalParameterOpen_le_of_dvd h
  have hData (i : I) := exists_logCompactification_of_smoothParameterOpen resolve (R i) (a i ≫ f)
    (hDom i) (S g) hNon (smooth_restrict_le (a i ≫ f).left hLe (hS i))
  choose L q v hq hv hComp hPB hL hD hSmooth hBasis using hData
  let u (i : I) := q i ≫ a i
  refine ⟨L,u,fun i => ?_,?_⟩
  · rw [show u i ≫ f = q i ≫ a i ≫ f from Category.assoc _ _ _]
    exact ⟨(hL i).trans (hR i),hD i,hSmooth i,hBasis i⟩
  · intro i z hz ⟨y,hy⟩
    have hp : (a i ≫ f).left y ∈ S g := by
      change f.left ((a i).left y) ∈ S g
      rwa [hy]
    let y' : (a i ≫ f).left ⁻¹ᵁ S g := ⟨y,hp⟩
    have hQ : (q i).left ((v i).left y') = y :=
      congrArg (fun e => e.left y') (hComp i)
    refine ⟨(v i).left y',?_⟩
    change (a i).left ((q i).left ((v i).left y')) = z
    rw [hQ,hy]

#print axioms exists_logSurfaceTests_after_principalRestriction

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
