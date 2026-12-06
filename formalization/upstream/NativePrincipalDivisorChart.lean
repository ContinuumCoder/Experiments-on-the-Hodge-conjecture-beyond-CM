import MumfordUpstream.NativePrincipalChartTangency
import MumfordUpstream.NativeChartLogarithmicNumerator
import MumfordUpstream.NativeHolomorphicExteriorPullback
import OAI.AlgebraicGeometry.CycleClass.Thom.Open.InclusionDifferential

/-! The native strict divisor in a normalized affine chart is
holomorphically the ordinary horizontal coordinate open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (Mumford.Cubic.hypersurfaceRing g)] [Algebra.Smooth ℂ (Mumford.Cubic.hypersurfaceRing g)]

private abbrev B := Mumford.Cubic.hypersurfaceRing g
private abbrev X := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ (B A g)
private abbrev D := AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ A (B A g)
  (IsScalarTower.toAlgHom ℂ A (B A g))
private abbrev i := schemeComplexPoints.map (D A g)

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (X A)) (N × ℂ))

abbrev principalAmbientChartOpen : Opens (schemeComplexPoints (X A)) := ⟨Q.source,Q.open_source⟩
abbrev principalNormalChartOpen : Opens (N × ℂ) := ⟨Q.target,Q.open_target⟩
abbrev principalDivisorChartOpen := preimageOpen (D A g) (principalAmbientChartOpen A Q)

variable (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))

include hEquation in
private theorem chartNormalZero_of_divisor (x : principalDivisorChartOpen A g Q) : (Q (i A g x.val)).2 = 0 :=
  (hEquation (i A g x.val) x.property).trans
    ((affinePrincipalDivisorPoint_mem_range_iff A g (i A g x.val)).mp ⟨x.val,rfl⟩)

/-- The actual point map of the divisor in horizontal coordinates. -/
def principalDivisorChartProjection (x : principalDivisorChartOpen A g Q) :
    normalZeroOpen (principalNormalChartOpen A Q) := by
  refine ⟨(Q (i A g x.val)).1,?_⟩
  have h : ((Q (i A g x.val)).1, (0 : ℂ)) = Q (i A g x.val) :=
    Prod.ext rfl (chartNormalZero_of_divisor A g Q hEquation x).symm
  change ((Q (i A g x.val)).1,(0:ℂ)) ∈ Q.target
  exact h.symm ▸ Q.map_source x.property

theorem principalDivisorChartProjection_bijective :
    Function.Bijective (principalDivisorChartProjection A g Q hEquation) := by
  let : IsClosedImmersion (D A g).left := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  constructor
  · intro x y hxy
    have hX : Q (i A g x.val) = Q (i A g y.val) := Prod.ext (congrArg Subtype.val hxy)
      ((chartNormalZero_of_divisor A g Q hEquation x).trans (chartNormalZero_of_divisor A g Q hEquation y).symm)
    have hI := (schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion (D A g)).isEmbedding.injective
    exact Subtype.ext (hI (Q.injOn x.property y.property hX))
  · intro y
    let p := ((y : N),(0 : ℂ))
    let z := Q.symm p
    have hz : z ∈ Q.source := Q.map_target y.property
    have hp : Q z = p := Q.right_inv y.property
    have hEval : RegularFunctions.globalEvaluation z (affineTopEquation A g) = 0 :=
      (hEquation z hz).symm.trans (congrArg Prod.snd hp)
    obtain ⟨x,hx⟩ := (affinePrincipalDivisorPoint_mem_range_iff A g z).mpr hEval
    have hx₀ : i A g x = z := hx
    have hx' : i A g x ∈ Q.source := hx₀.symm ▸ hz
    refine ⟨⟨x,hx'⟩,Subtype.ext ?_⟩
    exact (congrArg (fun v => (Q v).1) hx).trans (congrArg Prod.fst hp)

abbrev Mdivisor := RegularSmoothness.NativeModel (Y A g)
abbrev Mambient := RegularSmoothness.NativeModel (X A)

theorem principalDivisorChartProjection_analytic
    (hQ : ContMDiffOn 𝓘(ℂ,Mambient A) 𝓘(ℂ,N × ℂ) ω Q Q.source) :
    ContMDiff 𝓘(ℂ,Mdivisor A g) 𝓘(ℂ,N) ω (principalDivisorChartProjection A g Q hEquation) := by
  apply (RegularLocusComplement.contMDiff_intoOpen_iff (normalZeroOpen (principalNormalChartOpen A Q))
    (principalDivisorChartProjection A g Q hEquation) ω).mp
  intro x
  let hJ := (IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map (D A g) ω).comp
    (show ContMDiff 𝓘(ℂ,Mdivisor A g) 𝓘(ℂ,Mdivisor A g) ω
      (Subtype.val : principalDivisorChartOpen A g Q → schemeComplexPoints (Y A g)) from contMDiff_subtype_val)
  let fst : ContMDiff 𝓘(ℂ,N × ℂ) 𝓘(ℂ,N) ω (ContinuousLinearMap.fst ℂ N ℂ) :=
    (ContinuousLinearMap.fst ℂ N ℂ).contDiff.contMDiff
  exact (fst _).comp x
    ((hQ.contMDiffAt (Q.open_source.mem_nhds x.property)).comp x (hJ x))

theorem principalDivisorChartProjection_mfderiv_bijective
    (hQ : ContMDiffOn 𝓘(ℂ,Mambient A) 𝓘(ℂ,N × ℂ) ω Q Q.source)
    (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,Mambient A) ω Q.symm Q.target)
    (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (B A g)) (x : principalDivisorChartOpen A g Q) :
    Function.Bijective (mfderiv 𝓘(ℂ,Mdivisor A g) 𝓘(ℂ,N) (principalDivisorChartProjection A g Q hEquation) x) := by
  let I := 𝓘(ℂ,Mdivisor A g)
  let W := principalDivisorChartOpen A g Q
  let p := fun z : schemeComplexPoints (Y A g) => (Q (i A g z)).1
  have h₀ := nativePrincipalChartProjection_mfderiv_bijective A g Q
    ⟨hQ.mdifferentiableOn (by simp), hQ'.mdifferentiableOn (by simp)⟩ hEquation hDim x.val x.property
  have hp : MDifferentiableAt I 𝓘(ℂ,N) p x.val := mdifferentiableAt_of_mfderiv_injective h₀.injective
  have hV : MDifferentiableAt I I (Subtype.val : W → schemeComplexPoints (Y A g)) x :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (ω : ℕ∞ω) ≠ 0)
  have he := RegularLocusComplement.mfderiv_intoOpen_eq (𝕜 := ℂ) («E» := Mdivisor A g) (F := N)
    (normalZeroOpen (principalNormalChartOpen A Q)) (principalDivisorChartProjection A g Q hEquation) x
  change mfderiv I 𝓘(ℂ,N) (principalDivisorChartProjection A g Q hEquation) x =
    mfderiv I 𝓘(ℂ,N) (p ∘ Subtype.val) x at he
  rw [mfderiv_comp x hp hV, OAI.AlgebraicGeometry.CycleClass.Thom.Open.InclusionDifferential.Constructions.Manifold.mfderiv_subtypeVal] at he
  let L : Mdivisor A g →L[ℂ] N := mfderiv I 𝓘(ℂ,N) p x.val
  change (mfderiv I 𝓘(ℂ,N) (principalDivisorChartProjection A g Q hEquation) x : Mdivisor A g →L[ℂ] N) =
    L.comp (ContinuousLinearMap.id ℂ (Mdivisor A g)) at he
  exact (congrArg (fun l : Mdivisor A g →L[ℂ] N => Function.Bijective l) (he.trans L.comp_id)).mpr h₀

/-- The actual divisor chart is the horizontal coordinate open, with
its native complex manifold structure and inverse. -/
def principalDivisorChartDiffeomorph
    (hQ : ContMDiffOn 𝓘(ℂ,Mambient A) 𝓘(ℂ,N × ℂ) ω Q Q.source)
    (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,Mambient A) ω Q.symm Q.target)
    (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (B A g)) :
    Diffeomorph 𝓘(ℂ,Mdivisor A g) 𝓘(ℂ,N) (principalDivisorChartOpen A g Q)
      (normalZeroOpen (principalNormalChartOpen A Q)) ω := by
  apply IsLocalDiffeomorph.diffeomorphOfBijective (f := principalDivisorChartProjection A g Q hEquation)
  · intro x
    exact OAI.AlgebraicGeometry.CycleClass.Thom.AnalyticLocalInverseAt.Constructions.isLocalDiffeomorphAt_of_bijective_mfderiv
      _ x (principalDivisorChartProjection_analytic A g Q hEquation hQ x)
      (principalDivisorChartProjection_mfderiv_bijective A g Q hEquation hQ hQ' hDim x)
  · exact principalDivisorChartProjection_bijective A g Q hEquation

#print axioms principalDivisorChartDiffeomorph

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
