import MumfordUpstream.GaussianFixedRationalConnectivity
import MumfordUpstream.ProjectiveResolutionOfParameterGraph
import MumfordUpstream.ProjectiveRationalConnectednessBirational
import MumfordUpstream.CommonNonemptyOpenComposition
import MumfordUpstream.GaussianCofiniteProjectiveFibres
import MumfordUpstream.SurjectiveComplexPoints

/-! The affine form of Graber–Harris–Starr used in the proof follows
from its projective form. The resolved graph compactifies the chosen
open, and its general literal fibre has the same rational connectedness. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.SurjectiveComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev B := compactPeriodParameterLine

theorem cofinite_projectiveFibre_smooth (smooth : GenericSmoothnessOverComplexProjectiveLine)
    {R : Variety} (f : R.toOver ⟶ B) (hDom : DenseRange f.left) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad, Smooth (complexProjectiveFibre f (finiteParameterPoint c)).hom := by
  obtain ⟨g,hg,_,M,a,b,hCart,hSm,_,_⟩ := exists_gaussianSmoothProperPrincipalRestriction smooth R f hDom
  refine ⟨{c : ℂ | g.eval c = 0},finite_gaussianPrincipalParameterExcluded g hg,fun c hc => ?_⟩
  let z := (gaussianPrincipalParameterHomeomorph g).symm ⟨c,hc⟩
  have hz : z.left ≫ gaussianPrincipalParameterOpen g = (finiteParameterPoint c).left := by
    have h := gaussianPrincipalParameterHomeomorph_over g z
    rw [(gaussianPrincipalParameterHomeomorph g).apply_symm_apply] at h
    exact congrArg Over.Hom.left h
  let k := pullback.snd a z.left
  let _ : Smooth a := hSm
  let _ : Smooth k := inferInstanceAs (Smooth (pullback.snd a z.left))
  have hSq := (((IsPullback.of_hasPullback a z.left).flip).paste_vert hCart).flip
  rw [hz] at hSq
  let e := hSq.isoPullback
  have he : e.hom ≫ pullback.snd f.left (finiteParameterPoint c).left = k := hSq.isoPullback_hom_snd
  change Smooth (pullback.snd f.left (finiteParameterPoint c).left)
  have hEq : pullback.snd f.left (finiteParameterPoint c).left = e.inv ≫ k := by
    rw [← he,Iso.inv_hom_id_assoc]
  rw [hEq]
  infer_instance

theorem rationalConnectivityFromAffineGeneralFibres_of_projective
    (ghs : RationalConnectivityOverProjectiveLine)
    (smooth : GenericSmoothnessOverComplexProjectiveLine) (density : GeneralFibreOpenDensity)
    (reduced : SmoothComplexSchemeIsReduced) : RationalConnectivityFromAffineGeneralFibres := by
  intro U f hDom hInt _ _ hGood W hOpen
  obtain ⟨S,hS,i,j,hi,hj⟩ := hOpen
  let _ : Nonempty S.left := hS
  let _ : IsIntegral U.left := hInt
  let _ : IsOpenImmersion j.left := hj
  let _ : IsDominant j.left := ⟨j.left.isOpenEmbedding.isOpen_range.dense (range_nonempty j.left)⟩
  let _ : IsDominant f.left := hDom
  let _ : IsDominant (j ≫ f).left := inferInstanceAs (IsDominant (j.left ≫ f.left))
  obtain ⟨R,u,r,q,hu,hr,hq⟩ := exists_projectiveParameterGraph W i (j ≫ f) hi hS
  let _ : IsOpenImmersion u.left := hu
  let _ : IsIntegral R.toOver.left := R.property
  let _ : IsDominant u.left := ⟨u.left.isOpenEmbedding.isOpen_range.dense (range_nonempty u.left)⟩
  have hDense : DenseRange q.left := by
    have hd : DenseRange (u ≫ q).left := by rw [hq]; exact (inferInstance : IsDominant (j ≫ f).left).denseRange
    exact hd.mono (by rintro _ ⟨z,rfl⟩; exact ⟨u.left z,rfl⟩)
  let _ : IsSeparated B.hom := inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let _ : IsProper (q.left ≫ B.hom) := q.w.symm ▸ R.presentation.isProper
  let _ : IsProper q.left := IsProper.of_comp q.left B.hom
  have hqSurj := schemeComplexPoints_map_surjective_of_denseRange q hDense
  obtain ⟨D,hD,hSm⟩ := cofinite_projectiveFibre_smooth smooth q hDense
  obtain ⟨E,hE,hE'⟩ := density q ⟨hDense⟩ u hu u.left.denseRange
  obtain ⟨F,hF,hF'⟩ := hGood
  have hR : RationallyConnected R := by
    apply ghs R q ⟨hDense⟩
    refine ⟨D ∪ E ∪ F,(hD.union hE).union hF,fun c hc => ?_⟩
    let b := finiteParameterPoint c
    let Z := complexProjectiveFibre q b
    let Z₀ := actualComplexFibre (u ≫ q) b
    let Z₁ := actualComplexFibre f b
    let e : Z₀ ≅ actualComplexFibre (j ≫ f) b := eqToIso (congrArg (fun a : S ⟶ B => actualComplexFibre a b) hq)
    let k : Z₀ ⟶ Z₁ := e.hom ≫ complexFibreMap f b j
    let w : Z₀ ⟶ Z := complexFibreMap q b u
    let _ : IsOpenImmersion (complexFibreMap f b j).left := complexFibreMap_isOpenImmersion f b j hj
    let _ : IsOpenImmersion k.left := inferInstanceAs (IsOpenImmersion (e.hom.left ≫ (complexFibreMap f b j).left))
    let _ : IsOpenImmersion w.left := complexFibreMap_isOpenImmersion q b u hu
    have hW : DenseRange w.left := hE' c (fun h => hc (Or.inl (Or.inr h)))
    have hSmZ : Smooth Z.hom := hSm c (fun h => hc (Or.inl (Or.inl h)))
    obtain ⟨hI,D₀,hRC,hOpen₀⟩ := hF' c (fun h => hc (Or.inr h))
    let _ : IsIntegral Z₁.left := hI
    let _ : IsReduced Z.left := reduced Z.hom hSmZ
    obtain ⟨x,hx⟩ := hqSurj b
    have hx' : x.left ≫ q.left = b.left := congrArg Over.Hom.left hx
    let q₀ := pullback.lift x.left (𝟙 _) (hx'.trans (Category.id_comp _).symm)
    let _ : Nonempty Z.left := ⟨q₀ (⊥ : PrimeSpectrum ℂ)⟩
    obtain ⟨z₀⟩ := hW.nonempty
    let _ : Nonempty Z₀.left := ⟨z₀⟩
    let _ : IsIntegral Z₀.left := isIntegral_of_isOpenImmersion k.left
    have hImage : IsIrreducible (range w.left) := by
      have h := (IrreducibleSpace.isIrreducible_univ Z₀.left).image w.left w.left.continuous.continuousOn
      rwa [image_univ] at h
    have hAll : IsIrreducible (univ : Set Z.left) := hW.closure_eq ▸ hImage.closure
    let _ : IrreducibleSpace Z.left := (irreducibleSpace_def _).mpr hAll
    let _ : IsIntegral Z.left := isIntegral_of_irreducibleSpace_of_isReduced Z.left
    let D₁ := complexProjectiveFibre_variety q b hSmZ (inferInstance : IsIntegral Z.left)
    have hOpen₁ : CommonNonemptyOpen Z₁ D₁.toOver := ⟨Z₀,⟨z₀⟩,k,w,inferInstance,inferInstance⟩
    exact ⟨D₁,rationallyConnected_of_commonNonemptyOpen hRC (hOpen₀.trans hOpen₁),⟨Iso.refl _⟩⟩
  exact rationallyConnected_of_commonNonemptyOpen hR ⟨S,hS,u,i,hu,hi⟩

#print axioms rationalConnectivityFromAffineGeneralFibres_of_projective

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
