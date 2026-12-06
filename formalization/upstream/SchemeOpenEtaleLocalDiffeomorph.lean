import OAI.AlgebraicGeometry.Cycles.Functoriality.IntrinsicEtale
import MumfordUpstream.RelativeSupportPullback
import MumfordUpstream.BettiPushforwardOpen
import OAI.AlgebraicGeometry.Cycles.Functoriality.ImageOpen
import OAI.AlgebraicGeometry.CycleClass.Thom.Open.InclusionLocalInverse

/-! An étale restriction of a projective morphism is a local analytic
diffeomorphism on the corresponding open subspaces of its projective points. -/

namespace MumfordUpstream.SchemeOpenEtaleLocalDiffeomorph

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Set
open Mumford.Betti MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Open.InclusionLocalInverse.Constructions
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

section Local

variable {E F G M N P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace G P]

private theorem localDiffeomorphAt_of_eventuallyEq {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x)
    (he : f =ᶠ[𝓝 x] g) : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω g x := by
  obtain ⟨φ,hφ,hEQ⟩ := hf
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp he
  let ψ := φ.toOpenPartialHomeomorph.restr U
  have hS : ψ.source = φ.source ∩ U := φ.toOpenPartialHomeomorph.restr_source' U ho
  let ψ' : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) M N ω :=
    { toPartialEquiv := ψ.toPartialEquiv
      open_source := ψ.open_source
      open_target := ψ.open_target
      contMDiffOn_toFun := φ.contMDiffOn_toFun.mono (hS ▸ Set.inter_subset_left)
      contMDiffOn_invFun := φ.contMDiffOn_invFun.mono (by
        intro y hy
        have hs : ψ.symm y ∈ φ.source ∩ U := hS ▸ ψ.map_target hy
        have ht := φ.map_source hs.1
        change φ (ψ.symm y) ∈ φ.target at ht
        change ψ (ψ.symm y) ∈ φ.target at ht
        rwa [ψ.right_inv hy] at ht) }
  refine ⟨ψ',by change x ∈ ψ.source; rw [hS]; exact ⟨hφ,hx⟩, ?_⟩
  intro y hy
  have hy' : y ∈ φ.source ∩ U := hS ▸ hy
  exact (hU hy'.2).symm.trans (hEQ hy'.1)

private theorem isLocalDiffeomorph_of_comp_left {f : M → N} {g : N → P}
    (hc : Continuous f) (hg : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, G) ω g)
    (hgf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, G) ω (g ∘ f)) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ω f := by
  intro x
  have h := hg (f x)
  have H := IsLocalDiffeomorphAt.comp 𝓘(ℂ, F) N (hgf x) h.localInverse_isLocalDiffeomorphAt
  exact localDiffeomorphAt_of_eventuallyEq H
    (h.localInverse_eventuallyEq_left.comp_tendsto (hc.continuousAt (x := x)))

end Local

private abbrev C := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Fd (X : C) [IsIntegral X.left] := Betti.AffineDimension.Realization.functionFieldDifferentialDimension X.hom
private abbrev pts := schemeComplexPoints

private theorem openSchemePointHomeomorph_isLocalDiffeomorph (X : C)
    [IsIntegral X.left] [Smooth X.hom] (U : X.left.Opens) [Nonempty U] :
    let _ : IsIntegral (openSchemeOver X U).left := isIntegral_of_isOpenImmersion U.ι
    let _ : Smooth (openSchemeOver X U).hom := inferInstanceAs (Smooth (U.ι ≫ X.hom))
    IsLocalDiffeomorph 𝓘(ℂ, Fin (Fd (openSchemeOver X U)) → ℂ) 𝓘(ℂ, Fin (Fd X) → ℂ) ω
      (openSchemePointHomeomorph X U) := by
  dsimp only
  let : IsIntegral (openSchemeOver X U).left := isIntegral_of_isOpenImmersion U.ι
  let : Smooth (openSchemeOver X U).hom := inferInstanceAs (Smooth (U.ι ≫ X.hom))
  apply isLocalDiffeomorph_of_comp_left (G := Fin (Fd X) → ℂ)
    (g := (Subtype.val : schemeAnalyticOpen X U → pts X))
    (openSchemePointHomeomorph X U).continuous
  · exact inclusion_localInverse (schemeAnalyticOpen X U)
  · exact ImageOpen.Construction.isLocalDiffeomorph_nativeScheme_openImmersion (openSchemeInclusion X U)

variable {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (U : Y.toOver.left.Opens)

/-- Finite étaleness of the literal algebraic restriction supplies the
analytic hypothesis of the compact surface trace on the same open. -/
theorem inverseImageOpenMap_isLocalDiffeomorph_of_finite_etale
    [Nonempty (f.left ⁻¹ᵁ U)] [IsFinite (f.left ∣_ U)] [Etale (f.left ∣_ U)] :
    IsLocalDiffeomorph 𝓘(ℂ, Fin X.complexDimension → ℂ) 𝓘(ℂ, Fin Y.complexDimension → ℂ) ω
      (inverseImageOpenMap (pointsMap f) (schemeAnalyticOpen Y.toOver U)) := by
  let : IsIntegral X.toOver.left := X.property
  let : IsIntegral Y.toOver.left := Y.property
  let : Smooth X.toOver.hom := X.presentation.smooth
  let : Smooth Y.toOver.hom := Y.presentation.smooth
  let A := f.left ⁻¹ᵁ U
  let V := schemeAnalyticOpen Y.toOver U
  let : Nonempty U := by
    obtain ⟨x⟩ := (inferInstance : Nonempty A)
    exact ⟨⟨f.left x.val,x.property⟩⟩
  let : IsIntegral (openSchemeOver X.toOver A).left := isIntegral_of_isOpenImmersion A.ι
  let : IsIntegral (openSchemeOver Y.toOver U).left := isIntegral_of_isOpenImmersion U.ι
  let : Smooth (openSchemeOver X.toOver A).hom := inferInstanceAs (Smooth (A.ι ≫ X.toOver.hom))
  let : Smooth (openSchemeOver Y.toOver U).hom := inferInstanceAs (Smooth (U.ι ≫ Y.toOver.hom))
  let p := restrictedSchemeMap f U
  let : IsFinite p.left := inferInstanceAs (IsFinite (f.left ∣_ U))
  let : Etale p.left := inferInstanceAs (Etale (f.left ∣_ U))
  let u := openSchemePointHomeomorph X.toOver A
  let v := openSchemePointHomeomorph Y.toOver U
  let u' := (openSchemePointHomeomorph_isLocalDiffeomorph X.toOver A).diffeomorphOfBijective u.bijective
  have e (x : pts (openSchemeOver X.toOver A)) : v (schemeComplexPoints.map p x) =
      inverseImageOpenMap (pointsMap f) V (u x) := by
    apply Subtype.ext
    change schemeComplexPoints.map (openSchemeInclusion Y.toOver U) (schemeComplexPoints.map p x) =
      schemeComplexPoints.map f (schemeComplexPoints.map (openSchemeInclusion X.toOver A) x)
    rw [← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,restrictedSchemeMap_inclusion]
  have hMap : (inverseImageOpenMap (pointsMap f) V : _ → _) = v ∘ schemeComplexPoints.map p ∘ u'.symm := by
    funext x
    have hu : u (u'.symm x) = x := u'.apply_symm_apply x
    exact (congrArg (inverseImageOpenMap (pointsMap f) V) hu).symm.trans (e _).symm
  change IsLocalDiffeomorph 𝓘(ℂ, Fin (Fd X.toOver) → ℂ) 𝓘(ℂ, Fin (Fd Y.toOver) → ℂ) ω
    (inverseImageOpenMap (pointsMap f) V)
  rw [hMap]
  intro x
  have h₁ := u'.symm.isLocalDiffeomorph x
  have h₂ := IntrinsicEtale.Construction.isLocalDiffeomorph_nativeScheme_affineEtale p (u'.symm x)
  have h₃ := openSchemePointHomeomorph_isLocalDiffeomorph Y.toOver U (schemeComplexPoints.map p (u'.symm x))
  exact IsLocalDiffeomorphAt.comp 𝓘(ℂ, Fin (Fd Y.toOver) → ℂ) V
    (IsLocalDiffeomorphAt.comp 𝓘(ℂ, Fin (Fd (openSchemeOver Y.toOver U)) → ℂ) (pts (openSchemeOver Y.toOver U))
      h₁ h₂) h₃

#print axioms inverseImageOpenMap_isLocalDiffeomorph_of_finite_etale

end
end MumfordUpstream.SchemeOpenEtaleLocalDiffeomorph
