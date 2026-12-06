import MumfordUpstream.CubicRegularProjectiveResolution
import MumfordUpstream.CompactWeightFourQuotient
import MumfordUpstream.CubicAlgebraicRegularIHSign

/-! Realize cubic intersection cohomology as the pure quotient of a
smooth projective resolution by its actual Betti restriction kernel. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Opposite Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.PureHodgeTransport MumfordUpstream.CompactWeightFourQuotient
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
    range (movingSectionAmbientPoint q.rows q.2))

theorem cubicIH4ToAlgebraicRegularBetti_injective :
    Function.Injective (cubicIH4ToAlgebraicRegularBetti q hJ).hom := by
  let e : cubicFamilyRegularTop q ≅ schemePointSpace (movingCubicRegularOver q hJ) :=
    TopCat.isoOfHomeo (movingCubicRegularPointHomeomorph q hJ)
  let g := Functor.singularCohomologyPullback Q e.inv 4
  let : IsIso g := inferInstanceAs (IsIso ((Functor.singularCohomologyFunctor Q 4).map e.inv.op))
  have h := (ConcreteCategory.bijective_of_isIso g).injective
  exact h.comp (cubicFamilyIH4ToRegularBetti_injective q hJ)

variable (W : Variety) (u : movingCubicRegularOver q hJ ⟶ W.toOver)
  (hI : (schemeBettiMap Q 4 u).hom.range = (cubicIH4ToAlgebraicRegularBetti q hJ).hom.range)

def cubicResolvedIH4Equiv :
    cubicFamilyIntersectionCohomology q 4 ≃ₗ[ℚ] (schemeBettiMap Q 4 u).hom.range := by
  let f := (cubicIH4ToAlgebraicRegularBetti q hJ).hom.codRestrict (schemeBettiMap Q 4 u).hom.range
    (fun x => hI.symm ▸ LinearMap.mem_range_self _ x)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    exact cubicIH4ToAlgebraicRegularBetti_injective q hJ (congrArg Subtype.val h)
  · intro x
    have hx : x.val ∈ (cubicIH4ToAlgebraicRegularBetti q hJ).hom.range := hI ▸ x.property
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,Subtype.ext hy⟩

theorem cubicResolvedIH4Equiv_val (x : cubicFamilyIntersectionCohomology q 4) :
    (cubicResolvedIH4Equiv q hJ W u hI x).val = cubicIH4ToAlgebraicRegularBetti q hJ x := rfl

/-- The pure structure comes from the kernel of the actual restriction,
and is transported by the canonical intersection-cohomology restriction. -/
def cubicResolvedIntersectionPure (hK : RestrictionKernelStable W u) :
    Pure (cubicFamilyIntersectionCohomology q 4) 4 :=
  pullbackPure (cubicResolvedIH4Equiv q hJ W u hI) (fromCompactification W u hK).pureStructure

theorem cubicResolvedIntersectionPure_hodgeClasses_map
    (hK : RestrictionKernelStable W u) [FiniteDimensional ℚ (W.rationalCohomology 4)]
    (P : PurePolarization (compactPureFour W)) :
    ((cubicResolvedIntersectionPure q hJ W u hI hK).hodgeClasses 2).map
      (cubicIH4ToAlgebraicRegularBetti q hJ).hom ≤ compactHodgeRestrictionImage W u 2 := by
  let e := cubicResolvedIH4Equiv q hJ W u hI
  let H := fromCompactification W u hK
  rw [← fromCompactification_hodgeClasses W u hK P]
  rintro _ ⟨x,hx,rfl⟩
  have h : e x ∈ H.pureStructure.hodgeClasses 2 := by
    change complexifyEquiv e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ H.pureStructure.piece 2 2 at hx
    change ((1 : ℂ) ⊗ₜ[ℚ] e x) ∈ H.pureStructure.piece 2 2
    have he : complexifyEquiv e ((1 : ℂ) ⊗ₜ[ℚ] x) = (1 : ℂ) ⊗ₜ[ℚ] e x :=
      LinearMap.baseChange_tmul (A := ℂ) e.toLinearMap 1 x
    rwa [he] at hx
  exact ⟨e x,h,cubicResolvedIH4Equiv_val q hJ W u hI x⟩

/-- The native intersection Hodge classes lift to the compact Hodge
classes of every model of a marked affine chart in the regular cubic. -/
theorem cubicResolvedIntersectionPure_hodgeClasses_map_markedOpen
    (hK : RestrictionKernelStable W u) [FiniteDimensional ℚ (W.rationalCohomology 4)]
    (P : PurePolarization (compactPureFour W))
    {T : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (k : T ⟶ movingCubicRegularOver q hJ) [IsOpenImmersion k.left] [IsOpenImmersion u.left]
    (V : Variety) (v : T ⟶ V.toOver) [IsOpenImmersion v.left]
    (hT : IsIntegral T.left) (hA : IsAffine T.left) (hS : Smooth T.hom)
    (hW : 2 ≤ W.complexDimension) :
    ((cubicResolvedIntersectionPure q hJ W u hI hK).hodgeClasses 2).map
      ((schemeBettiMap Q 4 k).hom.comp (cubicIH4ToAlgebraicRegularBetti q hJ).hom) ≤
      compactHodgeRestrictionImage V v 2 := by
  let : IsOpenImmersion (k ≫ u).left := inferInstanceAs (IsOpenImmersion (k.left ≫ u.left))
  rw [← compactHodgeRestrictionImage_eq_of_commonOpen (k ≫ u) v hT hA hS 2 hW,
    ← compactHodgeRestrictionImage_map W u k 2, Submodule.map_comp]
  exact Submodule.map_mono (cubicResolvedIntersectionPure_hodgeClasses_map q hJ W u hI hK P)

/-- The involution of the native intersection cohomology preserves the
Hodge pieces transported from the equivariant resolution. -/
theorem cubicResolvedIntersectionPure_signPreservesHodge
    (hK : RestrictionKernelStable W u) (d : W.toOver ⟶ W.toOver)
    (hd : u ≫ d = movingCubicRegularAlgebraicSign q hJ ≫ u)
    (p k : ℕ) (x : ℂ ⊗[ℚ] cubicFamilyIntersectionCohomology q 4)
    (hx : x ∈ (cubicResolvedIntersectionPure q hJ W u hI hK).piece p k) :
    ((cubicFamilyIH4Sign q).toLinearMap.baseChange ℂ) x ∈
      (cubicResolvedIntersectionPure q hJ W u hI hK).piece p k := by
  let s := movingCubicRegularAlgebraicSign q hJ
  let t := (schemeBettiMap Q 4 s).hom
  let f := (schemeBettiMap Q 4 u).hom
  let d₄ := pullback d 4
  let e := cubicResolvedIH4Equiv q hJ W u hI
  let g := (cubicIH4ToAlgebraicRegularBetti q hJ).hom
  let σ := (cubicFamilyIH4Sign q).toLinearMap
  have h₁ : f.comp d₄ = t.comp f := by
    have he := congrArg (fun a => (schemeBettiFunctor Q 4).map a.op) hd
    rw [op_comp,op_comp,Functor.map_comp,Functor.map_comp] at he
    exact congrArg ModuleCat.Hom.hom he
  have hs : schemeComplexPointsFunctor.map s =
      (TopCat.isoOfHomeo (movingCubicRegularSignHomeomorph q hJ) :
        schemePointSpace (movingCubicRegularOver q hJ) ≅ schemePointSpace (movingCubicRegularOver q hJ)).hom := by
    apply TopCat.ext
    intro a
    exact congrFun (movingCubicRegularAlgebraicSign_points q hJ) a
  have h₂ : g.comp σ = t.comp g := by
    ext a
    have he := cubicIH4ToAlgebraicRegularBetti_sign q hJ a
    rw [← hs] at he
    exact he
  have hSubF : f.range.subtype.comp f.rangeRestrict = f := rfl
  have hSubE : f.range.subtype.comp e.toLinearMap = g := by
    ext a
    exact cubicResolvedIH4Equiv_val q hJ W u hI a
  have hF (v : ℂ ⊗[ℚ] W.rationalCohomology 4) :
      f.range.subtype.baseChange ℂ (f.rangeRestrict.baseChange ℂ v) = f.baseChange ℂ v := by
    have he := congrArg (LinearMap.baseChange ℂ) hSubF
    rw [LinearMap.baseChange_comp] at he
    exact DFunLike.congr_fun he v
  have hE (v : ℂ ⊗[ℚ] cubicFamilyIntersectionCohomology q 4) :
      f.range.subtype.baseChange ℂ (e.toLinearMap.baseChange ℂ v) = g.baseChange ℂ v := by
    have he := congrArg (LinearMap.baseChange ℂ) hSubE
    rw [LinearMap.baseChange_comp] at he
    exact DFunLike.congr_fun he v
  change (e.toLinearMap.baseChange ℂ) x ∈
    ((compactPureFour W).piece p k).map (f.rangeRestrict.baseChange ℂ) at hx
  change (e.toLinearMap.baseChange ℂ) ((σ.baseChange ℂ) x) ∈
    ((compactPureFour W).piece p k).map (f.rangeRestrict.baseChange ℂ)
  obtain ⟨y,hy,hyx⟩ := hx
  have hy' : (d₄.baseChange ℂ) y ∈ (compactPureFour W).piece p k :=
    MumfordUpstream.ProjectiveBettiPure.projectiveBettiPure_pullback_piece d 4 (by decide) p k y hy
  refine ⟨d₄.baseChange ℂ y,hy',?_⟩
  apply Module.Flat.lTensor_preserves_injective_linearMap f.range.subtype Subtype.val_injective
  have h₁' := congrArg (LinearMap.baseChange ℂ) h₁
  have h₂' := congrArg (LinearMap.baseChange ℂ) h₂
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h₁' h₂'
  calc
    _ = f.baseChange ℂ ((d₄.baseChange ℂ) y) := hF _
    _ = t.baseChange ℂ (f.baseChange ℂ y) := DFunLike.congr_fun h₁' y
    _ = t.baseChange ℂ (g.baseChange ℂ x) :=
      congrArg (t.baseChange ℂ) ((hF y).symm.trans ((congrArg (f.range.subtype.baseChange ℂ) hyx).trans (hE x)))
    _ = g.baseChange ℂ ((σ.baseChange ℂ) x) := (DFunLike.congr_fun h₂' x).symm
    _ = _ := (hE _).symm

theorem cubicResolvedIntersectionPure_piece_map (hK : RestrictionKernelStable W u) (p k : ℕ) :
    ((cubicResolvedIntersectionPure q hJ W u hI hK).piece p k).map
      ((cubicIH4ToAlgebraicRegularBetti q hJ).hom.baseChange ℂ) =
      compactWeightFourPiece W u (p,k) := by
  let f := (schemeBettiMap Q 4 u).hom
  let g := (cubicIH4ToAlgebraicRegularBetti q hJ).hom
  let e := cubicResolvedIH4Equiv q hJ W u hI
  let eC := complexifyEquiv e
  let P := ((compactPureFour W).piece p k).map (f.rangeRestrict.baseChange ℂ)
  have h₀ : f.range.subtype.comp e.toLinearMap = g := by
    ext a
    exact cubicResolvedIH4Equiv_val q hJ W u hI a
  have hE : (f.range.subtype.baseChange ℂ).comp eC.toLinearMap = g.baseChange ℂ := by
    change (f.range.subtype.baseChange ℂ).comp (e.toLinearMap.baseChange ℂ) = _
    rw [← LinearMap.baseChange_comp,h₀]
  change (P.comap eC.toLinearMap).map (g.baseChange ℂ) =
    ((compactPureFour W).piece p k).map (f.baseChange ℂ)
  rw [← hE,Submodule.map_comp,Submodule.map_comap_eq_of_surjective eC.surjective]
  unfold P
  rw [← Submodule.map_comp, ← LinearMap.baseChange_comp]
  rfl

/-- The actual pure structure on the intrinsic cubic group is independent
of the smooth projective resolution of the entire regular locus. -/
theorem cubicResolvedIntersectionPure_piece_eq_of_resolutions
    (loc : ProjectiveBoundaryLocalizationDegreeFive)
    [IsIntegral (movingCubicRegularOver q hJ).left] [Nonempty (movingCubicRegularOver q hJ).left]
    [IsOpenImmersion u.left] (hW : W.complexDimension = 4) (hK : RestrictionKernelStable W u)
    (V : Variety) (v : movingCubicRegularOver q hJ ⟶ V.toOver) [IsOpenImmersion v.left]
    (hV : V.complexDimension = 4)
    (hJ' : (schemeBettiMap Q 4 v).hom.range = (cubicIH4ToAlgebraicRegularBetti q hJ).hom.range)
    (hK' : RestrictionKernelStable V v) (p k : ℕ) :
    (cubicResolvedIntersectionPure q hJ W u hI hK).piece p k =
      (cubicResolvedIntersectionPure q hJ V v hJ' hK').piece p k := by
  have hi : Function.Injective ((cubicIH4ToAlgebraicRegularBetti q hJ).hom.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (cubicIH4ToAlgebraicRegularBetti_injective q hJ)
  apply Submodule.map_injective_of_injective hi
  rw [cubicResolvedIntersectionPure_piece_map,cubicResolvedIntersectionPure_piece_map]
  exact compactWeightFourPiece_eq_of_commonSmoothOpen loc u v inferInstance
    (movingCubicRegularOver_smooth q hJ) hW hV (p,k)

#print axioms cubicResolvedIH4Equiv_val
#print axioms cubicResolvedIntersectionPure_hodgeClasses_map
#print axioms cubicResolvedIntersectionPure_hodgeClasses_map_markedOpen
#print axioms cubicResolvedIntersectionPure_signPreservesHodge
#print axioms cubicResolvedIntersectionPure_piece_eq_of_resolutions

end
end MumfordUpstream.CubicAmbientTopology
