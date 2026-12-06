import MumfordUpstream.RationalPencilEndpointFibres
import MumfordUpstream.RationalPencilParameterDegree

/-! The endpoint components in the compact graph and the uniqueness
of their points above the target generic point. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Foundations.Scheme
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev L := compactPeriodParameterLine
private abbrev Γ₀ (A X : Variety) := rationalPencilAmbientVariety A X

abbrev rationalPencilMarkedSection (T : CS) (v : Bool) : T ⟶ T ⨯ L :=
  prod.lift (𝟙 T) (rationalCurveBaseMap T ≫ rationalPencilEndpoint v)

def rationalPencilEndpointEmbedding {A X : Variety} {D : IrreducibleCloseds (rationalPencilAmbient A X).left}
    {T : CS} (j : T ⨯ L ⟶ graphClosureOver D) (v : Bool) :
    T ⟶ (Γ₀ A X).toOver :=
  rationalPencilMarkedSection T v ≫ j ≫
    (Over.homMk (GenericPoint.reducedSupportι D) rfl : graphClosureOver D ⟶ rationalPencilAmbient A X)

theorem rationalPencilEndpointEmbedding_isImmersion {A X : Variety}
    {D : IrreducibleCloseds (rationalPencilAmbient A X).left}
    {T : CS} (j : T ⨯ L ⟶ graphClosureOver D) [IsOpenImmersion j.left] (v : Bool) :
    IsImmersion (rationalPencilEndpointEmbedding j v).left := by
  let u := rationalPencilEndpoint v
  let : IsProper L.hom := parameterLineVariety.presentation.isProper
  let : IsClosedImmersion (u.left ≫ L.hom) := by
    rw [u.w]
    exact MorphismProperty.id_mem (W := @IsClosedImmersion) _
  let : IsClosedImmersion u.left := IsClosedImmersion.of_comp u.left L.hom
  let : IsClosedImmersion (rationalPencilMarkedSection T v).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (rationalPencilSection_isPullback (T := T) u).flip inferInstance
  exact inferInstanceAs (IsImmersion ((rationalPencilMarkedSection T v).left ≫
    j.left ≫ GenericPoint.reducedSupportι D))

/-- Closing the endpoint section in the smooth projective ambient
gives the indicated cycle support, with its original generic point. -/
theorem exists_rationalPencilEndpoint_support {A X : Variety}
    {D : IrreducibleCloseds (rationalPencilAmbient A X).left}
    {T : CS} [IsIntegral T.left] [IsNoetherian T.left]
    (j : T ⨯ L ⟶ graphClosureOver D) [IsOpenImmersion j.left] (v : Bool)
    (p : ℕ) (hDim : TranscendenceDimension.schemeTranscendenceDimension T.hom + p =
      (Γ₀ A X).complexDimension) :
    ∃ C : DimensionCycleSupport (Γ₀ A X) p,
      C.genericPoint = (rationalPencilEndpointEmbedding j v).left (genericPoint T.left) := by
  let N := Γ₀ A X
  let a := rationalPencilEndpointEmbedding j v
  let : IsImmersion a.left := rationalPencilEndpointEmbedding_isImmersion j v
  let W := StratumClosure.integralImageClosure a.left
  have hW := StratumClosure.schemeTranscendenceDimension_eq_imageClosure a.left N.structureMap
  change TranscendenceDimension.schemeTranscendenceDimension (a.left ≫ N.toOver.hom) =
    SupportDimension.supportTranscendenceDimension W N.structureMap at hW
  rw [a.w] at hW
  have hCod := supportDimension_add_dimensionCodimension N W
  rw [← N.complexDimension_eq_transcendenceDimension, ← hW] at hCod
  let C : DimensionCycleSupport N p := ⟨W, Nat.add_left_cancel (hCod.trans hDim.symm)⟩
  refine ⟨C, ?_⟩
  have hg := (genericPoint_spec T.left).image a.left.continuous
  rw [Set.image_univ, ← StratumClosure.integralImageClosure_coe] at hg
  exact C.genericPoint_spec.eq hg

/-- A point of either endpoint fibre above the target generic point
is the image of the unique generic point of the finite parameter. -/
theorem rationalPencilEndpoint_unique_above_generic {A X : Variety}
    {D : IrreducibleCloseds (rationalPencilAmbient A X).left}
    {T : CS} [IsIntegral T.left] {U : X.toOver.left.Opens}
    (π : T ⟶ Over.mk (U.ι ≫ X.toOver.hom))
    (j : T ⨯ L ⟶ graphClosureOver D)
    (hU : genericPoint X.carrier ∈ U)
    (hUnique : ∀ t : T.left, (π.left ≫ U.ι) t = genericPoint X.carrier → t = genericPoint T.left)
    (hBase : j ≫ pencilGraphBase D = (prod.fst : T ⨯ L ⟶ T) ≫ π ≫
      rationalCurveOpenInclusion (X := X.toOver) U)
    (hLine : j ≫ pencilGraphLine D = prod.snd)
    (e : (T ⨯ L).left ≅ ((pencilGraphBase D).left ⁻¹ᵁ U))
    (he : e.hom ≫ ((pencilGraphBase D).left ⁻¹ᵁ U).ι = j.left)
    (v : Bool) (w : (graphClosureOver D).left)
    (hw : (pencilGraphBase D).left w = genericPoint X.carrier)
    (hEnd : (pencilGraphLine D).left w = (rationalPencilEndpoint v).left (IsLocalRing.closedPoint ℂ)) :
    w = j.left ((rationalPencilMarkedSection T v).left (genericPoint T.left)) := by
  let V := (pencilGraphBase D).left ⁻¹ᵁ U
  have hMem : w ∈ V := by change (pencilGraphBase D).left w ∈ U; rwa [hw]
  let z := e.inv ⟨w,hMem⟩
  have hz : j.left z = w := by
    have h := congrArg (fun m : (↑V : Scheme) ⟶ (graphClosureOver D).left => m ⟨w,hMem⟩)
      (e.inv_hom_id_assoc V.ι)
    exact (congrArg (fun m : (↑V : Scheme) ⟶ (graphClosureOver D).left => m ⟨w,hMem⟩)
      (congrArg (fun m => e.inv ≫ m) he)).symm.trans h
  have hLineLeft : j.left ≫ (pencilGraphLine D).left = (prod.snd : T ⨯ L ⟶ L).left :=
    congrArg Over.Hom.left hLine
  have hBaseLeft : j.left ≫ (pencilGraphBase D).left =
      (prod.fst : T ⨯ L ⟶ T).left ≫ π.left ≫ U.ι := congrArg Over.Hom.left hBase
  let u := rationalPencilEndpoint v
  let s := rationalPencilMarkedSection T v
  have hPull := rationalPencilSection_isPullback (T := T) u
  have hW : z ∈ Set.range (pullback.fst (prod.snd : T ⨯ L ⟶ L).left u.left) := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    have h := congrArg (fun m : (T ⨯ L).left ⟶ L.left => m z) hLineLeft
    change (pencilGraphLine D).left (j.left z) = (prod.snd : T ⨯ L ⟶ L).left z at h
    rw [hz,hEnd] at h
    exact h
  obtain ⟨b, hb⟩ := hW
  let t := hPull.isoPullback.inv b
  have ht : s.left t = z :=
    (congrArg (fun m : Limits.pullback (prod.snd : T ⨯ L ⟶ L).left u.left ⟶ (T ⨯ L).left => m b)
      hPull.isoPullback_inv_fst).trans hb
  have hs : s.left ≫ (prod.fst : T ⨯ L ⟶ T).left = 𝟙 T.left :=
    congrArg Over.Hom.left (prod.lift_fst (𝟙 T) (rationalCurveBaseMap T ≫ u))
  have hF : (π.left ≫ U.ι) t = genericPoint X.carrier := by
    have h := congrArg (fun m : (T ⨯ L).left ⟶ X.toOver.left => m (s.left t)) hBaseLeft
    change (pencilGraphBase D).left (j.left (s.left t)) =
      (π.left ≫ U.ι) ((s.left ≫ (prod.fst : T ⨯ L ⟶ T).left) t) at h
    rw [ht,hz,hw,hs] at h
    exact h.symm
  rw [← hUnique t hF, ht, hz]

#print axioms exists_rationalPencilEndpoint_support
#print axioms rationalPencilEndpoint_unique_above_generic

end
end Mumford.Betti
