import MumfordUpstream.ProjectiveBoundaryAtlasDimensions
import MumfordUpstream.OpenRefinementOfClosedIntersections
import MumfordUpstream.InvariantMarkedSNCAtlas
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral.ComponentFactor

/-! The integral divisor and stratum pieces in a native boundary atlas. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set Mumford.Betti
open OAI.AlgebraicGeometry.Resolution.Blowups.GlobalBoundary.Intersection.Construction
open OAI.AlgebraicGeometry.Resolution.Blowups.Global.MonomialBoundaryAtlas.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev CS := Over ProjectiveSpace.complexBase

variable {W : Variety} {β : Type} (D : β → W.carrier.IdealSheafData) {L : List (Finset β)}
  (A : GlobalMonomialBoundaryAtlas W.structureMap D L)

include A in
private theorem divisorSmooth (i : β) : Smooth ((D i).subschemeι ≫ W.structureMap) := by
  classical
  have he : boundaryIntersectionSheaf D ({i} : Finset β) = D i := by simp [boundaryIntersectionSheaf]
  exact he ▸ GlobalMonomialBoundaryAtlas.intersection_smooth W.structureMap D L A {i}

private def divisorPresentation (i : β) := smoothProjectiveIdealPresentation W (D i) (divisorSmooth D A i)

private abbrev DivisorComponent := Σ i : β, irreducibleComponents (D i).subscheme

private def divisorComponent (c : DivisorComponent D) : Variety :=
  (divisorPresentation D A c.1).componentVariety c.2

private def componentInclusion (c : DivisorComponent D) :
    (divisorComponent D A c).toOver ⟶ W.toOver :=
  Over.homMk ((divisorPresentation D A c.1).componentInclusion c.2 ≫ (D c.1).subschemeι)
    (by rw [Category.assoc]; rfl)

private abbrev pieceIdeal (c : DivisorComponent D) : W.carrier.IdealSheafData :=
  (componentInclusion D A c).left.ker

private instance componentInclusion_closed (c : DivisorComponent D) :
    IsClosedImmersion (componentInclusion D A c).left := inferInstanceAs
  (IsClosedImmersion ((divisorPresentation D A c.1).componentInclusion c.2 ≫ (D c.1).subschemeι))

private theorem divisor_le_piece (c : DivisorComponent D) : D c.1 ≤ pieceIdeal D A c := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (D c.1)]
  exact ((divisorPresentation D A c.1).componentInclusion c.2).le_ker_comp (D c.1).subschemeι

private def pieceIso (c : DivisorComponent D) :
    (divisorComponent D A c).carrier ≅ (pieceIdeal D A c).subscheme :=
  asIso (componentInclusion D A c).left.toImage

private theorem pieceIso_factor (c : DivisorComponent D) :
    (pieceIso D A c).hom ≫ idealSubschemeInclusion (divisor_le_piece D A c) =
      (divisorPresentation D A c.1).componentInclusion c.2 := by
  apply (cancel_mono (D c.1).subschemeι).1
  rw [Category.assoc,idealSubschemeInclusion_over]
  exact (componentInclusion D A c).left.toImage_imageι

private theorem pieceOpen (c : DivisorComponent D) :
    IsOpenImmersion (idealSubschemeInclusion (divisor_le_piece D A c)) := by
  let e := pieceIso D A c
  have he : idealSubschemeInclusion (divisor_le_piece D A c) =
      e.inv ≫ (divisorPresentation D A c.1).componentInclusion c.2 := by
    apply (cancel_epi e.hom).1
    rw [← Category.assoc e.hom e.inv,e.hom_inv_id,Category.id_comp]
    exact pieceIso_factor D A c
  rw [he]
  infer_instance

private theorem pieceInverse_over (c : DivisorComponent D) :
    (pieceIso D A c).inv ≫ (componentInclusion D A c).left = (pieceIdeal D A c).subschemeι := by
  let e := pieceIso D A c
  have h : e.hom ≫ (pieceIdeal D A c).subschemeι = (componentInclusion D A c).left :=
    (componentInclusion D A c).left.toImage_imageι
  change e.inv ≫ (componentInclusion D A c).left = _
  rw [← h,← Category.assoc e.inv,e.inv_hom_id,Category.id_comp]

private theorem iSup_label_eq [DecidableEq β] (s : Finset (DivisorComponent D)) :
    (⨆ i : s, D i.1.1) = boundaryIntersectionSheaf D (s.image Sigma.fst) := by
  classical
  unfold boundaryIntersectionSheaf
  apply le_antisymm
  · apply iSup_le
    intro i
    exact Finset.le_sup (f := D) (Finset.mem_image.mpr ⟨i.1,i.2,rfl⟩)
  · apply Finset.sup_le
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact le_iSup (fun k : s => D k.1.1) ⟨j,hj⟩

private theorem label_injective_when_intersection_nonempty (s : Finset (DivisorComponent D))
    [Nonempty (⨆ i : s, pieceIdeal D A i.1 : W.carrier.IdealSheafData).subscheme] :
    Set.InjOn Sigma.fst (s : Set (DivisorComponent D)) := by
  intro c hc d hd h
  rcases c with ⟨i,c⟩
  rcases d with ⟨j,d⟩
  change i = j at h
  subst j
  by_contra hcd
  have hc₀ : c ≠ d := fun h => hcd (by cases h; rfl)
  let J := ⨆ z : s, pieceIdeal D A z.1
  let x : J.subscheme := Classical.choice inferInstance
  let f := idealSubschemeInclusion (le_iSup (fun z : s => pieceIdeal D A z.1) ⟨⟨i,c⟩,hc⟩)
  let g := idealSubschemeInclusion (le_iSup (fun z : s => pieceIdeal D A z.1) ⟨⟨i,d⟩,hd⟩)
  let eC := pieceIso D A ⟨i,c⟩
  let eD := pieceIso D A ⟨i,d⟩
  let P := divisorPresentation D A i
  have hF : f ≫ eC.inv ≫ P.componentInclusion c =
      g ≫ eD.inv ≫ P.componentInclusion d := by
    apply (cancel_mono (D i).subschemeι).1
    have hC : eC.inv ≫ P.componentInclusion c ≫ (D i).subschemeι = (pieceIdeal D A ⟨i,c⟩).subschemeι :=
      pieceInverse_over D A ⟨i,c⟩
    have hD : eD.inv ≫ P.componentInclusion d ≫ (D i).subschemeι = (pieceIdeal D A ⟨i,d⟩).subschemeι :=
      pieceInverse_over D A ⟨i,d⟩
    have hf : f ≫ (pieceIdeal D A ⟨i,c⟩).subschemeι = J.subschemeι := idealSubschemeInclusion_over _
    have hg : g ≫ (pieceIdeal D A ⟨i,d⟩).subschemeι = J.subschemeι := idealSubschemeInclusion_over _
    simpa only [Category.assoc,hC,hD] using (hf.trans hg.symm)
  have hEq : P.componentInclusion c (eC.inv (f x)) = P.componentInclusion d (eD.inv (g x)) :=
    congrArg (fun k : J.subscheme ⟶ (D i).subscheme => k x) hF
  have hDisj := P.componentInclusionsOfStalkDomains_disjoint P.stalk_isDomain hc₀
  change Disjoint (P.componentInclusion c).opensRange (P.componentInclusion d).opensRange at hDisj
  have hx : P.componentInclusion c (eC.inv (f x)) ∈
      (P.componentInclusion c).opensRange ⊓ (P.componentInclusion d).opensRange :=
    ⟨⟨_,rfl⟩,⟨_,hEq.symm⟩⟩
  rw [hDisj.eq_bot] at hx
  exact hx

private theorem openComponentDim (X Y : Variety) (f : X.toOver ⟶ Y.toOver)
    [IsOpenImmersion f.left] : X.complexDimension = Y.complexDimension := by
  let : IsIntegral X.toOver.left := X.property
  let : IsIntegral Y.toOver.left := Y.property
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion f.left Y.toOver.hom
  rw [f.w] at h
  exact X.complexDimension_eq_transcendenceDimension.trans
    (h.trans Y.complexDimension_eq_transcendenceDimension.symm)

private theorem component_dimension_single (c : DivisorComponent D) :
    (divisorComponent D A c).complexDimension + 1 = W.complexDimension := by
  classical
  have hi : boundaryIntersectionSheaf D ({c.1} : Finset β) = D c.1 := by simp [boundaryIntersectionSheaf]
  have h := boundaryAtlas_component_dimension W D L A {c.1}
  dsimp only at h
  rw [hi] at h
  change ((smoothProjectiveIdealPresentation W (D c.1) (divisorSmooth D A c.1)).componentVariety c.2).complexDimension + 1 = _
  simpa only [Finset.card_singleton] using h (divisorSmooth D A c.1) c.2

private def intersectionPieces (s : Finset (DivisorComponent D)) :
    SmoothIntersectionPieces W (⨆ c : s, pieceIdeal D A c.1) s.card := by
  classical
  let t := s.image Sigma.fst
  let I := boundaryIntersectionSheaf D t
  let J := ⨆ c : s, pieceIdeal D A c.1
  have hSmoothI : Smooth (I.subschemeι ≫ W.structureMap) :=
    GlobalMonomialBoundaryAtlas.intersection_smooth W.structureMap D L A t
  have hExist : ∃ e : J.subscheme ⟶ I.subscheme, IsOpenImmersion e ∧ e ≫ I.subschemeι = J.subschemeι := by
    dsimp only [I,t]
    rw [← iSup_label_eq D s]
    let h (c : s) := divisor_le_piece D A c.1
    exact ⟨idealSubschemeInclusion (iSup_mono h),
      iSup_refinement_isOpenImmersion _ _ h (fun c => pieceOpen D A c.1),idealSubschemeInclusion_over _⟩
  let e := hExist.choose
  let : IsOpenImmersion e := hExist.choose_spec.1
  have hE := hExist.choose_spec.2
  have hSmoothJ : Smooth (J.subschemeι ≫ W.structureMap) := by
    rw [← hE,Category.assoc]
    exact inferInstanceAs (Smooth (e ≫ (I.subschemeι ≫ W.structureMap)))
  let PJ := smoothProjectiveIdealPresentation W J hSmoothJ
  let PI := smoothProjectiveIdealPresentation W I hSmoothI
  refine smoothIntersectionPiecesOfDimension W J s.card hSmoothJ ?_
  intro c
  let X := PJ.componentVariety c
  let j := PJ.componentInclusion c
  let : Nonempty J.subscheme := ⟨j (genericPoint X.carrier)⟩
  have hCard : t.card = s.card := Finset.card_image_of_injOn (label_injective_when_intersection_nonempty D A s)
  let u := j ≫ e
  let : IsIntegral X.carrier := X.property
  let : IsOpenImmersion u := inferInstance
  let m := OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral.ComponentFactor.component PI u
  let g := OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral.ComponentFactor.map PI u
  have hg := OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral.ComponentFactor.fac PI u
  let : IsOpenImmersion (g ≫ PI.componentInclusion m) := hg.symm ▸ (inferInstance : IsOpenImmersion u)
  let : IsOpenImmersion g := IsOpenImmersion.of_comp g (PI.componentInclusion m)
  let Y := PI.componentVariety m
  let g' : X.toOver ⟶ Y.toOver := Over.homMk g (by
    change g ≫ Y.structureMap = X.structureMap
    rw [← PI.componentInclusion_over m,← Category.assoc,hg]
    change (j ≫ e) ≫ I.subschemeι ≫ W.structureMap = X.structureMap
    rw [Category.assoc,← Category.assoc e,hE]
    exact PJ.componentInclusion_over c)
  let : IsOpenImmersion g'.left := inferInstanceAs (IsOpenImmersion g)
  change X.complexDimension + s.card = W.complexDimension
  rw [openComponentDim X Y g',← hCard]
  exact boundaryAtlas_component_dimension W D L A t hSmoothI m

/-- The native affine chart description produces the paper's compact
normal-crossing boundary, with finite integral pieces of every stratum. -/
theorem compactSNCBoundary_of_nativeAtlas {U : CS} (W : Variety) (j : U ⟶ W.toOver)
    (h : HasNativeSNCAtlas W j) : Nonempty (CompactSNCBoundary W j) := by
  classical
  obtain ⟨β,hβ,D,⟨A⟩,hB⟩ := h
  let : Fintype β := hβ
  let P (i : β) := divisorPresentation D A i
  let : ∀ i, AlgebraicGeometry.IsNoetherian (D i).subscheme := fun i => (P i).projective.isNoetherian
  let : ∀ i, Fintype (irreducibleComponents (D i).subscheme) := fun i =>
    (NoetherianSpace.finite_irreducibleComponents (α := (D i).subscheme)).fintype
  let e := (Fintype.equivFin (DivisorComponent D)).symm
  refine ⟨{
    count := Fintype.card (DivisorComponent D)
    component := fun c => divisorComponent D A (e c)
    inclusion := fun c => componentInclusion D A (e c)
    closedInclusion := fun _ => inferInstance
    codimOne := fun c => component_dimension_single D A (e c)
    boundary := ?_
    intersections := ?_ }⟩
  · ext x
    change x ∉ range j.left ↔ x ∈ ⋃ c, range (componentInclusion D A (e c)).left
    rw [hB x]
    constructor
    · rintro ⟨i,hi⟩
      have hY : x ∈ range (D i).subschemeι := by rwa [Scheme.IdealSheafData.range_subschemeι]
      obtain ⟨y,rfl⟩ := hY
      have hy : y ∈ ⋃₀ irreducibleComponents (D i).subscheme := by
        rw [sUnion_irreducibleComponents]
        trivial
      obtain ⟨C,hC,hy⟩ := mem_sUnion.mp hy
      have hy' : y ∈ range ((P i).componentInclusion ⟨C,hC⟩) :=
        ((P i).componentInclusion_range ⟨C,hC⟩).symm ▸ hy
      obtain ⟨z,rfl⟩ := hy'
      refine mem_iUnion.mpr ⟨e.symm ⟨i,⟨C,hC⟩⟩,?_⟩
      rw [e.apply_symm_apply]
      exact ⟨z,rfl⟩
    · intro hx
      obtain ⟨c,z,rfl⟩ := mem_iUnion.mp hx
      refine ⟨(e c).1,?_⟩
      change (componentInclusion D A (e c)).left z ∈ ((D (e c).1).support : Set W.carrier)
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨(P (e c).1).componentInclusion (e c).2 z,rfl⟩
  · intro s _
    let t := s.image e
    have hCard : t.card = s.card := Finset.card_image_of_injective _ e.injective
    have hJ : divisorIntersectionIdeal (fun c => divisorComponent D A (e c))
        (fun c => componentInclusion D A (e c)) s = ⨆ c : t, pieceIdeal D A c.1 := by
      unfold divisorIntersectionIdeal
      apply le_antisymm
      · apply iSup_le
        intro c
        exact le_iSup (fun i : t => pieceIdeal D A i.1) ⟨e c.1,Finset.mem_image.mpr ⟨_,c.2,rfl⟩⟩
      · apply iSup_le
        intro c
        obtain ⟨k,hk,he⟩ := Finset.mem_image.mp c.2
        rw [← he]
        exact le_iSup (fun i : s => pieceIdeal D A (e i.1)) ⟨k,hk⟩
    rw [hJ,← hCard]
    exact intersectionPieces D A t

/-- Equivariant projective resolution with the exact normal-crossing
boundary and marked pullback used in the Gaussian family. -/
theorem equivariantProjectiveLogResolutionForInvolution : EquivariantProjectiveLogResolutionForInvolution := by
  intro U Y i s hU hSmooth _ hY hI _ hs
  let : IsIntegral U.left := hU
  let : Smooth U.hom := hSmooth
  let : IsOpenImmersion i.left := hI
  obtain ⟨W,p,v,d,hp,hv,hi,hPull,hSq,hSign,hAtlas⟩ :=
    exists_equivariant_projective_marked_snc_atlas i s hY.some hs
  exact ⟨W,p,v,d,hp,hv,hi,hPull,hSq,hSign,compactSNCBoundary_of_nativeAtlas W v hAtlas⟩

#print axioms label_injective_when_intersection_nonempty
#print axioms component_dimension_single
#print axioms compactSNCBoundary_of_nativeAtlas
#print axioms equivariantProjectiveLogResolutionForInvolution

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
