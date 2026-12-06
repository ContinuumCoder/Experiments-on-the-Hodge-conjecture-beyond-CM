import MumfordUpstream.GenericMultisection
import MumfordUpstream.NativeProjectiveProduct
import MumfordUpstream.ProjectiveResolutionDimension
import MumfordUpstream.CurveEtaleRelativeDimension
import MumfordUpstream.BirationalPushPull
import MumfordUpstream.BettiPushforwardComposition

/-! A proper cover can be lifted after a generically finite projective modification. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Cycles.Functoriality
open Mumford.GenericMultisection Mumford.GeometricCorrespondences
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.ProjectiveResolutionDimension

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev dimension {T : Scheme} [IsIntegral T] (p : T ⟶ ProjectiveSpace.complexBase) :=
  TranscendenceDimension.schemeTranscendenceDimension p

private theorem finiteOpen_generic_and_dimension {S T : Scheme} [IsIntegral S] [IsIntegral T]
    (a : S ⟶ T) (g : T ⟶ ProjectiveSpace.complexBase) (U : T.Opens) (hU : genericPoint T ∈ U)
    [IsFinite (a ∣_ U)] (hs : Function.Surjective (a ∣_ U)) :
    a (genericPoint S) = genericPoint T ∧ dimension (a ≫ g) = dimension g := by
  let V := a ⁻¹ᵁ U
  let p := a ∣_ U
  let x : U := ⟨genericPoint T,hU⟩
  let : Nonempty U.toScheme := ⟨x⟩
  let : Nonempty V.toScheme := ⟨(hs x).choose⟩
  let : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  let : IsFinite p := inferInstanceAs (IsFinite (a ∣_ U))
  have hRange : range (fun x : V.toScheme => p x) = (univ : Set U.toScheme) := range_eq_univ.mpr hs
  have hp : p (genericPoint V.toScheme) = genericPoint U.toScheme := by
    apply IsGenericPoint.eq _ (genericPoint_spec U.toScheme)
    simpa only [image_univ,hRange,closure_univ] using (genericPoint_spec V.toScheme).image p.continuous
  have ha : V.ι ≫ a = p ≫ U.ι := (morphismRestrict_ι a U).symm
  have hGeneric : a (genericPoint S) = genericPoint T := by
    rw [← genericPoint_eq_of_isOpenImmersion V.ι,← genericPoint_eq_of_isOpenImmersion U.ι]
    change (V.ι ≫ a) (genericPoint V.toScheme) = _
    rw [ha,Scheme.Hom.comp_apply,hp]
  have hNear := schemeTranscendenceDimension_quasiFinite p (U.ι ≫ g) hp
  have hSrc := OpenFunctionField.schemeTranscendenceDimension_openImmersion V.ι (a ≫ g)
  have hTgt := OpenFunctionField.schemeTranscendenceDimension_openImmersion U.ι g
  have hh : p ≫ U.ι ≫ g = V.ι ≫ a ≫ g := by rw [← Category.assoc,← ha,Category.assoc]
  exact ⟨hGeneric,hSrc.symm.trans ((congrArg dimension hh).symm.trans (hNear.trans hTgt))⟩

theorem residueDegree_pos_of_genericPoint_eq_dimensions {X Y : Variety} (p : X.toOver ⟶ Y.toOver)
    (hGen : p.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (hDim : X.complexDimension = Y.complexDimension) :
    0 < p.left.residueDegree (genericPoint X.carrier) := by
  let : IsIntegral X.toOver.left := X.property
  let : IsIntegral Y.toOver.left := Y.property
  change p.left (genericPoint X.toOver.left) = genericPoint Y.toOver.left at hGen
  change 0 < p.left.residueDegree (genericPoint X.toOver.left)
  let : IsProper p.left := projectiveMap_isProper p
  let : LocallyOfFiniteType Y.toOver.hom := by
    let : IsProper Y.toOver.hom := Y.presentation.isProper
    infer_instance
  have hDim' : dimension Y.toOver.hom = dimension (p.left ≫ Y.toOver.hom) :=
    Y.complexDimension_eq_transcendenceDimension.symm.trans
      (hDim.symm.trans (X.complexDimension_eq_transcendenceDimension.trans (congrArg dimension p.w).symm))
  let : Algebra Y.toOver.left.functionField X.toOver.left.functionField :=
    (FunctionFields.Construction.genericFieldMap p.left hGen).hom.toAlgebra
  let : Module.Finite Y.toOver.left.functionField X.toOver.left.functionField :=
    FunctionFields.Construction.genericField_extension_finite p.left hGen Y.toOver.hom hDim'
  rw [← ResidueDegree.Construction.genericFieldMap_finrank_eq_residueDegree p.left hGen]
  exact Module.finrank_pos

/-- A map whose generic image is in a proper cover lifts to that cover
after a smooth projective cover of positive degree. -/
theorem exists_genericallyFinite_properCoverLift {X F E : Variety}
    (f : F.toOver ⟶ X.toOver) (j : E.toOver ⟶ X.toOver)
    [IsProper j.left] (hη : f.left (genericPoint F.carrier) ∈ range j.left) :
    ∃ (R : Variety) (p : R.toOver ⟶ F.toOver) (q : R.toOver ⟶ E.toOver),
      p ≫ f = q ≫ j ∧ p.left (genericPoint R.carrier) = genericPoint F.carrier ∧
      R.complexDimension = F.complexDimension ∧ 0 < p.left.residueDegree (genericPoint R.carrier) := by
  let : IsIntegral F.toOver.left := F.property
  let : AlgebraicGeometry.IsNoetherian F.toOver.left := F.presentation.projective.isNoetherian
  let : IsProper X.toOver.hom := X.presentation.isProper
  let M := Limits.pullback f.left j.left
  let p₀ := pullback.fst f.left j.left
  let q₀ := pullback.snd f.left j.left
  let : IsProper p₀ := inferInstanceAs (IsProper (pullback.fst f.left j.left))
  have hDom : genericPoint F.toOver.left ∈ range p₀ := by
    rw [Scheme.Pullback.range_fst]
    exact hη
  let P := nativeProduct F E
  let l₀ := pullback.map f.left j.left (f.left ≫ X.toOver.hom) (j.left ≫ X.toOver.hom)
    (𝟙 _) (𝟙 _) X.toOver.hom (Category.id_comp _).symm (Category.id_comp _).symm
  let e := pullback.congrHom f.w j.w
  let l : M ⟶ P.carrier := l₀ ≫ e.hom
  let : IsClosedImmersion l₀ := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (pullback_map_diagonal_isPullback f.left j.left X.toOver.hom)
    (inferInstance : IsClosedImmersion (pullback.diagonal X.toOver.hom))
  let : IsClosedImmersion l := inferInstanceAs (IsClosedImmersion (l₀ ≫ e.hom))
  have hL : l ≫ P.structureMap = p₀ ≫ F.toOver.hom := by
    change (l₀ ≫ e.hom) ≫ pullback.fst F.toOver.hom E.toOver.hom ≫ F.toOver.hom = _
    have he : e.hom ≫ pullback.fst F.toOver.hom E.toOver.hom =
        pullback.fst (f.left ≫ X.toOver.hom) (j.left ≫ X.toOver.hom) := by simp [e]
    have hFst : l₀ ≫ pullback.fst (f.left ≫ X.toOver.hom) (j.left ≫ X.toOver.hom) = p₀ := by
      simp [l₀,p₀,Limits.pullback.map]
    rw [← Category.assoc _ _ F.toOver.hom,Category.assoc l₀,he,hFst]
  obtain ⟨Z,U,hU,hFin,hEt,hSurj⟩ := exists_finiteEtale_multisection p₀ F.toOver.hom hDom
  let i := reducedSupportι Z
  let T := Over.mk ((i ≫ p₀) ≫ F.toOver.hom)
  let : IsIntegral T.left := inferInstanceAs (IsIntegral (reducedSupportScheme Z))
  let : IsFinite ((i ≫ p₀) ∣_ U) := hFin
  have hNear := finiteOpen_generic_and_dimension (i ≫ p₀) F.toOver.hom U hU hSurj
  let PT : SmoothProjective.ProjectivePresentation T.left T.hom :=
    ⟨P.presentation.projective.ambientDimension,i ≫ l ≫ P.presentation.projective.embedding,
      by let : IsClosedImmersion P.presentation.projective.embedding := P.presentation.projective.closedImmersion
         infer_instance,by rw [Category.assoc,Category.assoc,P.presentation.projective.over_base,
           hL,← Category.assoc]; rfl⟩
  obtain ⟨R,r,hr,_,⟨iso,hiso⟩,_⟩ :=
    Resolution.Blowups.Strong.Construction.resolution_of_singularities T.left T.hom PT
  let r' : R.toOver ⟶ T := Over.homMk r hr
  have hPair : p₀ ≫ f.left = q₀ ≫ j.left := pullback.condition
  have hQ : q₀ ≫ E.toOver.hom = p₀ ≫ F.toOver.hom := by
    rw [← j.w,← Category.assoc,← hPair,Category.assoc,f.w]
  let p : R.toOver ⟶ F.toOver := Over.homMk (r ≫ i ≫ p₀) (by simp only [Category.assoc] at hr ⊢; exact hr)
  let q : R.toOver ⟶ E.toOver := Over.homMk (r ≫ i ≫ q₀) (by
    change (r ≫ i ≫ q₀) ≫ E.toOver.hom = R.structureMap
    rw [Category.assoc,Category.assoc,hQ]
    change r ≫ ((i ≫ p₀) ≫ F.toOver.hom) = R.structureMap at hr
    simpa only [Category.assoc] using hr)
  have hEq : p ≫ f = q ≫ j := by
    apply Over.OverMorphism.ext
    change (r ≫ i ≫ p₀) ≫ f.left = (r ≫ i ≫ q₀) ≫ j.left
    simpa only [Category.assoc] using congrArg (fun k => r ≫ i ≫ k) hPair
  have hrη := BirationalDegree.Construction.genericPoint_of_partialIso r iso hiso
  have hGen : p.left (genericPoint R.carrier) = genericPoint F.carrier := by
    change (i ≫ p₀) (r (genericPoint R.carrier)) = genericPoint F.toOver.left
    rw [hrη]
    exact hNear.1
  have hR := schemeDimension_eq_of_birational r' iso hiso
  have hDim : R.complexDimension = F.complexDimension :=
    hR.trans (hNear.2.trans F.complexDimension_eq_transcendenceDimension.symm)
  have hPos := residueDegree_pos_of_genericPoint_eq_dimensions p hGen hDim
  exact ⟨R,p,q,hEq,hGen,hDim,hPos⟩

#print axioms exists_genericallyFinite_properCoverLift

end
end Mumford.Betti
