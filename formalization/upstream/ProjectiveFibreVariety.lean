import MumfordUpstream.GaussianRelativeProjectiveHilbert

/-! The projective variety of an actual smooth integral closed fibre. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev C₀ := Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev CS := Over C₀

abbrev complexProjectiveFibre {S : CS} {W : Variety} (f : W.toOver ⟶ S) (s : schemeComplexPoints S) :=
  Over.mk (pullback.snd f.left s.left)

theorem schemeComplexPoint_isClosedImmersion {S : CS} [IsSeparated S.hom] (s : schemeComplexPoints S) :
    IsClosedImmersion s.left := by
  let : IsClosedImmersion (s.left ≫ S.hom) := s.w.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 C₀))
  exact IsClosedImmersion.of_comp s.left S.hom

def complexProjectiveFibre_presentation {S : CS} [IsSeparated S.hom] {W : Variety}
    (f : W.toOver ⟶ S) (s : schemeComplexPoints S) :
    Foundations.Scheme.SmoothProjective.ProjectivePresentation (complexProjectiveFibre f s).left
      (complexProjectiveFibre f s).hom := by
  let g := (pullback.fst f.left s.left : (complexProjectiveFibre f s).left ⟶ W.carrier)
  let P := W.presentation.projective
  have hg : g ≫ W.structureMap = (complexProjectiveFibre f s).hom := by
    change pullback.fst f.left s.left ≫ W.toOver.hom = pullback.snd f.left s.left
    rw [← f.w, ← Category.assoc,pullback.condition,Category.assoc,s.w]
    exact Category.comp_id _
  let : IsClosedImmersion s.left := schemeComplexPoint_isClosedImmersion s
  let : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (pullback.fst f.left s.left))
  let : IsClosedImmersion P.embedding := P.closedImmersion
  exact ⟨P.ambientDimension,g ≫ P.embedding,inferInstance,by rw [Category.assoc,P.over_base,hg]⟩

def complexProjectiveFibre_variety {S : CS} [IsSeparated S.hom] {W : Variety}
    (f : W.toOver ⟶ S) (s : schemeComplexPoints S)
    (hSm : Smooth (complexProjectiveFibre f s).hom) (hI : IsIntegral (complexProjectiveFibre f s).left) :
    Variety :=
  ⟨⟨(complexProjectiveFibre f s).left,(complexProjectiveFibre f s).hom,
    complexProjectiveFibre_presentation f s,hSm⟩,hI⟩

theorem smooth_complexProjectiveFibre_of_restriction {S : CS} {W : Variety}
    (f : W.toOver ⟶ S) (s : schemeComplexPoints S) (U : S.left.Opens)
    (hs : schemeComplexPoints.underlying s ∈ U) (hSm : Smooth (f.left ∣_ U)) :
    Smooth (complexProjectiveFibre f s).hom := by
  let u := U.ι
  have hr : Set.range s.left ⊆ Set.range u := by
    rintro _ ⟨x,rfl⟩
    have hPoint (a b : C₀) : a = b := Subsingleton.elim _ _
    have he : x = schemeComplexPoints.basePoint := hPoint x _
    rw [he]
    exact ⟨⟨_,hs⟩,rfl⟩
  let z := IsOpenImmersion.lift u s.left hr
  have hz : z ≫ u = s.left := IsOpenImmersion.lift_fac _ _ _
  let k := pullback.snd (f.left ∣_ U) z
  let : Smooth (f.left ∣_ U) := hSm
  let : Smooth k := inferInstanceAs (Smooth (pullback.snd (f.left ∣_ U) z))
  have hSq := (((IsPullback.of_hasPullback (f.left ∣_ U) z).flip).paste_vert
    (isPullback_morphismRestrict f.left U)).flip
  rw [hz] at hSq
  let e := hSq.isoPullback
  have he : e.hom ≫ pullback.snd f.left s.left = k := hSq.isoPullback_hom_snd
  change Smooth (pullback.snd f.left s.left)
  have hEq : pullback.snd f.left s.left = e.inv ≫ k := by rw [← he, Iso.inv_hom_id_assoc]
  rw [hEq]
  infer_instance

#print axioms complexProjectiveFibre_variety
#print axioms smooth_complexProjectiveFibre_of_restriction

end
end Mumford.Betti
