import MumfordUpstream.ProjectiveFibreVariety

/-! An involution over the base induces the actual covering involution
on each scheme-theoretic fibre and on every invariant marked chart. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {X S : CS} (f : X ⟶ S) (s : schemeComplexPoints S)

abbrev actualComplexFibre := Over.mk (pullback.snd f.left s.left)

def complexFibreProjection : actualComplexFibre f s ⟶ X :=
  Over.homMk (pullback.fst f.left s.left) (by
    change pullback.fst f.left s.left ≫ X.hom = pullback.snd f.left s.left
    rw [← f.w, ← Category.assoc,pullback.condition,Category.assoc,s.w]
    exact Category.comp_id _)

theorem complexFibreProjection_image (y : schemeComplexPoints (actualComplexFibre f s)) :
    schemeComplexPoints.map f (schemeComplexPoints.map (complexFibreProjection f s) y) = s := by
  apply Over.OverMorphism.ext
  change y.left ≫ pullback.fst f.left s.left ≫ f.left = s.left
  rw [pullback.condition,← Category.assoc]
  have hy : y.left ≫ pullback.snd f.left s.left = 𝟙 _ := y.w
  rw [hy,Category.id_comp]

theorem exists_complexFibrePoint_of_image (x : schemeComplexPoints X) (hx : schemeComplexPoints.map f x = s) :
    ∃ y, schemeComplexPoints.map (complexFibreProjection f s) y = x := by
  have h : x.left ≫ f.left = (𝟙 _) ≫ s.left := by
    rw [Category.id_comp]
    exact congrArg Over.Hom.left hx
  let y : schemeComplexPoints (actualComplexFibre f s) := Over.homMk (pullback.lift x.left (𝟙 _) h)
    (pullback.lift_snd _ _ _)
  exact ⟨y,Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩

theorem complexFibreProjection_points_injective :
    Function.Injective (schemeComplexPoints.map (complexFibreProjection f s)) := by
  intro x y hxy
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg Over.Hom.left hxy
  · exact x.w.trans y.w.symm

def complexFibreEnd (d : X ⟶ X) (hd : d ≫ f = f) : actualComplexFibre f s ⟶ actualComplexFibre f s :=
  Over.homMk (pullback.lift (pullback.fst f.left s.left ≫ d.left) (pullback.snd f.left s.left) (by
    rw [Category.assoc,← Over.comp_left,hd]
    exact pullback.condition)) (pullback.lift_snd _ _ _)

@[reassoc] theorem complexFibreEnd_fst (d : X ⟶ X) (hd : d ≫ f = f) :
    (complexFibreEnd f s d hd).left ≫ pullback.fst f.left s.left = pullback.fst f.left s.left ≫ d.left :=
  pullback.lift_fst _ _ _

@[reassoc] theorem complexFibreEnd_snd (d : X ⟶ X) (hd : d ≫ f = f) :
    (complexFibreEnd f s d hd).left ≫ pullback.snd f.left s.left = pullback.snd f.left s.left :=
  pullback.lift_snd _ _ _

theorem complexFibreEnd_sq (d : X ⟶ X) (hd : d ≫ f = f) (h : d ≫ d = 𝟙 _) :
    complexFibreEnd f s d hd ≫ complexFibreEnd f s d hd = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hL : d.left ≫ d.left = 𝟙 X.left := congrArg Over.Hom.left h
    rw [Over.comp_left,Category.assoc,complexFibreEnd_fst,complexFibreEnd_fst_assoc,
      hL,Category.comp_id,Over.id_left,Category.id_comp]
  · rw [Over.comp_left,Category.assoc,complexFibreEnd_snd,complexFibreEnd_snd,Over.id_left,Category.id_comp]

variable {T : CS} (j : T ⟶ X)

def complexFibreMap : actualComplexFibre (j ≫ f) s ⟶ actualComplexFibre f s :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ j.left) (pullback.snd _ _) (by
    rw [Category.assoc, ← Over.comp_left]
    exact pullback.condition)) (pullback.lift_snd _ _ _)

@[reassoc] theorem complexFibreMap_fst :
    (complexFibreMap f s j).left ≫ pullback.fst f.left s.left = pullback.fst (j ≫ f).left s.left ≫ j.left :=
  pullback.lift_fst _ _ _

@[reassoc] theorem complexFibreMap_snd :
    (complexFibreMap f s j).left ≫ pullback.snd f.left s.left = pullback.snd (j ≫ f).left s.left :=
  pullback.lift_snd _ _ _

theorem complexFibreMap_projection :
    complexFibreMap f s j ≫ complexFibreProjection f s = complexFibreProjection (j ≫ f) s ≫ j := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

theorem complexFibreMap_isOpenImmersion (hJ : IsOpenImmersion j.left) :
    IsOpenImmersion (complexFibreMap f s j).left := by
  have hComm : pullback.fst (j ≫ f).left s.left ≫ j.left =
      (complexFibreMap f s j).left ≫ pullback.fst f.left s.left := (pullback.lift_fst _ _ _).symm
  have hOuter : IsPullback (pullback.fst (j ≫ f).left s.left)
      ((complexFibreMap f s j).left ≫ pullback.snd f.left s.left) (j.left ≫ f.left) s.left := by
    rw [complexFibreMap_snd,← Over.comp_left]
    exact IsPullback.of_hasPullback _ _
  have h₁ : IsPullback (pullback.fst (j ≫ f).left s.left) (complexFibreMap f s j).left j.left
      (pullback.fst f.left s.left) := hOuter.of_bot hComm (IsPullback.of_hasPullback _ _)
  exact MorphismProperty.of_isPullback h₁ hJ

theorem complexFibreMap_equivariant (d : X ⟶ X) (e : T ⟶ T)
    (hd : d ≫ f = f) (hJ : e ≫ j = j ≫ d) :
    let he : e ≫ j ≫ f = j ≫ f := by rw [← Category.assoc,hJ,Category.assoc,hd]
    complexFibreEnd (j ≫ f) s e he ≫ complexFibreMap f s j =
      complexFibreMap f s j ≫ complexFibreEnd f s d hd := by
  intro he
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hL : e.left ≫ j.left = j.left ≫ d.left := congrArg Over.Hom.left hJ
    rw [Over.comp_left,Over.comp_left,Category.assoc,Category.assoc,complexFibreMap_fst,
      complexFibreEnd_fst,complexFibreMap_fst_assoc,complexFibreEnd_fst_assoc,hL]
  · simp only [Over.comp_left,Category.assoc,complexFibreEnd_snd,complexFibreMap_snd]
    exact complexFibreEnd_snd (j ≫ f) s e he

#print axioms complexFibreEnd_sq
#print axioms complexFibreProjection_image
#print axioms complexFibreMap_isOpenImmersion
#print axioms complexFibreMap_equivariant

end
end Mumford.Betti
