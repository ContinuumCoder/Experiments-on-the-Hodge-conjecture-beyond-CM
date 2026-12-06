import MumfordUpstream.RelativeScalarFibrePoints
import MumfordUpstream.ScalarFibreInvolution

/-! Comparing a scalar fibre taken before or after the parameter-line
base change, retaining its projection into the original total space. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {X S B : Scheme.{0}} (f : X ⟶ S) (g : B ⟶ S) (p : complexBase ⟶ B)

private abbrev j := pullback.snd f g
private abbrev H := (IsPullback.of_hasPullback (j f g) p).paste_horiz (IsPullback.of_hasPullback f g)
private abbrev Y := Over.mk (pullback.snd (j f g) p)
private abbrev Z := Over.mk (pullback.snd f (p ≫ g))

def relativeIteratedScalarFibreIso : Y f g p ≅ Z f g p :=
  Over.isoMk (H f g p).isoPullback (H f g p).isoPullback_hom_snd

theorem relativeIteratedScalarFibreIso_hom_fst :
    (relativeIteratedScalarFibreIso f g p).hom.left ≫ pullback.fst f (p ≫ g) =
      pullback.fst (j f g) p ≫ pullback.fst f g :=
  (H f g p).isoPullback_hom_fst

theorem relativeIteratedScalarFibreIso_inv_fst :
    (relativeIteratedScalarFibreIso f g p).inv.left ≫ pullback.fst (j f g) p ≫ pullback.fst f g =
      pullback.fst f (p ≫ g) :=
  (H f g p).isoPullback_inv_fst

variable (s : S ⟶ complexBase) (b : B ⟶ complexBase) (hs : g ≫ s = b) (hp : p ≫ b = 𝟙 _)

private abbrev y : schemeComplexPoints (Over.mk b) := Over.homMk p hp
private abbrev T := Over.mk (j f g ≫ b)
private abbrev G : T f g b ⟶ Over.mk b := Over.homMk (j f g) rfl

/-- The map of pulled-back total spaces over the scalar field. -/
def relativeBaseChangeTotalMorphism : T f g b ⟶ Over.mk (f ≫ s) :=
  Over.homMk (pullback.fst f g)
    (by change pullback.fst f g ≫ f ≫ s = pullback.snd f g ≫ b
        rw [← Category.assoc, pullback.condition, Category.assoc,hs])

private abbrev pointFibre := {x : schemeComplexPoints (T f g b) //
  schemeComplexPointsFunctor.map (G f g b) x = y p b hp}

def relativeBaseChangedScalarInclusion : Z f g p ⟶ T f g b :=
  (relativeIteratedScalarFibreIso f g p).inv ≫ relativeProjectiveFibreInclusion (j f g) b p hp

@[reassoc]
theorem relativeBaseChangedScalarInclusion_fst :
    (relativeBaseChangedScalarInclusion f g p b hp).left ≫ pullback.fst f g = pullback.fst f (p ≫ g) :=
  relativeIteratedScalarFibreIso_inv_fst f g p

@[reassoc]
theorem relativeBaseChangedScalarInclusion_snd :
    (relativeBaseChangedScalarInclusion f g p b hp).left ≫ pullback.snd f g =
      pullback.snd f (p ≫ g) ≫ p := by
  let v := (relativeIteratedScalarFibreIso f g p).inv
  change (v.left ≫ pullback.fst (j f g) p) ≫ pullback.snd f g = _
  rw [Category.assoc,pullback.condition,← Category.assoc]
  exact congrArg (· ≫ p) v.w

/-- An involution over the original base acts compatibly on the scalar
fibre and on the pulled-back total space. -/
def relativeBaseChangeInvolution (d : X ⟶ X) (hd : d ≫ f = f) : T f g b ⟶ T f g b :=
  Over.homMk (scalarFibreInvolution f g d hd)
    (by change scalarFibreInvolution f g d hd ≫ pullback.snd f g ≫ b = _
        rw [scalarFibreInvolution_snd_assoc]
        rfl)

theorem relativeBaseChangedScalarInclusion_deck (d : X ⟶ X) (hd : d ≫ f = f) :
    scalarFibreInvolutionOver f (p ≫ g) d hd ≫ relativeBaseChangedScalarInclusion f g p b hp =
      relativeBaseChangedScalarInclusion f g p b hp ≫ relativeBaseChangeInvolution f g b d hd := by
  let k := relativeBaseChangedScalarInclusion f g p b hp
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (scalarFibreInvolution f (p ≫ g) d hd ≫ k.left) ≫ pullback.fst f g =
      (k.left ≫ scalarFibreInvolution f g d hd) ≫ pullback.fst f g
    simp only [Category.assoc,relativeBaseChangedScalarInclusion_fst,relativeBaseChangedScalarInclusion_fst_assoc,
      scalarFibreInvolution_fst,scalarFibreInvolution_fst_assoc,k]
  · change (scalarFibreInvolution f (p ≫ g) d hd ≫ k.left) ≫ pullback.snd f g =
      (k.left ≫ scalarFibreInvolution f g d hd) ≫ pullback.snd f g
    simp only [Category.assoc,relativeBaseChangedScalarInclusion_snd,scalarFibreInvolution_snd,
      scalarFibreInvolution_snd_assoc,k]

/-- The native scalar fibre of the original family is identified with
the point fibre of its pullback family over the parameter line. -/
def relativeBaseChangedScalarPointHomeomorph [CompactSpace (schemeComplexPoints (Y f g p))]
    [T2Space (schemeComplexPoints (T f g b))] :
    schemeComplexPoints (Z f g p) ≃ₜ pointFibre f g p b hp := by
  refine (TopCat.homeoOfIso (schemeComplexPointsFunctor.mapIso (relativeIteratedScalarFibreIso f g p).symm)).trans ?_
  refine @relativeScalarFibrePointHomeomorph _ _ (j f g) b (y p b hp) ?_ ?_
  · change CompactSpace (schemeComplexPoints (Y f g p))
    infer_instance
  · change T2Space (schemeComplexPoints (T f g b))
    infer_instance

theorem relativeBaseChangedScalarPointHomeomorph_val [CompactSpace (schemeComplexPoints (Y f g p))]
    [T2Space (schemeComplexPoints (T f g b))] (x : schemeComplexPoints (Z f g p)) :
    (relativeBaseChangedScalarPointHomeomorph f g p b hp x).val =
      schemeComplexPoints.map (relativeBaseChangedScalarInclusion f g p b hp) x := by
  change schemeComplexPoints.map (relativeProjectiveFibreInclusion (j f g) b p hp)
    (schemeComplexPoints.map (relativeIteratedScalarFibreIso f g p).inv x) = _
  rw [← schemeComplexPoints.map_comp]
  rfl

theorem relativeBaseChangedScalarPointHomeomorph_original [CompactSpace (schemeComplexPoints (Y f g p))]
    [T2Space (schemeComplexPoints (T f g b))] (x : schemeComplexPoints (Z f g p)) :
    schemeComplexPoints.map (relativeBaseChangeTotalMorphism f g s b hs)
      (relativeBaseChangedScalarPointHomeomorph f g p b hp x).val =
      schemeComplexPoints.map
        (relativeProjectiveFibreInclusion f s (p ≫ g) ((Category.assoc _ _ _).trans
          ((congrArg (p ≫ ·) hs).trans hp))) x := by
  let E := relativeIteratedScalarFibreIso f g p
  let a := relativeProjectiveFibreInclusion (j f g) b p hp
  let m := relativeBaseChangeTotalMorphism f g s b hs
  let z := relativeProjectiveFibreInclusion f s (p ≫ g) ((Category.assoc _ _ _).trans
    ((congrArg (p ≫ ·) hs).trans hp))
  have h : E.inv ≫ a ≫ m = z := by
    apply Over.OverMorphism.ext
    exact relativeIteratedScalarFibreIso_inv_fst f g p
  change schemeComplexPoints.map m (schemeComplexPoints.map a (schemeComplexPoints.map E.inv x)) =
    schemeComplexPoints.map z x
  simp only [← schemeComplexPoints.map_comp, Category.assoc, h]

#print axioms relativeIteratedScalarFibreIso_inv_fst
#print axioms relativeBaseChangedScalarPointHomeomorph_original
#print axioms relativeBaseChangedScalarInclusion_deck

end
end MumfordUpstream
