import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! An involution over the base induces the actual scalar fibre involution. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X S B : Scheme.{0}} (f : X ⟶ S) (p : B ⟶ S) (d : X ⟶ X) (hd : d ≫ f = f)

def scalarFibreInvolution : pullback f p ⟶ pullback f p :=
  pullback.lift (pullback.fst f p ≫ d) (pullback.snd f p)
    (by rw [Category.assoc,hd]; exact pullback.condition)

@[reassoc] theorem scalarFibreInvolution_fst :
    scalarFibreInvolution f p d hd ≫ pullback.fst f p = pullback.fst f p ≫ d :=
  pullback.lift_fst _ _ _

@[reassoc] theorem scalarFibreInvolution_snd :
    scalarFibreInvolution f p d hd ≫ pullback.snd f p = pullback.snd f p :=
  pullback.lift_snd _ _ _

theorem scalarFibreInvolution_sq (h : d ≫ d = 𝟙 _) :
    scalarFibreInvolution f p d hd ≫ scalarFibreInvolution f p d hd = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc,scalarFibreInvolution_fst,← Category.assoc,scalarFibreInvolution_fst,
      Category.assoc,h,Category.comp_id,Category.id_comp]
  · rw [Category.assoc,scalarFibreInvolution_snd,scalarFibreInvolution_snd,Category.id_comp]

def scalarFibreInvolutionOver : Over.mk (pullback.snd f p) ⟶ Over.mk (pullback.snd f p) :=
  Over.homMk (scalarFibreInvolution f p d hd) (scalarFibreInvolution_snd f p d hd)

theorem scalarFibreInvolutionOver_sq (h : d ≫ d = 𝟙 _) :
    scalarFibreInvolutionOver f p d hd ≫ scalarFibreInvolutionOver f p d hd = 𝟙 _ :=
  Over.OverMorphism.ext (scalarFibreInvolution_sq f p d hd h)

#print axioms scalarFibreInvolutionOver_sq

end
end MumfordUpstream
