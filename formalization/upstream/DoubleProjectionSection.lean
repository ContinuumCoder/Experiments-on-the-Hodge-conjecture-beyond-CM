import MumfordUpstream.ProjectionTautologicalSection
import MumfordUpstream.CartierPoleMapFromSquare

/-! The double-pole projection formula respects the square of the
tautological section of the pole line. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open AlgebraicExteriorModuleSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

local instance doubleProjectionMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance doubleProjectionSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

def tensorDoubleWithSection {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {P : C} (s : 𝟙_ C ⟶ P) (X : C) : X ⟶ X ⊗ (P ⊗ P) :=
  tensorWithSection s X ≫ tensorWithSection s (P ⊗ X) ≫ (α_ P P X).inv ≫ (β_ (P ⊗ P) X).hom

theorem doubleProjection_tensorDoubleWithSection {X Y : Scheme.{0}} (f : Y ⟶ X)
    (M : X.Modules) (h : Invertible.Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ Dual.Scheme.Modules.dualObj M) (B : Y.Modules) :
    let U := Scheme.Modules.pushforward f
    let F := Scheme.Modules.pullback f
    letI : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
    let s' := (Functor.Monoidal.εIso F).hom ≫ F.map s
    U.map (tensorDoubleWithSection s' B) ≫ (invertibleDualDoubleProjectionIso f M h B).hom =
      tensorDoubleWithSection s (U.obj B) := by
  let U := Scheme.Modules.pushforward f
  let F := Scheme.Modules.pullback f
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
  let P := Dual.Scheme.Modules.dualObj M
  let Q := F.obj P
  let s' := (Functor.Monoidal.εIso F).hom ≫ F.map s
  let e := invertibleDualDoubleProjectionIso f M h B
  let r := invertibleDualProjectionIso f M h
  change U.map (tensorDoubleWithSection s' B) ≫ e.hom = tensorDoubleWithSection s (U.obj B)
  apply (cancel_mono e.inv).mp
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hr (V : Y.Modules) : tensorWithSection s (U.obj V) ≫ r.hom.app V =
      U.map (tensorWithSection s' V) := by
    rw [show r.hom.app V = (invertibleDualProjectionIso f M h).hom.app V from rfl]
    rw [invertibleDualProjectionIso_hom_app]
    exact projection_tensorWithSection F U (Scheme.Modules.pullbackPushforwardAdjunction f) s V
  change U.map (tensorDoubleWithSection s' B) =
    (tensorDoubleWithSection s (U.obj B)) ≫
      ((β_ (P ⊗ P) (U.obj B)).inv ≫ (α_ P P (U.obj B)).hom ≫
        (𝟙 P ⊗ₘ r.hom.app B) ≫ r.hom.app (Q ⊗ B) ≫
        U.map (α_ Q Q B).inv ≫ U.map (β_ B (Q ⊗ Q)).inv)
  simp only [tensorDoubleWithSection,Functor.map_comp,Category.assoc,id_tensorHom]
  have hβ := (β_ (P ⊗ P) (U.obj B)).hom_inv_id
  have hα := (α_ P P (U.obj B)).inv_hom_id
  rw [reassoc_of% hβ,reassoc_of% hα]
  have hm : tensorWithSection s (P ⊗ U.obj B) ≫ (P ◁ r.hom.app B) =
      r.hom.app B ≫ tensorWithSection s (U.obj (Q ⊗ B)) := by
    let v : P ⊗ U.obj B ⟶ U.obj (Q ⊗ B) := r.hom.app B
    change tensorWithSection s (P ⊗ U.obj B) ≫ (P ◁ v) =
      v ≫ tensorWithSection s (U.obj (Q ⊗ B))
    simp only [tensorWithSection,Category.assoc]
    rw [← whisker_exchange]
    exact (leftUnitor_inv_naturality_assoc v (s ▷ U.obj (Q ⊗ B))).symm
  rw [reassoc_of% hm]
  rw [reassoc_of% (hr B),reassoc_of% (hr (Q ⊗ B))]
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding B (Q ⊗ Q)]

#print axioms doubleProjection_tensorDoubleWithSection

end
end MumfordUpstream
