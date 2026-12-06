import MumfordUpstream.CartierPolePullback
import MumfordUpstream.InverseCartierTensorTranspose
import MumfordUpstream.InvertibleProjectionNormalized
import OAI.AlgebraicGeometry.SheafCohomology.Projective.EquivalenceRightAdjointMate
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleTensorEquivalence

/-! A commuting square of effective Cartier divisors maps the inner
pole line to the pulled-back outer line. The line also satisfies the
projection formula for the same scheme morphism. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance poleFromSquareMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance poleFromSquareSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private abbrev I {X Z : Scheme.{0}} (c : Z ⟶ X) :=
  SchemeIdealModule.BundleCycles.schemeIdealModule c

private abbrev P {X Z : Scheme.{0}} (c : Z ⟶ X) := Dual.Scheme.Modules.dualObj (I c)

private def evaluateInvertible {X : Scheme.{0}} {M : X.Modules}
    (h : Invertible.Scheme.Modules.IsInvertible M) : M ⊗ Dual.Scheme.Modules.dualObj M ≅ 𝟙_ X.Modules :=
  TensorSections.monoidalTensorObjIso _ _ ≪≫
    InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso h ≪≫
    (TensorSections.monoidalUnitObjIso X).symm

private def pullbackEvaluation {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}
    (h : Invertible.Scheme.Modules.IsInvertible M) :
    (Scheme.Modules.pullback f).obj M ⊗ (Scheme.Modules.pullback f).obj (Dual.Scheme.Modules.dualObj M) ≅
      𝟙_ Y.Modules := by
  let F := Scheme.Modules.pullback f
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
  exact Functor.Monoidal.μIso F M (Dual.Scheme.Modules.dualObj M) ≪≫ F.mapIso (evaluateInvertible h) ≪≫
    (Functor.Monoidal.εIso F).symm

/-- A map of Cartier ideals in a commuting square gives a
map of the inverse ideals in the opposite direction. -/
def cartierPoleMapFromSquare {X Y D G : Scheme.{0}}
    (c : D ⟶ X) (j : G ⟶ Y) (f : Y ⟶ X) (g : G ⟶ D)
    (h : g ≫ c = j ≫ f) (hc : Invertible.Scheme.Modules.IsInvertible (I c))
    (hj : Invertible.Scheme.Modules.IsInvertible (I j)) :
    P j ⟶ (Scheme.Modules.pullback f).obj (P c) := by
  let F := Scheme.Modules.pullback f
  let M := F.obj (I c)
  let N := F.obj (P c)
  let J := I j
  let Q := P j
  let a : M ⟶ J := IdealPullbackMap.BundleCycles.schemeIdealPullbackMap c j f g h
  let e : M ⊗ N ≅ 𝟙_ Y.Modules := pullbackEvaluation f hc
  let ε : J ⊗ Q ≅ 𝟙_ Y.Modules := evaluateInvertible hj
  exact (λ_ Q).inv ≫ (e.inv ▷ Q) ≫ ((a ▷ N) ▷ Q) ≫
    ((β_ J N).hom ▷ Q) ≫ (α_ N J Q).hom ≫ (N ◁ ε.hom) ≫ (ρ_ N).hom

theorem cartierPoleMapFromSquare_evaluation {X Y D G : Scheme.{0}}
    (c : D ⟶ X) (j : G ⟶ Y) (f : Y ⟶ X) (g : G ⟶ D)
    (h : g ≫ c = j ≫ f) (hc : Invertible.Scheme.Modules.IsInvertible (I c))
    (hj : Invertible.Scheme.Modules.IsInvertible (I j))
    (hβ : let A := (Scheme.Modules.pullback f).obj (I c); (β_ A A).hom = 𝟙 (A ⊗ A)) :
    let A := (Scheme.Modules.pullback f).obj (I c)
    (A ◁ cartierPoleMapFromSquare c j f g h hc hj) ≫ (pullbackEvaluation f hc).hom =
      (IdealPullbackMap.BundleCycles.schemeIdealPullbackMap c j f g h ▷ P j) ≫ (evaluateInvertible hj).hom :=
  inverseTensorTranspose_evaluation (pullbackEvaluation f hc) (evaluateInvertible hj)
    (IdealPullbackMap.BundleCycles.schemeIdealPullbackMap c j f g h)
    (inverseTensorRawUnit_triangle _ hβ)

theorem map_tensorHom_isIso_of_map_isIso {X Y : Scheme.{0}}
    (u : Y ⟶ X) {A B C D : X.Modules} (f : A ⟶ B) (g : C ⟶ D)
    [IsIso ((Scheme.Modules.pullback u).map f)]
    [IsIso ((Scheme.Modules.pullback u).map g)] :
    IsIso ((Scheme.Modules.pullback u).map (f ⊗ₘ g)) := by
  let F := Scheme.Modules.pullback u
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal u
  have e : F.map (f ⊗ₘ g) = (Functor.Monoidal.μIso F A C).inv ≫
      (F.map f ⊗ₘ F.map g) ≫ (Functor.Monoidal.μIso F B D).hom := by
    apply (cancel_epi (Functor.Monoidal.μIso F A C).hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (Functor.LaxMonoidal.μ_natural F f g).symm
  rw [e]
  infer_instance

theorem cartierPoleMapFromSquare_pullback_isIso {X Y D G U : Scheme.{0}}
    (c : D ⟶ X) (j : G ⟶ Y) (f : Y ⟶ X) (g : G ⟶ D)
    (h : g ≫ c = j ≫ f) (hc : Invertible.Scheme.Modules.IsInvertible (I c))
    (hj : Invertible.Scheme.Modules.IsInvertible (I j)) (u : U ⟶ Y)
    (hu : IsIso ((Scheme.Modules.pullback u).map
      (IdealPullbackMap.BundleCycles.schemeIdealPullbackMap c j f g h))) :
    IsIso ((Scheme.Modules.pullback u).map (cartierPoleMapFromSquare c j f g h hc hj)) := by
  let F := Scheme.Modules.pullback f
  let K := Scheme.Modules.pullback u
  let J := I j
  let Q := P j
  let N := F.obj (P c)
  let a := IdealPullbackMap.BundleCycles.schemeIdealPullbackMap c j f g h
  let : IsIso (K.map a) := hu
  let : IsIso (K.map (a ▷ N)) := by
    simpa only [tensorHom_id] using map_tensorHom_isIso_of_map_isIso u a (𝟙 N)
  let : IsIso (K.map ((a ▷ N) ▷ Q)) := by
    simpa only [tensorHom_id] using map_tensorHom_isIso_of_map_isIso u (a ▷ N) (𝟙 Q)
  unfold cartierPoleMapFromSquare
  simp only [Functor.map_comp]
  infer_instance

/-- The projection formula for the dual of an invertible sheaf,
obtained by taking the mate of the tensor comparison for its inverse. -/
def invertibleDualProjectionIso {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules)
    (h : Invertible.Scheme.Modules.IsInvertible M) :
    Scheme.Modules.pushforward f ⋙ tensorLeft (Dual.Scheme.Modules.dualObj M) ≅
      tensorLeft ((Scheme.Modules.pullback f).obj (Dual.Scheme.Modules.dualObj M)) ⋙ Scheme.Modules.pushforward f := by
  let F := Scheme.Modules.pullback f
  let U := Scheme.Modules.pushforward f
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
  let N := Dual.Scheme.Modules.dualObj M
  let e := evaluateInvertible h
  let e' := pullbackEvaluation f h
  let A := InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse M N e (β_ N M ≪≫ e)
  let B := InvertibleTensorEquivalence.tensorLeftEquivalenceOfInverse (F.obj M) (F.obj N) e'
    (β_ (F.obj N) (F.obj M) ≪≫ e')
  have hF : A.functor ⋙ F ≅ F ⋙ B.functor := (Functor.Monoidal.commTensorLeft M (F := F)).symm
  exact EquivalenceRightAdjointMate.inverseEquivalenceCommutesWithRightAdjoint A B F U
    (Scheme.Modules.pullbackPushforwardAdjunction f) hF

/-- The original projection isomorphism is the usual tensorator
followed by the actual pullback-pushforward counit. -/
theorem invertibleDualProjectionIso_hom_app {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules)
    (h : Invertible.Scheme.Modules.IsInvertible M) (A : Y.Modules) :
    let F := Scheme.Modules.pullback f
    let U := Scheme.Modules.pushforward f
    letI : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
    let P := Dual.Scheme.Modules.dualObj M
    let adj := Scheme.Modules.pullbackPushforwardAdjunction f
    (invertibleDualProjectionIso f M h).hom.app A = adj.homEquiv (P ⊗ U.obj A) (F.obj P ⊗ A)
      ((Functor.Monoidal.μIso F P (U.obj A)).inv ≫ (F.obj P ◁ adj.counit.app A)) := by
  let F := Scheme.Modules.pullback f
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
  exact invertibleTensorProjection_hom F (evaluateInvertible h) (Scheme.Modules.pushforward f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) A

/-- The projection formula for the square of the dual line. -/
def invertibleDualDoubleProjectionIso {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules)
    (h : Invertible.Scheme.Modules.IsInvertible M) (A : Y.Modules) :
    (Scheme.Modules.pushforward f).obj
        (A ⊗ ((Scheme.Modules.pullback f).obj (Dual.Scheme.Modules.dualObj M) ⊗
          (Scheme.Modules.pullback f).obj (Dual.Scheme.Modules.dualObj M))) ≅
      (Scheme.Modules.pushforward f).obj A ⊗ (Dual.Scheme.Modules.dualObj M ⊗ Dual.Scheme.Modules.dualObj M) := by
  let P := Dual.Scheme.Modules.dualObj M
  let U := Scheme.Modules.pushforward f
  let Q := (Scheme.Modules.pullback f).obj P
  let r := invertibleDualProjectionIso f M h
  have rA : P ⊗ U.obj A ≅ U.obj (Q ⊗ A) := r.app A
  have rB : P ⊗ U.obj (Q ⊗ A) ≅ U.obj (Q ⊗ (Q ⊗ A)) := r.app (Q ⊗ A)
  exact U.mapIso (β_ A (Q ⊗ Q)) ≪≫ U.mapIso (α_ Q Q A) ≪≫ rB.symm ≪≫
    (Iso.refl P ⊗ᵢ rA.symm) ≪≫ (α_ P P (U.obj A)).symm ≪≫ β_ (P ⊗ P) (U.obj A)

#print axioms cartierPoleMapFromSquare
#print axioms cartierPoleMapFromSquare_evaluation
#print axioms cartierPoleMapFromSquare_pullback_isIso
#print axioms invertibleDualProjectionIso
#print axioms invertibleDualProjectionIso_hom_app
#print axioms invertibleDualDoubleProjectionIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
