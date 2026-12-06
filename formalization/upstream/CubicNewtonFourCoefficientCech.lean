import Mumford.CubicToricZeroPoleH2
import MumfordUpstream.CubicNewtonFourNumeratorEquivOnFaces

/-! The signed Newton Čech equations for a four-form split into the
five already computed scalar coefficient equations. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicTopology.DeRham.Comparison.SmoothCech

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev X := witnessNewtonScheme
private abbrev U := witnessNewtonMaximalOpens

def fourCoefficientPresheaf : TopCat.Presheaf AddCommGrpCat X.toTopCat where
  obj V := AddCommGrpCat.of (∀ i : Fin 5, (zeroPolePresheaf (fourHeightIndex i)).obj V)
  map f := AddCommGrpCat.ofHom {
    toFun := fun x i => (zeroPolePresheaf (fourHeightIndex i)).map f (x i)
    map_zero' := funext (fun _ => map_zero _)
    map_add' := fun x y => funext (fun i => map_add _ (x i) (y i)) }
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change (zeroPolePresheaf (fourHeightIndex i)).map (𝟙 V) (x i) = x i
    exact ConcreteCategory.congr_hom ((zeroPolePresheaf (fourHeightIndex i)).map_id V) (x i)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change (zeroPolePresheaf (fourHeightIndex i)).map (f ≫ g) (x i) =
      (zeroPolePresheaf (fourHeightIndex i)).map g ((zeroPolePresheaf (fourHeightIndex i)).map f (x i))
    rw [Functor.map_comp]
    rfl

private theorem fourCoefficientDelta_apply (n : ℕ)
    (c : AbelianCechCochain fourCoefficientPresheaf U n) (a : Fin (n + 2) → Fin 29)
    (i : Fin 5) :
    abelianCechDelta fourCoefficientPresheaf U n c a i =
      abelianCechDelta (zeroPolePresheaf (fourHeightIndex i)) U n (fun f => c f i) a := by
  let V := op (cechIntersection U a)
  let e : fourCoefficientPresheaf.obj V →+ (zeroPolePresheaf (fourHeightIndex i)).obj V :=
    { toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change e (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
    fourCoefficientPresheaf.map (homOfLE (cechIntersection_le_precomp U a j.succAbove)).op
      (c (a ∘ j.succAbove))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  rfl

theorem fourCoefficientPresheaf_Cech_H2_exact
    (c : AbelianCechCochain fourCoefficientPresheaf U 2)
    (hc : abelianCechDelta fourCoefficientPresheaf U 2 c = 0) :
    ∃ b : AbelianCechCochain fourCoefficientPresheaf U 1,
      abelianCechDelta fourCoefficientPresheaf U 1 b = c := by
  let a (i : Fin 5) : zeroPoleCochain (fourHeightIndex i) 2 := fun f => c f i
  have ha (i : Fin 5) : abelianCechDelta _ U 2 (a i) = 0 := by
    funext f
    rw [← fourCoefficientDelta_apply 2 c f i, hc]
    rfl
  choose b hb using fun i => zeroPole_nativeCech_H2_exact (fourHeightIndex i) (a i) (ha i)
  refine ⟨fun f i => b i f,?_⟩
  funext f i
  rw [fourCoefficientDelta_apply]
  exact congrFun (hb i) f

#print axioms fourCoefficientPresheaf_Cech_H2_exact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
