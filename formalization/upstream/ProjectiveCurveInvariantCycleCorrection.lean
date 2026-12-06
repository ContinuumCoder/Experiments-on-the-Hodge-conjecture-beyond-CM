import MumfordUpstream.CurveLefschetzInvariantCorrection
import MumfordUpstream.ProjectiveFibreInvolution
import MumfordUpstream.CyclicPeriodCompactParameterPoints

/-! Apply the invariant cycle and Lefschetz theorems to the literal
fibre of a smooth projective family over an open curve. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Coniveau (geometricConiveau Support)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev B := compactPeriodParameterLine

/-- On a smooth projective fivefold, an ample class invariant under an involution can be taken by
symmetrizing an ample divisor. General members meet any fixed support
properly, and restriction to a smooth fourfold satisfies hard Lefschetz. -/
def ProjectiveInvariantPolarization : Prop :=
  ∀ (X : Variety) (_ : X.complexDimension = 5) (d : X.toOver ⟶ X.toOver) (_ : d ≫ d = 𝟙 _),
    ∃ L : X.rationalCohomology 2, pullback d 2 L = L ∧
      (∀ Z : Support X 1, ∃ (D : DimensionCycleSupport X 1) (W : Support X 2),
        Z.points ∩ Set.range D.analyticInclusion ⊆ W.points ∧
        ∃ s : ℚ, s ≠ 0 ∧ D.rationalCycleClass = s • L) ∧
      (∀ (F : Variety) (_ : F.complexDimension = 4) (j : F.toOver ⟶ X.toOver) (_ : IsClosedImmersion j.left),
        ∃ Lf : F.rationalCohomology 3 ≃ₗ[ℚ] F.rationalCohomology 5,
          ∀ x, Lf x = cupAmple F (pullback j 2 L) x)

/-- Invariance in degrees three and five and compatibility of the two
monodromy actions with cup by the restriction of a global class. -/
def InvariantCyclesAndCupOnFibre (X F : Variety) (j : F.toOver ⟶ X.toOver) : Prop :=
  ∃ (I : Type) (M₃ : I → Module.End ℚ (F.rationalCohomology 3))
    (M₅ : I → Module.End ℚ (F.rationalCohomology 5)),
    (∀ g x, M₅ g (pullback j 5 x) = pullback j 5 x) ∧
    (∀ x, (∀ g, M₃ g x = x) → x ∈ (pullback j 3).range) ∧
    ∀ (L : X.rationalCohomology 2) g x,
      cupAmple F (pullback j 2 L) (M₃ g x) = M₅ g (cupAmple F (pullback j 2 L) x)

def ProjectiveCurveInvariantCycles : Prop :=
  ∀ (X : Variety) (f : X.toOver ⟶ B) (S : B.left.Opens) (_ : Smooth (f.left ∣_ S))
    (s : schemeComplexPoints B) (_ : schemeComplexPoints.underlying s ∈ S)
    (F : Variety) (e : F.toOver ≅ actualComplexFibre f s),
    InvariantCyclesAndCupOnFibre X F (e.hom ≫ complexFibreProjection f s)

theorem exists_fibreEdgeCorrection_of_projectiveInvariantCycles
    (polarization : ProjectiveInvariantPolarization) (invariantCycles : ProjectiveCurveInvariantCycles)
    (X : Variety) (hX : X.complexDimension = 5)
    (f : X.toOver ⟶ B) (S : B.left.Opens) (hS : Smooth (f.left ∣_ S))
    (s : schemeComplexPoints B) (hs : schemeComplexPoints.underlying s ∈ S)
    (F : Variety) (hF : F.complexDimension = 4) (e : F.toOver ≅ actualComplexFibre f s)
    (d : X.toOver ⟶ X.toOver) (hd : d ≫ f = f) (hSq : d ≫ d = 𝟙 _)
    (hN : geometricConiveau X 1 3 = ⊤)
    (x : X.rationalCohomology 5) (hOdd : pullback d 5 x = -x) :
    let j := e.hom ≫ complexFibreProjection f s
    ∃ y ∈ geometricConiveau X 2 5, pullback d 5 y = -y ∧ pullback j 5 y = pullback j 5 x := by
  intro j
  let r := complexFibreEnd f s d hd
  let dF := e.hom ≫ r ≫ e.inv
  have hr : r ≫ complexFibreProjection f s = complexFibreProjection f s ≫ d :=
    Over.OverMorphism.ext (complexFibreEnd_fst f s d hd)
  have hj : j ≫ d = dF ≫ j := by
    unfold dF
    simp only [j,Category.assoc,Iso.inv_hom_id_assoc]
    rw [hr]
  let : IsSeparated B.hom := inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let : IsClosedImmersion s.left := schemeComplexPoint_isClosedImmersion s
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have hClosed : IsClosedImmersion j.left := inferInstanceAs
    (IsClosedImmersion (e.hom.left ≫ pullback.fst f.left s.left))
  obtain ⟨L,hL,hMove,hHL⟩ := polarization X hX d hSq
  obtain ⟨a,ha⟩ := hHL F hF j hClosed
  obtain ⟨I,M₃,M₅,hInv,hGlob,hMon⟩ := invariantCycles X f S hS s hs F e
  apply exists_oddConiveauTwo_lift_of_geometricInvolution j d dF hSq hj L hL a ha M₃ M₅ _ hInv hGlob hN hMove x hOdd
  intro g z
  rw [ha,ha]
  exact hMon L g z

#print axioms exists_fibreEdgeCorrection_of_projectiveInvariantCycles

end
end Mumford.Betti
