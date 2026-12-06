import MumfordUpstream.ProjectiveCurveInvariantCycleCorrection
import MumfordUpstream.CurveInvariantAmpleClass
import MumfordUpstream.CurveLefschetzCoefficientReduction
import MumfordUpstream.CurveMovingDivisorConiveau

/-! The invariant-cycle correction using hard Lefschetz for the
restriction of an actual ample line bundle. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Coniveau (geometricConiveau)
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.ChernClasses
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev B := compactPeriodParameterLine

theorem exists_fibreEdgeCorrection_of_hardLefschetz
    (lefschetz : HardLefschetzFourfoldDegreeThree)
    (X : Variety) (f : X.toOver ⟶ B) (s : schemeComplexPoints B)
    (F : Variety) (hF : F.complexDimension = 4) (e : F.toOver ≅ actualComplexFibre f s)
    (invariantCycles : InvariantCyclesAndCupOnFibre X F (e.hom ≫ complexFibreProjection f s))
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
    simp only [j, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hr]
  let : IsSeparated B.hom := inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))
  let : IsClosedImmersion s.left := schemeComplexPoint_isClosedImmersion s
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  let : IsClosedImmersion j.left := inferInstanceAs
    (IsClosedImmersion (e.hom.left ≫ pullback.fst f.left s.left))
  obtain ⟨L, hL, hFixed, hAlg⟩ := exists_invariantAmpleChernClass X d hSq
  let c := lineBundleChernClass X.presentation L
  have hAmp : (L.pullback j.left).IsAmple := hL.pullback_of_isAffineHom j.left
  have hChern : lineBundleChernClass F.presentation (L.pullback j.left) = pullback j 2 c :=
    ChernEmbeddingIndependence.lineBundleChernClass_pullback j L
  have hBij : Function.Bijective (cupAmple F (pullback j 2 c)) := by
    rw [← hChern]
    exact lefschetz F hF (L.pullback j.left) hAmp
  let a := LinearEquiv.ofBijective (cupAmple F (pullback j 2 c)) hBij
  have ha (v : F.rationalCohomology 3) : a v = cupAmple F (pullback j 2 c) v := rfl
  have hCup (v : X.rationalCohomology 3) : cupAmple X c v ∈ geometricConiveau X 2 5 :=
    cup_algebraicDivisor_mem_coniveau_two c hAlg (by rw [hN]; exact Submodule.mem_top)
  obtain ⟨I, M₃, M₅, hInv, hGlob, hMon⟩ := invariantCycles
  apply exists_oddConiveauTwo_lift_of_geometricInvolution_of_cup j d dF hSq hj c hFixed a ha
    M₃ M₅ _ hInv hGlob hCup x hOdd
  intro g z
  rw [ha, ha]
  exact hMon c g z

#print axioms exists_fibreEdgeCorrection_of_hardLefschetz

end
end Mumford.Betti
