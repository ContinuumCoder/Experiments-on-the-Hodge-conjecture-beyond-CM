import MumfordUpstream.CubicWitnessInteriorThom
import MumfordUpstream.CubicWitnessIntrinsicPoleKernel
import MumfordUpstream.CubicIntrinsicRelativePointComparison

/-! The ordinary regular Thom map gives a complex relative class with the
two actual point germs zero. The pole test uses these properties directly. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory
open CubicAmbientTopology CubicProjectiveTopology CubicIntrinsicOddComplement
open CubicOddRelativeCohomology CubicRelativePointSigns CubicSingularRelativeKernel
open CubicRelativeGermVanishing
open CubicAnalyticJets RelativeBettiCoefficientExtension
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev f := compactWitnessIH4ToRelativeViaRegularThom.hom
private abbrev c := relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6

def compactWitnessComplexIH4ToRelativeViaRegularThom : ComplexWitnessIH4 →ₗ[ℂ] WitnessRelativeBetti6 :=
  c.comp (f.baseChange ℂ)

theorem compactWitnessComplexIH4ToRelativeViaRegularThom_injective :
    Function.Injective compactWitnessComplexIH4ToRelativeViaRegularThom := by
  let : Module.Free ℚ ℂ := Module.Free.of_divisionRing ℚ ℂ
  let : Module.Flat ℚ ℂ := Module.Flat.of_free
  exact (relativeCohomologyCoefficientMap_injective ℂ ambientTop _ 6).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ compactWitnessIH4ToRelativeViaRegularThom_injective)

theorem compactWitnessComplexIH4ToRelativeViaRegularThom_germ (i : Fin 2) (x : ComplexWitnessIH4) :
    compactRelativeComplexPointGerm i 6 (compactWitnessComplexIH4ToRelativeViaRegularThom x) = 0 := by
  let V := compactCubicRelativeGermKernel
  let F := f.codRestrict V (fun y => LinearMap.mem_ker.mpr (funext
    ((compactRelativeSixClass_zero_iff_points (f y)).mp (compactWitnessIH4ToRelativeViaRegularThom_zero_germs y))))
  have hV (v) (hv : v ∈ V) : compactRelativePointGerm i 6 v = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) i
  have h := compactRelativeComplexPointGerm_zero_of_scalarExtension i V hV (F.baseChange ℂ x)
  have hF : V.subtype.comp F = f := rfl
  change compactRelativeComplexPointGerm i 6 (c (f.baseChange ℂ x)) = 0
  rw [← hF,LinearMap.baseChange_comp,LinearMap.comp_apply]
  exact h

/-- Once the global representative gives the odd regular Thom class,
vanishing follows without choosing a second model of the relative group. -/
theorem witnessIH4_eq_zero_of_odd_regularThom_pole (x : ComplexWitnessIH4)
    (v : WitnessPoleHypercohomology5)
    (hPole : ambientPoleToRelativeBetti v = compactWitnessComplexIH4ToRelativeViaRegularThom x)
    (hOdd : actualDeckOnDegreeSix ℂ (ambientPoleToRelativeBetti v) = -ambientPoleToRelativeBetti v) :
    x = 0 := by
  have h := witnessRelativePoleClass_eq_zero_of_odd_germs v hOdd (fun i => by
    rw [hPole]
    exact compactWitnessComplexIH4ToRelativeViaRegularThom_germ i x)
  apply compactWitnessComplexIH4ToRelativeViaRegularThom_injective
  rw [← hPole,h,map_zero]

#print axioms compactWitnessComplexIH4ToRelativeViaRegularThom_injective
#print axioms compactWitnessComplexIH4ToRelativeViaRegularThom_germ
#print axioms witnessIH4_eq_zero_of_odd_regularThom_pole

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
