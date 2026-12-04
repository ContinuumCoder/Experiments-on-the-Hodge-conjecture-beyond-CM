import MumfordUpstream.CubicIntrinsicOddComplement
import MumfordUpstream.CubicRelativePointCoefficients

/-! # Vanishing of the complex relative germs on intrinsic intersection cohomology -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicIntrinsicIHRelativeDeck MumfordUpstream.CubicSingularRelativeKernel
open MumfordUpstream.CubicRelativePointSigns MumfordUpstream.RelativeBettiCoefficientExtension

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- The intrinsic complex intersection comparison lands in the kernel
of the actual complex relative germ at either singular point. -/
theorem compactIntrinsicComplexIH4ToRelative_pointGerm_zero (i : Fin 2) (x : ComplexWitnessIH4) :
    compactRelativeComplexPointGerm i 6 (compactIntrinsicComplexIH4ToRelative x) = 0 := by
  let e := compactIntrinsicIH4RelativeGermKernelEquiv
  let V := compactCubicRelativeGermKernel
  have hV (v) (hv : v ∈ V) : compactRelativePointGerm i 6 v = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) i
  have h := compactRelativeComplexPointGerm_zero_of_scalarExtension i V hV (e.toLinearMap.baseChange ℂ x)
  let c := relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6
  change compactRelativeComplexPointGerm i 6 (c ((V.subtype.comp e.toLinearMap).baseChange ℂ x)) = 0
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  exact h

#print axioms compactIntrinsicComplexIH4ToRelative_pointGerm_zero

end

end MumfordUpstream.CubicIntrinsicOddComplement
