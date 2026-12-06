import MumfordUpstream.BettiPushforward
import MumfordUpstream.GaussianAuxiliarySmoothProjective

/-! The three covering-curve factors and two elliptic factors of the
auxiliary product. -/

noncomputable section

open Mumford.Betti

namespace Mumford.QuaternionHodgeStructure

/-- The three copies of the covering curve and the two auxiliary
elliptic curves, in the order of the manuscript. -/
def auxiliaryCurveFactors (X : Variety) (Y : Fin 2 → Variety) : Fin 5 → Variety :=
  ![X,X,X,Y 0,Y 1]

end Mumford.QuaternionHodgeStructure

namespace MumfordUpstream.GaussianAuxiliaryCurves

/-- The native elliptic factors used in the Gaussian fivefold. -/
def gaussianEllipticFactor : Fin 2 → Variety :=
  Fin.cases (compactAuxiliaryVariety .E₀) (fun _ => compactAuxiliaryVariety .E_g)

end MumfordUpstream.GaussianAuxiliaryCurves

end
