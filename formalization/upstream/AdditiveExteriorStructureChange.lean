import MumfordUpstream.ExteriorStructureTransport

/-! The additive coefficient map for equal complex structure maps. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

def additiveExteriorStructureChange {X : Scheme.{0}} {a b : X ⟶ complexBase}
    (h : a = b) (q : ℕ) :=
  (SheafOfModules.toSheaf X.ringCatSheaf).map (exteriorStructureChange h q)

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
