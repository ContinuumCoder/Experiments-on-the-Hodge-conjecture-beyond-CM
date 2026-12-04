import MumfordUpstream.CubicAdditiveSupportDeck
import MumfordUpstream.InvariantOpenDerivedSupportBetti

/-! # Actual relative Betti cohomology and the geometric cubic derived support action -/

namespace MumfordUpstream.CubicGeometricSupportBetti

open CategoryTheory TopologicalSpace Set
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAdditiveSupportDeck MumfordUpstream.CubicSingularOrientationDeck
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.InvariantOpenDerivedSupportBetti
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev X := ambientTop
private abbrev ASh := X.Sheaf Ab
private abbrev O := ambientComplement
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev hO := ambientDeck_preimage_complement
private abbrev K : CochainComplex.Plus ASh := ⟨supportedInjectiveComplex X O, ⟨0, inferInstance⟩⟩
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance additiveSheafDerived (Y : TopCat.{0}) : HasDerivedCategory (Y.Sheaf Ab) := HasDerivedCategory.standard _
local instance additiveDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance : T2Space X := compactAmbient_t2Space
local instance : ∀ V : Opens X, ParacompactSpace V := compactAmbient_open_paracompact

private abbrev P := Γ.rightDerivedFunctorPlus
private abbrev q := DerivedCategory.Plus.Q (C := ASh)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
private abbrev L (n : ℕ) := relativeSingularCohomology Q X (O : Set X) n
private abbrev hSign : MapsTo E.hom (O : Set X) (O : Set X) :=
  fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev r (n : ℕ) := relativeSingularCohomologyMap Q E.hom hSign n

/-- The actual relative Betti group is identified with cohomology of derived
support using the normalization on genuine singular cochains. -/
def compactRelativeBettiToDerivedSupportIso (n : ℕ) : UQ.obj (L n) ≅ (H n).obj (P.obj (q.obj K)) :=
  relativeBettiDerivedSupportIso X O n compactAmbient_contractibleOpenBasis

/-- The geometric deck comparison on derived support, after taking global sections. -/
def compactGeometricDerivedSupportDeck (n : ℕ) : (H n).obj (P.obj (q.obj K)) ⟶ (H n).obj (P.obj (q.obj K)) :=
  invariantOpenDerivedSupportDeck X O n E hO

/-- The genuine relative singular cohomology action and the geometric derived
support action agree for the actual compact cubic. -/
theorem compactRelativeBettiToDerivedSupportIso_deck (n : ℕ) :
    UQ.map (r n) ≫ (compactRelativeBettiToDerivedSupportIso n).hom =
      (compactRelativeBettiToDerivedSupportIso n).hom ≫ compactGeometricDerivedSupportDeck n :=
  relativeBettiDerivedSupportIso_deck X O n compactAmbient_contractibleOpenBasis E hO

#print axioms compactRelativeBettiToDerivedSupportIso_deck

end

end MumfordUpstream.CubicGeometricSupportBetti
