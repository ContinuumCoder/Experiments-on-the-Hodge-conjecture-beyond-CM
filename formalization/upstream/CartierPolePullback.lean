import MumfordUpstream.AlgebraicCartierLogKernel
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealPullbackIso
import OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorGeneral

/-! The pole line in the native conormal construction commutes
with base change of an effective Cartier divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory BraidedCategory
open OAI.AlgebraicGeometry.Divisors.LineBundles OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance cartierPolePullbackMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance cartierPolePullbackSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private abbrev idealModule {X E : Scheme.{0}} (c : E ⟶ X) :=
  SchemeIdealModule.BundleCycles.schemeIdealModule c

private abbrev poleModule {X E : Scheme.{0}} (c : E ⟶ X) :=
  Dual.Scheme.Modules.dualObj (idealModule c)

private abbrev Cartier {X E : Scheme.{0}} (c : E ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c

theorem cartierIdealModule_isInvertible {X E : Scheme.{0}} (c : E ⟶ X) [IsClosedImmersion c]
    (hc : Cartier c) : Invertible.Scheme.Modules.IsInvertible (idealModule c) := by
  classical
  let L := Cartier.IdealBundle.Cycles.cartierIdealLineBundle c hc
  choose U hU frame using L.locallyTrivial
  refine ⟨X, U, top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩), ?_⟩
  intro x
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app (idealModule c)) ≪≫
    Classical.choice (frame x)⟩

private def poleEvaluation {X E : Scheme.{0}} (c : E ⟶ X) [IsClosedImmersion c] (hc : Cartier c) :
    idealModule c ⊗ poleModule c ≅ 𝟙_ X.Modules :=
  TensorSections.monoidalTensorObjIso _ _ ≪≫
    InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso (cartierIdealModule_isInvertible c hc) ≪≫
    (TensorSections.monoidalUnitObjIso X).symm

private def comparePoleFactors {X : Scheme.{0}} {I P Q : X.Modules}
    (a : I ⊗ P ≅ 𝟙_ X.Modules) (b : I ⊗ Q ≅ 𝟙_ X.Modules) : P ≅ Q :=
  (λ_ P).symm ≪≫ (b.symm ⊗ᵢ Iso.refl P) ≪≫ (braiding I Q ⊗ᵢ Iso.refl P) ≪≫
    α_ Q I P ≪≫ (Iso.refl Q ⊗ᵢ a) ≪≫ ρ_ Q

/-- In a Cartesian square of two effective Cartier divisors, the
literal inverse ideal sheaf is pulled back from the original pole line. -/
def cartierPoleModulePullbackIso {X E Y E' : Scheme.{0}} (c : E ⟶ X) (d : E' ⟶ Y)
    (f : Y ⟶ X) (g : E' ⟶ E) [IsClosedImmersion c] [IsClosedImmersion d]
    (H : IsPullback d g f c) (hc : Cartier c) (hd : Cartier d) :
    (Scheme.Modules.pullback f).obj (poleModule c) ≅ poleModule d := by
  let F := Scheme.Modules.pullback f
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f
  let I := idealModule c
  let P := poleModule c
  let a := Cartier.IdealPullbackIso.BundleCycles.cartierIdealPullbackIso c d f g H hc hd
  let H₁ : idealModule d ⊗ F.obj P ≅ 𝟙_ Y.Modules :=
    (a.symm ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso F I P ≪≫
    F.mapIso (poleEvaluation c hc) ≪≫ (Functor.Monoidal.εIso F).symm
  exact comparePoleFactors H₁ (poleEvaluation d hd)

#print axioms cartierPoleModulePullbackIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
