import MumfordUpstream.CubicFilteredPointStalkComparison
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk

/-! # Relative cochain stalks at the two cubic singularities -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite Set
open Mumford.PointDirectImage MumfordUpstream.CubicAnalyticJets MumfordUpstream.CubicIntrinsicOddComplement
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk
open OAI.AlgebraicTopology.Cohomology.Singular.SheafQuasiIso

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := ambientTop
private abbrev A : Set X := ambientComplement
private abbrev point := compactWitnessAmbientSingularPoint
private abbrev P (n : ℕ) := relativeCohomologyPresheaf C X A n

/-- Restrict a global relative class to a neighborhood of a cubic singularity
and take its germ in the cohomology of the actual relative cochain sheaf. -/
def compactRelativeComplexPointCochainGerm (i : Fin 2) (n : ℕ)
    (U : Opens X) (hU : point i ∈ U) :=
  (relativeCohomologyPresheafTopIso C X A n).inv ≫
    (P n).map (homOfLE (le_top : U ≤ ⊤)).op ≫
    HomologicalComplex.homologyMap (relativeSheafCochainGerm C X A U (point i) hU) n

/-- The cochain stalk comparison agrees with the compact relative Betti germ
for any choice of neighborhood of either singularity. -/
theorem compactRelativeComplexPointCochainGerm_comp (i : Fin 2) (n : ℕ)
    (U : Opens X) (hU : point i ∈ U) :
    compactRelativeComplexPointCochainGerm i n U hU ≫
      (relativeSheafStalkCohomologyIso C X A (point i) n).hom =
    compactRelativeComplexPointGerm i n := by
  simp only [compactRelativeComplexPointCochainGerm, Category.assoc,
    relativeSheafStalkCohomologyIso_germ]
  change (relativeCohomologyPresheafTopIso C X A n).inv ≫
      ((P n).map (homOfLE (le_top : U ≤ ⊤)).op ≫ (P n).germ U (point i) hU) = _
  rw [TopCat.Presheaf.germ_res]
  rfl

/-- The localization condition on an integrated pole class can be checked
in the cohomology of the actual relative cochain sheaf stalk. -/
theorem compactPoleRelativeCochainGerm_eq_zero_iff (i : Fin 2)
    (U : Opens X) (hU : point i ∈ U) (a : WitnessPoleHypercohomology5) :
    compactRelativeComplexPointCochainGerm i 6 U hU (ambientPoleToRelativeBetti a) = 0 ↔
      compactRelativeComplexPointGerm i 6 (ambientPoleToRelativeBetti a) = 0 := by
  let e := relativeSheafStalkCohomologyIso C X A (point i) 6
  have h := ConcreteCategory.congr_hom (compactRelativeComplexPointCochainGerm_comp i 6 U hU)
    (ambientPoleToRelativeBetti a)
  change e.hom (compactRelativeComplexPointCochainGerm i 6 U hU (ambientPoleToRelativeBetti a)) = _ at h
  have h0 : e.hom 0 = 0 := e.hom.hom.map_zero
  constructor
  · intro hz
    exact h.symm.trans ((congrArg (fun v => e.hom v) hz).trans h0)
  · intro hz
    exact (ConcreteCategory.bijective_of_isIso e.hom).injective
      (h.trans (hz.trans h0.symm))

/-- Degree-six cohomology of the sheafified relative singular cochain stalk. -/
abbrev WitnessRelativeCochainPointStalk (i : Fin 2) : ModuleCat.{0} ℂ :=
  (sheafStalkCochainComplex (sheafifiedCochainComplex (relativePresheafComplex C X A))
    (point i)).homology 6

/-- A local filtered comparison into the actual relative cochain stalk
identifies the compact point-germ kernel with the local double-pole jet kernel. -/
theorem witnessPole_pointGerm_zero_iff_jet_zero_of_cochainComparison (i : Fin 2)
    (U : Opens X) (hU : point i ∈ U) {H : Type} [AddCommGroup H] [Module ℂ H]
    (F : ℤ → Submodule ℂ H) (hF : Antitone F) (h₅ : F 5 = ⊥)
    [FiniteDimensional ℂ (F 4)] (h₄ : Module.finrank ℂ (F 4) = 4)
    (q : doublePoleSpace (witnessEquationAt i) →ₗ[ℂ] level F 1) (hq : Function.Surjective q)
    (hlinear : ∀ (r : OriginGerm 5) (a : originIdeal 5),
      levelOneDistribution F hF h₅ (q (numeratorToDoublePole (witnessEquationAt_ne_zero i) (r • a))) =
        pointJetAction 5 r (levelOneDistribution F hF h₅
          (q (numeratorToDoublePole (witnessEquationAt_ne_zero i) a))))
    (hder : ∀ a : doublePoleSpace (witnessEquationAt i),
      a.val = meromorphicDerivative (Fin.last 4) (germToMeromorphic (witnessEquationAt i))⁻¹ → q a = 0)
    (toCochainStalk : level F 1 →ₗ[ℂ] WitnessRelativeCochainPointStalk i)
    (hinj : Function.Injective toCochainStalk)
    (hcomm : ∀ a : WitnessPoleHypercohomology5, toCochainStalk (q (witnessLocalPole a i)) =
      compactRelativeComplexPointCochainGerm i 6 U hU (ambientPoleToRelativeBetti a))
    (a : WitnessPoleHypercohomology5) :
    compactRelativeComplexPointGerm i 6 (ambientPoleToRelativeBetti a) = 0 ↔
      doublePoleJet (witnessEquationAt_ne_zero i) (witnessLocalPole a i) = 0 := by
  let e : WitnessRelativeCochainPointStalk i ≅ WitnessRelativePointStalk i :=
    relativeSheafStalkCohomologyIso C X A (point i) 6
  let toStalk := e.hom.hom.comp toCochainStalk
  refine witnessPole_pointGerm_zero_iff_jet_zero i F hF h₅ h₄ q hq hlinear hder toStalk
    ((ConcreteCategory.bijective_of_isIso e.hom).injective.comp hinj) ?_ a
  intro v
  exact (congrArg (fun w => e.hom w) (hcomm v)).trans
    (ConcreteCategory.congr_hom (compactRelativeComplexPointCochainGerm_comp i 6 U hU)
      (ambientPoleToRelativeBetti v))

#print axioms compactRelativeComplexPointCochainGerm_comp
#print axioms compactPoleRelativeCochainGerm_eq_zero_iff
#print axioms witnessPole_pointGerm_zero_iff_jet_zero_of_cochainComparison

end

end MumfordUpstream.CubicAmbientTopology
