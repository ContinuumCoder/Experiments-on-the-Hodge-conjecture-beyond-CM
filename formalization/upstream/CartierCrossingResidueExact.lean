import MumfordUpstream.CartierCrossingResidueOverlap
import MumfordUpstream.CartierLogDifferentialAlgebraEquiv
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! Exactness on a crossing chart, expressed in the sections of the
actual logarithmic modules on the scheme and its closed divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Module TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 250000

attribute [local instance] sectionAlgebra
attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex

variable {Y : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i]
  {E : Y.left.IdealSheafData} (U : CartierCrossingSectionChart Y i E)

private abbrev D₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev DU : D.affineOpens := ⟨i ⁻¹ᵁ U.U.1,U.U.2.preimage i⟩
private abbrev B := sectionRing (D₀ (i := i)) (op (DU U).1)
private abbrev e := closedCartierSectionEquiv Y i U.U U.c.g U.g_conormal
private abbrev H {Z : Scheme.{0}} (I : Z.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)

local instance strictSectionComplex : Algebra ℂ (B U) :=
  specSectionScalarAlgebra (i ≫ Y.hom) (DU U).1

def CartierCrossingSectionChart.strictFrame : Basis (TangentVariables U.c.normalIndex) (B U) Ω[B U⁄ℂ] := by
  let S := hypersurfaceRing U.c.g
  let B₀ := B U
  let φ := e U
  let : Algebra S B₀ := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ S B₀ := IsScalarTower.of_algebraMap_eq (fun z => (φ.commutes z).symm)
  let : Algebra.Etale S B₀ := (RingHom.Etale.of_bijective (f := φ.toRingHom) φ.bijective).toAlgebra
  let : Module.Free S Ω[S⁄ℂ] := Module.Free.of_basis U.c.tangentFrame
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale ℂ S B₀).basis U.c.tangentFrame

include U in
abbrev CartierCrossingSectionChart.strictChart : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) := by
  let : Module.Free (B U) Ω[B U⁄ℂ] := Module.Free.of_basis U.strictFrame
  let : Module.Finite (B U) Ω[B U⁄ℂ] := Module.Finite.of_basis U.strictFrame
  refine affineLogChart_of_freeDifferentials (D₀ (i := i)) (E.comap i) (DU U) (e U U.c.tStrict)
    (strictBoundarySection_isRegular Y i U.U U.c U.g_conormal) ?_
  have h := strictBoundarySection_principal Y i E U.U U.c U.g_conormal U.t_principal
  change RingHom.ker ((E.comap i).subschemeι.app (DU U).1).hom = _ at h
  rwa [← Scheme.Hom.ker_apply _ (DU U),Scheme.IdealSheafData.ker_subschemeι] at h

variable (hE : H E) (hT : H (i.ker*E)) (hD : H (E.comap i)) (q : ℕ)

private def strictSectionEquiv :
    (logNumeratorLattice (K := ℂ) q U.c.tStrict) ≃
      (cartierLogModule (D₀ (i := i)) (E.comap i).subschemeι q hD).val.obj (op (DU U).1) :=
  (logNumeratorEquivOfAlgEquiv (e U) q U.c.tStrict).toEquiv.trans
    (U.strictChart.sections hD q).toEquiv

private theorem strictSectionEquiv_zero : strictSectionEquiv U hD q 0 = 0 := by
  let a := (logNumeratorEquivOfAlgEquiv (e U) q U.c.tStrict).toLinearMap
  let b := (U.strictChart.sections hD q).toLinearMap
  change b (a 0) = 0
  rw [map_zero,map_zero]

theorem CartierCrossingSectionChart.residue_section_formula
    (w : logNumeratorLattice (K := ℂ) (q+1) (U.c.g*U.c.t)) :
    U.residue hT hD q (U.additional.total.sections hT (q+1) w) =
      strictSectionEquiv U hD q (crossingLogResidue U.c.frame U.c.normalIndex q U.c.g U.c.t
        U.c.normalDerivative U.c.boundaryRegularOnStrict U.c.normalRegularOnBoundary w) := by
  refine (U.residue_apply hT hD q w).trans ?_
  rfl

theorem CartierCrossingSectionChart.exact_sections
    (hBasis : Opens.IsBasis (Set.range (fun V : AdditionalDivisorChart Y E i.ker => V.U.1))) :
    let f := (cartierLogAdditionalDivisorInclusion hE hT (q+1) hBasis).val.app (op U.U.1)
    let r := U.residue hT hD q
    Function.Injective f ∧ Function.Exact f r ∧ Function.Surjective r := by
  dsimp only
  let r := crossingLogResidue U.c.frame U.c.normalIndex q U.c.g U.c.t U.c.normalDerivative
    U.c.boundaryRegularOnStrict U.c.normalRegularOnBoundary
  let f := crossingRegularNumerator U.c.frame q U.c.g U.c.t
    U.c.boundaryRegularOnStrict U.c.normalRegularOnBoundary
  let β := U.additional.base.sections hE (q+1)
  let α := U.additional.total.sections hT (q+1)
  let γ := strictSectionEquiv U hD q
  let F := (cartierLogAdditionalDivisorInclusion hE hT (q+1) hBasis).val.app (op U.U.1)
  let R := U.residue hT hD q
  have hF (w : logNumeratorLattice (K := ℂ) (q+1) U.c.t) : F (β w) = α (f w) := by
    rw [show F (β w) = α (logNumeratorAdditionalDivisor (q+1) U.c.g U.c.t w) from
      cartierLogAdditionalDivisorInclusion_app hE hT (q+1) hBasis U.additional w]
    exact congrArg α (Subtype.ext rfl)
  have hR (w : logNumeratorLattice (K := ℂ) (q+1) (U.c.g*U.c.t)) : R (α w) = γ (r w) :=
    U.residue_section_formula hT hD q w
  have hInj := crossingRegularNumerator_injective U.c.frame q U.c.g U.c.t
    U.c.boundaryRegularOnStrict U.c.normalRegularOnBoundary U.c.normalRegular
  have hEx := crossingLogResidue_exact U.c.frame U.c.normalIndex q U.c.g U.c.t U.c.normalDerivative
    U.c.boundaryRegularOnStrict U.c.normalRegularOnBoundary
  have hSurj := crossingLogResidue_surjective_of_numeratorLift U.c.frame U.c.normalIndex q U.c.g U.c.t
    U.c.normalDerivative U.c.boundaryRegularOnStrict U.c.normalRegularOnBoundary (U.c.numeratorLift q)
  refine ⟨?_,?_,?_⟩
  · intro x y h
    obtain ⟨w,rfl⟩ := β.surjective x
    obtain ⟨v,rfl⟩ := β.surjective y
    rw [hF,hF] at h
    exact congrArg β (hInj (α.injective h))
  · intro x
    obtain ⟨w,rfl⟩ := α.surjective x
    constructor
    · intro hw
      have hz : r w = 0 := γ.injective ((hR w).symm.trans (hw.trans (strictSectionEquiv_zero U hD q).symm))
      obtain ⟨v,hv⟩ := (hEx w).mp hz
      exact ⟨β v,(hF v).trans (congrArg α hv)⟩
    · rintro ⟨x,hx⟩
      obtain ⟨v,rfl⟩ := β.surjective x
      have hv : f v = w := α.injective ((hF v).symm.trans hx)
      rw [hR,(hEx w).mpr ⟨v,hv⟩]
      exact strictSectionEquiv_zero U hD q
  · intro x
    obtain ⟨v,rfl⟩ := γ.surjective x
    obtain ⟨w,hw⟩ := hSurj v
    exact ⟨α w,(hR w).trans (congrArg γ hw)⟩

private def strictDifferential
    (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) => V.U.1))) :
    (cartierLogModule (D₀ (i := i)) (E.comap i).subschemeι q hD).val.obj (op (DU U).1) →+
      (cartierLogModule (D₀ (i := i)) (E.comap i).subschemeι (q+1) hD).val.obj (op (DU U).1) :=
  (cartierLogDifferentialOnBasis (Z := D₀ (i := i)) (I := E.comap i) hD q hStrict).hom.app
    (op (DU U).1) |>.hom

private theorem strictSectionEquiv_differential
    (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) => V.U.1)))
    (v : logNumeratorLattice (K := ℂ) q U.c.tStrict) :
    strictDifferential U hD q hStrict (strictSectionEquiv U hD q v) =
      strictSectionEquiv U hD (q+1)
        (nativeLogDifferential U.c.tangentFrame q U.c.tStrict U.c.boundaryRegularOnStrict v) := by
  let c := U.c
  let β := U.strictChart
  let η (k : ℕ) := logNumeratorEquivOfAlgEquiv (e U) k c.tStrict
  have h₁ := cartierLogDifferentialOnBasis_app (Z := D₀ (i := i)) (I := E.comap i)
    hD q hStrict β (η q v)
  have h₂ := nativeLogDifferential_algEquiv (e U) c.tangentFrame β.frame q c.tStrict
    c.boundaryRegularOnStrict β.regular v
  exact h₁.trans (congrArg (β.sections hD (q+1)) h₂)

private theorem strictSectionEquiv_neg (v : logNumeratorLattice (K := ℂ) q U.c.tStrict) :
    strictSectionEquiv U hD q (-v) = -(strictSectionEquiv U hD q v) := by
  let a := (logNumeratorEquivOfAlgEquiv (e U) q U.c.tStrict).toLinearMap
  let b := (U.strictChart.sections hD q).toLinearMap
  change b (a (-v)) = -(b (a v))
  exact (congrArg b (map_neg a v)).trans (map_neg b (a v))

private def localResidue (k : ℕ) :=
  crossingLogResidue U.c.frame U.c.normalIndex k U.c.g U.c.t U.c.normalDerivative
    U.c.boundaryRegularOnStrict U.c.normalRegularOnBoundary

/-- On the actual strict chart the residue has the negative differential
required by the degree shift. -/
private theorem residue_numerator_differential_aux
    (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) => V.U.1)))
    (w : logNumeratorLattice (K := ℂ) (q+1) (U.c.g*U.c.t)) :
    strictSectionEquiv U hD (q+1) (localResidue U (q+1)
        (nativeLogDifferential U.c.frame (q+1) (U.c.g*U.c.t) (U.additional.total.regular) w)) =
      -(strictDifferential U hD q hStrict (strictSectionEquiv U hD q (localResidue U q w))) := by
  let c := U.c
  have hResidue := crossingLogResidue_differential c.frame c.normalIndex q c.g c.t c.tangentFrame
    c.normalDerivative c.normalRegular c.boundaryRegular c.normalRegularOnBoundary c.boundaryRegularOnStrict w
  rw [strictSectionEquiv_differential U hD q hStrict]
  exact (congrArg (strictSectionEquiv U hD (q+1)) hResidue).trans (strictSectionEquiv_neg U hD (q+1) _)

theorem CartierCrossingSectionChart.residue_numerator_differential
    (hStrict : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart (D₀ (i := i)) (E.comap i) => V.U.1)))
    (w : logNumeratorLattice (K := ℂ) (q+1) (U.c.g*U.c.t)) :
    let α := U.additional.total
    U.residue hT hD (q+1) (α.sections hT (q+2) (nativeLogDifferential α.frame (q+1) α.t α.regular w)) =
      -(strictDifferential U hD q hStrict (U.residue hT hD q (α.sections hT (q+1) w))) := by
  dsimp only
  let α := U.additional.total
  rw [U.residue_section_formula hT hD (q+1), U.residue_section_formula hT hD q]
  have hFrame := nativeLogDifferential_basis_independent α.frame U.c.frame (q+1) α.t α.regular w
  exact (congrArg (fun v => strictSectionEquiv U hD (q+1) (localResidue U (q+1) v)) hFrame).trans
    (residue_numerator_differential_aux U hD q hStrict w)

#print axioms CartierCrossingSectionChart.residue_section_formula
#print axioms CartierCrossingSectionChart.exact_sections
#print axioms CartierCrossingSectionChart.residue_numerator_differential

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
