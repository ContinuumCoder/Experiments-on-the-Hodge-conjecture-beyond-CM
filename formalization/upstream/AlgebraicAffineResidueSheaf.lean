import MumfordUpstream.AlgebraicAffineResidueOnSections
import MumfordUpstream.AlgebraicAffineLogNumeratorLinearity
import MumfordUpstream.AffineQuasiCoherentSectionMaps
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The coordinate residue on a principal crossing is a morphism of
the actual algebraic module sheaves, with target on the strict divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module Opposite
open Mumford.Cubic MumfordUpstream.AffineQuasiCoherentSectionMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]
variable (c : AffineCrossingData A ι)

abbrev boundaryLogSheaf (q : ℕ) := affineCartierLogModule A q c.t c.boundaryRegular
abbrev crossingLogSheaf (q : ℕ) := affineCartierLogModule A q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)
abbrev strictBoundaryLogSheaf (q : ℕ) := affineCartierLogModule c.S q c.tStrict c.boundaryRegularOnStrict
abbrev strictLogPushforward (q : ℕ) :=
  (Scheme.Modules.pushforward (affineDivisorSchemeInclusion A c.g)).obj (c.strictBoundaryLogSheaf q)

private abbrev quotientMap : CommRingCat.of A ⟶ CommRingCat.of c.S :=
  CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {c.g}))

def boundaryNumeratorModuleEquiv (q : ℕ) :
    logNumeratorLattice (K := ℂ) q c.t ≃ₗ[A] moduleSpecΓFunctor.obj (c.boundaryLogSheaf q) := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  exact affineLogNumeratorModuleEquiv A q c.t c.boundaryRegular

def crossingNumeratorModuleEquiv (q : ℕ) :
    logNumeratorLattice (K := ℂ) q (c.g*c.t) ≃ₗ[A] moduleSpecΓFunctor.obj (c.crossingLogSheaf q) := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  exact affineLogNumeratorModuleEquiv A q (c.g*c.t) (c.normalRegular.mul c.boundaryRegular)

def strictNumeratorModuleEquiv (q : ℕ) :
    logNumeratorLattice (K := ℂ) q c.tStrict ≃ₗ[A] moduleSpecΓFunctor.obj (c.strictLogPushforward q) := by
  let : Module.Free c.S Ω[c.S⁄ℂ] := Module.Free.of_basis c.tangentFrame
  let φ := c.quotientMap
  let e := affineLogNumeratorModuleEquiv c.S q c.tStrict c.boundaryRegularOnStrict
  let e' : ModuleCat.of c.S (logNumeratorLattice (K := ℂ) q c.tStrict) ≅
      moduleSpecΓFunctor.obj (c.strictBoundaryLogSheaf q) := e.toModuleIso
  let v := (ModuleCat.restrictScalars φ.hom).mapIso e'
  exact (v ≪≫ (pushforwardTopIso φ (c.strictBoundaryLogSheaf q)).symm).toLinearEquiv

private abbrev inclusion (q : ℕ) := crossingRegularNumerator c.frame q c.g c.t
  c.boundaryRegularOnStrict c.normalRegularOnBoundary

private abbrev residue (q : ℕ) := crossingLogResidue c.frame c.normalIndex q c.g c.t c.normalDerivative
  c.boundaryRegularOnStrict c.normalRegularOnBoundary

private theorem nativeExact (q : ℕ) : Function.Exact (c.inclusion q) (c.residue q) :=
  crossingLogResidue_exact c.frame c.normalIndex q c.g c.t c.normalDerivative
    c.boundaryRegularOnStrict c.normalRegularOnBoundary

/-- The coordinate module sequence after changing coordinates to the actual
logarithmic sections and the pushforward sections on the closed divisor. -/
abbrev logSectionsShortComplex (q : ℕ) : ShortComplex (ModuleCat A) := by
  let e := c.boundaryNumeratorModuleEquiv (q+1)
  let f := c.crossingNumeratorModuleEquiv (q+1)
  let g := c.strictNumeratorModuleEquiv q
  let P : ModuleCat A := moduleSpecΓFunctor.obj (c.boundaryLogSheaf (q+1))
  let Q : ModuleCat A := moduleSpecΓFunctor.obj (c.crossingLogSheaf (q+1))
  let T : ModuleCat A := moduleSpecΓFunctor.obj (c.strictLogPushforward q)
  let i : P ⟶ Q := ConcreteCategory.ofHom (C := ModuleCat A) (X := P) (Y := Q)
    ((f.toLinearMap.comp (c.inclusion q)).comp e.symm.toLinearMap)
  let z : Q ⟶ T := ConcreteCategory.ofHom (C := ModuleCat A) (X := Q) (Y := T)
    ((g.toLinearMap.comp (c.residue q)).comp f.symm.toLinearMap)
  refine ShortComplex.mk i z ?_
  apply ConcreteCategory.hom_ext
  intro w
  change g (c.residue q (f.symm (f (c.inclusion q (e.symm w))))) = 0
  rw [f.symm_apply_apply, (c.nativeExact q).apply_apply_eq_zero, map_zero]

abbrev inclusionSectionMap (q : ℕ) := (c.logSectionsShortComplex q).f
abbrev residueSectionMap (q : ℕ) := (c.logSectionsShortComplex q).g

/-- Inclusion of logarithmic forms whose only possible pole is on the boundary. -/
def logSheafInclusion (q : ℕ) : c.boundaryLogSheaf (q+1) ⟶ c.crossingLogSheaf (q+1) := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  exact homOfSections (affineCartierLogModule_fromTilde_isIso A (q+1) c.t c.boundaryRegular)
    (c.inclusionSectionMap q)

/-- The actual Poincaré residue morphism on this principal crossing. -/
def logSheafResidue (q : ℕ) : c.crossingLogSheaf (q+1) ⟶ c.strictLogPushforward q := by
  let : Module.Free A Ω[A⁄ℂ] := Module.Free.of_basis c.frame
  exact homOfSections (affineCartierLogModule_fromTilde_isIso A (q+1) (c.g*c.t)
    (c.normalRegular.mul c.boundaryRegular)) (c.residueSectionMap q)

theorem logSheafInclusion_onSections (q : ℕ) :
    moduleSpecΓFunctor.map (c.logSheafInclusion q) = c.inclusionSectionMap q :=
  homOfSections_map _ _

theorem logSheafResidue_onSections (q : ℕ) :
    moduleSpecΓFunctor.map (c.logSheafResidue q) = c.residueSectionMap q :=
  homOfSections_map _ _

theorem logSectionsShortComplex_shortExact (q : ℕ) : (c.logSectionsShortComplex q).ShortExact := by
  let e := c.boundaryNumeratorModuleEquiv (q+1)
  let f := c.crossingNumeratorModuleEquiv (q+1)
  let g := c.strictNumeratorModuleEquiv q
  have hi := crossingRegularNumerator_injective c.frame q c.g c.t
    c.boundaryRegularOnStrict c.normalRegularOnBoundary c.normalRegular
  have hs := crossingLogResidue_surjective_of_numeratorLift c.frame c.normalIndex q c.g c.t c.normalDerivative
    c.boundaryRegularOnStrict c.normalRegularOnBoundary (c.numeratorLift q)
  refine ModuleCat.shortComplex_shortExact _ ?_ (f.injective.comp (hi.comp e.symm.injective))
    (g.surjective.comp (hs.comp f.symm.surjective))
  intro w
  constructor
  · intro h
    have h₀ : c.residue q (f.symm w) = 0 := g.injective (h.trans (map_zero g).symm)
    obtain ⟨a,ha⟩ := (c.nativeExact q (f.symm w)).mp h₀
    refine ⟨e a,?_⟩
    change f (c.inclusion q (e.symm (e a))) = w
    rw [e.symm_apply_apply, ha, f.apply_symm_apply]
  · rintro ⟨a,rfl⟩
    change g (c.residue q (f.symm (f (c.inclusion q (e.symm a))))) = 0
    rw [f.symm_apply_apply, (c.nativeExact q).apply_apply_eq_zero, map_zero]

#print axioms logSectionsShortComplex_shortExact
#print axioms logSheafInclusion_onSections
#print axioms logSheafResidue_onSections

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.AffineCrossingData
