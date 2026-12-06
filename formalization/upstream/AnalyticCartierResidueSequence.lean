import MumfordUpstream.CartierResidueSheafSequence
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.ModuleExact
import OAI.AlgebraicGeometry.Comparison.Betti.ClosedImmersion.Module

/-! Degreewise analytification of the intrinsic Cartier residue
sequence, with the algebraic residue morphism fixed. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.ModuleExact
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i] {E : Y.left.IdealSheafData}

local instance cartierAnalytificationAdditive :
    (Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification Y).Additive :=
  holomorphicModuleAnalytification_additive Y

local instance cartierAnalytificationPreservesZero :
    (Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification Y).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

private abbrev InvertibleIdeal {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)

variable (hT : InvertibleIdeal (i.ker * E)) (hD : InvertibleIdeal (E.comap i)) (q : ℕ)
  (hBasis : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : InvertibleIdeal E)
  (hAdditional : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))

/-- Analytify each term as a module over the actual holomorphic
structure sheaf. The residue in this row is the analytification of
the original Cartier residue morphism. -/
def analyticCartierResidueSheafSequence :
    ShortComplex (SheafOfModules.{0} (Holomorphic.StructureMorphism.analyticHolomorphicStructureSheaf Y)) := by
  let F := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification Y
  letI : F.PreservesZeroMorphisms := cartierAnalytificationPreservesZero (Y := Y)
  exact (cartierResidueSheafSequence hT hD q hBasis hE hAdditional).map F

theorem analyticCartierResidueSheafSequence_shortExact :
    (analyticCartierResidueSheafSequence hT hD q hBasis hE hAdditional).ShortExact := by
  let F := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification Y
  letI : F.PreservesZeroMorphisms := cartierAnalytificationPreservesZero (Y := Y)
  letI : PreservesFiniteLimits F := holomorphicModuleAnalytification_preservesFiniteLimits Y
  letI : F.IsLeftAdjoint := holomorphicModuleAnalytification_isLeftAdjoint Y
  exact (cartierResidueSheafSequence_shortExact hT hD q hBasis hE hAdditional).map_of_exact F

#print axioms analyticCartierResidueSheafSequence_shortExact

private abbrev strictOver (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) :=
  Over.mk (i ≫ Y.hom)

private def strictMap (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) :
    strictOver Y i ⟶ Y :=
  Over.homMk i

variable [IsIntegral D] [Smooth (i ≫ Y.hom)]

local instance analStrictIntegral : IsIntegral (strictOver Y i).left :=
  inferInstanceAs (IsIntegral D)

local instance analStrictSmooth : Smooth (strictOver Y i).hom :=
  inferInstanceAs (Smooth (i ≫ Y.hom))

local instance analStrictClosed : IsClosedImmersion (strictMap Y i).left :=
  inferInstanceAs (IsClosedImmersion i)

private abbrev pushStrict (q : ℕ) (hD : InvertibleIdeal (E.comap i)) :=
  (Holomorphic.ModulePushforwardSquare.analyticHolomorphicModulePushforward (strictMap Y i)).obj
    ((Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification (strictOver Y i)).obj
      (cartierLogModule (strictOver Y i) (E.comap i).subschemeι q hD))

private def residueTargetIso :
    (analyticCartierResidueSheafSequence hT hD q hBasis hE hAdditional).X₃ ≅
      pushStrict (Y := Y) q hD :=
  (ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso (strictMap Y i)).app
    (cartierLogModule (strictOver Y i) (E.comap i).subschemeι q hD)

/-- The analytic residue sequence with the target identified as the
actual closed pushforward of the strict logarithmic module. -/
def analyticCartierResidueSequenceOnStrict :=
  let S := analyticCartierResidueSheafSequence hT hD q hBasis hE hAdditional
  let a := residueTargetIso hT hD q hBasis hE hAdditional
  ShortComplex.mk S.f (S.g ≫ a.hom) (by rw [← Category.assoc,S.zero,zero_comp])

def analyticCartierResidueClosedTargetIso :=
  residueTargetIso hT hD q hBasis hE hAdditional

theorem analyticCartierResidueSequenceOnStrict_residue_factor :
    (analyticCartierResidueSequenceOnStrict hT hD q hBasis hE hAdditional).g =
      (analyticCartierResidueSheafSequence hT hD q hBasis hE hAdditional).g ≫
        (analyticCartierResidueClosedTargetIso hT hD q hBasis hE hAdditional).hom := rfl

theorem analyticCartierResidueSequenceOnStrict_shortExact :
    (analyticCartierResidueSequenceOnStrict hT hD q hBasis hE hAdditional).ShortExact := by
  let S := analyticCartierResidueSheafSequence hT hD q hBasis hE hAdditional
  let T := analyticCartierResidueSequenceOnStrict hT hD q hBasis hE hAdditional
  have e : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (residueTargetIso hT hD q hBasis hE hAdditional)
    (by change 𝟙 _ ≫ S.f = S.f ≫ 𝟙 _
        rw [Category.id_comp,Category.comp_id])
    (by change 𝟙 _ ≫ (S.g ≫ (residueTargetIso hT hD q hBasis hE hAdditional).hom) = _
        rw [Category.id_comp])
  exact ShortComplex.shortExact_of_iso e
    (analyticCartierResidueSheafSequence_shortExact hT hD q hBasis hE hAdditional)

#print axioms analyticCartierResidueSequenceOnStrict_shortExact

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
