import MumfordUpstream.CartierRelaxedPoleOverlap
import MumfordUpstream.NativeRelaxedDifferentialOverlap

/-! The relaxed differential on actual Cartier pole coefficients
is determined by its native numerator in the affine frames. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local instance relaxedDifferentialMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable {Z : Over complexBase} {E G : Z.left.IdealSheafData}

attribute [local instance] sectionAlgebra

private abbrev H (I : Z.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Z.left.IdealSheafData) (hI : H I) (q : ℕ) := cartierLogModule Z I.subschemeι q hI
private abbrev P (I : Z.left.IdealSheafData) := poleLine Z I.subschemeι
private abbrev R (U : AdditionalDivisorChart Z E G) := sectionRing Z (op U.U.1)

abbrev relaxedSimpleModule (hE : H E) (q : ℕ) : Z.left.Modules := L E hE q ⊗ P G
abbrev relaxedDoubleModule (hE : H E) (q : ℕ) : Z.left.Modules := L E hE q ⊗ (P G ⊗ P G)

theorem AdditionalDivisorChart.strict_transition (U V : AdditionalDivisorChart Z E G) (hVU : V.U.1 ≤ U.U.1) :
    ∃ a : (R V)ˣ, sectionRestriction Z (homOfLE hVU).op U.g = (a : R V)*V.g := by
  obtain ⟨_,h⟩ := regularPrincipal_restrict_affine Z G (U := V.U) hVU U.g U.g_regular U.g_principal
  exact unit_mul_of_equal_regularPrincipal V.g_regular (h.symm.trans V.g_principal)

variable (hE : H E) (q : ℕ)

private def relaxedDifferentialOnChart (U : AdditionalDivisorChart Z E G) :
    Γ(relaxedSimpleModule (G := G) hE q,U.U.1) →+ Γ(relaxedDoubleModule (G := G) hE (q+1),U.U.1) :=
  (U.relaxedDoubleSections hE (q+1)).toLinearMap.toAddMonoidHom.comp
    ((nativeRelaxedDifferential U.base.frame q U.g U.t U.t_regular).toAddMonoidHom.comp
      (U.relaxedSimpleSections hE q).symm.toLinearMap.toAddMonoidHom)

/-- The native relaxed differential evaluated in the same affine
frame uses exactly its derivative of a simple-pole numerator. -/
private theorem relaxedDifferentialOnChart_apply (U : AdditionalDivisorChart Z E G)
    (w : logNumeratorLattice (K := ℂ) q U.t) :
    relaxedDifferentialOnChart hE q U (U.relaxedSimpleSections hE q w) =
      U.relaxedDoubleSections hE (q+1) (nativeRelaxedDifferential U.base.frame q U.g U.t U.t_regular w) := by
  change U.relaxedDoubleSections hE (q+1) (nativeRelaxedDifferential U.base.frame q U.g U.t U.t_regular
    ((U.relaxedSimpleSections hE q).symm (U.relaxedSimpleSections hE q w))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem relaxedDifferentialOnChart_restrict (U V : AdditionalDivisorChart Z E G)
    (hVU : V.U.1 ≤ U.U.1) (x : Γ(relaxedSimpleModule (G := G) hE q,U.U.1)) :
    relaxedDifferentialOnChart hE q V ((relaxedSimpleModule (G := G) hE q).val.map (homOfLE hVU).op x) =
      (relaxedDoubleModule (G := G) hE (q+1)).val.map (homOfLE hVU).op (relaxedDifferentialOnChart hE q U x) := by
  obtain ⟨w,rfl⟩ := (U.relaxedSimpleSections hE q).surjective x
  let f := (homOfLE hVU).op
  let σ := sectionRestriction Z f
  let : Algebra (R U) (R V) := σ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U) (R V) := IsScalarTower.of_algebraMap_eq (fun z => (σ.commutes z).symm)
  obtain ⟨a,ha⟩ := U.strict_transition V hVU
  obtain ⟨e,he⟩ := U.base.transition V.base hVU
  obtain ⟨v₀,hv₀⟩ := exists_scaled_logNumerator q e he
    (logNumeratorRestriction (K := ℂ) (B := R V) q U.t w)
  let v : logNumeratorLattice (K := ℂ) q V.t := (↑a⁻¹ : R V) • v₀
  have hv : coefficientExteriorMap ℂ (R U) (R V) q w.val = (e : R V) • ((a : R V) • v.val) := by
    change coefficientExteriorMap ℂ (R U) (R V) q w.val =
      (e : R V) • ((a : R V) • ((↑a⁻¹ : R V) • v₀.val))
    rw [smul_smul (a : R V), Units.mul_inv, one_smul]
    exact hv₀
  rw [AdditionalDivisorChart.relaxedSimpleSections_restrict U V hVU a e ha he hE q w v hv,
    relaxedDifferentialOnChart_apply, relaxedDifferentialOnChart_apply]
  symm
  apply AdditionalDivisorChart.relaxedDoubleSections_restrict U V hVU a e ha he hE
  exact nativeRelaxedDifferential_restrict_units U.base.frame V.base.frame q U.g U.t V.g V.t
    a e ha he U.t_regular V.t_regular w v hv

private abbrev W (U : AdditionalDivisorChart Z E G) := U.U.1
private abbrev F := SheafOfModules.toSheaf Z.left.ringCatSheaf

/-- The relaxed pole differential on the actual additive sheaves. -/
def cartierRelaxedDifferential
    (hB : Opens.IsBasis (Set.range (W (Z := Z) (E := E) (G := G)))) :
    (F (Z := Z)).obj (relaxedSimpleModule (G := G) hE q) ⟶
      (F (Z := Z)).obj (relaxedDoubleModule (G := G) hE (q+1)) := by
  let A := (F (Z := Z)).obj (relaxedSimpleModule (G := G) hE q)
  let B := (F (Z := Z)).obj (relaxedDoubleModule (G := G) hE (q+1))
  let m : (inducedFunctor W).op ⋙ A.obj ⟶ (inducedFunctor W).op ⋙ B.obj :=
    { app := fun U => AddCommGrpCat.ofHom (relaxedDifferentialOnChart hE q U.unop)
      naturality := by
        intro U V p
        apply ConcreteCategory.hom_ext
        intro x
        exact relaxedDifferentialOnChart_restrict hE q U.unop V.unop p.unop.hom.down.down x }
  exact ⟨TopCat.Sheaf.restrictHomEquivHom A.obj B hB m⟩

theorem cartierRelaxedDifferential_app (hB : Opens.IsBasis (Set.range (W (Z := Z) (E := E) (G := G))))
    (U : AdditionalDivisorChart Z E G) (w : logNumeratorLattice (K := ℂ) q U.t) :
    (cartierRelaxedDifferential hE q hB).hom.app (op U.U.1) (U.relaxedSimpleSections hE q w) =
      U.relaxedDoubleSections hE (q+1) (nativeRelaxedDifferential U.base.frame q U.g U.t U.t_regular w) := by
  dsimp only [cartierRelaxedDifferential]
  rw [TopCat.Sheaf.extend_hom_app]
  exact relaxedDifferentialOnChart_apply hE q U w

#print axioms cartierRelaxedDifferential
#print axioms cartierRelaxedDifferential_app

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
