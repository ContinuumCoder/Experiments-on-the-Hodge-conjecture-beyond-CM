import MumfordUpstream.CartierRelaxedPoleOverlap
import MumfordUpstream.CartierResidueSheafSequence

/-! The strict logarithmic numerators define global morphisms into
the relaxed simple- and double-pole sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local instance strictRelaxedMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable {Y : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i]
  {E : Y.left.IdealSheafData}

attribute [local instance] sectionAlgebra
attribute [local instance] CartierCrossingSectionChart.finiteIndex
attribute [local instance] CartierCrossingSectionChart.orderIndex

/-- Charts on which each divisor remains regular after restriction to
the other. Off the strict divisor its equation is a unit. -/
structure CartierRelaxedSectionChart (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left)
    [IsClosedImmersion i] (E : Y.left.IdealSheafData) where
  additional : AdditionalDivisorChart Y E i.ker
  boundaryRegularOnStrict : IsRegular (algebraMap (sectionRing Y (op additional.U.1))
    (hypersurfaceRing additional.g) additional.t)
  normalRegularOnBoundary : IsRegular (algebraMap (sectionRing Y (op additional.U.1))
    (hypersurfaceRing additional.t) additional.g)

abbrev CartierRelaxedSectionChart.U (c : CartierRelaxedSectionChart Y i E) := c.additional.U

def CartierResidueChart.relaxed (c : CartierResidueChart Y i E) : CartierRelaxedSectionChart Y i E := by
  rcases c with c | ⟨c,hc⟩
  · exact ⟨c.additional,c.c.boundaryRegularOnStrict,c.c.normalRegularOnBoundary⟩
  · have hg : Ideal.span {c.g} = ⊤ := c.g_principal.symm.trans
        (closedImmersion_ideal_eq_top_of_empty_preimage i c.U hc)
    let : Subsingleton (hypersurfaceRing c.g) := Ideal.Quotient.subsingleton_iff.mpr hg
    exact ⟨c,⟨fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => Subsingleton.elim _ _⟩,
      ((Ideal.span_singleton_eq_top.mp hg).map _).isRegular⟩

theorem CartierResidueChart.relaxed_isBasis
    (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E)))) :
    Opens.IsBasis (Set.range (fun U : CartierRelaxedSectionChart Y i E => U.U.1)) := by
  rw [Opens.isBasis_iff_nbhd] at hB ⊢
  intro W x hx
  obtain ⟨_,⟨U,rfl⟩,hxU,hUW⟩ := hB hx
  cases U with
  | inl U => exact ⟨U.U.1,⟨CartierResidueChart.relaxed (Sum.inl U : CartierResidueChart Y i E),rfl⟩,hxU,hUW⟩
  | inr U => exact ⟨U.val.U.1,⟨CartierResidueChart.relaxed (Sum.inr U : CartierResidueChart Y i E),rfl⟩,hxU,hUW⟩

private abbrev H (I : Y.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Y.left.IdealSheafData) (hI : H I) (q : ℕ) := cartierLogModule Y I.subschemeι q hI
private abbrev P := poleLine Y i.ker.subschemeι
private abbrev C := CartierRelaxedSectionChart Y i E
private abbrev R (U : C (i := i) (E := E)) := sectionRing Y (op U.U.1)
private abbrev W (U : C (i := i) (E := E)) := U.U.1
private abbrev B := Opens.IsBasis (Set.range (W (i := i) (E := E)))

variable (hE : H E) (hT : H (i.ker*E))

private def strictRelaxedFourOnChart (U : C (i := i) (E := E)) :
    (L (i.ker*E) hT 4).val.obj (op U.U.1) ⟶ (L E hE 4 ⊗ P (i := i)).val.obj (op U.U.1) :=
  ModuleCat.ofHom (strictLogToRelaxedFourSections U.additional hE hT
    U.boundaryRegularOnStrict U.normalRegularOnBoundary)

private def strictRelaxedFiveOnChart (U : C (i := i) (E := E)) :
    (L (i.ker*E) hT 5).val.obj (op U.U.1) ⟶
      (L E hE 5 ⊗ (P (i := i) ⊗ P (i := i))).val.obj (op U.U.1) :=
  ModuleCat.ofHom (strictLogToRelaxedFiveSections U.additional hE hT
    U.boundaryRegularOnStrict U.normalRegularOnBoundary)

private theorem strictNativeNumerator_overlap
    (U V : C (i := i) (E := E)) (hVU : V.U.1 ≤ U.U.1)
    (q s : ℕ) (a e : (R V)ˣ) (ha : sectionRestriction Y (homOfLE hVU).op U.additional.g = (a : R V)*V.additional.g)
    (w : logNumeratorLattice (K := ℂ) q (U.additional.g*U.additional.t))
    (v : logNumeratorLattice (K := ℂ) q (V.additional.g*V.additional.t))
    (hw : letI : Algebra (R U) (R V) := (sectionRestriction Y (homOfLE hVU).op).toRingHom.toAlgebra
      letI : IsScalarTower ℂ (R U) (R V) :=
        IsScalarTower.of_algebraMap_eq (fun z => ((sectionRestriction Y (homOfLE hVU).op).commutes z).symm)
      coefficientExteriorMap ℂ (R U) (R V) q w.val = ((a*e : (R V)ˣ) : R V) • v.val) :
    letI : Algebra (R U) (R V) := (sectionRestriction Y (homOfLE hVU).op).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (R U) (R V) :=
      IsScalarTower.of_algebraMap_eq (fun z => ((sectionRestriction Y (homOfLE hVU).op).commutes z).symm)
    coefficientExteriorMap ℂ (R U) (R V) q
      (strictLogToRelaxed U.additional.base.frame q U.additional.g U.additional.t U.boundaryRegularOnStrict U.normalRegularOnBoundary s w).val =
    (e : R V) • ((a : R V)^(s+1) •
      (strictLogToRelaxed V.additional.base.frame q V.additional.g V.additional.t V.boundaryRegularOnStrict V.normalRegularOnBoundary s v).val) := by
  let f := (homOfLE hVU).op
  let σ := sectionRestriction Y f
  let : Algebra (R U) (R V) := σ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U) (R V) := IsScalarTower.of_algebraMap_eq (fun z => (σ.commutes z).symm)
  change coefficientExteriorMap ℂ (R U) (R V) q w.val = ((a*e : (R V)ˣ) : R V) • v.val at hw
  change coefficientExteriorMap ℂ (R U) (R V) q (U.additional.g^s • w.val) =
    (e : R V) • ((a : R V)^(s+1) • (V.additional.g^s • v.val))
  rw [map_smul, ← algebraMap_smul (R V), map_pow, hw]
  change (sectionRestriction Y (homOfLE hVU).op U.additional.g)^s • (((a*e : (R V)ˣ) : R V) • v.val) = _
  rw [ha, Units.val_mul, mul_pow, pow_succ, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

private theorem strictTotalTransition (U V : C (i := i) (E := E)) (hVU : V.U.1 ≤ U.U.1) :
    ∃ a e : (R V)ˣ,
      sectionRestriction Y (homOfLE hVU).op U.additional.g = (a : R V)*V.additional.g ∧
      sectionRestriction Y (homOfLE hVU).op U.additional.t = (e : R V)*V.additional.t ∧
      sectionRestriction Y (homOfLE hVU).op (U.additional.g*U.additional.t) = ((a*e : (R V)ˣ) : R V)*(V.additional.g*V.additional.t) := by
  obtain ⟨e,he⟩ := U.additional.base.transition V.additional.base hVU
  obtain ⟨_,h⟩ := regularPrincipal_restrict_affine Y i.ker (U := V.U) hVU U.additional.g U.additional.g_regular U.additional.g_principal
  obtain ⟨a,ha⟩ := unit_mul_of_equal_regularPrincipal V.additional.g_regular (h.symm.trans V.additional.g_principal)
  have ha' : sectionRestriction Y (homOfLE hVU).op U.additional.g = (a : R V)*V.additional.g := ha
  have he' : sectionRestriction Y (homOfLE hVU).op U.additional.t = (e : R V)*V.additional.t := he
  refine ⟨a,e,ha',he',?_⟩
  rw [map_mul,ha',he',Units.val_mul]
  ring

private theorem strictRelaxedFourOnChart_restrict (U V : C (i := i) (E := E)) (hVU : V.U.1 ≤ U.U.1)
    (x : (L (i.ker*E) hT 4).val.obj (op U.U.1)) :
    strictRelaxedFourOnChart hE hT V ((L (i.ker*E) hT 4).val.map (homOfLE hVU).op x) =
      (L E hE 4 ⊗ P (i := i)).val.map (homOfLE hVU).op (strictRelaxedFourOnChart hE hT U x) := by
  obtain ⟨w,rfl⟩ := (U.additional.total.sections hT 4).surjective x
  let f := (homOfLE hVU).op
  let σ := sectionRestriction Y f
  let : Algebra (R U) (R V) := σ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U) (R V) := IsScalarTower.of_algebraMap_eq (fun z => (σ.commutes z).symm)
  obtain ⟨a,e,ha,he,hp⟩ := strictTotalTransition U V hVU
  obtain ⟨v,hv⟩ := exists_scaled_logNumerator 4 (a*e) hp
    (logNumeratorRestriction (K := ℂ) (B := R V) 4 (U.additional.g*U.additional.t) w)
  have hS := cartierLogAffineSectionFromNumerator_restrict Y (i.ker*E).subschemeι 4 U.U V.U hVU
    (U.additional.g*U.additional.t) (V.additional.g*V.additional.t) (a*e) U.additional.total.conormal_principal
    (U.additional.g_regular.mul U.additional.t_regular) V.additional.total.conormal_principal
    (V.additional.g_regular.mul V.additional.t_regular) hT hp w v hv
  change (L (i.ker*E) hT 4).val.map f (U.additional.total.sections hT 4 w) =
    V.additional.total.sections hT 4 v at hS
  rw [hS]
  change strictLogToRelaxedFourSections V.additional hE hT _ _ (V.additional.total.sections hT 4 v) =
    (L E hE 4 ⊗ P (i := i)).val.map f
      (strictLogToRelaxedFourSections U.additional hE hT _ _ (U.additional.total.sections hT 4 w))
  rw [strictLogToRelaxedFourSections_apply, strictLogToRelaxedFourSections_apply]
  symm
  apply AdditionalDivisorChart.relaxedSimpleSections_restrict U.additional V.additional hVU a e ha he hE
  simpa only [Nat.zero_add,pow_one] using strictNativeNumerator_overlap U V hVU 4 0 a e ha w v hv

private theorem strictRelaxedFiveOnChart_restrict (U V : C (i := i) (E := E)) (hVU : V.U.1 ≤ U.U.1)
    (x : (L (i.ker*E) hT 5).val.obj (op U.U.1)) :
    strictRelaxedFiveOnChart hE hT V ((L (i.ker*E) hT 5).val.map (homOfLE hVU).op x) =
      (L E hE 5 ⊗ (P (i := i) ⊗ P (i := i))).val.map (homOfLE hVU).op (strictRelaxedFiveOnChart hE hT U x) := by
  obtain ⟨w,rfl⟩ := (U.additional.total.sections hT 5).surjective x
  let f := (homOfLE hVU).op
  let σ := sectionRestriction Y f
  let : Algebra (R U) (R V) := σ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U) (R V) := IsScalarTower.of_algebraMap_eq (fun z => (σ.commutes z).symm)
  obtain ⟨a,e,ha,he,hp⟩ := strictTotalTransition U V hVU
  obtain ⟨v,hv⟩ := exists_scaled_logNumerator 5 (a*e) hp
    (logNumeratorRestriction (K := ℂ) (B := R V) 5 (U.additional.g*U.additional.t) w)
  have hS := cartierLogAffineSectionFromNumerator_restrict Y (i.ker*E).subschemeι 5 U.U V.U hVU
    (U.additional.g*U.additional.t) (V.additional.g*V.additional.t) (a*e) U.additional.total.conormal_principal
    (U.additional.g_regular.mul U.additional.t_regular) V.additional.total.conormal_principal
    (V.additional.g_regular.mul V.additional.t_regular) hT hp w v hv
  change (L (i.ker*E) hT 5).val.map f (U.additional.total.sections hT 5 w) =
    V.additional.total.sections hT 5 v at hS
  rw [hS]
  change strictLogToRelaxedFiveSections V.additional hE hT _ _ (V.additional.total.sections hT 5 v) =
    (L E hE 5 ⊗ (P (i := i) ⊗ P (i := i))).val.map f
      (strictLogToRelaxedFiveSections U.additional hE hT _ _ (U.additional.total.sections hT 5 w))
  rw [strictLogToRelaxedFiveSections_apply, strictLogToRelaxedFiveSections_apply]
  symm
  apply AdditionalDivisorChart.relaxedDoubleSections_restrict U.additional V.additional hVU a e ha he hE
  exact strictNativeNumerator_overlap U V hVU 5 1 a e ha w v hv

/-- The strict logarithmic four-forms map to the actual
simple-pole coefficient sheaf. -/
def strictLogToRelaxedFour (hB : B (i := i) (E := E)) :
    L (i.ker*E) hT 4 ⟶ L E hE 4 ⊗ P (i := i) := by
  let A := L (i.ker*E) hT 4
  let T := L E hE 4 ⊗ P (i := i)
  let f : ∀ U : C (i := i) (E := E), A.val.obj (op U.U.1) ⟶ T.val.obj (op U.U.1) :=
    fun U => strictRelaxedFourOnChart hE hT U
  refine ModuleSheafBasisGluing.glue (W (i := i) (E := E)) hB A T f ?_
  intro U V h x
  exact strictRelaxedFourOnChart_restrict hE hT U V h x

/-- The strict logarithmic five-forms map to the actual
double-pole coefficient sheaf. -/
def strictLogToRelaxedFive (hB : B (i := i) (E := E)) :
    L (i.ker*E) hT 5 ⟶ L E hE 5 ⊗ (P (i := i) ⊗ P (i := i)) := by
  let A := L (i.ker*E) hT 5
  let T := L E hE 5 ⊗ (P (i := i) ⊗ P (i := i))
  let f : ∀ U : C (i := i) (E := E), A.val.obj (op U.U.1) ⟶ T.val.obj (op U.U.1) :=
    fun U => strictRelaxedFiveOnChart hE hT U
  refine ModuleSheafBasisGluing.glue (W (i := i) (E := E)) hB A T f ?_
  intro U V h x
  exact strictRelaxedFiveOnChart_restrict hE hT U V h x

theorem strictLogToRelaxedFour_app (hB : B (i := i) (E := E)) (U : C (i := i) (E := E))
    (w : logNumeratorLattice (K := ℂ) 4 (U.additional.g*U.additional.t)) :
    (strictLogToRelaxedFour hE hT hB).val.app (op U.U.1) (U.additional.total.sections hT 4 w) =
      U.additional.relaxedSimpleSections hE 4 (strictLogToRelaxed U.additional.base.frame 4 U.additional.g U.additional.t
        U.boundaryRegularOnStrict U.normalRegularOnBoundary 0 w) := by
  rw [strictLogToRelaxedFour, ModuleSheafBasisGluing.glue_app]
  exact strictLogToRelaxedFourSections_apply U.additional hE hT _ _ w

theorem strictLogToRelaxedFive_app (hB : B (i := i) (E := E)) (U : C (i := i) (E := E))
    (w : logNumeratorLattice (K := ℂ) 5 (U.additional.g*U.additional.t)) :
    (strictLogToRelaxedFive hE hT hB).val.app (op U.U.1) (U.additional.total.sections hT 5 w) =
      U.additional.relaxedDoubleSections hE 5 (strictLogToRelaxed U.additional.base.frame 5 U.additional.g U.additional.t
        U.boundaryRegularOnStrict U.normalRegularOnBoundary 1 w) := by
  rw [strictLogToRelaxedFive, ModuleSheafBasisGluing.glue_app]
  exact strictLogToRelaxedFiveSections_apply U.additional hE hT _ _ w

#print axioms strictLogToRelaxedFour_app
#print axioms strictLogToRelaxedFive_app

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
