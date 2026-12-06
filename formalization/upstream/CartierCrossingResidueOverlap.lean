import MumfordUpstream.AffineResidueClosedLinear
import MumfordUpstream.CartierLogAdditionalDivisorSheaf

/-! Restriction of residue on affine charts of a smooth Cartier pair. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (E : Y.left.IdealSheafData)

private abbrev H (I : Y.left.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (I : Y.left.IdealSheafData) (h : H Y I) (q : ℕ) :=
  cartierLogModule Y I.subschemeι q h
private abbrev P (h : H (Over.mk (i ≫ Y.hom)) (E.comap i)) (q : ℕ) :=
  (Scheme.Modules.pushforward i).obj (L (Over.mk (i ≫ Y.hom)) (E.comap i) h q)

structure CartierCrossingSectionChart where
  U : Y.left.affineOpens
  ι : Type
  finiteIndex : Fintype ι
  orderIndex : LinearOrder ι
  c : @AffineCrossingData Γ(Y.left,U.1) ι _ (sectionAlgebra Y (op U.1)) finiteIndex
  g_principal : i.ker.ideal U = Ideal.span {@AffineCrossingData.g _ _ _ _ finiteIndex c}
  t_principal : E.ideal U = Ideal.span {@AffineCrossingData.t _ _ _ _ finiteIndex c}

variable {Y i E}

attribute [local instance] CartierCrossingSectionChart.finiteIndex
attribute [local instance] CartierCrossingSectionChart.orderIndex

abbrev CartierCrossingSectionChart.additional (U : CartierCrossingSectionChart Y i E) :
    AdditionalDivisorChart Y E i.ker where
  U := U.U
  t := U.c.t
  g := U.c.g
  t_regular := U.c.boundaryRegular
  g_regular := U.c.normalRegular
  t_principal := U.t_principal
  g_principal := U.g_principal
  free := Module.Free.of_basis U.c.frame
  finite := Module.Finite.of_basis U.c.frame

theorem CartierCrossingSectionChart.g_conormal (U : CartierCrossingSectionChart Y i E) :
    conormalIdeal Y i (op U.U.1) = Ideal.span {U.c.g} := by
  change RingHom.ker (i.app U.U.1).hom = _
  rw [← Scheme.Hom.ker_apply i U.U]
  exact U.g_principal

variable (hT : H Y (i.ker*E)) (hD : H (Over.mk (i ≫ Y.hom)) (E.comap i)) (q : ℕ)

def CartierCrossingSectionChart.residue (U : CartierCrossingSectionChart Y i E) :
    (L Y (i.ker*E) hT (q+1)).val.obj (op U.U.1) ⟶ (P Y i E hD q).val.obj (op U.U.1) := by
  let : Fintype U.ι := U.finiteIndex
  let : LinearOrder U.ι := U.orderIndex
  refine ConcreteCategory.ofHom (C := ModuleCat Γ(Y.left,U.U.1)) ?_
  exact (affineResidueToClosedLogSections Y i E U.U U.c U.g_conormal
    U.t_principal q hD).comp (U.additional.total.sections hT (q+1)).symm.toLinearMap

theorem CartierCrossingSectionChart.residue_apply (U : CartierCrossingSectionChart Y i E)
    (w : logNumeratorLattice (K := ℂ) (q+1) (U.c.g*U.c.t)) :
    U.residue hT hD q (U.additional.total.sections hT (q+1) w) =
      affineClosedResidueSection Y i U.U U.c U.g_conormal E U.t_principal hD q w := by
  let : Fintype U.ι := U.finiteIndex
  let : LinearOrder U.ι := U.orderIndex
  change affineResidueToClosedLogSections Y i E U.U U.c U.g_conormal U.t_principal q hD
    ((U.additional.total.sections hT (q+1)).symm (U.additional.total.sections hT (q+1) w)) = _
  rw [LinearEquiv.symm_apply_apply,affineResidueToClosedLogSections_apply]

theorem CartierCrossingSectionChart.residue_restrict
    (U V : CartierCrossingSectionChart Y i E) (hVU : V.U.1 ≤ U.U.1)
    (x : (L Y (i.ker*E) hT (q+1)).val.obj (op U.U.1)) :
    V.residue hT hD q ((L Y (i.ker*E) hT (q+1)).val.map (homOfLE hVU).op x) =
      (P Y i E hD q).val.map (homOfLE hVU).op (U.residue hT hD q x) := by
  let : Fintype U.ι := U.finiteIndex
  let : Fintype V.ι := V.finiteIndex
  let : LinearOrder U.ι := U.orderIndex
  let : LinearOrder V.ι := V.orderIndex
  let A := Γ(Y.left,U.U.1)
  let B := Γ(Y.left,V.U.1)
  let f := (homOfLE hVU).op
  let σ := sectionRestriction Y f
  let : Algebra A B := σ.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (σ.commutes z).symm)
  obtain ⟨w,rfl⟩ := (U.additional.total.sections hT (q+1)).surjective x
  obtain ⟨v,hv⟩ := U.additional.base.transition V.additional.base hVU
  obtain ⟨_,hG⟩ := regularPrincipal_restrict_affine Y i.ker (U := V.U) hVU
    U.c.g U.c.normalRegular U.g_principal
  obtain ⟨u,hu⟩ := unit_mul_of_equal_regularPrincipal V.c.normalRegular (hG.symm.trans V.g_principal)
  have hu₀ : σ U.c.g = (u : B)*V.c.g := hu
  have hv₀ : σ U.c.t = (v : B)*V.c.t := hv
  have hp : σ (U.c.g*U.c.t) = ((u*v : Bˣ) : B)*(V.c.g*V.c.t) := by
    rw [map_mul, hu₀, hv₀, Units.val_mul]
    ring
  obtain ⟨w',hw⟩ := exists_scaled_logNumerator (q+1) (u*v) hp
    (logNumeratorRestriction (K := ℂ) (B := B) (q+1) (U.c.g*U.c.t) w)
  have hS : (L Y (i.ker*E) hT (q+1)).val.map f (U.additional.total.sections hT (q+1) w) =
      V.additional.total.sections hT (q+1) w' :=
    cartierLogAffineSectionFromNumerator_restrict Y (i.ker*E).subschemeι (q+1) U.U V.U hVU
      (U.c.g*U.c.t) (V.c.g*V.c.t) (u*v) U.additional.total.conormal_principal
      (U.c.normalRegular.mul U.c.boundaryRegular) V.additional.total.conormal_principal
      (V.c.normalRegular.mul V.c.boundaryRegular) hT hp w w' hw
  rw [hS, V.residue_apply, U.residue_apply]
  symm
  apply affineClosedResidueSection_restrict Y i U.U U.c U.g_conormal E U.t_principal hD
    V.U V.c V.g_conormal V.t_principal hVU u⁻¹ v⁻¹
  · rw [hu₀, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [hv₀, ← mul_assoc, Units.inv_mul, one_mul]
  · change coefficientExteriorMap ℂ A B (q+1) w.val = ((u*v : Bˣ) : B) • w'.val at hw
    change w'.val = ((u⁻¹*v⁻¹ : Bˣ) : B) • coefficientExteriorMap ℂ A B (q+1) w.val
    rw [hw, smul_smul]
    have hunit : (u⁻¹*v⁻¹)*(u*v) = (1 : Bˣ) := by rw [mul_comm u v, mul_assoc, ← mul_assoc v⁻¹,
      inv_mul_cancel, one_mul, inv_mul_cancel]
    change w'.val = (((u⁻¹*v⁻¹)*(u*v) : Bˣ) : B) • w'.val
    rw [hunit, Units.val_one, one_smul]

#print axioms CartierCrossingSectionChart.residue_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
