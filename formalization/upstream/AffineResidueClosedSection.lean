import MumfordUpstream.StrictCartierResidueSections
import Mumford.CubicEtaleLogNumeratorLift

/-! On an affine crossing the normalized numerator of the residue is
the literal restriction of a residue representative to the divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (U : Y.left.affineOpens) {ι : Type} [Fintype ι] [LinearOrder ι]
  (c : AffineCrossingData Γ(Y.left,U.1) ι)
  (hg : conormalIdeal Y i (op U.1) = Ideal.span {c.g})

private abbrev A := Γ(Y.left,U.1)
private abbrev B := Γ((Over.mk (i ≫ Y.hom)).left,i ⁻¹ᵁ U.1)
private abbrev e := closedCartierSectionEquiv Y i U c.g hg
private abbrev p := closedSectionAlgebraMap Y i U.1

def affineClosedResidueNumerator (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    logNumeratorLattice (K := ℂ) q (e Y i U c hg c.tStrict) :=
  logNumeratorEquivOfAlgEquiv (e Y i U c hg) q c.tStrict
    (crossingLogResidue c.frame c.normalIndex q c.g c.t c.normalDerivative
      c.boundaryRegularOnStrict c.normalRegularOnBoundary w)

/-- The normalized residue numerator depends only on the restriction
of a representative modulo the strict equation. -/
theorem affineClosedResidueNumerator_of_rep (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t))
    (v : ⋀[A Y U]^q Ω[A Y U⁄ℂ]) (hv : logResidueRepresentative q c.g w.val v) :
    letI : Algebra (A Y U) (B Y i U) := (p Y i U).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (A Y U) (B Y i U) :=
      IsScalarTower.of_algebraMap_eq (fun x => ((p Y i U).commutes x).symm)
    (affineClosedResidueNumerator Y i U c hg q w).val = coefficientExteriorMap ℂ (A Y U) (B Y i U) q v := by
  let A₀ := A Y U
  let B₀ := B Y i U
  let S := hypersurfaceRing c.g
  let E := e Y i U c hg
  let φ := p Y i U
  let : Algebra A₀ B₀ := φ.toRingHom.toAlgebra
  let : Algebra S B₀ := E.toRingHom.toAlgebra
  let : IsScalarTower ℂ A₀ B₀ := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  let : IsScalarTower ℂ S B₀ := IsScalarTower.of_algebraMap_eq (fun x => (E.commutes x).symm)
  let : IsScalarTower A₀ S B₀ := IsScalarTower.of_algebraMap_eq (fun r =>
    (closedCartierSectionEquiv_mk Y i U c.g hg r).symm)
  change exteriorFormsEquivOfAlgEquiv E q (hypersurfaceResidue c.frame c.normalIndex q c.g w.val) =
    coefficientExteriorMap ℂ A₀ B₀ q v
  rw [hypersurfaceResidue_of_representative c.frame c.normalIndex q c.g c.normalDerivative _ _ hv]
  have he (a : ⋀[S]^q Ω[S⁄ℂ]) :
      exteriorFormsEquivOfAlgEquiv E q a = coefficientExteriorMap ℂ S B₀ q a :=
    (LinearMap.congr_fun (coefficientExteriorMap_restrict S B₀ q) a).symm
  rw [he]
  exact coefficientExteriorMap_comp_apply (K := ℂ) (B := S) q v

#print axioms affineClosedResidueNumerator_of_rep

private theorem logResidueRepresentative_smul {R : Type} [CommRing R] [Algebra ℂ R]
    (q : ℕ) (g a : R) (w : ⋀[R]^(q+1) Ω[R⁄ℂ]) (v : ⋀[R]^q Ω[R⁄ℂ])
    (h : logResidueRepresentative q g w v) :
    logResidueRepresentative q g (a • w) (a • v) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨a • k,by rw [hk, map_smul, smul_add, smul_comm a g]⟩

/-- The strict equation unit cancels from the residue numerator. The
boundary equation unit acts by its restriction to the closed divisor. -/
theorem affineClosedResidueNumerator_restrict
    (V : Y.left.affineOpens) {κ : Type} [Fintype κ] [LinearOrder κ]
    (d : AffineCrossingData Γ(Y.left,V.1) κ)
    (hgd : conormalIdeal Y i (op V.1) = Ideal.span {d.g})
    (hVU : V.1 ≤ U.1) (u v : (A Y V)ˣ)
    (hn : d.g = (u : A Y V) * sectionRestriction Y (homOfLE hVU).op c.g)
    (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t))
    (w' : logNumeratorLattice (K := ℂ) (q+1) (d.g*d.t))
    (hw : let σ := sectionRestriction Y (homOfLE hVU).op
      letI : Algebra (A Y U) (A Y V) := σ.toRingHom.toAlgebra
      letI : IsScalarTower ℂ (A Y U) (A Y V) := IsScalarTower.of_algebraMap_eq (fun k => (σ.commutes k).symm)
      w'.val = ((u*v : (A Y V)ˣ) : A Y V) • coefficientExteriorMap ℂ (A Y U) (A Y V) (q+1) w.val) :
    let j := TopologicalSpace.Opens.map i.base
    let τ := sectionRestriction (Over.mk (i ≫ Y.hom)) (homOfLE (j.monotone hVU)).op
    letI : Algebra (B Y i U) (B Y i V) := τ.toRingHom.toAlgebra
    letI : IsScalarTower ℂ (B Y i U) (B Y i V) := IsScalarTower.of_algebraMap_eq (fun k => (τ.commutes k).symm)
    (affineClosedResidueNumerator Y i V d hgd q w').val =
      (p Y i V (v : A Y V)) • coefficientExteriorMap ℂ (B Y i U) (B Y i V) q
        (affineClosedResidueNumerator Y i U c hg q w).val := by
  dsimp only
  let A₀ := A Y U
  let A₁ := A Y V
  let B₀ := B Y i U
  let B₁ := B Y i V
  let σ := sectionRestriction Y (homOfLE hVU).op
  let τ := sectionRestriction (Over.mk (i ≫ Y.hom))
    (homOfLE ((TopologicalSpace.Opens.map i.base).monotone hVU)).op
  let p₀ := p Y i U
  let p₁ := p Y i V
  let : Algebra A₀ A₁ := σ.toRingHom.toAlgebra
  let : Algebra B₀ B₁ := τ.toRingHom.toAlgebra
  let : Algebra A₀ B₀ := p₀.toRingHom.toAlgebra
  let : Algebra A₁ B₁ := p₁.toRingHom.toAlgebra
  let : Algebra A₀ B₁ := (τ.comp p₀).toRingHom.toAlgebra
  let : IsScalarTower ℂ A₀ A₁ := IsScalarTower.of_algebraMap_eq (fun k => (σ.commutes k).symm)
  let : IsScalarTower ℂ B₀ B₁ := IsScalarTower.of_algebraMap_eq (fun k => (τ.commutes k).symm)
  let : IsScalarTower ℂ A₀ B₀ := IsScalarTower.of_algebraMap_eq (fun k => (p₀.commutes k).symm)
  let : IsScalarTower ℂ A₁ B₁ := IsScalarTower.of_algebraMap_eq (fun k => (p₁.commutes k).symm)
  let : IsScalarTower ℂ A₀ B₁ := IsScalarTower.of_algebraMap_eq (fun k => ((τ.comp p₀).commutes k).symm)
  let : IsScalarTower A₀ B₀ B₁ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower A₀ A₁ B₁ := IsScalarTower.of_algebraMap_eq (closedSectionAlgebraMap_restrict Y i hVU)
  obtain ⟨η,hη⟩ := residueRepresentative_exists c.frame c.normalIndex q c.g c.normalDerivative w.val
    (mem_logNumeratorLattice_mul c.frame (q+1) c.g c.t c.boundaryRegularOnStrict
      c.normalRegularOnBoundary w.val w.property).1
  let θ := coefficientExteriorMap ℂ A₀ A₁ q η
  let W := coefficientExteriorMap ℂ A₀ A₁ (q+1) w.val
  let g := σ c.g
  have h₀ : logResidueRepresentative q g W θ := logResidueRepresentative_restrict (B := A₁) q c.g w.val η hη
  have h₁ := (logResidueRepresentative_changeEquation q g u W θ).mpr h₀
  have h₂ := logResidueRepresentative_smul q ((u : A₁)*g) v.val ((u : A₁) • W) θ h₁
  have hW : (v : A₁) • ((u : A₁) • W) = w'.val := by
    rw [smul_smul]
    exact (congrArg (· • W) (mul_comm (v : A₁) (u : A₁))).trans hw.symm
  have hv : logResidueRepresentative q d.g w'.val ((v : A₁) • θ) :=
    Eq.mp (congrArg₂ (fun r z => logResidueRepresentative q r z ((v : A₁) • θ)) hn.symm hW) h₂
  rw [affineClosedResidueNumerator_of_rep Y i V d hgd q w' _ hv,
    affineClosedResidueNumerator_of_rep Y i U c hg q w _ hη, map_smul, ← algebraMap_smul B₁]
  change (p₁ v.val) • coefficientExteriorMap ℂ A₁ B₁ q θ =
    (p₁ v.val) • coefficientExteriorMap ℂ B₀ B₁ q (coefficientExteriorMap ℂ A₀ B₀ q η)
  apply congrArg (p₁ v.val • ·)
  exact (coefficientExteriorMap_comp_apply (K := ℂ) (B := A₁) q η).trans
    (coefficientExteriorMap_comp_apply (K := ℂ) (B := B₀) q η).symm

#print axioms affineClosedResidueNumerator_restrict

variable (E : Y.left.IdealSheafData)

private abbrev D₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev preimageAffine (W : Y.left.affineOpens) : D.affineOpens := ⟨i ⁻¹ᵁ W.1,W.2.preimage i⟩
private abbrev I := (E.comap i).subschemeι
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule (I Y i E))

def affineClosedResidueSection (ht : E.ideal U = Ideal.span {c.t}) (h : H Y i E)
    (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t)) :
    (cartierLogModule (D₀ Y i) (I Y i E) q h).val.obj (op (preimageAffine Y i U).1) :=
  strictCartierSectionFromNumerator Y i E U c hg ht q h
    (crossingLogResidue c.frame c.normalIndex q c.g c.t c.normalDerivative
      c.boundaryRegularOnStrict c.normalRegularOnBoundary w)

/-- Residue on sections of the actual strict-boundary logarithmic
module commutes with restriction of the ambient section. -/
theorem affineClosedResidueSection_restrict
    (ht : E.ideal U = Ideal.span {c.t}) (h : H Y i E)
    (V : Y.left.affineOpens) {κ : Type} [Fintype κ] [LinearOrder κ]
    (d : AffineCrossingData Γ(Y.left,V.1) κ)
    (hgd : conormalIdeal Y i (op V.1) = Ideal.span {d.g})
    (htd : E.ideal V = Ideal.span {d.t})
    (hVU : V.1 ≤ U.1) (u v : (A Y V)ˣ)
    (hn : d.g = (u : A Y V) * sectionRestriction Y (homOfLE hVU).op c.g)
    (htn : d.t = (v : A Y V) * sectionRestriction Y (homOfLE hVU).op c.t)
    (q : ℕ) (w : logNumeratorLattice (K := ℂ) (q+1) (c.g*c.t))
    (w' : logNumeratorLattice (K := ℂ) (q+1) (d.g*d.t))
    (hw : let σ := sectionRestriction Y (homOfLE hVU).op
      letI : Algebra (A Y U) (A Y V) := σ.toRingHom.toAlgebra
      letI : IsScalarTower ℂ (A Y U) (A Y V) := IsScalarTower.of_algebraMap_eq (fun k => (σ.commutes k).symm)
      w'.val = ((u*v : (A Y V)ˣ) : A Y V) • coefficientExteriorMap ℂ (A Y U) (A Y V) (q+1) w.val) :
    let j := TopologicalSpace.Opens.map i.base
    (cartierLogModule (D₀ Y i) (I Y i E) q h).val.map (homOfLE (j.monotone hVU)).op
      (affineClosedResidueSection Y i U c hg E ht h q w) =
    affineClosedResidueSection Y i V d hgd E htd h q w' := by
  dsimp only
  let j := TopologicalSpace.Opens.map i.base
  let h' := j.monotone hVU
  let τ := sectionRestriction (D₀ Y i) (homOfLE h').op
  let p₁ := p Y i V
  let v₁ : (B Y i V)ˣ := Units.map p₁.toMonoidHom v
  let t₀ := e Y i U c hg c.tStrict
  let t₁ := e Y i V d hgd d.tStrict
  have h0 : t₀ = p Y i U c.t := closedCartierSectionEquiv_mk Y i U c.g hg c.t
  have h1 : t₁ = p₁ d.t := closedCartierSectionEquiv_mk Y i V d.g hgd d.t
  have ht₁ : t₁ = v₁.val * τ t₀ := by
    rw [h1, htn, map_mul, h0]
    exact congrArg (v₁.val * ·) (closedSectionAlgebraMap_restrict Y i hVU c.t).symm
  have ht₀ : τ t₀ = (v₁⁻¹).val * t₁ := by
    rw [ht₁, ← mul_assoc, Units.inv_mul, one_mul]
  apply cartierLogAffineSectionFromNumerator_restrict (D₀ Y i) (I Y i E) q
    (preimageAffine Y i U) (preimageAffine Y i V) h' t₀ t₁ v₁⁻¹
    (strictBoundarySection_principal Y i E U c hg ht) (strictBoundarySection_isRegular Y i U c hg)
    (strictBoundarySection_principal Y i E V d hgd htd) (strictBoundarySection_isRegular Y i V d hgd) h ht₀
  let : Algebra (B Y i U) (B Y i V) := τ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (B Y i U) (B Y i V) := IsScalarTower.of_algebraMap_eq (fun k => (τ.commutes k).symm)
  let z := coefficientExteriorMap ℂ (B Y i U) (B Y i V) q (affineClosedResidueNumerator Y i U c hg q w).val
  have hz : (affineClosedResidueNumerator Y i V d hgd q w').val = v₁.val • z :=
    affineClosedResidueNumerator_restrict Y i U c hg V d hgd hVU u v hn q w w' hw
  change z = (v₁⁻¹).val • (affineClosedResidueNumerator Y i V d hgd q w').val
  rw [hz,smul_smul,Units.inv_mul,one_smul]

#print axioms affineClosedResidueSection_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
