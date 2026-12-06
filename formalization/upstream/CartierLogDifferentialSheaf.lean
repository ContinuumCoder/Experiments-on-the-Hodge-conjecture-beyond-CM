import MumfordUpstream.CartierLogDifferentialTransitions
import MumfordUpstream.CubicNewtonCartierSectionBijective
import MumfordUpstream.ModuleSheafBasisGluing

/-! The de Rham differential on the intrinsic Cartier logarithmic
sheaves, constructed by gluing the native numerator differential. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable (Z : Over complexBase) (I : Z.left.IdealSheafData)

private abbrev R (U : Z.left.Opens) := sectionRing Z (op U)
private abbrev H := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev L (h : H Z I) (q : ℕ) := cartierLogModule Z I.subschemeι q h
private abbrev Adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
private abbrev K (q : ℕ) := kernel (conormalWedgePresheaf Z I.subschemeι q)

local instance affineLogDiffComplex (U : Z.left.Opens) : Algebra ℂ (R Z U) :=
  specSectionScalarAlgebra Z.hom U

/-- A principal affine chart with free differentials, on which native
conormal sections compute the actual sheaf sections. -/
structure AffineLogDifferentialChart where
  U : Z.left.affineOpens
  t : R Z U.1
  regular : IsRegular t
  principal : I.ideal U = Ideal.span {t}
  frameSize : ℕ
  frame : Basis (Fin frameSize) (R Z U.1) Ω[R Z U.1⁄ℂ]
  unit_bijective : ∀ q, Function.Bijective (((Adj Z).unit.app (K Z I q)).app (op U.1))

variable {Z I}

theorem AffineLogDifferentialChart.conormal_principal (U : AffineLogDifferentialChart Z I) :
    conormalIdeal Z I.subschemeι (op U.U.1) = Ideal.span {U.t} := by
  change RingHom.ker (I.subschemeι.app U.U.1).hom = Ideal.span {U.t}
  rw [← Scheme.Hom.ker_apply I.subschemeι U.U, Scheme.IdealSheafData.ker_subschemeι]
  exact U.principal

def AffineLogDifferentialChart.sections (U : AffineLogDifferentialChart Z I) (h : H Z I) (q : ℕ) :
    logNumeratorLattice (K := ℂ) q U.t ≃ₗ[R Z U.U.1] (L Z I h q).val.obj (op U.U.1) :=
  LinearEquiv.ofBijective (cartierLogAffineSectionFromNumeratorLinear Z I.subschemeι q
    U.U U.t U.conormal_principal U.regular h)
    (cartierLogAffineSectionFromNumerator_bijective Z I.subschemeι q
      U.U U.t U.conormal_principal U.regular h (U.unit_bijective q))

theorem unit_mul_of_equal_regularPrincipal {A : Type} [CommRing A] {r s : A}
    (hs : IsRegular s) (h : Ideal.span {r} = Ideal.span {s}) : ∃ u : Aˣ, r = (u : A) * s := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp (h ▸ Ideal.mem_span_singleton_self r)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (h.symm ▸ Ideal.mem_span_singleton_self s)
  have hab : a*b = 1 := by
    apply hs.right
    calc
      (a*b)*s = b*(a*s) := by ring
      _ = s := by rw [ha,hb]
      _ = 1*s := (one_mul _).symm
  exact ⟨Units.mkOfMulEqOne a b hab,ha.symm⟩

theorem AffineLogDifferentialChart.transition
    (U V : AffineLogDifferentialChart Z I) (hVU : V.U.1 ≤ U.U.1) :
    ∃ u : (R Z V.U.1)ˣ, sectionRestriction Z (homOfLE hVU).op U.t = (u : R Z V.U.1)*V.t := by
  let f := (homOfLE hVU).op
  have eq : I.ideal V.U = Ideal.span {sectionRestriction Z f U.t} := by
    rw [← I.map_ideal hVU, U.principal, Ideal.map_span, Set.image_singleton]
    rfl
  exact unit_mul_of_equal_regularPrincipal V.regular (eq.symm.trans V.principal)

theorem exists_scaled_logNumerator {A : Type} [CommRing A] [Algebra ℂ A] (q : ℕ)
    {r s : A} (u : Aˣ) (h : r = (u : A)*s) (w : logNumeratorLattice (K := ℂ) q r) :
    ∃ v : logNumeratorLattice (K := ℂ) q s, w.val = (u : A) • v.val := by
  subst r
  let v₀ := changeNumeratorEquation q ((u : A)*s) u⁻¹ w
  have hs : ((u⁻¹ : Aˣ) : A) * ((u : A)*s) = s := by simp [← mul_assoc]
  let hv : v₀.val ∈ logNumeratorLattice (K := ℂ) q s :=
    Eq.mp (congrArg (fun t => v₀.val ∈ logNumeratorLattice (K := ℂ) q t) hs) v₀.property
  let v : logNumeratorLattice (K := ℂ) q s := ⟨v₀.val,hv⟩
  refine ⟨v,?_⟩
  change w.val = (u : A) • (((u⁻¹ : Aˣ) : A) • w.val)
  rw [smul_smul,Units.mul_inv,one_smul]

private def AffineLogDifferentialChart.differential
    (U : AffineLogDifferentialChart Z I) (h : H Z I) (q : ℕ) :
    (L Z I h q).val.obj (op U.U.1) →+ (L Z I h (q+1)).val.obj (op U.U.1) :=
  (U.sections h (q+1)).toLinearMap.toAddMonoidHom.comp
    ((nativeLogDifferential U.frame q U.t U.regular).toAddMonoidHom.comp
      (U.sections h q).symm.toLinearMap.toAddMonoidHom)

private theorem AffineLogDifferentialChart.differential_restrict
    (U V : AffineLogDifferentialChart Z I) (hVU : V.U.1 ≤ U.U.1) (h : H Z I) (q : ℕ)
    (x : (L Z I h q).val.obj (op U.U.1)) :
    V.differential h q ((L Z I h q).val.map (homOfLE hVU).op x) =
      (L Z I h (q+1)).val.map (homOfLE hVU).op (U.differential h q x) := by
  let f := (homOfLE hVU).op
  let : Algebra (R Z U.U.1) (R Z V.U.1) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U.U.1) (R Z V.U.1) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  obtain ⟨w,rfl⟩ := (U.sections h q).surjective x
  obtain ⟨u,hu⟩ := U.transition V hVU
  obtain ⟨v,hv⟩ := exists_scaled_logNumerator q u hu
    (logNumeratorRestriction (K := ℂ) (B := R Z V.U.1) q U.t w)
  have eq : (L Z I h q).val.map f (U.sections h q w) = V.sections h q v :=
    cartierLogAffineSectionFromNumerator_restrict Z I.subschemeι q U.U V.U hVU U.t V.t u
      U.conormal_principal U.regular V.conormal_principal V.regular h hu w v hv
  rw [eq]
  simp only [differential, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (cartierLogAffineSection_d_restrict Z I.subschemeι q U.U V.U hVU U.frame V.frame U.t V.t u
    U.conormal_principal U.regular V.conormal_principal V.regular h hu w v hv).symm

/-- The differential as a morphism of abelian sheaves. Its restriction
to a principal chart is the de Rham differential on the native numerator. -/
def cartierLogDifferentialOnBasis (h : H Z I) (q : ℕ)
    (hBasis : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z I => U.U.1))) :
    (SheafOfModules.toSheaf Z.left.ringCatSheaf).obj (L Z I h q) ⟶
      (SheafOfModules.toSheaf Z.left.ringCatSheaf).obj (L Z I h (q+1)) := by
  let W := fun U : AffineLogDifferentialChart Z I => U.U.1
  let P := (SheafOfModules.toSheaf Z.left.ringCatSheaf).obj (L Z I h q)
  let Q := (SheafOfModules.toSheaf Z.left.ringCatSheaf).obj (L Z I h (q+1))
  let f : (inducedFunctor W).op ⋙ P.obj ⟶ (inducedFunctor W).op ⋙ Q.obj :=
    { app := fun U => AddCommGrpCat.ofHom (U.unop.differential h q)
      naturality := by
        intro U V p
        apply ConcreteCategory.hom_ext
        intro x
        exact U.unop.differential_restrict V.unop p.unop.hom.down.down h q x }
  exact ⟨TopCat.Sheaf.restrictHomEquivHom P.obj Q hBasis f⟩

theorem cartierLogDifferentialOnBasis_app (h : H Z I) (q : ℕ)
    (hBasis : Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z I => U.U.1)))
    (U : AffineLogDifferentialChart Z I) (w : logNumeratorLattice (K := ℂ) q U.t) :
    (cartierLogDifferentialOnBasis h q hBasis).hom.app (op U.U.1) (U.sections h q w) =
      U.sections h (q+1) (nativeLogDifferential U.frame q U.t U.regular w) := by
  dsimp only [cartierLogDifferentialOnBasis]
  rw [TopCat.Sheaf.extend_hom_app]
  change U.differential h q (U.sections h q w) = _
  simp only [AffineLogDifferentialChart.differential, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

#print axioms cartierLogDifferentialOnBasis
#print axioms cartierLogDifferentialOnBasis_app

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
