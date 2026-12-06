import MumfordUpstream.CartierStrictToRelaxedSheaf
import MumfordUpstream.CartierRelaxedDifferentialSheaf
import MumfordUpstream.AlgebraicCartierLogQuasicoherent
import MumfordUpstream.ModuleOpenMapIso

/-! The strict-to-relaxed map is an isomorphism after removing the
strict divisor. The other logarithmic boundary may remain. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

local instance strictRelaxedAwayMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance strictRelaxedAwaySymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private theorem strictLogToRelaxed_bijective_of_isUnit {A ι : Type} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [LinearOrder ι] (b : Module.Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g)) (s : ℕ) (hg : IsUnit g) :
    Function.Bijective (strictLogToRelaxed b q g t ht' hg' s) := by
  obtain ⟨u,rfl⟩ := hg
  have he : logNumeratorLattice (K := ℂ) q ((u : A)*t) = logNumeratorLattice (K := ℂ) q t :=
    logNumeratorLattice_mul_unit q t u
  constructor
  · intro x y h
    apply Subtype.ext
    have h₀ := congrArg Subtype.val h
    change (u : A)^s • x.val = (u : A)^s • y.val at h₀
    have hh := congrArg (fun z => (↑(u⁻¹ : Aˣ) : A)^s • z) h₀
    rw [smul_smul,smul_smul,← mul_pow,Units.inv_mul,one_pow,one_smul,one_smul] at hh
    exact hh
  · intro y
    let x₀ := (↑(u⁻¹ : Aˣ) : A)^s • y.val
    have hx : x₀ ∈ logNumeratorLattice (K := ℂ) q ((u : A)*t) :=
      he.symm ▸ Submodule.smul_mem _ _ y.property
    refine ⟨⟨x₀,hx⟩,Subtype.ext ?_⟩
    change (u : A)^s • ((↑(u⁻¹ : Aˣ) : A)^s • y.val) = y.val
    rw [smul_smul,← mul_pow,Units.mul_inv,one_pow,one_smul]

variable {Y : Over complexBase} {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i]
  {E : Y.left.IdealSheafData} [Smooth Y.hom]

private abbrev H (I : Y.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev B := Opens.IsBasis (Set.range (fun U : CartierRelaxedSectionChart Y i E => U.U.1))
private abbrev P := poleLine Y i.ker.subschemeι
private abbrev L (I : Y.left.IdealSheafData) (hI : H I) (q : ℕ) := cartierLogModule Y I.subschemeι q hI

omit [Smooth Y.hom] in
private theorem CartierRelaxedSectionChart.isUnit_of_le_complement (U : CartierRelaxedSectionChart Y i E)
    (V : Y.left.Opens) (hV : ∀ x : D, i x ∉ V) (hUV : U.U.1 ≤ V) : IsUnit U.additional.g := by
  have h : i ⁻¹ᵁ U.U.1 = ⊥ := by
    ext x
    exact ⟨fun hx => (hV x (hUV hx)).elim,False.elim⟩
  exact Ideal.span_singleton_eq_top.mp (U.additional.g_principal.symm.trans
    (closedImmersion_ideal_eq_top_of_empty_preimage i U.U h))

variable (hE : H E) (hG : H i.ker) (hT : H (i.ker*E)) (hB : B (i := i) (E := E))
  (V : Y.left.Opens) (hV : ∀ x : D, i x ∉ V)

include hG hV in
theorem strictLogToRelaxedFour_restrict_isIso :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map (strictLogToRelaxedFour hE hT hB)) := by
  let p : Invertible.Scheme.Modules.IsInvertible (P (i := i)) := hG.dual
  let : (L (i.ker*E) hT 4).IsQuasicoherent := cartierLogModule_isQuasicoherent Y _ 4 hT
  let : (L E hE 4).IsQuasicoherent := cartierLogModule_isQuasicoherent Y _ 4 hE
  let : (relaxedSimpleModule (G := i.ker) hE 4).IsQuasicoherent := p.tensorObj_isQuasicoherent
  apply moduleMap_restrict_isIso_of_affine_neighborhoods _ V
  intro x
  obtain ⟨_,⟨U,rfl⟩,hx,hUV⟩ := Opens.isBasis_iff_nbhd.mp hB x.property
  refine ⟨U.U.1,hUV,hx,U.U.2,?_⟩
  have hF := strictLogToRelaxed_bijective_of_isUnit U.additional.base.frame 4 U.additional.g U.additional.t
    U.boundaryRegularOnStrict U.normalRegularOnBoundary 0 (U.isUnit_of_le_complement V hV hUV)
  let e := U.additional.total.sections hT 4
  let f := U.additional.relaxedSimpleSections hE 4
  have h := f.bijective.comp (hF.comp e.symm.bijective)
  let v := strictLogToRelaxed U.additional.base.frame 4 U.additional.g U.additional.t
    U.boundaryRegularOnStrict U.normalRegularOnBoundary 0
  have he : (fun x => (strictLogToRelaxedFour hE hT hB).val.app (op U.U.1) x) = (⇑f ∘ ⇑v ∘ ⇑e.symm) := by
    funext x
    obtain ⟨w,rfl⟩ := e.surjective x
    rw [Function.comp_apply,Function.comp_apply,e.symm_apply_apply]
    exact strictLogToRelaxedFour_app hE hT hB U w
  exact (congrArg Function.Bijective he).mpr h

include hG hV in
theorem strictLogToRelaxedFive_restrict_isIso :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map (strictLogToRelaxedFive hE hT hB)) := by
  let p : Invertible.Scheme.Modules.IsInvertible (P (i := i)) := hG.dual
  let : (L (i.ker*E) hT 5).IsQuasicoherent := cartierLogModule_isQuasicoherent Y _ 5 hT
  let S := L E hE 5
  let : S.IsQuasicoherent := cartierLogModule_isQuasicoherent Y _ 5 hE
  let : (S ⊗ P).IsQuasicoherent := p.tensorObj_isQuasicoherent
  let qc := Quasicoherent.Scheme.Modules.isQuasicoherent Y.left
  let : (relaxedDoubleModule (G := i.ker) hE 5).IsQuasicoherent := qc.prop_of_iso (α_ S P P) p.tensorObj_isQuasicoherent
  apply moduleMap_restrict_isIso_of_affine_neighborhoods _ V
  intro x
  obtain ⟨_,⟨U,rfl⟩,hx,hUV⟩ := Opens.isBasis_iff_nbhd.mp hB x.property
  refine ⟨U.U.1,hUV,hx,U.U.2,?_⟩
  have hF := strictLogToRelaxed_bijective_of_isUnit U.additional.base.frame 5 U.additional.g U.additional.t
    U.boundaryRegularOnStrict U.normalRegularOnBoundary 1 (U.isUnit_of_le_complement V hV hUV)
  let e := U.additional.total.sections hT 5
  let f := U.additional.relaxedDoubleSections hE 5
  have h := f.bijective.comp (hF.comp e.symm.bijective)
  let v := strictLogToRelaxed U.additional.base.frame 5 U.additional.g U.additional.t
    U.boundaryRegularOnStrict U.normalRegularOnBoundary 1
  have he : (fun x => (strictLogToRelaxedFive hE hT hB).val.app (op U.U.1) x) = (⇑f ∘ ⇑v ∘ ⇑e.symm) := by
    funext x
    obtain ⟨w,rfl⟩ := e.surjective x
    rw [Function.comp_apply,Function.comp_apply,e.symm_apply_apply]
    exact strictLogToRelaxedFive_app hE hT hB U w
  exact (congrArg Function.Bijective he).mpr h

#print axioms strictLogToRelaxedFour_restrict_isIso
#print axioms strictLogToRelaxedFive_restrict_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
