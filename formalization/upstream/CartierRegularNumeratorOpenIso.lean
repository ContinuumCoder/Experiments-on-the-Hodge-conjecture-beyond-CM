import MumfordUpstream.CartierRegularNumeratorInclusion
import MumfordUpstream.AlgebraicCartierLogQuasicoherent
import MumfordUpstream.ModuleOpenMapIso
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ExteriorFrames

/-! An ordinary form and its logarithmic numerator describe the
same coefficients on the complement of the Cartier boundary. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}

attribute [local instance] sectionAlgebra

private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev W (U : AffineLogDifferentialChart Z I) := U.U.1
private abbrev B := Opens.IsBasis (Set.range (W (Z := Z) (I := I)))

private theorem regularLogNumerator_unit_bijective {A : Type} [CommRing A] [Algebra ℂ A]
    (q : ℕ) (t : A) (ht : IsUnit t) : Function.Bijective (regularLogNumerator q t) := by
  obtain ⟨u,hu⟩ := ht
  subst t
  constructor
  · intro x y he
    have he' := congrArg (fun z : logNumeratorLattice (K := ℂ) q (u : A) => (↑u⁻¹ : A) • z.val) he
    change (↑u⁻¹ : A) • ((u : A) • x) = (↑u⁻¹ : A) • ((u : A) • y) at he'
    simpa only [smul_smul, Units.inv_mul, one_smul] using he'
  · intro w
    refine ⟨(↑u⁻¹ : A) • w.val,Subtype.ext ?_⟩
    change (u : A) • ((↑u⁻¹ : A) • w.val) = w.val
    rw [smul_smul, Units.mul_inv, one_smul]

/-- The actual global regular numerator inclusion is invertible on
any open whose inverse image in the Cartier divisor is empty. -/
theorem cartierRegularNumeratorInclusion_restrict_isIso [Smooth Z.hom]
    (h : H (I := I)) (hB : B (I := I)) (q : ℕ)
    (D : Z.left.Opens) (hD : I.subschemeι ⁻¹ᵁ D = ⊥) :
    IsIso ((Scheme.Modules.restrictFunctor D.ι).map (cartierRegularNumeratorInclusion h hB q)) := by
  let M := exteriorModuleSheaf Z q
  let N := cartierLogModule Z I.subschemeι q h
  let : M.IsQuasicoherent := Smooth.ExteriorFrames.smooth_exteriorFormsModuleSheaf_quasicoherent Z q
  let : N.IsQuasicoherent := cartierLogModule_isQuasicoherent Z I.subschemeι q h
  apply moduleMap_restrict_isIso_of_affine_neighborhoods
  intro x
  obtain ⟨_,⟨_,⟨U,rfl⟩,rfl⟩,hx,hUD⟩ := hB.exists_subset_of_mem_open x.property D.isOpen
  refine ⟨U.U.1,hUD,hx,U.U.2,?_⟩
  let A := Γ(Z.left,U.U.1)
  have h' : I.subschemeι ⁻¹ᵁ U.U.1 = ⊥ := by
    have hm : I.subschemeι ⁻¹ᵁ U.U.1 ≤ I.subschemeι ⁻¹ᵁ D := fun _ hx => hUD hx
    exact le_antisymm (hD ▸ hm) bot_le
  let : Subsingleton Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.U.1) :=
    h'.symm ▸ inferInstanceAs (Subsingleton Γ(I.subscheme, ⊥))
  have hOne : (1 : A) ∈ conormalIdeal Z I.subschemeι (op U.U.1) := by
    change (I.subschemeι.app U.U.1).hom 1 = 0
    exact Subsingleton.elim _ _
  have hTop : Ideal.span {U.t} = ⊤ := U.conormal_principal.symm.trans
    (Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one)
  have ht : IsUnit U.t := Ideal.span_singleton_eq_top.mp hTop
  let Adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
  let L := ((Adj.unit.app (exteriorModulePresheaf Z q)).app (op U.U.1))
  let b := (cartierRegularNumeratorInclusion h hB q).val.app (op U.U.1)
  let E := (exteriorModulePresheaf Z q).obj (op U.U.1)
  have hL : Function.Bijective L := ordinaryFrame_bijective U q
  have hfun : (fun w : E => b (L w)) = fun w : E => U.sections h q (regularLogNumerator q U.t w) :=
    funext (cartierRegularNumeratorInclusion_unit h hB q U)
  have hb : Function.Bijective (fun w : E => b (L w)) :=
    hfun.symm ▸ (U.sections h q).bijective.comp (regularLogNumerator_unit_bijective q U.t ht)
  exact ⟨fun y z he => by
    obtain ⟨u,rfl⟩ := hL.surjective y
    obtain ⟨v,rfl⟩ := hL.surjective z
    exact congrArg L (hb.injective he),fun y => by
      obtain ⟨u,hu⟩ := hb.surjective y
      exact ⟨L u,hu⟩⟩

#print axioms cartierRegularNumeratorInclusion_restrict_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
