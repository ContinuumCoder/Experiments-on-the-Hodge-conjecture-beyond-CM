import MumfordUpstream.CartierResidueSheafSequence
import MumfordUpstream.CartierRegularNumeratorComparison
import MumfordUpstream.PrincipalLogDegreeZero
import MumfordUpstream.AlgebraicAffineCartierSections

/-! Ordinary functions are the degree-zero logarithmic forms for a
smooth Cartier divisor, on the original sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

attribute [local instance] sectionAlgebra

private theorem regularNumeratorZero_injective {A : Type} [CommRing A] [Algebra ℂ A]
    (g : A) (hg : IsRegular g) : Function.Injective (regularLogNumerator 0 g) := by
  intro u v h
  let e := exteriorPower.zeroEquiv A Ω[A⁄ℂ]
  have hv : g • u = g • v := congrArg Subtype.val h
  apply e.injective
  exact hg.left (by simpa only [map_smul,smul_eq_mul] using congrArg e hv)

private theorem regularNumeratorZero_surjective_of_unit {A : Type} [CommRing A] [Algebra ℂ A]
    (g : A) (hg : IsUnit g) : Function.Surjective (regularLogNumerator 0 g) := by
  obtain ⟨u,rfl⟩ := hg
  intro w
  refine ⟨(↑u⁻¹ : A) • w.val,Subtype.ext ?_⟩
  change (u : A) • ((↑u⁻¹ : A) • w.val) = w.val
  rw [smul_smul,Units.mul_inv,one_smul]

variable {Y : Over complexBase} [Smooth Y.hom] {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  {E : Y.left.IdealSheafData}

private abbrev I := i.ker
private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule (I i).subschemeι)

private def logChart (U : CartierResidueChart Y i E) : AffineLogDifferentialChart Y (I i) := by
  let V := U.additional
  let : Module.Free Γ(Y.left,V.U.1) Ω[Γ(Y.left,V.U.1)⁄ℂ] := V.free
  let : Module.Finite Γ(Y.left,V.U.1) Ω[Γ(Y.left,V.U.1)⁄ℂ] := V.finite
  exact affineLogChart_of_freeDifferentials Y (I i) V.U V.g V.g_regular V.g_principal

private theorem chartNumeratorSurjective (U : CartierResidueChart Y i E) :
    Function.Surjective (regularLogNumerator 0 (logChart i U).t) := by
  cases U with
  | inl U =>
      let : Fintype U.ι := U.finiteIndex
      exact regularLogNumerator_degreeZero_surjective U.c.frame U.c.normalIndex U.c.g U.c.normalDerivative
  | inr U =>
      have hg : IsUnit U.val.g := Ideal.span_singleton_eq_top.mp
        (U.val.g_principal.symm.trans (closedImmersion_ideal_eq_top_of_empty_preimage i U.val.U U.property))
      exact regularNumeratorZero_surjective_of_unit U.val.g hg

theorem regularToSmoothCartierLogModule_zero_isIso (h : H i)
    (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E)))) :
    IsIso (regularToCartierLogModule Y (I i).subschemeι 0 h) := by
  have hAff : Opens.IsBasis (Set.range (fun V : AffineLogDifferentialChart Y (I i) => V.U.1)) := by
    apply affineLogDifferentialChart_isBasis Y (I i)
    intro x
    obtain ⟨_,⟨U,rfl⟩,hx,_⟩ := (Opens.isBasis_iff_nbhd.mp hB)
      (show x ∈ (⊤ : Y.left.Opens) by trivial)
    let V := U.additional
    exact ⟨V.U,hx,V.g,V.g_regular,V.g_principal⟩
  let f := cartierRegularNumeratorInclusion (Z := Y) (I := I i) h hAff 0
  rw [← cartierRegularNumeratorInclusion_eq_intrinsic (Z := Y) (I := I i) h hAff 0]
  change IsIso f
  apply Scheme.ModuleBasisIso.BundleCycles.schemeModule_isIso_of_basis f hB
  rintro _ ⟨U,rfl⟩
  let V := logChart i U
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)
  let e := (adj.unit.app (exteriorModulePresheaf Y 0)).app (op V.U.1)
  let m := f.val.app (op V.U.1)
  let S := (exteriorModulePresheaf Y 0).obj (op V.U.1)
  have he : Function.Bijective e := ordinaryFrame_bijective V 0
  have hm : (fun a : S => m (e a)) = fun a : S => V.sections h 0 (regularLogNumerator 0 V.t a) :=
    funext (cartierRegularNumeratorInclusion_unit h hAff 0 V)
  have hNum : Function.Bijective (regularLogNumerator 0 V.t) :=
    ⟨regularNumeratorZero_injective V.t V.regular,chartNumeratorSurjective i U⟩
  have hMe : Function.Bijective (fun a : S => m (e a)) :=
    hm.symm ▸ (V.sections h 0).bijective.comp hNum
  exact ⟨fun u v huv => by
    obtain ⟨a,rfl⟩ := he.surjective u
    obtain ⟨b,rfl⟩ := he.surjective v
    exact congrArg e (hMe.injective huv), fun v => by
      obtain ⟨a,ha⟩ := hMe.surjective v
      exact ⟨e a,ha⟩⟩

#print axioms regularToSmoothCartierLogModule_zero_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
