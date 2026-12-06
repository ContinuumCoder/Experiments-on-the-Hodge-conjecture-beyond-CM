import MumfordUpstream.CartierLogAdditionalDivisorSheaf

/-! On the open complement of the strict divisor the residue target is
zero and adding its equation does not change the logarithmic sheaf. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem closedPushforward_sections_subsingleton {Y D : Scheme.{0}} (i : D ⟶ Y)
    (N : D.Modules) (U : Y.Opens) (hU : i ⁻¹ᵁ U = ⊥) :
    Subsingleton (((Scheme.Modules.pushforward i).obj N).val.obj (op U)) := by
  let V := i ⁻¹ᵁ U
  change Subsingleton (N.val.obj (op V))
  let : Subsingleton Γ(D,V) := by
    change Subsingleton Γ(D,i ⁻¹ᵁ U)
    rw [hU]
    infer_instance
  exact Module.subsingleton Γ(D,V) (N.val.obj (op V))

theorem closedImmersion_ideal_eq_top_of_empty_preimage {Y D : Scheme.{0}} (i : D ⟶ Y)
    [IsClosedImmersion i] (U : Y.affineOpens) (hU : i ⁻¹ᵁ U.1 = ⊥) : i.ker.ideal U = ⊤ := by
  rw [Scheme.Hom.ker_apply]
  let : Subsingleton Γ(D,i ⁻¹ᵁ U.1) := hU.symm ▸ inferInstanceAs (Subsingleton Γ(D,⊥))
  have hOne : (1 : Γ(Y,U.1)) ∈ RingHom.ker (i.app U.1).hom := Subsingleton.elim _ _
  exact Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one

theorem logNumeratorAdditionalDivisor_bijective_of_isUnit {A : Type} [CommRing A] [Algebra ℂ A]
    (q : ℕ) (g t : A) (hg : IsUnit g) : Function.Bijective (logNumeratorAdditionalDivisor q g t) := by
  obtain ⟨u,rfl⟩ := hg
  constructor
  · intro w v hw
    apply Subtype.ext
    have h : (u : A) • w.val = (u : A) • v.val := congrArg Subtype.val hw
    have h' := congrArg ((u⁻¹ : Aˣ).val • ·) h
    simpa only [smul_smul, Units.inv_mul, one_smul] using h'
  · intro v
    let w := changeNumeratorEquation q ((u : A)*t) u⁻¹ v
    have hw : ((u⁻¹ : Aˣ) : A)*((u : A)*t) = t := by rw [← mul_assoc,Units.inv_mul,one_mul]
    have hm : w.val ∈ logNumeratorLattice (K := ℂ) q t :=
      Eq.mp (congrArg (fun s => w.val ∈ logNumeratorLattice (K := ℂ) q s) hw) w.property
    refine ⟨⟨w.val,hm⟩,Subtype.ext ?_⟩
    change (u : A) • ((u⁻¹ : Aˣ).val • v.val) = v.val
    rw [smul_smul,Units.mul_inv,one_smul]

#print axioms closedPushforward_sections_subsingleton
#print axioms closedImmersion_ideal_eq_top_of_empty_preimage
#print axioms logNumeratorAdditionalDivisor_bijective_of_isUnit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
