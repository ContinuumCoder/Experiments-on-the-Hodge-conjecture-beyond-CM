import MumfordUpstream.CubicWitnessFreeHartogs
import MumfordUpstream.ModuleHartogsRestriction
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! A finite projective module on the affine cubic chart has the same
unique extension property as a finite free module. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic.Toric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev A := NewtonAmbientRing
private abbrev R := CommRingCat.of A
private abbrev X := Spec R
private abbrev U := witnessFiniteAffineEmbedding ⁻¹ᵁ witnessModelOutside
private abbrev sections {B : CommRingCat.{0}} (M : (Spec B).Modules) :=
  (moduleSpecΓFunctor (R := B)).obj M

theorem affineProjective_hartogs_of_functions {B : CommRingCat.{0}} (M : (Spec B).Modules)
    (U : (Spec B).Opens) [M.IsQuasicoherent] [Module.Finite B (sections M)] [Module.Projective B (sections M)]
    (H : ∀ r : Γ(Spec B,U), ∃! s : Γ(Spec B,⊤), (Spec B).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = r)
    (x : Γ(M,U)) :
    ∃! y : Γ(M,⊤), M.val.map (homOfLE (le_top : U ≤ ⊤)).op y = x := by
  obtain ⟨n, p₀, hp₀⟩ := Module.Finite.exists_fin' B (sections M)
  let p := p₀.comp (Finsupp.linearEquivFunOnFinite B B (Fin n)).toLinearMap
  have hp : Function.Surjective p :=
    hp₀.comp (Finsupp.linearEquivFunOnFinite B B (Fin n)).surjective
  obtain ⟨i, hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let W := ModuleCat.of B ((Fin n) →₀ B)
  let T := tilde.functor B
  let e : T.obj (sections M) ≅ M := asIso M.fromTildeΓ
  let F := T.obj W
  let u : sections M ⟶ W := ConcreteCategory.ofHom (C := ModuleCat B) (X := sections M) (Y := W) i
  let v : W ⟶ sections M := ConcreteCategory.ofHom (C := ModuleCat B) (X := W) (Y := sections M) p
  let I : M ⟶ F := e.inv ≫ T.map u
  let P : F ⟶ M := T.map v ≫ e.hom
  have hIP : I ≫ P = 𝟙 M := by
    have hi' : u ≫ v = 𝟙 (sections M) := by
      apply ModuleCat.hom_ext
      change p.comp i = LinearMap.id
      exact hi
    change e.inv ≫ T.map u ≫ T.map v ≫ e.hom = 𝟙 M
    rw [← Functor.map_comp_assoc,hi',T.map_id,Category.id_comp,e.inv_hom_id]
  obtain ⟨z,hz,hu⟩ := framedModule_hartogs_of_functions U
    (tildeFinsupp (R := B) (Fin n)) H (I.val.app (op U) x)
  let z' := P.val.app (op ⊤) z
  have hLeft (W : (Spec B).Opens) (w : Γ(M,W)) : P.val.app (op W) (I.val.app (op W) w) = w :=
    congrArg (fun k : M ⟶ M => k.val.app (op W) w) hIP
  refine ⟨z',?_,?_⟩
  · have h := PresheafOfModules.naturality_apply P.val (homOfLE (le_top : U ≤ ⊤)).op z
    exact h.symm.trans ((congrArg (P.val.app (op U)) hz).trans (hLeft U x))
  · intro w hw
    have hz' := PresheafOfModules.naturality_apply I.val (homOfLE (le_top : U ≤ ⊤)).op w
    have hw' : I.val.app (op ⊤) w = z := hu _ (hz'.symm.trans (congrArg (I.val.app (op U)) hw))
    exact (hLeft ⊤ w).symm.trans (congrArg (P.val.app (op ⊤)) hw')

theorem witnessFiniteAffine_projective_hartogs (M : X.Modules) [M.IsQuasicoherent]
    [Module.Finite A (sections M)] [Module.Projective A (sections M)] (x : Γ(M,U)) :
    ∃! y : Γ(M,⊤), M.val.map (homOfLE (le_top : U ≤ ⊤)).op y = x :=
  affineProjective_hartogs_of_functions M U witnessFiniteAffine_hartogs x

theorem witnessFiniteAffine_projective_restrictUnit_isIso (M : X.Modules)
    [M.IsQuasicoherent] [IsLocallyNoetherian X]
    [Module.Finite A (sections M)] [Module.Flat A (sections M)] :
    IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app M) := by
  let : Module.FinitePresentation A (sections M) := Module.finitePresentation_of_finite A (sections M)
  let : Module.Projective A (sections M) := Module.Flat.projective_of_finitePresentation
  let : (M.restrict U.ι).IsQuasicoherent := inferInstance
  exact moduleRestrictionUnit_isIso_of_affine_hartogs U M (witnessFiniteAffine_projective_hartogs M)

#print axioms affineProjective_hartogs_of_functions
#print axioms witnessFiniteAffine_projective_restrictUnit_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
