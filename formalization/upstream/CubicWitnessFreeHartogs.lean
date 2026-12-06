import MumfordUpstream.CubicWitnessFiniteHartogs
import MumfordUpstream.CubicProjectiveFreeSections

/-! Extension of framed modules from extension of regular functions,
applied to the two witness points. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Mumford.Cubic.Toric
open CubicProjectiveFreeSections
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev S := Spec (CommRingCat.of NewtonAmbientRing)
private abbrev U := witnessFiniteAffineEmbedding ⁻¹ᵁ witnessModelOutside
private abbrev freeOn (X : Scheme.{0}) (I : Type) :=
  SheafOfModules.free (R := X.ringCatSheaf) I

local instance witnessFreeHartogsBiproducts (X : Scheme.{0}) : HasFiniteBiproducts X.Modules :=
  Abelian.hasFiniteBiproducts

private theorem freeSectionCoordinates_restrict {X : Scheme.{0}} {I : Type} [Fintype I]
    {V W : X.Opens} (h : V ≤ W) (x : Γ(freeOn X I,W)) (i : I) :
    finiteFreeSectionsLinearEquiv X V I ((freeOn X I).val.map (homOfLE h).op x) i =
      X.presheaf.map (homOfLE h).op (finiteFreeSectionsLinearEquiv X W I x i) := by
  let M : I → X.Modules := fun _ => SheafOfModules.unit X.ringCatSheaf
  let p := CoproductMatrixComponents.finiteCoproductProjection M i
  have hV := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply (sectionEvaluation X V) M
    ((freeOn X I).val.map (homOfLE h).op x) i
  have hW := AdditiveCoproductMatrix.additiveCoproductIsoPi_hom_apply (sectionEvaluation X W) M x i
  change _ = (p.val.app (op V)) ((freeOn X I).val.map (homOfLE h).op x) at hV
  change _ = (p.val.app (op W)) x at hW
  exact hV.trans ((PresheafOfModules.naturality_apply p.val (homOfLE h).op x).trans
    (congrArg (X.presheaf.map (homOfLE h).op) hW.symm))

theorem framedModule_hartogs_of_functions {X : Scheme.{0}} (U : X.Opens) {M : X.Modules} {I : Type}
    [Fintype I] (e : M ≅ freeOn X I)
    (H : ∀ r : Γ(X,U), ∃! s : Γ(X,⊤), X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = r)
    (x : Γ(M,U)) : ∃! y : Γ(M,⊤), M.val.map (homOfLE (le_top : U ≤ ⊤)).op y = x := by
  let W := (⊤ : X.Opens)
  let h : U ≤ W := le_top
  let σ := (homOfLE h).op
  let c (V : X.Opens) : Γ(M,V) ≃ Γ((freeOn X I),V) :=
    ((SheafOfModules.evaluation X.ringCatSheaf (op V)).mapIso e).toLinearEquiv.toEquiv
  let f (V : X.Opens) : Γ(M,V) ≃ (I → Γ(X,V)) :=
    (c V).trans (finiteFreeSectionsLinearEquiv X V I).toEquiv
  have hf (y : Γ(M,W)) (i : I) : f U (M.val.map σ y) i = X.presheaf.map σ (f W y i) := by
    change finiteFreeSectionsLinearEquiv X U I (e.hom.val.app (op U) (M.val.map σ y)) i = _
    rw [PresheafOfModules.naturality_apply]
    exact freeSectionCoordinates_restrict h (e.hom.val.app (op W) y) i
  choose p hp hu using fun i : I => H (f U x i)
  let y := (f W).symm p
  have hy : f W y = p := (f W).apply_symm_apply p
  refine ⟨y, (f U).injective (funext (fun i => ?_)), ?_⟩
  · rw [hf, hy]
    exact hp i
  · intro z hz
    apply (f W).injective
    rw [hy]
    funext i
    apply hu i
    rw [← hf, hz]

/-- A finite frame on the affine witness chart extends through both
removed points. -/
theorem witnessFiniteAffine_framed_hartogs {M : S.Modules} {I : Type} [Fintype I]
    (e : M ≅ freeOn S I) (x : Γ(M,U)) :
    ∃! y : Γ(M,⊤), M.val.map (homOfLE (le_top : U ≤ ⊤)).op y = x :=
  framedModule_hartogs_of_functions U e witnessFiniteAffine_hartogs x

#print axioms framedModule_hartogs_of_functions
#print axioms witnessFiniteAffine_framed_hartogs

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
