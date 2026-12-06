import MumfordUpstream.AffineFlatModuleSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.ModuleSectionIdentity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.ScalarBaseChange
import OAI.AlgebraicGeometry.SheafCohomology.Projective.ModuleRestrictPushforward
import OAI.AlgebraicGeometry.Divisors.LineBundles.LineBundle.MorphismCoordinate

/-! The affine coefficient module agrees with literal sections of the
restricted direct image. -/

namespace MumfordUpstream.AffineFlatModuleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open Coefficient.GlobalSectionsFunctor Global.ModuleSectionIdentity Global.ScalarBaseChange

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

def coefficientGlobalSectionsPushforwardIso {X S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) :
    (coefficientGlobalSectionsFunctor f.appTop.hom).obj M ≃ₗ[Γ(S,⊤)]
      Γ((Scheme.Modules.pushforward f).obj M,⊤) := by
  let F := (ModuleCat.restrictScalars f.appTop.hom).obj (ModuleCat.of Γ(X,⊤) Γ(M,⊤))
  let H : f ⁻¹ᵁ (⊤ : S.Opens) = ⊤ := by simp
  let e₀ := M.presheaf.mapIso (eqToIso H).op
  let e : F ≃ₗ[Γ(S,⊤)] Γ((Scheme.Modules.pushforward f).obj M,⊤) := by
    refine { __ := e₀.addCommGroupIsoToAddEquiv, map_smul' := ?_ }
    intro r x
    let x₀ : Γ(M,⊤) := x
    let k := homOfLE (show f ⁻¹ᵁ (⊤ : S.Opens) ≤ (⊤ : X.Opens) from le_top)
    have he : e₀.hom = M.presheaf.map k.op := by
      change M.presheaf.map (eqToHom H).op = _
      congr 1
    change e₀.hom ((f.appTop r) • x₀) = (f.app ⊤ r) • e₀.hom x₀
    rw [he]
    rw [Scheme.Modules.map_smul]
    have hs := globalFunction_pullback_restrict f r (⊤ : S.Opens)
    have hId : (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : S.Opens)) :=
      Subsingleton.elim _ _
    rw [hId, S.presheaf.map_id] at hs
    exact congrArg (fun a : Γ(X,f ⁻¹ᵁ (⊤ : S.Opens)) => a • M.presheaf.map k.op x₀) hs
  exact (coefficientGlobalSectionsNativeIso f.appTop.hom M).trans e

def coefficientGlobalSectionsOpenPushforwardIso {X S : Scheme.{0}} (f : X ⟶ S)
    (M : X.Modules) (V : S.Opens) :
    (coefficientGlobalSectionsFunctor (f ∣_ V).appTop.hom).obj (M.restrict (f ⁻¹ᵁ V).ι)
      ≃ₗ[Γ(V.toScheme,⊤)] Γ(((Scheme.Modules.pushforward f).obj M).restrict V.ι,⊤) := by
  let e := ModuleRestrictPushforward.Scheme.Modules.restrictPushforwardIsoOfIsPullbackApp
    f (f ∣_ V) (f ⁻¹ᵁ V).ι V.ι (isPullback_morphismRestrict f V) M
  let g := OAI.AlgebraicGeometry.Divisors.LineBundles.LineBundle.MorphismCoordinate.Cycles.moduleSectionLinearMap e.inv ⊤
  have hb : Function.Bijective g := by
    constructor
    · intro z w hw
      have h (x : Γ((Scheme.Modules.pushforward (f ∣_ V)).obj (M.restrict (f ⁻¹ᵁ V).ι), ⊤)) :
          e.hom.app ⊤ (e.inv.app ⊤ x) = x :=
        congrArg (fun a => a.app ⊤ x) e.inv_hom_id
      exact (h z).symm.trans ((congrArg (e.hom.app ⊤) hw).trans (h w))
    · intro z
      exact ⟨e.hom.app ⊤ z, congrArg (fun a => a.app ⊤ z) e.hom_inv_id⟩
  let h := LinearEquiv.ofBijective g hb
  exact (coefficientGlobalSectionsPushforwardIso (f ∣_ V) (M.restrict (f ⁻¹ᵁ V).ι)).trans h

#print axioms coefficientGlobalSectionsOpenPushforwardIso

end
end MumfordUpstream.AffineFlatModuleCohomology
