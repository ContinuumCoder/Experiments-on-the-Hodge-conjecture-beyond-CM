import MumfordUpstream.InvariantOpenRelativeBettiDeck

/-! # The actual supported injective pullback for a fixed open complement is invertible in the derived category -/

namespace MumfordUpstream.InvariantOpenSupportQuasiIso

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.InvariantOpenRelativeBettiDeck
open MumfordUpstream.SingularResolutionDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-- A geometric supported injective pullback for a preserved open remains
a quasi-isomorphism under the canonical equality of its complements. -/
theorem invariantOpenSupportedInjectiveDeck_quasiIso {X : TopCat.{0}}
    (e : X ≅ X) (O : Opens X) (h : (Opens.map e.hom).obj O = O) :
    QuasiIso (invariantOpenSupportedInjectiveDeck e O h).hom := by
  let F := TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.hom
  let : F.Additive := ⟨by intros; rfl⟩
  let K (U : Opens X) : CochainComplex.Plus (X.Sheaf AddCommGrpCat.{0}) :=
    ⟨supportedInjectiveComplex X U, ⟨0, inferInstance⟩⟩
  let f := supportedInjectiveDeckPullback e O
  let g := F.mapCochainComplexPlus.map (eqToHom (congrArg K h))
  let : QuasiIso f.hom := supportedInjectiveDeckPullback_quasiIso e O
  let : IsIso g.hom := by
    change IsIso ((CochainComplex.Plus.ι _).map g)
    infer_instance
  change QuasiIso (f.hom ≫ g.hom)
  exact quasiIso_comp f.hom g.hom

#print axioms invariantOpenSupportedInjectiveDeck_quasiIso

end

end MumfordUpstream.InvariantOpenSupportQuasiIso
