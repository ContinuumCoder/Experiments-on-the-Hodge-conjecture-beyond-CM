import MumfordUpstream.RelativeOpenPullbackCast

/-! # Deck comparisons for a geometrically invariant open complement -/

namespace MumfordUpstream.InvariantOpenCohomologyDeck

open CategoryTheory TopologicalSpace HomologicalComplex
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedSingularSheafDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}

variable {X : TopCat.{0}} (e : X ≅ X) (O : Opens X) (n : ℕ)

private abbrev O' := (Opens.map e.hom).obj O
private abbrev F := TopCat.Sheaf.pushforward C e.hom
private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
private abbrev G := rationalSheafForget X
private abbrev L := fun U : Opens X => relativeOpenCohomologySheaf X U n
private abbrev S := fun U : Opens X => (supportedSingularComplex X U).homology (n : ℤ)

/-- The geometric pullback on the actual relative cohomology sheaf for a preserved complement. -/
def invariantOpenRelativeSheafDeck (h : O' e O = O) : L n O ⟶ (F e).obj (L n O) :=
  relativeOpenSheafPullback e.hom O n ≫ (F e).map (eqToHom (congrArg (L n) h))

/-- The actual supported complex uses the same inverse-image normalization. -/
def invariantOpenSupportedCohomologyDeck (h : O' e O = O) : S n O ⟶ (P e).obj (S n O) :=
  supportedCohomologyDeck O n e ≫ (P e).map (eqToHom (congrArg (S n) h))

variable [T2Space X] (hX : ∀ U : Opens X, ParacompactSpace U)

private abbrev s (V : Opens X) := (relativeBettiToSupportedCohomologySheafIso X hX V n).hom

private theorem relativeBettiToSupportedCohomologySheafIso_eqToHom {V W : Opens X}
    (h : V = W) :
    s n hX V ≫ eqToHom (congrArg (S n) h) =
      (G (X := X)).map (eqToHom (congrArg (L n) h)) ≫ s n hX W := by
  subst W
  let G₀ := G (X := X)
  change s n hX V ≫ 𝟙 (S n V) = G₀.map (𝟙 (L n V)) ≫ s n hX V
  rw [G₀.map_id, Category.id_comp, Category.comp_id]

/-- The relative Betti and supported singular sheaf comparisons intertwine
the geometric action with the original open complement held fixed. -/
theorem invariantOpenSupportedCohomologyDeck_square (h : O' e O = O) :
    s n hX O ≫ invariantOpenSupportedCohomologyDeck e O n h =
      (G (X := X)).map (invariantOpenRelativeSheafDeck e O n h) ≫ (P e).map (s n hX O) := by
  let H := G (X := X)
  let g := relativeOpenSheafPullback e.hom O n
  let c := eqToHom (congrArg (L n) h)
  let d := eqToHom (congrArg (S n) h)
  let t := supportedCohomologyDeck O n e
  have h₁ : s n hX O ≫ t = H.map g ≫ (P e).map (s n hX (O' e O)) :=
    relativeBettiToSupportedCohomologySheafIso_pullback O n e hX hX
  have h₂ : s n hX (O' e O) ≫ d = H.map c ≫ s n hX O :=
    relativeBettiToSupportedCohomologySheafIso_eqToHom n hX h
  have h₃ : H.map (g ≫ (F e).map c) = H.map g ≫ (P e).map (H.map c) :=
    (H.map_comp _ _).trans (by rfl)
  change s n hX O ≫ (t ≫ (P e).map d) = H.map (g ≫ (F e).map c) ≫ (P e).map (s n hX O)
  calc
    _ = (s n hX O ≫ t) ≫ (P e).map d := (Category.assoc _ _ _).symm
    _ = H.map g ≫ (P e).map (s n hX (O' e O) ≫ d) := by
      rw [h₁, (P e).map_comp, Category.assoc]
    _ = _ := by rw [h₂, (P e).map_comp, h₃, Category.assoc]

#print axioms invariantOpenSupportedCohomologyDeck_square

end

end MumfordUpstream.InvariantOpenCohomologyDeck
