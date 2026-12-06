import MumfordUpstream.AdditiveToHolomorphicPushforwardReadout

/-! The extension isomorphism for an ordinary closed direct image,
read in any nonnegative degree. -/

namespace MumfordUpstream.AdditiveHolomorphicBettiReadout

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev B := AddCommGrpCat.{0}
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
local instance holomorphicDirectZero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance holomorphicUnderlyingZero (X : TopCat.{0}) :
    (complexSheafUnderlying X).PreservesZeroMorphisms := ⟨by intros; rfl⟩

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ∞ X]

private abbrev F := complexSheafUnderlying X
private abbrev H := Holomorphic.SheafComplex.sheafComplex V X
private abbrev Q := ((F (X := X)).mapHomologicalComplex (.up ℕ)).obj (H (X := X) V)
private abbrev R := ((P f).mapHomologicalComplex (.up ℕ)).obj (Q (X := X) V)
private abbrev L := additiveHolomorphicPlus X V

def additiveHolomorphicPushforwardPlusIso :
    positiveComplex (R f V) ≅ (P f).mapCochainComplexPlus.obj (L V) :=
  (CochainComplex.Plus.fullyFaithfulι (Y.Sheaf B)).preimageIso
    ((Complex.Extension.mapExtendIso (P f) E (Q V)).symm ≪≫
      ((P f).mapHomologicalComplex (.up ℤ)).mapIso (Complex.Extension.mapExtendIso F E (H V)).symm)

private theorem additiveHolomorphicPushforwardPlusIso_hom :
    (additiveHolomorphicPushforwardPlusIso f V).hom = additiveToHolomorphicPushforward f V (𝟙 (R f V)) := by
  let I := CochainComplex.Plus.ι (Y.Sheaf B)
  let j := CochainComplex.Plus.fullyFaithfulι (Y.Sheaf B)
  let K := positiveComplex (R f V)
  let M := (P f).mapCochainComplexPlus.obj (L V)
  let v : K.obj ⟶ M.obj := (Complex.Extension.mapExtendIso (P f) E (Q V)).inv ≫
    ((P f).mapHomologicalComplex (.up ℤ)).map (Complex.Extension.mapExtendIso F E (H V)).inv
  apply I.map_injective
  change I.map (j.preimage (X := K) (Y := M) v) = extendMap (𝟙 (R f V)) E ≫ v
  rw [j.map_preimage,extendMap_id,Category.id_comp]

theorem additiveHolomorphicPushforwardPlusIso_hom_f_read (q : ℕ) :
    ((R f V).extendXIso E (show E.f q = (q : ℤ) by simp [E])).inv ≫
      (additiveHolomorphicPushforwardPlusIso f V).hom.hom.f (q : ℤ) ≫
      (P f).map (additiveHolomorphicDegreeRead (M := (X : Type)) (E := V) q).hom =
      𝟙 ((R f V).X q) := by
  rw [additiveHolomorphicPushforwardPlusIso_hom]
  exact additiveToHolomorphicPushforward_f_read f V (𝟙 (R f V)) q

#print axioms additiveHolomorphicPushforwardPlusIso_hom_f_read

end
end MumfordUpstream.AdditiveHolomorphicBettiReadout
