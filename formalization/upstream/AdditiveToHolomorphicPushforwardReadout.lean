import MumfordUpstream.AdditiveHolomorphicCochainPullback
import MumfordUpstream.PositiveCochainDerivedDirectImage

/-! Extending nonnegative cochains to integer degrees preserves the
individual component of a morphism into holomorphic direct image. -/

namespace MumfordUpstream.AdditiveHolomorphicBettiReadout

open CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.PositiveCochainDerivedDirectImage
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

private abbrev B := AddCommGrpCat.{0}
private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev P {S W : TopCat.{0}} (f : S ⟶ W) := TopCat.Sheaf.pushforward B f

local instance additiveHolomorphicReadoutDirectZero {S W : TopCat.{0}} (f : S ⟶ W) :
    (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance additiveHolomorphicReadoutUnderlyingZero (S : TopCat.{0}) :
    (complexSheafUnderlying S).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance additiveHolomorphicReadoutDirectAdditive {S W : TopCat.{0}} (f : S ⟶ W) :
    (P f).Additive := ⟨by intros; rfl⟩
local instance additiveHolomorphicReadoutUnderlyingAdditive (S : TopCat.{0}) :
    (complexSheafUnderlying S).Additive := complexSheafUnderlying_additive S

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ∞ X]

private abbrev F := complexSheafUnderlying X
private abbrev H := Holomorphic.SheafComplex.sheafComplex V X
private abbrev Q := ((F (X := X)).mapHomologicalComplex (.up ℕ)).obj (H (X := X) V)
private abbrev R := ((P f).mapHomologicalComplex (.up ℕ)).obj (Q (X := X) V)

variable {K : CochainComplex (Y.Sheaf B) ℕ} (m : K ⟶ R f V)

def additiveToHolomorphicPushforward :
    positiveComplex K ⟶ ((P f).mapCochainComplexPlus).obj (additiveHolomorphicPlus X V) :=
  ⟨extendMap m E ≫ (Complex.Extension.mapExtendIso (P f) E (Q V)).inv ≫
    ((P f).mapHomologicalComplex (.up ℤ)).map (Complex.Extension.mapExtendIso F E (H V)).inv⟩

theorem additiveToHolomorphicPushforward_f_read (q : ℕ) :
    (K.extendXIso E (show E.f q = (q : ℤ) by simp [E])).inv ≫
      (additiveToHolomorphicPushforward f V m).hom.f (q : ℤ) ≫
      (P f).map (additiveHolomorphicDegreeRead (M := (X : Type)) (E := V) q).hom =
      m.f q := by
  let z : E.f q = (q : ℤ) := by simp [E]
  let eK := K.extendXIso E z
  let eR := (R f V).extendXIso E z
  let eQ := (Q (X := X) V).extendXIso E z
  let eH := (H (X := X) V).extendXIso E z
  let a := Complex.Extension.mapExtendIso (P f) E (Q V)
  let b := Complex.Extension.mapExtendIso (F (X := X)) E (H V)
  have ha : a.hom.f (q : ℤ) ≫ eR.hom = (P f).map eQ.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f (P f) E (Q V) z
  have hb : b.hom.f (q : ℤ) ≫ eQ.hom = F.map eH.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f F E (H V) z
  have ha' : a.inv.f (q : ℤ) ≫ (P f).map eQ.hom = eR.hom := by
    rw [← ha,← Category.assoc]
    exact (congrArg (· ≫ eR.hom) (congrArg (fun u => u.f (q : ℤ)) a.inv_hom_id)).trans (Category.id_comp _)
  have hb' : b.inv.f (q : ℤ) ≫ F.map eH.hom = eQ.hom := by
    rw [← hb,← Category.assoc]
    exact (congrArg (· ≫ eQ.hom) (congrArg (fun u => u.f (q : ℤ)) b.inv_hom_id)).trans (Category.id_comp _)
  change eK.inv ≫ (extendMap m E ≫ a.inv ≫ ((P f).mapHomologicalComplex (.up ℤ)).map b.inv).f (q : ℤ) ≫
    (P f).map (F.map eH.hom) = _
  rw [comp_f,comp_f,extendMap_f m E z,Functor.mapHomologicalComplex_map_f]
  simp only [Category.assoc]
  rw [← (P f).map_comp,hb',ha',Iso.inv_hom_id,Category.comp_id,← Category.assoc,eK.inv_hom_id,Category.id_comp]

#print axioms additiveToHolomorphicPushforward_f_read

end
end MumfordUpstream.AdditiveHolomorphicBettiReadout
