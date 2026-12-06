import MumfordUpstream.AdditiveHolomorphicBettiReadout
import MumfordUpstream.TopologicalCochainPushforward
import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionMapExtension

/-! The original holomorphic pullback gives a map of the additive
bounded-below complexes through the actual topological direct image. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.TopologicalCochainPushforward
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev I := ComplexShape.embeddingUpIntGE 0
private abbrev T (M : Type) [TopologicalSpace M] := TopCat.of M
private abbrev U (X : TopCat.{0}) := sheafCompose (Opens.grothendieckTopology X) (forget₂ C B)
private abbrev pc {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward C f
private abbrev pa {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f

local instance additiveHolomorphicModuleDirectZero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (pc f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance additiveHolomorphicGroupDirectZero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (pa f).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance additiveHolomorphicUnderlyingZero (X : TopCat.{0}) :
    (U X).PreservesZeroMorphisms := ⟨by intros; rfl⟩

private abbrev pcN {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pc f).PreservesZeroMorphisms := additiveHolomorphicModuleDirectZero f
  (pc f).mapHomologicalComplex (.up ℕ)
private abbrev paN {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pa f).PreservesZeroMorphisms := additiveHolomorphicGroupDirectZero f
  (pa f).mapHomologicalComplex (.up ℕ)
private abbrev paZ {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pa f).PreservesZeroMorphisms := additiveHolomorphicGroupDirectZero f
  (pa f).mapHomologicalComplex (.up ℤ)
private abbrev paPlus {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  letI : (pa f).PreservesZeroMorphisms := additiveHolomorphicGroupDirectZero f
  (pa f).mapCochainComplexPlus
private abbrev forgetN (X : TopCat.{0}) :=
  letI : (U X).PreservesZeroMorphisms := additiveHolomorphicUnderlyingZero X
  (U X).mapHomologicalComplex (.up ℕ)

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

private abbrev g := holomorphicTopHom f hf
private abbrev K := Holomorphic.SheafComplex.sheafComplex E M
private abbrev L := Holomorphic.SheafComplex.sheafComplex F N

private def holomorphicAdditiveNatDirectMap :
    (forgetN (T N)).obj (L (F := F) (N := N)) ⟶
      (paN (g f hf)).obj ((forgetN (T M)).obj (K (E := E) (M := M))) :=
  (forgetN (T N)).map (holomorphicSheafDirectPullback f hf) ≫
    (underlyingPushforwardCochain (g f hf) (K (E := E) (M := M))).hom

private def holomorphicAdditiveDirectExtend :
    ((paN (g f hf)).obj ((forgetN (T M)).obj (K (E := E) (M := M)))).extend I ≅
      (paZ (g f hf)).obj (additiveHolomorphicPlus (T M) E).obj := by
  let P := pa (g f hf)
  let U₀ := U (T M)
  let K₀ := K (E := E) (M := M)
  letI : P.Additive := ⟨by intros; rfl⟩
  letI : U₀.Additive := ⟨by intros; rfl⟩
  letI : P.PreservesZeroMorphisms := additiveHolomorphicGroupDirectZero (g f hf)
  letI : U₀.PreservesZeroMorphisms := additiveHolomorphicUnderlyingZero (T M)
  exact (Complex.Extension.mapExtendIso P I ((forgetN (T M)).obj K₀)).symm ≪≫
    (P.mapHomologicalComplex (.up ℤ)).mapIso (Complex.Extension.mapExtendIso U₀ I K₀).symm

private def holomorphicAdditiveSourceExtend :
    (additiveHolomorphicPlus (T N) F).obj ≅
      ((forgetN (T N)).obj (L (F := F) (N := N))).extend I := by
  let U₀ := U (T N)
  letI : U₀.Additive := ⟨by intros; rfl⟩
  letI : U₀.PreservesZeroMorphisms := additiveHolomorphicUnderlyingZero (T N)
  exact Complex.Extension.mapExtendIso U₀ I (L (F := F) (N := N))

def additiveHolomorphicDirectPullback :
    additiveHolomorphicPlus (T N) F ⟶ (paPlus (g f hf)).obj (additiveHolomorphicPlus (T M) E) :=
  (CochainComplex.Plus.fullyFaithfulι ((T N).Sheaf B)).preimage
    ((holomorphicAdditiveSourceExtend (F := F) (N := N)).hom ≫
      ((ComplexShape.embeddingUpIntGE 0).extendFunctor _).map (holomorphicAdditiveNatDirectMap f hf) ≫
      (holomorphicAdditiveDirectExtend f hf).hom)

def additiveHolomorphicDegreeRead (q : ℕ) :
    (additiveHolomorphicPlus (T M) E).obj.X (q : ℤ) ≅
      (U (T M)).obj ((K (E := E) (M := M)).X q) :=
  (U (T M)).mapIso ((K (E := E) (M := M)).extendXIso I (show I.f q = (q : ℤ) by simp [I]))

theorem additiveHolomorphicDirectPullback_f_read (q : ℕ) :
    (additiveHolomorphicDegreeRead (M := N) (E := F) q).inv ≫
      (additiveHolomorphicDirectPullback f hf).hom.f (q : ℤ) ≫
      (pa (g f hf)).map (additiveHolomorphicDegreeRead (M := M) (E := E) q).hom =
    (U (T N)).map ((holomorphicSheafDirectPullback f hf).f q) := by
  let P := pa (g f hf)
  let G := U (T M)
  let H := U (T N)
  let X := K (E := E) (M := M)
  let Y := L (F := F) (N := N)
  letI : P.Additive := ⟨by intros; rfl⟩
  letI : G.Additive := complexSheafUnderlying_additive _
  letI : H.Additive := complexSheafUnderlying_additive _
  letI : P.PreservesZeroMorphisms := additiveHolomorphicGroupDirectZero (g f hf)
  letI : G.PreservesZeroMorphisms := additiveHolomorphicUnderlyingZero (T M)
  letI : H.PreservesZeroMorphisms := additiveHolomorphicUnderlyingZero (T N)
  let X' := (G.mapHomologicalComplex (.up ℕ)).obj X
  let Y' := (H.mapHomologicalComplex (.up ℕ)).obj Y
  let Q := (P.mapHomologicalComplex (.up ℕ)).obj X'
  let z : I.f q = (q : ℤ) := by simp [I]
  let eX := X.extendXIso I z
  let eY := Y.extendXIso I z
  let eX' := X'.extendXIso I z
  let eY' := Y'.extendXIso I z
  let eQ := Q.extendXIso I z
  let s := Complex.Extension.mapExtendIso H I Y
  let u := Complex.Extension.mapExtendIso P I X'
  let v := Complex.Extension.mapExtendIso G I X
  let w := holomorphicAdditiveNatDirectMap f hf
  have hs : s.hom.f (q : ℤ) ≫ eY'.hom = H.map eY.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f H I Y z
  have hu : u.hom.f (q : ℤ) ≫ eQ.hom = P.map eX'.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f P I X' z
  have hv : v.hom.f (q : ℤ) ≫ eX'.hom = G.map eX.hom :=
    ResolutionMapExtension.Complex.mapExtendIso_hom_f G I X z
  have hu' : u.inv.f (q : ℤ) ≫ P.map eX'.hom = eQ.hom := by
    rw [← hu,← Category.assoc]
    exact (congrArg (· ≫ eQ.hom) (congrArg (fun m => m.f (q : ℤ)) u.inv_hom_id)).trans (Category.id_comp _)
  have hv' : v.inv.f (q : ℤ) ≫ G.map eX.hom = eX'.hom := by
    rw [← hv,← Category.assoc]
    exact (congrArg (· ≫ eX'.hom) (congrArg (fun m => m.f (q : ℤ)) v.inv_hom_id)).trans (Category.id_comp _)
  change H.map eY.inv ≫
    (s.hom ≫ extendMap w I ≫ u.inv ≫ (P.mapHomologicalComplex (.up ℤ)).map v.inv).f (q : ℤ) ≫
    P.map (G.map eX.hom) = _
  rw [comp_f,comp_f,comp_f,extendMap_f w I z,Functor.mapHomologicalComplex_map_f]
  simp only [Category.assoc]
  rw [← P.map_comp,hv',hu',Iso.inv_hom_id,Category.comp_id]
  change H.map eY.inv ≫ s.hom.f (q : ℤ) ≫ eY'.hom ≫ w.f q = _
  rw [← Category.assoc (s.hom.f (q : ℤ)) eY'.hom,hs,← H.map_comp_assoc,
    eY.inv_hom_id,H.map_id,Category.id_comp]
  rfl

#print axioms additiveHolomorphicDirectPullback
#print axioms additiveHolomorphicDirectPullback_f_read

end
end MumfordUpstream.NativeHolomorphicSheafPullback
