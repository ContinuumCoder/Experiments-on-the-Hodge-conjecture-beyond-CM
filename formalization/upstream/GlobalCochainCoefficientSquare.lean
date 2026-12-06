import MumfordUpstream.MapExtendHomologyCompatibility
import MumfordUpstream.CochainExtensionComposition

/-! Coefficient restriction and global evaluation give the same
cochain square before and after extension to integer degrees. -/

namespace MumfordUpstream.GlobalCochainCoefficientSquare

open CategoryTheory HomologicalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open MumfordUpstream.MapExtendHomologyCompatibility

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {C T E B : Type*} [Category C] [Category T] [Category E] [Category B]
  [Abelian C] [Abelian T] [Abelian E] [Abelian B]
  (P : C ⥤ E) (V : E ⥤ B) (F : C ⥤ T) (Q : T ⥤ B)
  [P.Additive] [V.Additive] [F.Additive] [Q.Additive]
  (η : P ⋙ V ≅ F ⋙ Q)

private abbrev N := ComplexShape.up ℕ
private abbrev Z := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingUpNat

theorem globalCochainCoefficientSquare (K : CochainComplex C ℕ) :
    ((NatIso.mapHomologicalComplex η Z).app (K.extend e)).hom ≫
        (Q.mapHomologicalComplex Z).map (mapExtendCanonicalIso F K e).hom ≫
        (mapExtendCanonicalIso Q ((F.mapHomologicalComplex N).obj K) e).hom =
      (V.mapHomologicalComplex Z).map (mapExtendCanonicalIso P K e).hom ≫
        (mapExtendCanonicalIso V ((P.mapHomologicalComplex N).obj K) e).hom ≫
        extendMap ((NatIso.mapHomologicalComplex η N).hom.app K) e := by
  let a := ((NatIso.mapHomologicalComplex η Z).app (K.extend e)).hom
  let v := (mapExtendCanonicalIso V ((P.mapHomologicalComplex N).obj K) e).hom
  let q := (mapExtendCanonicalIso Q ((F.mapHomologicalComplex N).obj K) e).hom
  let T := (Q.mapHomologicalComplex Z).map (mapExtendCanonicalIso F K e).hom
  let S := (V.mapHomologicalComplex Z).map (mapExtendCanonicalIso P K e).hom
  let b := extendMap ((NatIso.mapHomologicalComplex η N).hom.app K) e
  have h₁ : T ≫ q = (mapExtendCanonicalIso (F ⋙ Q) K e).hom :=
    mapExtendCanonicalIso_composition F K e Q
  have h₂ : S ≫ v = (mapExtendCanonicalIso (P ⋙ V) K e).hom :=
    mapExtendCanonicalIso_composition P K e V
  have hn : a ≫ (mapExtendCanonicalIso (F ⋙ Q) K e).hom =
      (mapExtendCanonicalIso (P ⋙ V) K e).hom ≫ b :=
    mapExtendCanonicalIso_natTrans (P ⋙ V) K e η.hom
  calc
    _ = a ≫ (mapExtendCanonicalIso (F ⋙ Q) K e).hom := congrArg (a ≫ ·) h₁
    _ = (mapExtendCanonicalIso (P ⋙ V) K e).hom ≫ b := hn
    _ = (S ≫ v) ≫ b := congrArg (· ≫ b) h₂.symm
    _ = _ := Category.assoc _ _ _

#print axioms globalCochainCoefficientSquare

omit P V F Q η in
theorem cochainExtendForgetHomologyInv (V₀ : E ⥤ B)
    [V₀.Additive] [Limits.PreservesFiniteLimits V₀] [Limits.PreservesFiniteColimits V₀]
    (K : CochainComplex E ℕ) (n : ℕ) :
    let h : e.f n = (n : ℤ) := rfl
    let T₀ := (V₀.mapHomologicalComplex N).obj K
    V₀.map (K.extendHomologyIso e h).inv ≫ (((K.extend e).sc (n : ℤ)).mapHomologyIso V₀).inv =
      ((K.sc n).mapHomologyIso V₀).inv ≫ (T₀.extendHomologyIso e h).inv ≫
        homologyMap (mapExtendCanonicalIso V₀ K e).inv (n : ℤ) := by
  intro h T₀
  let u := homologyMapIso (mapExtendCanonicalIso V₀ K e) (n : ℤ)
  let v := T₀.extendHomologyIso e h
  let w := ((K.sc n).mapHomologyIso V₀)
  let p := (((K.extend e).sc (n : ℤ)).mapHomologyIso V₀)
  let q := V₀.mapIso (K.extendHomologyIso e h)
  have hz : (u ≪≫ v ≪≫ w).hom = (p ≪≫ q).hom := mapExtend_homology V₀ K e h
  have hr : (u ≪≫ v ≪≫ w).inv = (p ≪≫ q).inv := congrArg Iso.inv (Iso.ext hz)
  exact hr.symm.trans (Category.assoc _ _ _)

#print axioms cochainExtendForgetHomologyInv

end
end MumfordUpstream.GlobalCochainCoefficientSquare
