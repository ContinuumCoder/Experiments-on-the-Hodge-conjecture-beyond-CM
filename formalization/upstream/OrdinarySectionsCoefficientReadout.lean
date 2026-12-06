import MumfordUpstream.GlobalCochainCoefficientSquare

/-! The ordinary cochain readout commutes with coefficient change on
the extended global-sections complex. -/

namespace MumfordUpstream.OrdinarySectionsCoefficientReadout

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open MumfordUpstream.GlobalCochainCoefficientSquare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev e := ComplexShape.embeddingUpNat
private abbrev N := ComplexShape.up ℕ
private abbrev Z := ComplexShape.up ℤ

theorem ordinarySectionsCoefficientReadout {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (V : C ⥤ D) [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    {J : CochainComplex C ℕ} {L : CochainComplex C ℤ} {S : CochainComplex D ℤ}
    (ι : L ≅ J.extend e) (q : S ≅ (((V.mapHomologicalComplex N).obj J).extend e))
    (m : (V.mapHomologicalComplex Z).obj L ⟶ S)
    (h : m ≫ q.hom = (V.mapHomologicalComplex Z).map ι.hom ≫ (mapExtendCanonicalIso V J e).hom)
    (n : ℕ) :
    V.map ((J.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫ homologyMap ι.inv (n : ℤ)) ≫
        ((L.sc (n : ℤ)).mapHomologyIso V).inv ≫ homologyMap m (n : ℤ) =
      ((J.sc n).mapHomologyIso V).inv ≫
        (((V.mapHomologicalComplex N).obj J).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
        homologyMap q.inv (n : ℤ) := by
  let d := V.mapHomologicalComplex Z
  let H := homologyFunctor D Z (n : ℤ)
  let k := mapExtendCanonicalIso V J e
  let a := (L.sc (n : ℤ)).mapHomologyIso V
  let b := ((J.extend e).sc (n : ℤ)).mapHomologyIso V
  let p := J.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  have h₁ : V.map (homologyMap ι.inv (n : ℤ)) ≫ a.inv =
      b.inv ≫ homologyMap (d.map ι.inv) (n : ℤ) := by
    have hh : homologyMap (d.map ι.inv) (n : ℤ) ≫ a.hom =
        b.hom ≫ V.map (homologyMap ι.inv n) :=
      ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor C Z (n : ℤ)).map ι.inv) V
    apply (cancel_mono a.hom).mp
    rw [Category.assoc,Category.assoc,hh,b.inv_hom_id_assoc,a.inv_hom_id]
    exact Category.comp_id _
  have h₂ : d.map ι.inv ≫ m = k.hom ≫ q.inv := by
    apply (cancel_mono q.hom).mp
    rw [Category.assoc,h,← d.map_comp_assoc,ι.inv_hom_id,d.map_id,Category.id_comp,
      Category.assoc,q.inv_hom_id,Category.comp_id]
  have h₃ : H.map (d.map ι.inv) ≫ H.map m =
      H.map k.hom ≫ H.map q.inv :=
    (H.map_comp _ _).symm.trans ((congrArg H.map h₂).trans (H.map_comp _ _))
  let w := ((J.sc n).mapHomologyIso V).inv
  let v := (((V.mapHomologicalComplex N).obj J).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv
  have h₄ : V.map p.inv ≫ b.inv = w ≫ v ≫ H.map k.inv := cochainExtendForgetHomologyInv V J n
  have hk : H.map k.inv ≫ H.map k.hom = 𝟙 _ := (H.mapIso k).inv_hom_id
  change V.map (p.inv ≫ homologyMap ι.inv (n : ℤ)) ≫ a.inv ≫ H.map m =
    w ≫ v ≫ H.map q.inv
  calc
    _ = V.map p.inv ≫ (V.map (homologyMap ι.inv (n : ℤ)) ≫ a.inv) ≫ H.map m := by
      simp only [V.map_comp,Category.assoc]
    _ = (V.map p.inv ≫ b.inv) ≫ (H.map (d.map ι.inv) ≫ H.map m) := by
      rw [h₁]
      simp only [Category.assoc]
      rfl
    _ = (w ≫ v ≫ H.map k.inv) ≫ (H.map k.hom ≫ H.map q.inv) := by rw [h₃,h₄]
    _ = _ := by simp only [Category.assoc,reassoc_of% hk]

#print axioms ordinarySectionsCoefficientReadout

end
end MumfordUpstream.OrdinarySectionsCoefficientReadout
