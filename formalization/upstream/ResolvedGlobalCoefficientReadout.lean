import MumfordUpstream.DerivedCoefficientGlobalReadout

/-! A normalized augmentation into an injective resolution reads the
same global cochain before and after restriction of coefficients. -/

namespace MumfordUpstream.ResolvedGlobalCoefficientReadout

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Functor
open MumfordUpstream.DerivedCoefficientGlobalReadout

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable {C T E B : Type*} [Category C] [Category T] [Category E] [Category B]
  [Abelian C] [Abelian T] [Abelian E] [Abelian B]
  [HasDerivedCategory C] [HasDerivedCategory T] [HasDerivedCategory E] [HasDerivedCategory B]
  [EnoughInjectives C] [EnoughInjectives T] [EnoughInjectives E] [EnoughInjectives B]
  (U : C ⥤ T) (G : C ⥤ E) (A : T ⥤ B) (V : E ⥤ B)
  [U.Additive] [G.Additive] [A.Additive] [V.Additive]
  [U.PreservesInjectiveObjects]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (ψ : G ⋙ V ≅ U ⋙ A)

private abbrev Q (X : Type*) [Category X] [Abelian X] [HasDerivedCategory X] :=
  DerivedCategory.Plus.Q (C := X)
private abbrev H (X : Type*) [Category X] [Abelian X] [HasDerivedCategory X] :=
  DerivedCategory.Plus.homologyFunctor X
private abbrev P {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y]
    (F : X ⥤ Y) [F.Additive] := F.mapCochainComplexPlus
private abbrev D {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y]
    [HasDerivedCategory X] [HasDerivedCategory Y] [EnoughInjectives X] (F : X ⥤ Y) [F.Additive] :=
  F.rightDerivedFunctorPlus
private abbrev Γ {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y]
    [HasDerivedCategory X] [HasDerivedCategory Y] [EnoughInjectives X] (F : X ⥤ Y) [F.Additive]
    (n : ℤ) := D F ⋙ H Y n

private theorem invertAugmentationSquare {C : Type*} [Category C]
    {X Y A B : C} {a : X ⟶ Y} {b : A ⟶ B} [IsIso a] [IsIso b]
    {u : X ⟶ A} {v : Y ⟶ B} (h : a ≫ v = u ≫ b) :
    inv a ≫ u = v ≫ inv b := by
  apply (cancel_epi a).mp
  rw [← Category.assoc,IsIso.hom_inv_id,Category.id_comp,← Category.assoc,h,Category.assoc,
    IsIso.hom_inv_id,Category.comp_id]

theorem exactGlobalReadout_augmented {K J : CochainComplex.Plus C}
    {L M : CochainComplex.Plus T} (a : K ⟶ J) (b : L ⟶ M)
    [IsIso ((Q C).map a)] [IsIso ((Q T).map b)]
    (u : (P U).obj K ⟶ L) (v : (P U).obj J ⟶ M)
    (h : (P U).map a ≫ v = u ≫ b) (n : ℤ) :
    V.map ((Γ G n).map (inv ((Q C).map a))) ≫ (exactGlobalReadout U G A V ψ K n).hom ≫
        (Γ A n).map ((Q T).map u) =
      (exactGlobalReadout U G A V ψ J n).hom ≫ (Γ A n).map ((Q T).map v) ≫
        (Γ A n).map (inv ((Q T).map b)) := by
  let F := Γ G n
  let T₀ := Γ A n
  let j := Q T
  let a₀ := (Q C).map a
  let b₀ := j.map b
  let c := j.map ((P U).map a)
  let e := (exactGlobalReadout U G A V ψ K n)
  let f := (exactGlobalReadout U G A V ψ J n)
  have hn : V.map (F.map a₀) ≫ f.hom = e.hom ≫ T₀.map c :=
    exactGlobalReadout_natural U G A V ψ a n
  have hc : c ≫ j.map v = j.map u ≫ b₀ :=
    (j.map_comp _ _).symm.trans ((congrArg j.map h).trans (j.map_comp _ _))
  have hp : V.map (F.map a₀) ≫ V.map (F.map (inv a₀)) = 𝟙 _ :=
    ((F ⋙ V).mapIso (asIso a₀)).hom_inv_id
  apply (cancel_epi (V.map (F.map a₀))).mp
  change V.map (F.map a₀) ≫ (V.map (F.map (inv a₀)) ≫ e.hom ≫ T₀.map (j.map u)) =
    V.map (F.map a₀) ≫ (f.hom ≫ T₀.map (j.map v) ≫ T₀.map (inv b₀))
  rw [reassoc_of% hp, ← Category.assoc _ f.hom, hn]
  have hr : T₀.map c ≫ T₀.map (j.map v) ≫ T₀.map (inv b₀) = T₀.map (j.map u) := by
    rw [← T₀.map_comp_assoc, hc, T₀.map_comp_assoc]
    have hq : T₀.map b₀ ≫ T₀.map (inv b₀) = 𝟙 _ := (T₀.mapIso (asIso b₀)).hom_inv_id
    exact (congrArg (T₀.map (j.map u) ≫ ·) hq).trans (Category.comp_id _)
  exact ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) hr)).symm

#print axioms exactGlobalReadout_augmented

/-- The standard readout from the cohomology of an actual global
resolution into derived global cohomology of its coefficient object. -/
def resolvedGlobalHom {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y]
    [HasDerivedCategory X] [HasDerivedCategory Y] [EnoughInjectives X]
    (G₀ : X ⥤ Y) [G₀.Additive] {K J : CochainComplex.Plus X} (a : K ⟶ J)
    [IsIso ((Q X).map a)] (n : ℤ) :
    ((P G₀).obj J).obj.homology n ⟶ (Γ G₀ n).obj ((Q X).obj K) :=
  (DerivedCategory.homologyFunctorFactors Y n).inv.app ((P G₀).obj J).obj ≫
    (H Y n).map (G₀.rightDerivedFunctorPlusUnit.app J) ≫ (Γ G₀ n).map (inv ((Q X).map a))

theorem resolvedGlobalHom_coefficient {K J : CochainComplex.Plus C}
    {L M : CochainComplex.Plus T} (a : K ⟶ J) (b : L ⟶ M)
    [IsIso ((Q C).map a)] [IsIso ((Q T).map b)]
    (u : (P U).obj K ⟶ L) (v : (P U).obj J ⟶ M)
    (h : (P U).map a ≫ v = u ≫ b) (n : ℤ) :
    let W := (P G).obj J
    let e := (Mumford.DeligneIntersectionComplex.mapCochainComplexPlusCompNatIso G V ψ).app J
    V.map (resolvedGlobalHom G a n) ≫ (exactGlobalReadout U G A V ψ K n).hom ≫
        (Γ A n).map ((Q T).map u) =
      ((W.obj.sc n).mapHomologyIso V).inv ≫ homologyMap e.hom.hom n ≫
        homologyMap (((P A).map v).hom) n ≫ resolvedGlobalHom A b n := by
  dsimp only
  let H₀ := H B n
  let F := Γ A n
  let Q₀ := Q T
  let N := (P U).obj J
  let W := (P G).obj J
  let W₀ := (P A).obj N
  let e := (Mumford.DeligneIntersectionComplex.mapCochainComplexPlusCompNatIso G V ψ).app J
  let x := (DerivedCategory.homologyFunctorFactors E n).app W.obj
  let y := (DerivedCategory.homologyFunctorFactors B n).app W₀.obj
  let z := (DerivedCategory.homologyFunctorFactors B n).app ((P A).obj M).obj
  let p := ((W.obj.sc n).mapHomologyIso V).inv
  let s := G.rightDerivedFunctorPlusUnit.app J
  let t := A.rightDerivedFunctorPlusUnit.app N
  let t' := A.rightDerivedFunctorPlusUnit.app M
  let q := (P A).map v
  let c := homologyMap e.hom.hom n
  let d := homologyMap q.hom n
  have h₂ : V.map ((H E n).map s) ≫ (exactGlobalReadout U G A V ψ J n).hom =
      V.map x.hom ≫ p ≫ c ≫ y.inv ≫ H₀.map t := exactGlobalReadout_unit U G A V ψ J n
  have hc : V.map ((Γ G n).map (inv ((Q C).map a))) ≫
      (exactGlobalReadout U G A V ψ K n).hom ≫ F.map (Q₀.map u) =
      (exactGlobalReadout U G A V ψ J n).hom ≫ F.map (Q₀.map v) ≫
        F.map (inv (Q₀.map b)) := exactGlobalReadout_augmented U G A V ψ a b u v h n
  have hn : (Q B).map q ≫ t' = t ≫ (D A).map (Q₀.map v) :=
    A.rightDerivedFunctorPlusUnit.naturality v
  have hz : d ≫ z.inv = y.inv ≫ H₀.map ((Q B).map q) :=
    (DerivedCategory.homologyFunctorFactors B n).inv.naturality q.hom
  have hq : y.inv ≫ H₀.map t ≫ F.map (Q₀.map v) =
      d ≫ z.inv ≫ H₀.map t' := calc
    _ = y.inv ≫ H₀.map (t ≫ (D A).map (Q₀.map v)) :=
      congrArg (y.inv ≫ ·) (H₀.map_comp _ _).symm
    _ = y.inv ≫ H₀.map ((Q B).map q ≫ t') := congrArg (fun m => y.inv ≫ H₀.map m) hn.symm
    _ = (y.inv ≫ H₀.map ((Q B).map q)) ≫ H₀.map t' :=
      (congrArg (y.inv ≫ ·) (H₀.map_comp _ _)).trans (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ H₀.map t') hz.symm).trans (Category.assoc _ _ _)
  change V.map (x.inv ≫ (H E n).map s ≫ (Γ G n).map (inv ((Q C).map a))) ≫
    (exactGlobalReadout U G A V ψ K n).hom ≫ F.map (Q₀.map u) =
    p ≫ c ≫ d ≫ z.inv ≫ H₀.map t' ≫ F.map (inv (Q₀.map b))
  calc
    _ = V.map x.inv ≫ V.map ((H E n).map s) ≫
        (V.map ((Γ G n).map (inv ((Q C).map a))) ≫
          (exactGlobalReadout U G A V ψ K n).hom ≫ F.map (Q₀.map u)) := by
      simp only [V.map_comp,Category.assoc]
    _ = V.map x.inv ≫ (V.map ((H E n).map s) ≫ (exactGlobalReadout U G A V ψ J n).hom) ≫
        F.map (Q₀.map v) ≫ F.map (inv (Q₀.map b)) := by rw [hc]; simp only [Category.assoc]
    _ = p ≫ c ≫ (y.inv ≫ H₀.map t ≫ F.map (Q₀.map v)) ≫ F.map (inv (Q₀.map b)) := by
      rw [h₂]
      have hh : V.map x.inv ≫ V.map x.hom = 𝟙 _ := (V.mapIso x).inv_hom_id
      simp only [Category.assoc,reassoc_of% hh]
    _ = _ := by rw [hq]; simp only [Category.assoc]

#print axioms resolvedGlobalHom_coefficient

section ChangeGlobalSections

open Mumford.DeligneIntersectionComplex

private def globalSectionsCochainIso {X Y : Type*} [Category X] [Category Y]
    [Abelian X] [Abelian Y] {G₀ G₁ : X ⥤ Y} [G₀.Additive] [G₁.Additive] (σ : G₀ ≅ G₁) :
    P G₀ ≅ P G₁ :=
  ((CochainComplex.Plus.fullyFaithfulι Y).whiskeringRight (CochainComplex.Plus X)).preimageIso
    (G₀.mapCochainComplexPlusCompι ≪≫
      isoWhiskerLeft (CochainComplex.Plus.ι X) (NatIso.mapHomologicalComplex σ (.up ℤ)) ≪≫
      G₁.mapCochainComplexPlusCompι.symm)

omit U G A V ψ in
theorem resolvedGlobalHom_sectionsIso {X Y : Type*} [Category X] [Category Y]
    [Abelian X] [Abelian Y] [HasDerivedCategory X] [HasDerivedCategory Y] [EnoughInjectives X]
    (G₀ G₁ : X ⥤ Y) [G₀.Additive] [G₁.Additive] (σ : G₀ ≅ G₁)
    {K J : CochainComplex.Plus X} (a : K ⟶ J) [IsIso ((Q X).map a)] (n : ℤ) :
    resolvedGlobalHom G₀ a n ≫ (H Y n).map ((rightDerivedNatIso σ).hom.app ((Q X).obj K)) =
      homologyMap ((NatIso.mapHomologicalComplex σ (.up ℤ)).hom.app J.obj) n ≫ resolvedGlobalHom G₁ a n := by
  let Qx := Q X
  let Qy := Q Y
  let h := H Y n
  let u := G₀.rightDerivedFunctorPlusUnit.app J
  let v := G₁.rightDerivedFunctorPlusUnit.app J
  let f := (rightDerivedNatIso σ).hom
  let e₀ := DerivedCategory.homologyFunctorFactors Y n
  let p := e₀.inv.app ((P G₀).obj J).obj
  let q := e₀.inv.app ((P G₁).obj J).obj
  let w := (NatIso.mapHomologicalComplex σ (.up ℤ)).hom.app J.obj
  let w₀ : (P G₀).obj J ⟶ (P G₁).obj J := ⟨w⟩
  let x := inv (Qx.map a)
  have hw : (globalSectionsCochainIso σ).hom.app J = w₀ := by
    apply (CochainComplex.Plus.ι Y).map_injective
    apply HomologicalComplex.Hom.ext
    funext i
    change 𝟙 _ ≫ σ.hom.app (J.obj.X i) ≫ 𝟙 _ = σ.hom.app (J.obj.X i)
    simp only [Category.id_comp,Category.comp_id]
  have h₁ : u ≫ f.app (Qx.obj J) = Qy.map w₀ ≫ v := by
    let t := (isoWhiskerRight (globalSectionsCochainIso σ) Qy).hom
    have h₀ : u ≫ f.app (Qx.obj J) = Qy.map ((globalSectionsCochainIso σ).hom.app J) ≫ v :=
      Functor.rightDerivedNatTrans_app _ _ G₀.rightDerivedFunctorPlusUnit G₁.rightDerivedFunctorPlusUnit
        (CochainComplex.Plus.quasiIso X) t J
    exact h₀.trans (congrArg (fun w₁ => Qy.map w₁ ≫ v) hw)
  have h₂ : (D G₀).map x ≫ f.app (Qx.obj K) = f.app (Qx.obj J) ≫ (D G₁).map x := f.naturality x
  have h₃ : p ≫ h.map (Qy.map w₀) = homologyMap w n ≫ q := (e₀.inv.naturality w).symm
  change (p ≫ h.map u ≫ h.map ((D G₀).map x)) ≫ h.map (f.app (Qx.obj K)) =
    homologyMap w n ≫ q ≫ h.map v ≫ h.map ((D G₁).map x)
  calc
    _ = p ≫ h.map (u ≫ (D G₀).map x ≫ f.app (Qx.obj K)) := by
      simp only [h.map_comp,Category.assoc]
    _ = p ≫ h.map (u ≫ f.app (Qx.obj J) ≫ (D G₁).map x) := congrArg (fun m => p ≫ h.map (u ≫ m)) h₂
    _ = p ≫ h.map (Qy.map w₀ ≫ v ≫ (D G₁).map x) := by
      rw [← Category.assoc u,h₁,Category.assoc]
    _ = _ := by simp only [h.map_comp,Category.assoc,reassoc_of% h₃]

#print axioms resolvedGlobalHom_sectionsIso

end ChangeGlobalSections

omit U G A V ψ in
theorem resolvedGlobalHom_resolutionIso {X Y : Type*} [Category X] [Category Y]
    [Abelian X] [Abelian Y] [HasDerivedCategory X] [HasDerivedCategory Y] [EnoughInjectives X]
    (G₀ : X ⥤ Y) [G₀.Additive] {K J J' : CochainComplex.Plus X}
    (a : K ⟶ J) (b : K ⟶ J') (t : J ≅ J') (h : a ≫ t.hom = b)
    [IsIso ((Q X).map a)] [IsIso ((Q X).map b)] (n : ℤ) :
    resolvedGlobalHom G₀ a n =
      homologyMap (((P G₀).map t.hom).hom) n ≫ resolvedGlobalHom G₀ b n := by
  let Qx := Q X
  let Qy := Q Y
  let A₀ := Γ G₀ n
  let H₀ := H Y n
  let p := (DerivedCategory.homologyFunctorFactors Y n).inv
  let u := G₀.rightDerivedFunctorPlusUnit
  let f := (P G₀).map t.hom
  have hq : Qx.map a ≫ Qx.map t.hom = Qx.map b :=
    (Qx.map_comp a t.hom).symm.trans (congrArg Qx.map h)
  have hi : inv (Qx.map a) = Qx.map t.hom ≫ inv (Qx.map b) := by
    apply (cancel_epi (Qx.map a)).mp
    rw [← Category.assoc,hq,IsIso.hom_inv_id,IsIso.hom_inv_id]
  have hn : Qy.map f ≫ u.app J' = u.app J ≫ (D G₀).map (Qx.map t.hom) := u.naturality t.hom
  have hp : homologyMap f.hom n ≫ p.app ((P G₀).obj J').obj =
      p.app ((P G₀).obj J).obj ≫ H₀.map (Qy.map f) := p.naturality f.hom
  change p.app ((P G₀).obj J).obj ≫ H₀.map (u.app J) ≫ A₀.map (inv (Qx.map a)) =
    homologyMap f.hom n ≫ p.app ((P G₀).obj J').obj ≫ H₀.map (u.app J') ≫ A₀.map (inv (Qx.map b))
  rw [hi,A₀.map_comp]
  have hl : H₀.map (u.app J) ≫ A₀.map (Qx.map t.hom) = H₀.map (Qy.map f) ≫ H₀.map (u.app J') :=
    (H₀.map_comp _ _).symm.trans ((congrArg H₀.map hn.symm).trans (H₀.map_comp _ _))
  rw [reassoc_of% hl,reassoc_of% hp]

#print axioms resolvedGlobalHom_resolutionIso

end
end MumfordUpstream.ResolvedGlobalCoefficientReadout
