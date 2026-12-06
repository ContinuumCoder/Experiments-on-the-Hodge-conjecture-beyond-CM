import MumfordUpstream.AbsoluteLocallyConstantModel
import MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
import MumfordUpstream.GlobalCochainExtendComparison
import MumfordUpstream.OrdinarySectionsCoefficientReadout

/-! Forgetting complex coefficients and replacing abstract global
sections by evaluation on the whole space preserve the pinned cochains. -/

namespace MumfordUpstream.AbsoluteComplexCochainNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream
open MumfordUpstream.AbsoluteLocallyConstantModel MumfordUpstream.AbsoluteInjectiveIntegerAugmentation
open MumfordUpstream.SingularResolutionGlobalSections MumfordUpstream.GlobalCochainExtendComparison
open MumfordUpstream.OrdinarySectionsCoefficientReadout MumfordUpstream.MapExtendHomologyCompatibility
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev V : C ⥤ Ab := forget₂ _ _
private abbrev U := complexSheafUnderlying
private abbrev G (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev A₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev A₁ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev T (X : TopCat.{0}) := FlasqueBiproduct.sections (⊤ : Opens X)
private abbrev N := ComplexShape.up ℕ
private abbrev Z := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev E := ComplexShape.embeddingUpIntGE 0

local instance (X : TopCat.{0}) : (A₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance (X : TopCat.{0}) : (A₁ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (T X).Additive := ⟨by intros; rfl⟩

private abbrev σ (X : TopCat.{0}) : G X ≅ T X :=
  Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) C
    (isTerminalTop : IsTerminal (⊤ : Opens X))
private abbrev τ (X : TopCat.{0}) := globalSectionsTopIso X

private theorem forgetSectionsIso_top (X : TopCat.{0}) (B : S X) :
    (forgetSectionsIso X).hom.app B ≫ (τ X).hom.app ((U X).obj B) =
      V.map ((σ X).hom.app B) := by
  change (V.map ((σ X).hom.app B) ≫ 𝟙 _ ≫ (τ X).inv.app ((U X).obj B)) ≫
    (τ X).hom.app ((U X).obj B) = _
  simp only [Category.assoc,Category.id_comp,Iso.inv_hom_id_app]
  exact Category.comp_id _

private abbrev I₀ {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) := ((U X).mapHomologicalComplex N).obj I
private abbrev W {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) := ((T X).mapHomologicalComplex N).obj I
private abbrev J {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) :
    CochainComplex.Plus (S X) := ⟨I.extend e,⟨0,inferInstance⟩⟩

private abbrev i {X : TopCat.{0}} (I : CochainComplex (S X) ℕ)
    (d : N.Embedding Z) := mapExtendCanonicalIso (U X) I d
private abbrev t {X : TopCat.{0}} (I : CochainComplex (S X) ℕ)
    (d : N.Embedding Z) := (NatIso.mapHomologicalComplex (σ X) Z).app (I.extend d)
private abbrev q {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) :=
  mapExtendCanonicalIso (A₁ X) (I₀ I) e

private theorem forgetCochain_top {X : TopCat.{0}} (J₀ : CochainComplex.Plus (S X)) :
    (complexUnderlyingGlobalCochainsIso X J₀).hom.hom ≫
        (NatIso.mapHomologicalComplex (τ X) Z).hom.app ((U X).mapCochainComplexPlus.obj J₀).obj =
      (V.mapHomologicalComplex Z).map ((NatIso.mapHomologicalComplex (σ X) Z).hom.app J₀.obj) := by
  apply HomologicalComplex.Hom.ext
  funext n
  let B := J₀.obj.X n
  let p := (τ X).hom.app ((U X).obj B)
  have h : (complexUnderlyingGlobalCochainsIso X J₀).hom.hom.f n = (forgetSectionsIso X).hom.app B :=
    mapCochainComplexPlusCompNatIso_hom_f (G X) V (forgetSectionsIso X) J₀ n
  change (complexUnderlyingGlobalCochainsIso X J₀).hom.hom.f n ≫ p = V.map ((σ X).hom.app B)
  exact (congrArg (· ≫ p) h).trans (forgetSectionsIso_top X B)

abbrev complexOrdinaryTopCochainIso {X : TopCat.{0}} (I : CochainComplex (S X) ℕ)
    (d : N.Embedding Z) :=
  t I d ≪≫ mapExtendCanonicalIso (T X) I d

private abbrev L {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) := ((G X).mapHomologicalComplex Z).obj (J I).obj
private abbrev r {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) := (complexUnderlyingGlobalCochainsIso X (J I)).hom.hom
private abbrev z {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) :=
  (NatIso.mapHomologicalComplex (τ X) Z).hom.app ((J I).obj |> ((U X).mapHomologicalComplex Z).obj)
private abbrev m {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) :=
  r I ≫ ((A₀ X).mapHomologicalComplex Z).map (i I e).hom ≫
    (NatIso.mapHomologicalComplex (τ X) Z).hom.app ((I₀ I).extend e)

private theorem forgetCochain_extend {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) :
    m I ≫ (q I).hom = (V.mapHomologicalComplex Z).map (complexOrdinaryTopCochainIso I e).hom ≫
      (mapExtendCanonicalIso V (W I) e).hom := by
  let c := NatIso.mapHomologicalComplex (τ X) Z
  let A := (A₀ X).mapHomologicalComplex Z
  let B := (A₁ X).mapHomologicalComplex Z
  let V₀ := V.mapHomologicalComplex Z
  let p := (i I e).hom
  let j := (mapExtendCanonicalIso (T X) I e).hom
  let k := (mapExtendCanonicalIso V (W I) e).hom
  have hn : A.map p ≫ c.hom.app ((I₀ I).extend e) = z I ≫ B.map p := c.hom.naturality p
  have h₁ : B.map p ≫ (q I).hom = (mapExtendCanonicalIso (U X ⋙ A₁ X) I e).hom :=
    mapExtendCanonicalIso_composition (U X) I e (A₁ X)
  have h₂ : V₀.map j ≫ k = (mapExtendCanonicalIso (T X ⋙ V) I e).hom :=
    mapExtendCanonicalIso_composition (T X) I e V
  have hh : (mapExtendCanonicalIso (U X ⋙ A₁ X) I e).hom =
      (mapExtendCanonicalIso (T X ⋙ V) I e).hom := rfl
  have ht : r I ≫ z I = V₀.map (t I e).hom := forgetCochain_top (J I)
  change (r I ≫ A.map p ≫ c.hom.app ((I₀ I).extend e)) ≫ (q I).hom =
    V₀.map ((t I e).hom ≫ j) ≫ k
  calc
    _ = (r I ≫ z I) ≫ B.map p ≫ (q I).hom := by rw [hn]; simp only [Category.assoc]
    _ = V₀.map (t I e).hom ≫ (mapExtendCanonicalIso (T X ⋙ V) I e).hom :=
      (congrArg ((r I ≫ z I) ≫ ·) (h₁.trans hh)).trans (congrArg (· ≫ _) ht)
    _ = _ := by rw [V₀.map_comp,Category.assoc,h₂]

theorem complexCochainCoefficient_readout {X : TopCat.{0}} (I : CochainComplex (S X) ℕ) (n : ℕ) :
    V.map (((W I).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
      homologyMap (complexOrdinaryTopCochainIso I e).inv (n : ℤ)) ≫
        (((L I).sc (n : ℤ)).mapHomologyIso V).inv ≫ homologyMap (r I) (n : ℤ) ≫
        homologyMap (((A₀ X).mapHomologicalComplex Z).map (i I e).hom) (n : ℤ) ≫
        homologyMap ((NatIso.mapHomologicalComplex (τ X) Z).hom.app ((I₀ I).extend e)) (n : ℤ) =
      (((W I).sc n).mapHomologyIso V).inv ≫
        (((V.mapHomologicalComplex N).obj (W I)).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
        homologyMap (q I).inv (n : ℤ) := by
  simpa only [m,homologyMap_comp,Category.assoc] using
    ordinarySectionsCoefficientReadout V (complexOrdinaryTopCochainIso I e) (q I) (m I)
      (forgetCochain_extend I) n

theorem complexTopCochainEmbeddingChange {X : TopCat.{0}} (I : CochainComplex (S X) ℕ)
    {d d' : N.Embedding Z} (h : d = d') (n : ℕ) (hn : d.f n = (n : ℤ)) (hn' : d'.f n = (n : ℤ)) :
    ((W I).extendHomologyIso d hn).inv ≫ homologyMap (complexOrdinaryTopCochainIso I d).inv (n : ℤ) ≫
        homologyMap (((G X).mapHomologicalComplex Z).map (eqToIso (congrArg (I.extend ·) h)).hom) (n : ℤ) =
      ((W I).extendHomologyIso d' hn').inv ≫ homologyMap (complexOrdinaryTopCochainIso I d').inv (n : ℤ) := by
  subst d'
  simp only [eqToIso_refl,Iso.refl_hom]
  let D := (G X).mapHomologicalComplex Z
  let H := homologyFunctor C Z (n : ℤ)
  have h₀ : H.map (D.map (𝟙 (I.extend d))) = 𝟙 _ := (congrArg H.map (D.map_id _)).trans (H.map_id _)
  change _ ≫ _ ≫ H.map (D.map (𝟙 (I.extend d))) = _
  rw [h₀,Category.comp_id]

theorem complexInjectiveTopCochainIso_eq {X : TopCat.{0}} [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] :
    singularInjectiveTopCochainIso (T := X) =
      complexOrdinaryTopCochainIso (singularInjectiveResolution X).cocomplex E := by
  change (NatIso.mapHomologicalComplex (σ X) Z).app _ ≪≫ Complex.Extension.mapExtendIso (T X) E _ = _
  rw [globalCochainExtendComparison]

#print axioms complexCochainCoefficient_readout
#print axioms complexTopCochainEmbeddingChange
#print axioms complexInjectiveTopCochainIso_eq

end
end MumfordUpstream.AbsoluteComplexCochainNormalization
