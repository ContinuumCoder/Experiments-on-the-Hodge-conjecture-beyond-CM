import MumfordUpstream.FamilyBettiPullbackGlobal

/-! Normalization of the derived family pullback in each ordinary
singular Betti degree. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk
open MumfordUpstream.CurveSurfaceDerivedGlobal MumfordUpstream.CurveSurfaceBettiNormalization
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev eNat := ComplexShape.embeddingUpNat
private abbrev pull := @Functor.singularPullback ℚ _ Q

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _

private abbrev F (S : TopCat.{0}) := derivedRationalGlobalSections S
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor R (n : ℤ)
private abbrev Qm := DerivedCategory.Plus.Q (C := R)
private abbrev L {Z S : TopCat.{0}} (f : Z ⟶ S) : CochainComplex.Plus R :=
  ⟨(K (TopCat.of ((Opens.map f).obj (⊤ : Opens S)))).extend eNat, ⟨0,inferInstance⟩⟩

variable {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S} (a : Y ⟶ X) (w : a ≫ f = g)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
  (I : InjectiveResolution (constantRationalSheaf X)) (J : InjectiveResolution (constantRationalSheaf Y))

/-- The canonical global comparison in degree (n) intertwines
the native family morphism with the real singular Betti pullback. -/
theorem nativeFamilyBettiIso_familyPullback (n : ℕ) :
    (nativeFamilyBettiIso f I n).hom ≫
      (rationalHypercohomology S (n : ℤ)).map (familyDerivedPullback a w I J) =
    Functor.singularCohomologyPullback Q (mapOnPreimages a w ⊤) n ≫ (nativeFamilyBettiIso g J n).hom := by
  let v := pull (mapOnPreimages a w ⊤)
  let vP : L f ⟶ L g := ⟨extendMap v eNat⟩
  let α := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app (L f).obj
  let β := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).app (L g).obj
  let e := (K (TopCat.of ((Opens.map f).obj (⊤ : Opens S)))).extendHomologyIso
    eNat (rfl : eNat.f n = (n : ℤ))
  let e' := (K (TopCat.of ((Opens.map g).obj (⊤ : Opens S)))).extendHomologyIso
    eNat (rfl : eNat.f n = (n : ℤ))
  have hα : α.inv ≫ (H n).map (Qm.map vP) = homologyMap vP.hom (n : ℤ) ≫ β.inv := by
    apply (cancel_mono β.hom).mp
    have h := (DerivedCategory.homologyFunctorFactors R (n : ℤ)).hom.naturality vP.hom
    change (H n).map (Qm.map vP) ≫ β.hom = α.hom ≫ homologyMap vP.hom (n : ℤ) at h
    rw [Category.assoc, h, α.inv_hom_id_assoc, Category.assoc, β.inv_hom_id]
    exact (Category.comp_id _).symm
  have hE : e.inv ≫ homologyMap vP.hom (n : ℤ) = homologyMap v n ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    have h : homologyMap vP.hom (n : ℤ) ≫ e'.hom = e.hom ≫ homologyMap v n :=
      extendHomologyIso_hom_naturality v eNat (rfl : eNat.f n = (n : ℤ))
    rw [Category.assoc, h, e.inv_hom_id_assoc, Category.assoc, e'.inv_hom_id, Category.comp_id]
  have hG := congrArg (H n).map (nativeBettiGlobalIso_familyPullback a w I J)
  rw [Functor.map_comp, Functor.map_comp] at hG
  change (e.inv ≫ α.inv ≫ (H n).map (nativeBettiGlobalIso f I).hom) ≫
      (H n).map ((F S).map (familyDerivedPullback a w I J)) =
    homologyMap v n ≫ e'.inv ≫ β.inv ≫ (H n).map (nativeBettiGlobalIso g J).hom
  simp only [Category.assoc]
  rw [hG, ← Category.assoc α.inv, hα]
  simp only [Category.assoc]
  rw [reassoc_of% hE]

#print axioms nativeFamilyBettiIso_familyPullback
/-- The inverse-image identification with ordinary cohomology of the
whole total space is compatible with the singular maps. -/
def absoluteFamilyBettiIso (n : ℕ) : Basic.singularCohomology Q X n ≅
    (rationalHypercohomology S (n : ℤ)).obj (directImageConstant f) :=
  (singularCohomologyPresheafTopIso Q X n).symm ≪≫ nativeFamilyBettiIso f I n

theorem absoluteFamilyBettiIso_familyPullback (n : ℕ) :
    (absoluteFamilyBettiIso I n (f := f)).hom ≫
      (rationalHypercohomology S (n : ℤ)).map (familyDerivedPullback a w I J) =
    Functor.singularCohomologyPullback Q a n ≫ (absoluteFamilyBettiIso J n (f := g)).hom := by
  let q := singularCohomologyPresheafTopIso Q X n
  let r := singularCohomologyPresheafTopIso Q Y n
  have h : q.inv ≫ Functor.singularCohomologyPullback Q (mapOnPreimages a w ⊤) n =
      Functor.singularCohomologyPullback Q a n ≫ r.inv := by
    change Functor.singularCohomologyPullback Q ((Opens.map f).obj ⊤).inclusion' n ≫
        Functor.singularCohomologyPullback Q (mapOnPreimages a w ⊤) n =
      Functor.singularCohomologyPullback Q a n ≫
        Functor.singularCohomologyPullback Q ((Opens.map g).obj ⊤).inclusion' n
    rw [← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp,
      mapOnPreimages_comp_inclusion]
  change (q.inv ≫ (nativeFamilyBettiIso f I n).hom) ≫ _ =
    Functor.singularCohomologyPullback Q a n ≫ r.inv ≫ (nativeFamilyBettiIso g J n).hom
  rw [Category.assoc, nativeFamilyBettiIso_familyPullback a w I J n, ← Category.assoc, h, Category.assoc]

theorem absoluteFamilyBettiIso_total (n : ℕ) :
    (absoluteFamilyBettiIso I n (f := f)).hom ≫
      (hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)).hom =
      (totalBettiSheafIso f I n).hom := by
  change ((singularCohomologyPresheafTopIso Q X n).inv ≫ (nativeFamilyBettiIso f I n).hom) ≫ _ = _
  rw [Category.assoc, nativeFamilyBettiIso_absolute, Iso.inv_hom_id_assoc]

#print axioms absoluteFamilyBettiIso_familyPullback


end

end MumfordUpstream.FamilyBettiPullback
