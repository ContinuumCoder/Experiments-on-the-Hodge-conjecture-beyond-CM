import MumfordUpstream.FamilyBettiPullbackCohomology
import MumfordUpstream.RationalBettiOpenRestriction
import MumfordUpstream.ParabolicCompactTest
import MumfordUpstream.LerayFiberRestrictionGlobalNormalization
import MumfordUpstream.RationalOrdinaryBettiPullback

/-! The parabolic test using an actual map between families. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk
open Mumford.DerivedOpenSupport Mumford.LerayFiberRestriction Mumford.RationalLerayEdgeNaturality
open Mumford.CurveSheafLifting
open MumfordUpstream.ConnectedOpenBetti MumfordUpstream.CompactPunctureGerms
open MumfordUpstream.RationalOrdinaryBettiPullback MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.RationalOpenBaseChangeMate MumfordUpstream.CurveCoverCompactImage
open MumfordUpstream.RationalBettiOpenRestriction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev Op {S : TopCat.{0}} (V : Opens S) := (Opens.toTopCat S).obj V
private abbrev H (S : TopCat.{0}) (n : ℤ) := rationalHypercohomology S n
private abbrev T {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S) :=
  (Opens.toTopCat X).obj ((Opens.map f).obj V)

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
private abbrev t (S : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)

theorem absoluteFamilyBettiIso_compactToOpen {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace (T f V)]
    [StronglyLocallyContractibleSpace (T f V)] [MetrizableSpace (T f V)]
    (I : InjectiveResolution (constantRationalSheaf X))
    (J : InjectiveResolution (constantRationalSheaf (T f V))) (n : ℕ) :
    (absoluteFamilyBettiIso I n (f := f)).hom ≫ compactToOpenLerayRestriction f V (n : ℤ) =
      Functor.singularCohomologyPullback Q ((Opens.map f).obj V).inclusion' n ≫
        (absoluteFamilyBettiIso J n (f := restrictedMap f V)).hom := by
  let F := restrictedMap f V
  let W := (Opens.map f).obj V
  let e := (hypercohomology_pushforwardIso F (n : ℤ) (constantRationalComplex (T f V))).hom
  have hOpen : compactToOpenLerayRestriction f V (n : ℤ) ≫ e =
      (hypercohomology_pushforwardIso f (n : ℤ) (constantRationalComplex X)).hom ≫
        restrictCohomology W.inclusion' W.isOpenEmbedding (n : ℤ) :=
    compactToOpenLerayRestriction_eq_totalRestriction f V (n : ℤ)
  have hTot : (absoluteFamilyBettiIso J n (f := F)).hom ≫ e = (totalBettiSheafIso F J n).hom :=
    absoluteFamilyBettiIso_total J n (f := F)
  apply (cancel_mono e).mp
  simp only [Category.assoc]
  rw [hOpen, reassoc_of% (absoluteFamilyBettiIso_total I n (f := f)), hTot]
  exact totalBettiSheafIso_pullback W.inclusion' J I f F W.isOpenEmbedding n

/-- The ordinary first Leray step of a restricted compact class has
the exact derived-category restriction used by the compact tests. -/
theorem firstStep_eq_compactToOpen_of_totalRestriction
    {X S : TopCat.{0}} (f : X ⟶ S) (V : Opens S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X))
    (x : Basic.singularCohomology Q X 5)
    (y : (H (Op V) 5).obj (((t (Op V)).truncLE 4).obj (directImageConstant (restrictedMap f V))))
    (hy : lerayStepOne (restrictedMap f V) 5 y =
      restrictCohomology ((Opens.map f).obj V).inclusion' ((Opens.map f).obj V).isOpenEmbedding 5
        ((compactBettiSheafIso I 5).hom x)) :
    (H (Op V) 5).map (((t (Op V)).truncLEι 4).app (directImageConstant (restrictedMap f V))) y =
      compactToOpenLerayRestriction f V 5 ((absoluteFamilyBettiIso I 5 (f := f)).hom x) := by
  let r := hypercohomology_pushforwardIso (restrictedMap f V) 5 (constantRationalComplex (T f V))
  apply (ConcreteCategory.bijective_of_isIso r.hom).injective
  let w := (absoluteFamilyBettiIso I 5 (f := f)).hom x
  let res := restrictCohomology ((Opens.map f).obj V).inclusion' ((Opens.map f).obj V).isOpenEmbedding 5
  have hR := ConcreteCategory.congr_hom (compactToOpenLerayRestriction_eq_totalRestriction f V 5) w
  change r.hom (compactToOpenLerayRestriction f V 5 w) =
    res ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom w) at hR
  have hT := ConcreteCategory.congr_hom (absoluteFamilyBettiIso_total I 5 (f := f)) x
  change (hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom w =
    (totalBettiSheafIso f I 5).hom x at hT
  change _ = r.hom (compactToOpenLerayRestriction f V 5 w)
  rw [show r.hom ((H (Op V) 5).map (((t (Op V)).truncLEι 4).app
    (directImageConstant (restrictedMap f V))) y) = lerayStepOne (restrictedMap f V) 5 y from rfl, hy]
  rw [compactBettiSheafIso_eq_totalBettiSheafIso I f 5]
  exact (hR.trans (congrArg (fun v => res v) hT)).symm

#print axioms firstStep_eq_compactToOpen_of_totalRestriction

private theorem canonicalEdge_zero_of_germs {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S)
    (x : Basic.singularCohomology Q X n) (h : ∀ y : S, bettiNeighborhoodGerm f n y x = 0) :
    lerayEdge f (n : ℤ) ((totalBettiSheafIso f I n).hom x) = 0 := by
  obtain ⟨u,hu⟩ := (firstStepToBetti_range_iff_all_germs_zero f I n s x).mpr h
  let e := totalBettiSheafIso f I n
  have h' := ConcreteCategory.congr_hom (firstStepToBetti_eq_canonical f I n s) u
  change firstStepToBetti f I n s u = e.inv (lerayStepOne f (n : ℤ) u) at h'
  rw [hu] at h'
  change lerayEdge f (n : ℤ) (e.hom x) = 0
  rw [h', e.inv_hom_id_apply]
  exact LinearMap.mem_ker.mp ((lerayStepOne_range_eq_ker_edge f (n : ℤ)) ▸
    (LinearMap.mem_range_self (lerayStepOne f (n : ℤ)).hom u))

theorem mapOnPreimages_over {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S}
    (a : Y ⟶ X) (w : a ≫ f = g) (V : Opens S) :
    mapOnPreimages a w V ≫ restrictedMap f V = restrictedMap g V := by
  ext y
  apply Subtype.ext
  exact congrArg (fun p : Y ⟶ S => p y.val) w

variable {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S} (a : Y ⟶ X) (w : a ≫ f = g)
  (V : Opens S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
  [LocallyPathConnectedSpace (T f V)]
  [StronglyLocallyContractibleSpace (T f V)] [MetrizableSpace (T f V)]
  [LocallyPathConnectedSpace (T g V)]
  [StronglyLocallyContractibleSpace (T g V)] [MetrizableSpace (T g V)]
  (I : InjectiveResolution (constantRationalSheaf X))
  (J : InjectiveResolution (constantRationalSheaf Y))
  (I₀ : InjectiveResolution (constantRationalSheaf (T f V)))
  (J₀ : InjectiveResolution (constantRationalSheaf (T g V)))

/-- The actual derived pullback after restriction to the common open. -/
def familyRestrictedDerivedPullback :
    directImageConstant (restrictedMap f V) ⟶ directImageConstant (restrictedMap g V) := by
  let c : T g V ⟶ T f V := mapOnPreimages a w V
  have hc : c ≫ restrictedMap f V = restrictedMap g V := mapOnPreimages_over a w V
  exact familyDerivedPullback c hc I₀ J₀
private abbrev u := familyRestrictedDerivedPullback a w V I₀ J₀
private abbrev K {X S : TopCat.{0}} (p : X ⟶ S) (V : Opens S) :=
  directImageConstant (restrictedMap p V)
private abbrev H₄ (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) 4

include J in
/-- Detect a quotient first Leray class by actual pullback of the compact
Betti class to a family in which all the degree-five germs vanish. -/
theorem firstTerm_mem_parabolic_of_compact_betti_pullback
    {A : RationalSheaves (Op V)}
    (q : (H₄ (Op V)).obj (K f V) ⟶ A)
    (b : A ⟶ (H₄ (Op V)).obj (K g V))
    (r : (H₄ (Op V)).obj (K g V) ⟶ A)
    (hb : (H₄ (Op V)).map (u a w V I₀ J₀) = q ≫ b) (hr : b ≫ r = 𝟙 A)
    (x : Basic.singularCohomology Q X 5)
    (y : (H (Op V) 5).obj (((t (Op V)).truncLE 4).obj (K f V)))
    (hy : (H (Op V) 5).map (((t (Op V)).truncLEι 4).app (K f V)) y =
      compactToOpenLerayRestriction f V 5 ((absoluteFamilyBettiIso I 5 (f := f)).hom x))
    (s : S)
    (hGerms : ∀ t : S, bettiNeighborhoodGerm g 5 t (Functor.singularCohomologyPullback Q a 5 x) = 0) :
    sheafCohomologyMap q 1 ((firstStepToDegreeOne (Op V) 4).app (K f V) y) ∈
      parabolicImage V.inclusion' A := by
  let z := Functor.singularCohomologyPullback Q a 5 x
  let G := (absoluteFamilyBettiIso J 5 (f := g)).hom z
  have hz := canonicalEdge_zero_of_germs g J 5 s z hGerms
  have he : (hypercohomology_pushforwardIso g 5 (constantRationalComplex Y)).hom G =
      (totalBettiSheafIso g J 5).hom z :=
    ConcreteCategory.congr_hom (absoluteFamilyBettiIso_total J 5 (f := g)) z
  apply firstTerm_mem_parabolic_of_split_test f g V (u a w V I₀ J₀) q b r hb hr y G
  · rw [he]
    exact hz
  · let Ux := (Opens.map f).obj V
    let Uy := (Opens.map g).obj V
    let c : T g V ⟶ T f V := mapOnPreimages a w V
    have hX := ConcreteCategory.congr_hom (absoluteFamilyBettiIso_compactToOpen f V I I₀ 5) x
    have hY := ConcreteCategory.congr_hom (absoluteFamilyBettiIso_compactToOpen g V J J₀ 5) z
    have hA := ConcreteCategory.congr_hom
      (absoluteFamilyBettiIso_familyPullback c (mapOnPreimages_over a w V) I₀ J₀ 5)
      (Functor.singularCohomologyPullback Q Ux.inclusion' 5 x)
    change compactToOpenLerayRestriction f V 5 ((absoluteFamilyBettiIso I 5 (f := f)).hom x) =
      (absoluteFamilyBettiIso I₀ 5 (f := restrictedMap f V)).hom
        (Functor.singularCohomologyPullback Q Ux.inclusion' 5 x) at hX
    change compactToOpenLerayRestriction g V 5 G =
      (absoluteFamilyBettiIso J₀ 5 (f := restrictedMap g V)).hom
        (Functor.singularCohomologyPullback Q Uy.inclusion' 5 z) at hY
    change (H (Op V) 5).map (u a w V I₀ J₀)
      ((absoluteFamilyBettiIso I₀ 5 (f := restrictedMap f V)).hom
        (Functor.singularCohomologyPullback Q Ux.inclusion' 5 x)) =
      (absoluteFamilyBettiIso J₀ 5 (f := restrictedMap g V)).hom
        (Functor.singularCohomologyPullback Q c 5
          (Functor.singularCohomologyPullback Q Ux.inclusion' 5 x)) at hA
    rw [hy, hX, hA, hY]
    apply congrArg (absoluteFamilyBettiIso J₀ 5 (f := restrictedMap g V)).hom
    have hcomp := Functor.singularCohomologyPullback_comp Q c Ux.inclusion' 5
    have hcomp' := Functor.singularCohomologyPullback_comp Q Uy.inclusion' a 5
    rw [mapOnPreimages_comp_inclusion a w V] at hcomp
    exact ConcreteCategory.congr_hom (hcomp.symm.trans hcomp') x

#print axioms firstTerm_mem_parabolic_of_compact_betti_pullback

include J in
/-- The entire degree-four test readout is parabolic when the compact
pullback has no degree-five germs. -/
theorem firstTerm_test_mem_parabolic_of_compact_betti_pullback
    (x : Basic.singularCohomology Q X 5)
    (y : (H (Op V) 5).obj (((t (Op V)).truncLE 4).obj (K f V)))
    (hy : (H (Op V) 5).map (((t (Op V)).truncLEι 4).app (K f V)) y =
      compactToOpenLerayRestriction f V 5 ((absoluteFamilyBettiIso I 5 (f := f)).hom x))
    (s : S)
    (hGerms : ∀ t : S, bettiNeighborhoodGerm g 5 t (Functor.singularCohomologyPullback Q a 5 x) = 0) :
    sheafCohomologyMap ((H₄ (Op V)).map (u a w V I₀ J₀)) 1
      ((firstStepToDegreeOne (Op V) 4).app (K f V) y) ∈
        parabolicImage V.inclusion' ((H₄ (Op V)).obj (K g V)) :=
  firstTerm_mem_parabolic_of_compact_betti_pullback a w V I J I₀ J₀
    _ (𝟙 _) (𝟙 _) (Category.comp_id _).symm (Category.comp_id _) x y hy s hGerms

#print axioms firstTerm_test_mem_parabolic_of_compact_betti_pullback

end

end MumfordUpstream.FamilyBettiPullback
