import MumfordUpstream.CubicSupportDeligneComparison
import MumfordUpstream.DerivedExactTruncationNaturality
import MumfordUpstream.RationalOpenGlobalRectangle
import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.DerivedShiftModelComparison

/-! The regular-square comparison of the intrinsic Deligne complex with
the ambient lower direct image commutes with its genuine lower inclusion. -/

namespace MumfordUpstream.CubicSupportDeligneComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Topology
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.CurveDerivedPushforward
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.RationalTopologicalDirectImage
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.DerivedExactTruncationNaturality
open MumfordUpstream.RationalOpenGlobalRectangle
open MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.DerivedShiftModelComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000

private theorem lowerTruncationShiftIso_hom_comp_inclusion
    {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    (P : DerivedCategory.Plus D) (a l b : ℤ) (h : l + b = a) (he : Even l) :
    (lowerTruncationShiftIso P a l b h).hom ≫
      (DerivedCategory.Plus.TStructure.t.truncLEι b).app (P⟦l⟧) =
    (shiftFunctor (DerivedCategory.Plus D) l).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι a).app P) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  let T := (t.triangleLEGT a).obj P
  let T' := (shiftFunctor (Triangle (DerivedCategory.Plus D)) l).obj T
  have hT : T' ∈ distTriang _ := Triangle.shift_distinguished T (t.triangleLEGT_distinguished a P) l
  let : t.IsLE T.obj₁ a := inferInstanceAs (t.IsLE ((t.truncLE a).obj P) a)
  let : t.IsGE T.obj₃ (a + 1) := inferInstanceAs (t.IsGE ((t.truncGT a).obj P) (a + 1))
  let : T'.obj₁.IsLE b := t.isLE_shift T.obj₁ a l b h
  let : T'.obj₃.IsGE (b + 1) := t.isGE_shift T.obj₃ (a + 1) l (b + 1) (by omega)
  unfold lowerTruncationShiftIso
  have heq : T'.mor₁ = (shiftFunctor (DerivedCategory.Plus D) l).map ((t.truncLEι a).app P) := by
    change l.negOnePow • (shiftFunctor (DerivedCategory.Plus D) l).map ((t.truncLEι a).app P) = _
    rw [Int.negOnePow_even l he, one_smul]
  exact (lowerTruncationOfDistinguished_hom_comp_ι T' b hT).trans heq

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev rs (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := rationalSheafPushforward f
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := derivedRationalPushforward f
private abbrev shift (X : TopCat.{0}) := shiftFunctor (rs X) (-2 : ℤ)
private abbrev c₂ (S : TopCat.{0}) := (DerivedCategory.Plus.singleFunctor (RationalSheaves S) 2).obj
  (constantRationalSheaf S)
private abbrev B {S U A : TopCat.{0}} (i : S ⟶ U) (k : U ⟶ A) := (R k).obj
  ((DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj ((P i).obj (constantRationalSheaf S)))

variable {S U Z A : TopCat.{0}} (i : S ⟶ U) (k : U ⟶ A) (j : S ⟶ Z) (I : Z ⟶ A)
  (hi : IsClosedEmbedding i) (hSquare : i ≫ k = j ≫ I)

private def squareBeforeShift : B i k ≅ (R I).obj ((R j).obj (c₂ S)) := by
  let h := rationalClosedPushforward_exact i hi
  let : PreservesFiniteLimits (P i) := h.1
  let : PreservesFiniteColimits (P i) := h.2
  let q := rightDerivedSingleTransport (P i) (Iso.refl ((P i).obj (constantRationalSheaf S))) 2
  exact (R k).mapIso q.symm ≪≫ (derivedDirectImageRectangleIso i I j k hSquare).app (c₂ S)

private def singleShift (S : TopCat.{0}) : c₂ S ≅ (constantRationalComplex S)⟦(-2 : ℤ)⟧ :=
  (((DerivedCategory.Plus.singleFunctors (RationalSheaves S)).shiftIso (-2 : ℤ) 2 0
    (by norm_num)).app (constantRationalSheaf S)).symm

private def directImageShift : (R j).obj (c₂ S) ≅ ((R j).obj (constantRationalComplex S))⟦(-2 : ℤ)⟧ :=
  (R j).mapIso (singleShift S) ≪≫ ((R j).commShiftIso (-2 : ℤ)).app (constantRationalComplex S)

/-- The genuine, untruncated direct-image comparison over the regular square. -/
def rationalFullSupportIsoOfRegularSquare :
    B i k ≅ (R I).obj (((R j).obj (constantRationalComplex S))⟦(-2 : ℤ)⟧) :=
  squareBeforeShift i k j I hi hSquare ≪≫ (R I).mapIso (directImageShift j)

/-- After identifying the shifted Deligne image by the actual regular
square, its restriction to the regular source is the same lower
truncation inclusion as on the ambient model. -/
theorem rationalDeligneIsoOfRegularSquare_inclusion (hj : IsOpenEmbedding j) (hI : IsClosedEmbedding I) :
    (rationalDeligneIsoOfRegularSquare i k j I hj hi hI hSquare).hom ≫ (R I).map
      ((shift Z).map ((t Z).truncLEι 3 |>.app ((R j).obj (constantRationalComplex S)))) =
    ((t A).truncLEι 5).app (B i k) ≫ (rationalFullSupportIsoOfRegularSquare i k j I hi hSquare).hom := by
  let G := P I
  let hG := rationalClosedPushforward_exact I hI
  let : PreservesFiniteLimits G := hG.1
  let : PreservesFiniteColimits G := hG.2
  let K := (R j).obj (c₂ S)
  let L := (R j).obj (constantRationalComplex S)
  let u := squareBeforeShift i k j I hi hSquare
  let v := directImageShift j
  let p := rightDerivedExactTruncLEIso G K 5
  let s := lowerTruncationShiftIso L 3 (-2) 5 (by norm_num)
  let a := (shift Z).map ((t Z).truncLEι 3 |>.app L)
  have hs : s.inv ≫ a = ((t Z).truncLEι 5).app (L⟦(-2 : ℤ)⟧) := by
    have h : s.hom ≫ ((t Z).truncLEι 5).app (L⟦(-2 : ℤ)⟧) = a :=
      lowerTruncationShiftIso_hom_comp_inclusion L 3 (-2) 5 (by norm_num) (by decide)
    exact ((cancel_epi s.hom).1 (by rw [s.hom_inv_id_assoc, h]))
  have hp : p.inv ≫ (R I).map (((t Z).truncLEι 5).app K) =
      ((t A).truncLEι 5).app ((R I).obj K) := by
    have h := rightDerivedExactTruncLEIso_hom_comp_ι G K 5
    rw [← h, p.inv_hom_id_assoc]
  have hv : ((t Z).truncLE 5).map v.hom ≫ s.inv ≫ a =
      ((t Z).truncLEι 5).app K ≫ v.hom := by
    rw [hs]
    exact ((t Z).truncLEι 5).naturality v.hom
  change (((t A).truncLE 5).map u.hom ≫ p.inv ≫
    (R I).map (((t Z).truncLE 5).map v.hom ≫ s.inv)) ≫ (R I).map a =
      ((t A).truncLEι 5).app (B i k) ≫ u.hom ≫ (R I).map v.hom
  simp only [Category.assoc]
  rw [← (R I).map_comp, Category.assoc, hv, (R I).map_comp, ← Category.assoc p.inv,
    hp, ← Category.assoc (((t A).truncLE 5).map u.hom),
    ((t A).truncLEι 5).naturality u.hom, Category.assoc]
  rfl

private abbrev G := derivedRationalGlobalSections
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) n
private abbrev Q (X : TopCat.{0}) (n : ℤ) := rationalHypercohomology X n

local instance (X : TopCat.{0}) : (G X).CommShift ℤ :=
  standardRightDerivedCommShift (rationalGlobalSections X)

private def globalShiftIso {T : TopCat.{0}} (K : rs T) :
    (Q T 6).obj (K⟦(-2 : ℤ)⟧) ≅ (Q T 4).obj K :=
  (H 6).mapIso (((G T).commShiftIso (-2 : ℤ)).app K) ≪≫
    (((H 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).app ((G T).obj K))

/-- Global sections of the closed shifted image, with the real normal
degree removed. -/
def rationalClosedShiftGlobalIso (K : rs Z) :
    (Q A 6).obj ((R I).obj (K⟦(-2 : ℤ)⟧)) ≅ (Q Z 4).obj K :=
  hypercohomology_pushforwardIso I 6 (K⟦(-2 : ℤ)⟧) ≪≫ globalShiftIso K

private theorem globalClosedShiftIso_naturality {K L : rs Z} (f : K ⟶ L) :
    (Q A 6).map ((R I).map ((shift Z).map f)) ≫ (rationalClosedShiftGlobalIso I L).hom =
      (rationalClosedShiftGlobalIso I K).hom ≫ (Q Z 4).map f := by
  let a := derivedSections_pushforwardIso I
  let b := (G Z).commShiftIso (-2 : ℤ)
  let d := (H 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)
  have h₁ := congrArg (H 6).map (a.hom.naturality ((shift Z).map f))
  rw [Functor.map_comp, Functor.map_comp] at h₁
  have h₂ := congrArg (H 6).map (b.hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  have h₃ : (H 6).map ((shiftFunctor (DerivedCategory.Plus (ModuleCat.{0} ℚ)) (-2 : ℤ)).map
      ((G Z).map f)) ≫ d.hom.app ((G Z).obj L) = d.hom.app ((G Z).obj K) ≫ (H 4).map ((G Z).map f) :=
    d.hom.naturality ((G Z).map f)
  change (H 6).map ((G A).map ((R I).map ((shift Z).map f))) ≫
      (H 6).map (a.hom.app (L⟦(-2 : ℤ)⟧)) ≫ (H 6).map (b.hom.app L) ≫ d.hom.app ((G Z).obj L) =
    ((H 6).map (a.hom.app (K⟦(-2 : ℤ)⟧)) ≫ (H 6).map (b.hom.app K) ≫ d.hom.app ((G Z).obj K)) ≫
      (H 4).map ((G Z).map f)
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂]
  exact congrArg (fun m => (H 6).map (a.hom.app ((shift Z).obj K)) ≫
    (H 6).map (b.hom.app K) ≫ m) h₃

private theorem globalShiftIso_pushforward (K : rs S) :
    (Q Z 6).map (((R j).commShiftIso (-2 : ℤ)).hom.app K) ≫
      (globalShiftIso ((R j).obj K)).hom ≫ (hypercohomology_pushforwardIso j 4 K).hom =
    (hypercohomology_pushforwardIso j 6 (K⟦(-2 : ℤ)⟧)).hom ≫ (globalShiftIso K).hom := by
  let J := R j
  let a := (J.commShiftIso (-2 : ℤ)).hom.app K
  let e := ((G Z).commShiftIso (-2 : ℤ)).hom.app (J.obj K)
  let f := ((G S).commShiftIso (-2 : ℤ)).hom.app K
  let θ := (derivedSections_pushforwardIso j).hom
  let b := ((H 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).hom
  let T := shiftFunctor (DerivedCategory.Plus (ModuleCat.{0} ℚ)) (-2 : ℤ)
  let : (P j).PreservesInjectiveObjects :=
    Mumford.CurveDerivedPushforward.rationalPushforward_preservesInjectives j
  let a₀ := (mathlibShiftIso (P j) (-2)).hom.app K
  have h₀ : a₀ = a := derivedShiftIso_hom_eq (P j) (-2) K
  have hn : (G Z).map a ≫ e ≫ T.map (θ.app K) = θ.app (K⟦(-2 : ℤ)⟧) ≫ f := by
    rw [← h₀]
    letI : J.CommShift ℤ :=
      mathlibDerivedShift (Mumford.DeligneIntersectionComplex.rationalSheafPushforward j)
    let : NatTrans.CommShift θ ℤ :=
      rightDerivedCompositeComparison_commShift (Mumford.DeligneIntersectionComplex.rationalSheafPushforward j)
        (rationalGlobalSections Z) (rationalGlobalSections S) (rationalGlobalSections_pushforwardIso j)
    simpa only [a₀,mathlibShiftIso,e,f,T,Functor.commShiftIso_comp_hom_app,Category.assoc] using
      NatTrans.shift_app_comm θ (-2 : ℤ) K
  have hb : (H 6).map (T.map (θ.app K)) ≫ b.app ((G S).obj K) =
      b.app ((G Z).obj (J.obj K)) ≫ (H 4).map (θ.app K) := b.naturality (θ.app K)
  change (H 6).map ((G Z).map a) ≫ (((H 6).map e ≫ b.app ((G Z).obj (J.obj K))) ≫
    (H 4).map (θ.app K)) = (H 6).map (θ.app (K⟦(-2 : ℤ)⟧)) ≫
      ((H 6).map f ≫ b.app ((G S).obj K))
  simp only [Category.assoc,← hb,← (H 6).map_comp_assoc]
  rw [hn]

def closedSingleTransport : (R i).obj (c₂ S) ≅
    (DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj
      ((P i).obj (constantRationalSheaf S)) := by
  let h := rationalClosedPushforward_exact i hi
  let : PreservesFiniteLimits (P i) := h.1
  let : PreservesFiniteColimits (P i) := h.2
  exact rightDerivedSingleTransport (P i) (Iso.refl _) 2

/-- The rational regular divisor readout before passage to its ordinary
Betti realization. -/
def rationalRegularDivisorCohomologyIso :
    (Q U 6).obj ((DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj
      ((P i).obj (constantRationalSheaf S))) ≅ (Q S 4).obj (constantRationalComplex S) :=
  (Q U 6).mapIso (closedSingleTransport i hi).symm ≪≫
    hypercohomology_pushforwardIso i 6 (c₂ S) ≪≫ (Q S 6).mapIso (singleShift S) ≪≫
    globalShiftIso (constantRationalComplex S)

/-- The full support readout is the ordinary readout on the smooth divisor,
with the positive normal degree removed after the two ambient direct images. -/
theorem rationalFullSupportIsoOfRegularSquare_global :
    let C := constantRationalComplex S
    let L := (R j).obj C
    let T := (DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj
      ((P i).obj (constantRationalSheaf S))
    (Q A 6).map (rationalFullSupportIsoOfRegularSquare i k j I hi hSquare).hom ≫
      (rationalClosedShiftGlobalIso I L).hom ≫ (hypercohomology_pushforwardIso j 4 C).hom =
    (hypercohomology_pushforwardIso k 6 T).hom ≫ (Q U 6).map (closedSingleTransport i hi).inv ≫
      (hypercohomology_pushforwardIso i 6 (c₂ S)).hom ≫ (Q S 6).map (singleShift S).hom ≫
      (globalShiftIso C).hom := by
  intro C L T
  let u := (closedSingleTransport i hi).inv
  let t := (derivedDirectImageRectangleIso i I j k hSquare).hom.app (c₂ S)
  let a := (directImageShift j).hom
  let v := (singleShift S).hom
  let w := ((R j).commShiftIso (-2 : ℤ)).hom.app C
  have ht : (Q A 6).map t ≫
        (hypercohomology_pushforwardIso I 6 ((R j).obj (c₂ S))).hom ≫
        (hypercohomology_pushforwardIso j 6 (c₂ S)).hom =
      (hypercohomology_pushforwardIso k 6 ((R i).obj (c₂ S))).hom ≫
        (hypercohomology_pushforwardIso i 6 (c₂ S)).hom := by
    let h := (derivedSections_pushforwardIso_rectangle i I j k hSquare (c₂ S)).symm
    change (H 6).map ((G A).map t) ≫ (H 6).map _ ≫ (H 6).map _ =
      (H 6).map _ ≫ (H 6).map _
    simpa only [Functor.map_comp,Iso.app_hom,Category.assoc,t] using congrArg (H 6).map h
  have hI : (Q A 6).map ((R I).map a) ≫
        (hypercohomology_pushforwardIso I 6 ((shift Z).obj L)).hom =
      (hypercohomology_pushforwardIso I 6 ((R j).obj (c₂ S))).hom ≫ (Q Z 6).map a := by
    let h := (derivedSections_pushforwardIso I).hom.naturality a
    change (H 6).map ((G A).map ((R I).map a)) ≫ (H 6).map _ =
      (H 6).map _ ≫ (H 6).map ((G Z).map a)
    simpa only [Functor.map_comp,Functor.comp_map,Iso.app_hom]
      using congrArg (H 6).map h
  have hj : (Q Z 6).map ((R j).map v) ≫
        (hypercohomology_pushforwardIso j 6 ((shift S).obj C)).hom =
      (hypercohomology_pushforwardIso j 6 (c₂ S)).hom ≫ (Q S 6).map v := by
    let h := (derivedSections_pushforwardIso j).hom.naturality v
    change (H 6).map ((G Z).map ((R j).map v)) ≫ (H 6).map _ =
      (H 6).map _ ≫ (H 6).map ((G S).map v)
    simpa only [Functor.map_comp,Functor.comp_map,Iso.app_hom]
      using congrArg (H 6).map h
  have hk : (Q A 6).map ((R k).map u) ≫
        (hypercohomology_pushforwardIso k 6 ((R i).obj (c₂ S))).hom =
      (hypercohomology_pushforwardIso k 6 T).hom ≫ (Q U 6).map u := by
    let h := (derivedSections_pushforwardIso k).hom.naturality u
    change (H 6).map ((G A).map ((R k).map u)) ≫ (H 6).map _ =
      (H 6).map _ ≫ (H 6).map ((G U).map u)
    simpa only [Functor.map_comp,Functor.comp_map,Iso.app_hom]
      using congrArg (H 6).map h
  change (Q A 6).map (((R k).map u ≫ t) ≫ (R I).map a) ≫
      ((hypercohomology_pushforwardIso I 6 ((shift Z).obj L)).hom ≫ (globalShiftIso L).hom) ≫
      (hypercohomology_pushforwardIso j 4 C).hom = _
  simp only [Functor.map_comp,Category.assoc]
  rw [reassoc_of% hI]
  change _ ≫ _ ≫ _ ≫ (Q Z 6).map ((R j).map v ≫ w) ≫ _ ≫ _ = _
  simp only [Functor.map_comp,Category.assoc]
  rw [globalShiftIso_pushforward j C,reassoc_of% hj,reassoc_of% ht,reassoc_of% hk]

/-- The ordinary restriction from the intrinsic Deligne complex and the
ambient lower-support restriction agree on global rational sections,
including removal of the normal degree shift. -/
theorem rationalDeligneRegularRestriction_global (hj : IsOpenEmbedding j) (hI : IsClosedEmbedding I) :
    let D := deligneComplex j hj 4
    let L := (R j).obj (constantRationalComplex S)
    let s := ((t Z).truncLEι 3).app L
    let a := (t A).truncLEι 5 |>.app (B i k)
    let e := rationalDeligneIsoOfRegularSquare i k j I hj hi hI hSquare
    let u := rationalFullSupportIsoOfRegularSquare i k j I hi hSquare
    (Q A 6).map a ≫ (Q A 6).map u.hom ≫ (rationalClosedShiftGlobalIso I L).hom ≫
      (hypercohomology_pushforwardIso j 4 (constantRationalComplex S)).hom =
    (Q A 6).map e.hom ≫ (rationalClosedShiftGlobalIso I D).hom ≫ (Q Z 4).map s ≫
      (hypercohomology_pushforwardIso j 4 (constantRationalComplex S)).hom := by
  intro D L s a e u
  have h : a ≫ u.hom = e.hom ≫ (R I).map ((shift Z).map s) :=
    (rationalDeligneIsoOfRegularSquare_inclusion i k j I hi hSquare hj hI).symm
  rw [← (Q A 6).map_comp_assoc, h, (Q A 6).map_comp_assoc,
    reassoc_of% globalClosedShiftIso_naturality I s]
  rfl

#print axioms rationalDeligneIsoOfRegularSquare_inclusion
#print axioms rationalDeligneRegularRestriction_global
#print axioms rationalFullSupportIsoOfRegularSquare_global

theorem rationalFullSupportIsoOfRegularSquare_factor :
    let C := constantRationalComplex S
    let T := (DerivedCategory.Plus.singleFunctor (RationalSheaves U) 2).obj
      ((P i).obj (constantRationalSheaf S))
    (Q A 6).map (rationalFullSupportIsoOfRegularSquare i k j I hi hSquare).hom ≫
      (rationalClosedShiftGlobalIso I ((R j).obj C)).hom ≫ (hypercohomology_pushforwardIso j 4 C).hom =
    (hypercohomology_pushforwardIso k 6 T).hom ≫ (rationalRegularDivisorCohomologyIso i hi).hom := by
  simpa only [rationalRegularDivisorCohomologyIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc] using
    rationalFullSupportIsoOfRegularSquare_global i k j I hi hSquare

end
end MumfordUpstream.CubicSupportDeligneComparison
