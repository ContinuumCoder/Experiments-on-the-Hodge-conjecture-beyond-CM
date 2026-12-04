import MumfordUpstream.CurveFinitePunctures
import MumfordUpstream.DerivedExactTruncationNaturality
import Mumford.CurveSheafLifting
import Mumford.FiniteDirectImage

/-! # Compact image for the actual cohomology of a finite cover

For a map extending over compactifications, the degree-zero part of the
derived open direct image of the cover's local system recovers the compact
curve contribution. Both cohomology comparisons come from the actual
direct images on the four spaces of the square.
-/

namespace MumfordUpstream.CurveCoverCompactImage

open CategoryTheory Limits Functor Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.CurveCompactImage Mumford.CurveDerivedPushforward Mumford.FiniteDirectImage
open Mumford.CurveConstantExtension MumfordUpstream.CurveFinitePunctures
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.DerivedExactTruncationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev H (X : TopCat.{0}) := rationalHypercohomology X 1

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)

local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint

local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance {A B : TopCat.{0}} (g : A ⟶ B) : (rationalSheafPushforward g).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    rfl

local instance {A B : TopCat.{0}} (g : A ⟶ B) : (rationalSheafPushforward g).IsRightAdjoint :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction Coeff g).isRightAdjoint

/-- A closed map with finite fibers has exact rational direct image. -/
theorem finitePushforward_preservesFiniteColimits {A B : TopCat.{0}} [T2Space A]
    (g : A ⟶ B) (hg : IsClosedMap g) (hfin : ∀ b : B, (g ⁻¹' ({b} : Set B)).Finite) :
    PreservesFiniteColimits (rationalSheafPushforward g) := by
  let F := rationalSheafPushforward g
  let : F.PreservesEpimorphisms := finitePushforward_preservesEpimorphisms g hg hfin
  let : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  exact Functor.preservesFiniteColimits_of_preservesHomology F

private abbrev single (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (RationalSheaves X) 0

/-- Degree-one cohomology of the extension to `B`, formed using the
degree-zero truncation of the actual derived direct image of the coefficients. -/
def parabolicInclusion {S B : TopCat.{0}} (j : S ⟶ B) (F : RationalSheaves S) :
    (H B).obj ((t B).truncLE 0 |>.obj ((derivedRationalPushforward j).obj ((single S).obj F))) ⟶
      rationalSheafCohomology S 1 F :=
  (H B).map ((t B).truncLEι 0 |>.app ((derivedRationalPushforward j).obj ((single S).obj F))) ≫
    (hypercohomology_pushforwardIso j 1 ((single S).obj F)).hom

/-- The compact image is a subspace of actual degree-one cohomology on the open. -/
def parabolicImage {S B : TopCat.{0}} (j : S ⟶ B) (F : RationalSheaves S) :
    Submodule ℚ (rationalSheafCohomology S 1 F) := (parabolicInclusion j F).hom.range

/-- A coefficient map acts on the actual parabolic cohomology groups. -/
def parabolicCohomologyMap {S B : TopCat.{0}} (j : S ⟶ B)
    {F G : RationalSheaves S} (a : F ⟶ G) :
    (H B).obj ((t B).truncLE 0 |>.obj ((derivedRationalPushforward j).obj ((single S).obj F))) ⟶
      (H B).obj ((t B).truncLE 0 |>.obj ((derivedRationalPushforward j).obj ((single S).obj G))) :=
  (single S ⋙ derivedRationalPushforward j ⋙ (t B).truncLE 0 ⋙ H B).map a

/-- The parabolic inclusion is compatible with the ordinary map on the
open determined by the same morphism of sheaves. -/
theorem parabolicInclusion_naturality {S B : TopCat.{0}} (j : S ⟶ B)
    {F G : RationalSheaves S} (a : F ⟶ G) :
    parabolicCohomologyMap j a ≫ parabolicInclusion j G =
      parabolicInclusion j F ≫ Mumford.CurveSheafLifting.sheafCohomologyMap a 1 := by
  let J := derivedRationalPushforward j
  let truncInclusion := (t B).truncLEι 0
  let b := (single S).map a
  let eF := hypercohomology_pushforwardIso j 1 ((single S).obj F)
  let eG := hypercohomology_pushforwardIso j 1 ((single S).obj G)
  let iF : _ ⟶ J.obj ((single S).obj F) := truncInclusion.app (J.obj ((single S).obj F))
  let iG : _ ⟶ J.obj ((single S).obj G) := truncInclusion.app (J.obj ((single S).obj G))
  have hn : ((t B).truncLE 0).map (J.map b) ≫ iG = iF ≫ J.map b := truncInclusion.naturality (J.map b)
  have hN : (H B).map (J.map b) ≫ eG.hom = eF.hom ≫ (H S).map b := by
    let c := derivedSections_pushforwardIso j
    have h := congrArg (DerivedCategory.Plus.homologyFunctor Coeff 1).map (c.hom.naturality b)
    change (DerivedCategory.Plus.homologyFunctor Coeff 1).map
        ((derivedRationalGlobalSections B).map (J.map b) ≫ c.hom.app ((single S).obj G)) =
      (DerivedCategory.Plus.homologyFunctor Coeff 1).map
        (c.hom.app ((single S).obj F) ≫ (derivedRationalGlobalSections S).map b) at h
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  change (H B).map (((t B).truncLE 0).map (J.map b)) ≫ (H B).map iG ≫ eG.hom =
    ((H B).map iF ≫ eF.hom) ≫ (H S).map b
  rw [← Functor.map_comp_assoc, hn, Functor.map_comp, Category.assoc, hN, Category.assoc]

/-- If the coefficient epimorphism splits, its parabolic image surjects
onto the parabolic image of the quotient. The lift is obtained on the
compact base by applying the splitting before returning to the open. -/
theorem parabolicImage_map_eq_of_rightInverse {S B : TopCat.{0}} (j : S ⟶ B)
    {F G : RationalSheaves S} (a : F ⟶ G) (s : G ⟶ F) (h : s ≫ a = 𝟙 G) :
    (parabolicImage j F).map (Mumford.CurveSheafLifting.sheafCohomologyMap a 1).hom =
      parabolicImage j G := by
  let A := single S ⋙ derivedRationalPushforward j ⋙ (t B).truncLE 0 ⋙ H B
  have hs : parabolicCohomologyMap j s ≫ parabolicCohomologyMap j a = 𝟙 _ := by
    change A.map s ≫ A.map a = 𝟙 _
    rw [← Functor.map_comp, h]
    exact A.map_id G
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨parabolicCohomologyMap j a z,
      ConcreteCategory.congr_hom (parabolicInclusion_naturality j a) z⟩
  · rintro ⟨z, rfl⟩
    let y := parabolicCohomologyMap j s z
    refine ⟨parabolicInclusion j F y, ⟨y, rfl⟩, ?_⟩
    have he : parabolicCohomologyMap j a y = z := ConcreteCategory.congr_hom hs z
    have h' := ConcreteCategory.congr_hom (parabolicInclusion_naturality j a) y
    change parabolicInclusion j G (parabolicCohomologyMap j a y) =
      Mumford.CurveSheafLifting.sheafCohomologyMap a 1 (parabolicInclusion j F y) at h'
    rw [he] at h'
    exact h'.symm

private def constantCompactTruncationIso {U X : TopCat.{0}} (i : U ⟶ X)
    (hi : Topology.IsOpenEmbedding i) (h : HasConnectedPreimageBasis i) :
    constantRationalComplex X ≅ (t X).truncLE 0 |>.obj
      ((derivedRationalPushforward i).obj (constantRationalComplex U)) := by
  let T := (openSupportSheafTriangle i).triangle
  let T' := T.rotate
  have h₀ := derivedRestriction_degreeZero_isIso i hi (constantSheafRestriction_isIso i h)
  let : T.obj₁.IsGE 2 := support_isGE_two_of_degreeZeroIso i h₀
  let : T'.obj₃.IsGE (0 + 1) := (t X).isGE_shift T.obj₁ 2 1 (0 + 1) (by decide)
  let : T'.obj₁.IsLE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)).IsLE 0)
  exact lowerTruncationOfDistinguished T' 0 (rot_of_distTriang _ (openSupportSheafTriangle i).distinguished)

private theorem constantCompactTruncationIso_inclusion {U X : TopCat.{0}} (i : U ⟶ X)
    (hi : Topology.IsOpenEmbedding i) (h : HasConnectedPreimageBasis i) :
    (constantCompactTruncationIso i hi h).hom ≫
      ((t X).truncLEι 0).app ((derivedRationalPushforward i).obj (constantRationalComplex U)) =
    derivedConstantRestriction i := by
  let T' := ((openSupportSheafTriangle i).triangle).rotate
  have h₀ := derivedRestriction_degreeZero_isIso i hi (constantSheafRestriction_isIso i h)
  let : (openSupportSheafTriangle i).triangle.obj₁.IsGE 2 := support_isGE_two_of_degreeZeroIso i h₀
  let : T'.obj₃.IsGE (0 + 1) :=
    (t X).isGE_shift (openSupportSheafTriangle i).triangle.obj₁ 2 1 (0 + 1) (by decide)
  let : T'.obj₁.IsLE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)).IsLE 0)
  exact lowerTruncationOfDistinguished_hom_comp_ι T' 0
    (rot_of_distTriang _ (openSupportSheafTriangle i).distinguished)

section CoverSquare

variable {U X S B : TopCat.{0}} [T2Space U] [T2Space X]
  (i : U ⟶ X) (j : S ⟶ B) (f : U ⟶ S) (g : X ⟶ B) (comm : i ≫ g = f ≫ j)
  (hf : IsClosedMap f) (hfin : ∀ s : S, (f ⁻¹' ({s} : Set S)).Finite)
  (hg : IsClosedMap g) (hgin : ∀ b : B, (g ⁻¹' ({b} : Set B)).Finite)

private abbrev C := (rationalSheafPushforward f).obj (constantRationalSheaf U)
private abbrev A := (derivedRationalPushforward i).obj (constantRationalComplex U)
private abbrev D := (derivedRationalPushforward j).obj ((single S).obj (C f))

include hg hgin in
private def derivedCoverSquareIso : derivedRationalPushforward i ⋙ derivedRationalPushforward g ≅
    derivedRationalPushforward f ⋙ derivedRationalPushforward j := by
  let : PreservesFiniteColimits (rationalSheafPushforward g) := finitePushforward_preservesFiniteColimits g hg hgin
  let : (rationalSheafPushforward f).PreservesInjectiveObjects := rationalPushforward_preservesInjectives f
  exact (rightDerivedCompositionIsoOfExact (rationalSheafPushforward i) (rationalSheafPushforward g)).symm ≪≫
    rightDerivedNatIso (rationalSheafPushforwardCompIso i g ≪≫
      eqToIso (congrArg rationalSheafPushforward comm) ≪≫ (rationalSheafPushforwardCompIso f j).symm) ≪≫
    rightDerivedCompositionIsoOfPreservesInjectives (rationalSheafPushforward f) (rationalSheafPushforward j)

include hf hfin hg hgin in
/-- The derived compactification rectangle expressed by the actual
degree-zero finite direct image on the open cover. -/
def directImageCoverSquareIso : (derivedRationalPushforward g).obj (A i) ≅ D j f := by
  let : PreservesFiniteColimits (rationalSheafPushforward f) := finitePushforward_preservesFiniteColimits f hf hfin
  exact (derivedCoverSquareIso i j f g comm hg hgin).app (constantRationalComplex U) ≪≫
    (derivedRationalPushforward j).mapIso (rightDerivedSingleTransport (rationalSheafPushforward f) (Iso.refl _) 0)

include hf hfin hg hgin in
/-- The cohomology of the local system is identified with the cohomology of
the open covering curve by the map coming from its compactification square. -/
def coverOpenCohomologyIso : rationalSheafCohomology S 1 (C f) ≅
    rationalSheafCohomology U 1 (constantRationalSheaf U) :=
  (hypercohomology_pushforwardIso j 1 ((single S).obj (C f))).symm ≪≫
    (H B).mapIso (directImageCoverSquareIso i j f g comm hf hfin hg hgin).symm ≪≫
    hypercohomology_pushforwardIso g 1 (A i) ≪≫
    hypercohomology_pushforwardIso i 1 (constantRationalComplex U)

include hf hfin hg hgin in
/-- The compact covering curve computes the parabolic term on the base. -/
def coverCompactCohomologyIso (hi : Topology.IsOpenEmbedding i)
    (h : HasConnectedPreimageBasis i) :
    rationalSheafCohomology X 1 (constantRationalSheaf X) ≅ (H B).obj ((t B).truncLE 0 |>.obj (D j f)) := by
  let : PreservesFiniteColimits (rationalSheafPushforward g) := finitePushforward_preservesFiniteColimits g hg hgin
  exact (H X).mapIso (constantCompactTruncationIso i hi h) ≪≫
    (hypercohomology_pushforwardIso g 1 ((t X).truncLE 0 |>.obj (A i))).symm ≪≫
    (H B).mapIso (rightDerivedExactTruncLEIso (rationalSheafPushforward g) (A i) 0) ≪≫
    (H B).mapIso ((t B).truncLE 0 |>.mapIso (directImageCoverSquareIso i j f g comm hf hfin hg hgin))

include hf hfin hg hgin in
theorem coverCompactCohomologyIso_inclusion (hi : Topology.IsOpenEmbedding i)
    (h : HasConnectedPreimageBasis i) :
    (coverCompactCohomologyIso i j f g comm hf hfin hg hgin hi h).hom ≫ parabolicInclusion j (C f) ≫
      (coverOpenCohomologyIso i j f g comm hf hfin hg hgin).hom =
    restrictCohomology i hi 1 := by
  let : PreservesFiniteColimits (rationalSheafPushforward g) := finitePushforward_preservesFiniteColimits g hg hgin
  let Gi := derivedRationalPushforward g
  let e := directImageCoverSquareIso i j f g comm hf hfin hg hgin
  let X₀ := constantCompactTruncationIso i hi h
  let eT := rightDerivedExactTruncLEIso (rationalSheafPushforward g) (A i) 0
  let inclX : ((t X).truncLE 0).obj (A i) ⟶ A i := ((t X).truncLEι 0).app (A i)
  let inclB : ((t B).truncLE 0).obj (D j f) ⟶ D j f := ((t B).truncLEι 0).app (D j f)
  let inclG : ((t B).truncLE 0).obj (Gi.obj (A i)) ⟶ Gi.obj (A i) := ((t B).truncLEι 0).app (Gi.obj (A i))
  let trunc := (t B).truncLE 0
  let g₀ := hypercohomology_pushforwardIso g 1 ((t X).truncLE 0 |>.obj (A i))
  let g₁ := hypercohomology_pushforwardIso g 1 (A i)
  let j₁ := hypercohomology_pushforwardIso j 1 ((single S).obj (C f))
  let i₁ := hypercohomology_pushforwardIso i 1 (constantRationalComplex U)
  have hB : trunc.map e.hom ≫ inclB = inclG ≫ e.hom := ((t B).truncLEι 0).naturality e.hom
  have hG : eT.hom ≫ inclG = Gi.map inclX := rightDerivedExactTruncLEIso_hom_comp_ι _ _ _
  have hM : eT.hom ≫ trunc.map e.hom ≫ inclB ≫ e.inv = Gi.map inclX := by
    rw [← Category.assoc (trunc.map e.hom), hB, Category.assoc, e.hom_inv_id, Category.comp_id, hG]
  have hN : (H B).map (Gi.map inclX) ≫ g₁.hom = g₀.hom ≫ (H X).map inclX := by
    have hn := (derivedSections_pushforwardIso g).hom.naturality inclX
    have hh := congrArg (DerivedCategory.Plus.homologyFunctor Coeff 1).map hn
    change (DerivedCategory.Plus.homologyFunctor Coeff 1).map
        ((derivedRationalGlobalSections B).map (Gi.map inclX) ≫
          (derivedSections_pushforwardIso g).hom.app (A i)) =
      (DerivedCategory.Plus.homologyFunctor Coeff 1).map
        ((derivedSections_pushforwardIso g).hom.app (((t X).truncLE 0).obj (A i)) ≫
          (derivedRationalGlobalSections X).map inclX) at hh
    rw [Functor.map_comp, Functor.map_comp] at hh
    exact hh
  have hX : X₀.hom ≫ inclX = derivedConstantRestriction i := constantCompactTruncationIso_inclusion i hi h
  change (H X).map X₀.hom ≫ g₀.inv ≫ (H B).map eT.hom ≫ (H B).map (trunc.map e.hom) ≫
    (H B).map inclB ≫ j₁.hom ≫ j₁.inv ≫ (H B).map e.inv ≫ g₁.hom ≫ i₁.hom = _
  simp only [Iso.hom_inv_id_assoc]
  simp only [← Functor.map_comp_assoc]
  rw [hM, ← Category.assoc ((H B).map (Gi.map inclX)) g₁.hom i₁.hom, hN]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, hX]
  change (H X).map (derivedConstantRestriction i) ≫ i₁.hom =
    (DerivedCategory.Plus.homologyFunctor Coeff 1).map
      ((derivedRationalGlobalSections X).map (derivedConstantRestriction i) ≫
        (derivedSections_pushforwardIso i).hom.app (constantRationalComplex U))
  exact (Functor.map_comp (DerivedCategory.Plus.homologyFunctor Coeff 1) _ _).symm

include hf hfin hg hgin in
/-- On the covering curve the parabolic image is exactly the native
compact restriction image. -/
theorem map_parabolicImage_eq_compactImage (hi : Topology.IsOpenEmbedding i)
    (h : HasConnectedPreimageBasis i) :
    (parabolicImage j (C f)).map (coverOpenCohomologyIso i j f g comm hf hfin hg hgin).hom.hom =
      (restrictCohomology i hi 1).hom.range := by
  let e₀ := coverCompactCohomologyIso i j f g comm hf hfin hg hgin hi h
  let e₁ := coverOpenCohomologyIso i j f g comm hf hfin hg hgin
  let a := parabolicInclusion j (C f)
  let r := restrictCohomology i hi 1
  have hc : e₀.hom ≫ a ≫ e₁.hom = r :=
    coverCompactCohomologyIso_inclusion i j f g comm hf hfin hg hgin hi h
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨e₀.inv z, ?_⟩
    have he : e₀.hom (e₀.inv z) = z := ConcreteCategory.congr_hom e₀.inv_hom_id z
    have hr := ConcreteCategory.congr_hom hc (e₀.inv z)
    change e₁.hom (a (e₀.hom (e₀.inv z))) = r (e₀.inv z) at hr
    rw [he] at hr
    exact hr.symm
  · rintro ⟨z, rfl⟩
    refine ⟨a (e₀.hom z), ⟨e₀.hom z, rfl⟩, ?_⟩
    exact ConcreteCategory.congr_hom hc z

end CoverSquare

/-- For actual finite punctures on the compact covering curve, the
parabolic classes are detected by the native point boundaries. -/
theorem map_parabolicImage_eq_punctureKernel {X S B : TopCat.{0}} [T2Space X] [ChartedSpace ℂ X]
    {ι : Type} [Finite ι] (p : ι → X) (j : S ⟶ B) (g : X ⟶ B)
    (hg : IsClosedMap g) (hgin : ∀ b : B, (g ⁻¹' ({b} : Set B)).Finite) :
    let U : Opens X := ⟨(Set.range p)ᶜ, (Set.finite_range p).isClosed.isOpen_compl⟩
    letI : T2Space ((Opens.toTopCat X).obj U) := inferInstanceAs (T2Space U)
    ∀ (f : (Opens.toTopCat X).obj U ⟶ S) (comm : U.inclusion' ≫ g = f ≫ j)
      (hf : IsCoveringMap f) (hfin : ∀ s : S, (f ⁻¹' ({s} : Set S)).Finite),
    (parabolicImage j (C f)).map
      (coverOpenCohomologyIso U.inclusion' j f g comm (finiteCover_isClosedMap hf hfin) hfin hg hgin).hom.hom =
      (punctureBoundary U.inclusion' U.isOpenEmbedding p).ker := by
  dsimp only
  intro f comm hf hfin
  let U : Opens X := ⟨(Set.range p)ᶜ, (Set.finite_range p).isClosed.isOpen_compl⟩
  letI : T2Space ((Opens.toTopCat X).obj U) := inferInstanceAs (T2Space U)
  exact (map_parabolicImage_eq_compactImage U.inclusion' j f g comm (finiteCover_isClosedMap hf hfin)
    hfin hg hgin U.isOpenEmbedding
    (finitePunctures_hasConnectedPreimageBasis (Set.range p) (Set.finite_range p))).trans
      (finitePunctures_compactImage p)

#print axioms coverOpenCohomologyIso
#print axioms coverCompactCohomologyIso_inclusion
#print axioms map_parabolicImage_eq_compactImage
#print axioms parabolicInclusion_naturality
#print axioms parabolicImage_map_eq_of_rightInverse
#print axioms map_parabolicImage_eq_punctureKernel

end

end MumfordUpstream.CurveCoverCompactImage
