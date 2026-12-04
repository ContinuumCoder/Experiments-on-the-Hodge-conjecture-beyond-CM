import MumfordUpstream.RationalSingularAugmentationPullback
import MumfordUpstream.RationalFlasqueResolutionCohomology
import Mumford.FiniteDirectImage

/-! Rational singular cochains compare with sheaf resolutions over a
closed map with finite fibres. -/

namespace MumfordUpstream.RationalFiniteCochainTransfer

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.FiniteDirectImage
open Mumford.CurveConstantExtension
open MumfordUpstream.RationalSingularAugmentationPullback
open MumfordUpstream.RationalFlasqueResolutionCohomology
open MumfordUpstream.SingularSheafPullback MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.OpenSheafComparison
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ
abbrev LC (X : TopCat.{0}) := LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf Q X
private abbrev S (X : TopCat.{0}) := CoefficientSingularSheafResolution.coefficientSingularSheafComplex Q X
private abbrev F {X Y : TopCat.{0}} (f : X ⟶ Y) := rationalSheafPushforward f
private abbrev Fc {X Y : TopCat.{0}} (f : X ⟶ Y) := (F f).mapHomologicalComplex (.up ℕ)
private abbrev U {X Y : TopCat.{0}} (f : X ⟶ Y) (V : Opens Y) := (Opens.map f).obj V

private instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (F f).Additive where
  map_add := by intros; rfl

private instance pushforwardPreservesFiniteLimits {X Y : TopCat.{0}} (f : X ⟶ Y) :
    CategoryTheory.Limits.PreservesFiniteLimits (F f) := by
  let : (F f).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) f).isRightAdjoint
  infer_instance

/-- A finite closed map carries the actual augmented singular-cochain
resolution of its source to an exact augmented resolution on its target. -/
def finiteSingularResolution {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite) :
    Data ((F f).obj (LC X)) := by
  let P := F f
  let : P.PreservesEpimorphisms := finitePushforward_preservesEpimorphisms f hf hfin
  let : P.PreservesHomology := CategoryTheory.Functor.preservesHomology_of_preservesEpis_and_kernels P
  let : CategoryTheory.Limits.PreservesFiniteColimits P :=
    CategoryTheory.Functor.preservesFiniteColimits_of_preservesHomology P
  exact exactImage (rationalSingularResolution X) P

theorem finiteSingularResolution_augmentation {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite) :
    (finiteSingularResolution f hf hfin).augmentation = (F f).map (rationalSingularAugmentation X) := rfl

private theorem finiteSingularResolution_flasque {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite) (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((finiteSingularResolution f hf hfin).complex.X n) where
  epi i := (CoefficientSingularSheafResolution.coefficientSingularSheaf_flasque Q X n).epi
    (((Opens.map f).op).map i)

private def singularCompare (X : TopCat.{0}) [MetrizableSpace X] (V : Opens X) (n : ℕ) :
    Basic.singularCohomology Q (TopCat.of V) n ≅ (singularSheafSections Q X V).homology n := by
  let : MetricSpace X := metrizableSpaceMetric X
  let c := singularCochainsToOpenSheafSections Q X V
  have : QuasiIso c := quasiIso_singularCochainsToOpenSheafSections_of_paracompact ℚ X V
  exact isoOfQuasiIsoAt c n

/-- Singular cohomology over the actual inverse image of an open is
computed by the pushed-forward constant coefficient sheaf. -/
def finiteCochainIso {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    (V : Opens Y) (n : ℕ) :
    Basic.singularCohomology Q (TopCat.of (U f V)) n ≅
      (resolutionCohomology V n).obj ((F f).obj (LC X)) :=
  singularCompare X (U f V) n ≪≫
    flasqueSectionsIso (finiteSingularResolution f hf hfin) V
      (finiteSingularResolution_flasque f hf hfin) n

/-- Singular cohomology of the target open computes ordinary rational
sheaf cohomology of its locally constant coefficients. -/
def openCochainIso (Y : TopCat.{0}) [LocallyPathConnectedSpace Y]
    [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y] (V : Opens Y) (n : ℕ) :
    Basic.singularCohomology Q (TopCat.of V) n ≅ (resolutionCohomology V n).obj (LC Y) :=
  singularCompare Y V n ≪≫ flasqueSectionsIso (rationalSingularResolution Y) V
    (CoefficientSingularSheafResolution.coefficientSingularSheaf_flasque Q Y) n

/-- The comparison with the finite direct image carries the actual
singular pullback to the map on locally constant coefficients. -/
theorem finiteCochainIso_pullback {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    (V : Opens Y) (n : ℕ) :
    Functor.singularCohomologyPullback Q (inverseImageOpenMap f V) n ≫
      (finiteCochainIso f hf hfin V n).hom =
      (openCochainIso Y V n).hom ≫ (resolutionCohomology V n).map (lcRestriction f) := by
  let I := rationalSingularResolution Y
  let J := finiteSingularResolution f hf hfin
  let a := CoefficientSingularSheafResolution.coefficientSingularSheaf_flasque Q Y
  let b := finiteSingularResolution_flasque f hf hfin
  let s := singularSheafComplexPullback Q f
  have h₁ := flasqueSectionsIso_naturality I J (lcRestriction f) s
    (rationalSingularAugmentation_pullback f) V a b n
  have h₂ := congrArg (fun φ => homologyMap φ n) (singularSheafSectionsPullback_unit Q f V)
  change homologyMap (Functor.singularPullback Q (inverseImageOpenMap f V)) n ≫
    (homologyMap (singularCochainsToOpenSheafSections Q X (U f V)) n ≫
    (flasqueSectionsIso J V b n).hom) =
      (homologyMap (singularCochainsToOpenSheafSections Q Y V) n ≫
        (flasqueSectionsIso I V a n).hom) ≫ _
  rw [homologyMap_comp, homologyMap_comp] at h₂
  rw [← Category.assoc, ← h₂]
  simp only [Category.assoc]
  exact congrArg (homologyMap (singularCochainsToOpenSheafSections Q Y V) n ≫ ·) h₁

/-- The restriction of a commuting map over a common target to two
actual inverse image opens. -/
def mapOverOpen {X X' Y : TopCat.{0}} (r : X' ⟶ X) (f : X ⟶ Y) (g : X' ⟶ Y)
    (h : r ≫ f = g) (V : Opens Y) : TopCat.of (U g V) ⟶ TopCat.of (U f V) := by
  subst g
  exact inverseImageOpenMap r (U f V)

/-- The constant-coefficient morphism on the target of a commuting map
over (Y). -/
def mapOverLC {X X' Y : TopCat.{0}} (r : X' ⟶ X) (f : X ⟶ Y) (g : X' ⟶ Y)
    (h : r ≫ f = g) : (F f).obj (LC X) ⟶ (F g).obj (LC X') := by
  subst g
  exact (F f).map (lcRestriction r)

theorem mapOverOpen_apply {X X' Y : TopCat.{0}} (r : X' ⟶ X) (f : X ⟶ Y) (g : X' ⟶ Y)
    (h : r ≫ f = g) (V : Opens Y) (x : U g V) :
    (mapOverOpen r f g h V x).val = r x.val := by
  subst g
  rfl

theorem mapOverLC_apply {X X' Y : TopCat.{0}} (r : X' ⟶ X) (f : X ⟶ Y) (g : X' ⟶ Y)
    (h : r ≫ f = g) (V : Opens Y) (a : LocallyConstant (U f V) ℚ) (x : U g V) :
    (show LocallyConstant (U g V) ℚ from (mapOverLC r f g h).hom.app (op V) a) x =
      a (mapOverOpen r f g h V x) := by
  subst g
  rfl

/-- Pointwise evaluation on every inverse image open determines the
constant-coefficient morphism of a map over the common target. -/
theorem eq_mapOverLC_of_apply {X X' Y : TopCat.{0}} (r : X' ⟶ X) (f : X ⟶ Y) (g : X' ⟶ Y)
    (h : r ≫ f = g) (u : (F f).obj (LC X) ⟶ (F g).obj (LC X'))
    (hu : ∀ (V : Opens Y) (a : LocallyConstant (U f V) ℚ) (x : U g V),
      (show LocallyConstant (U g V) ℚ from u.hom.app (op V) a) x =
        a (mapOverOpen r f g h V x)) : u = mapOverLC r f g h := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LocallyConstant.ext
  intro x
  exact (hu V.unop a x).trans (mapOverLC_apply r f g h V.unop a x).symm

private def mapOverComplex {X X' Y : TopCat.{0}} (r : X' ⟶ X) (f : X ⟶ Y) (g : X' ⟶ Y)
    (h : r ≫ f = g) : (Fc f).obj (S X) ⟶ (Fc g).obj (S X') := by
  subst g
  exact (Fc f).map (singularSheafComplexPullback Q r)

private theorem mapOverComplex_augmentation {X X' Y : TopCat.{0}} (r : X' ⟶ X)
    (f : X ⟶ Y) (g : X' ⟶ Y) (h : r ≫ f = g) :
    (F f).map (rationalSingularAugmentation X) ≫ (mapOverComplex r f g h).f 0 =
      mapOverLC r f g h ≫ (F g).map (rationalSingularAugmentation X') := by
  subst g
  change (F f).map (rationalSingularAugmentation X) ≫ (F f).map (singularSheafDegreePullback Q r 0) =
    (F f).map (lcRestriction r) ≫ (F f).map ((F r).map (rationalSingularAugmentation X'))
  rw [← (F f).map_comp, ← (F f).map_comp, rationalSingularAugmentation_pullback]

private theorem mapOverComplex_sections_unit {X X' Y : TopCat.{0}} (r : X' ⟶ X)
    (f : X ⟶ Y) (g : X' ⟶ Y) (h : r ≫ f = g) (V : Opens Y) :
    singularCochainsToOpenSheafSections Q X (U f V) ≫
      ((rationalSheafSections V).mapHomologicalComplex (.up ℕ)).map (mapOverComplex r f g h) =
    Functor.singularPullback Q (mapOverOpen r f g h V) ≫
      singularCochainsToOpenSheafSections Q X' (U g V) := by
  subst g
  exact singularSheafSectionsPullback_unit Q r (U f V)

/-- The finite direct image comparison respects actual singular
pullbacks between the inverse images of each open. -/
theorem finiteCochainIso_mapOver {X X' Y : TopCat.{0}} [T2Space X] [T2Space X']
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace X'] [StronglyLocallyContractibleSpace X'] [MetrizableSpace X']
    (r : X' ⟶ X) (f : X ⟶ Y) (g : X' ⟶ Y) (h : r ≫ f = g)
    (hf : IsClosedMap f) (hfinf : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    (hg : IsClosedMap g) (hfing : ∀ y : Y, (g ⁻¹' ({y} : Set Y)).Finite)
    (V : Opens Y) (n : ℕ) :
    Functor.singularCohomologyPullback Q (mapOverOpen r f g h V) n ≫
      (finiteCochainIso g hg hfing V n).hom =
      (finiteCochainIso f hf hfinf V n).hom ≫ (resolutionCohomology V n).map (mapOverLC r f g h) := by
  let I := finiteSingularResolution f hf hfinf
  let J := finiteSingularResolution g hg hfing
  let a := finiteSingularResolution_flasque f hf hfinf
  let b := finiteSingularResolution_flasque g hg hfing
  let s := mapOverComplex r f g h
  have h₁ := flasqueSectionsIso_naturality I J (mapOverLC r f g h) s
    (mapOverComplex_augmentation r f g h) V a b n
  have h₂ := congrArg (fun φ => homologyMap φ n) (mapOverComplex_sections_unit r f g h V)
  change homologyMap (Functor.singularPullback Q (mapOverOpen r f g h V)) n ≫
    (homologyMap (singularCochainsToOpenSheafSections Q X' (U g V)) n ≫
    (flasqueSectionsIso J V b n).hom) =
      (homologyMap (singularCochainsToOpenSheafSections Q X (U f V)) n ≫
        (flasqueSectionsIso I V a n).hom) ≫ _
  rw [homologyMap_comp, homologyMap_comp] at h₂
  rw [← Category.assoc, ← h₂]
  simp only [Category.assoc]
  exact congrArg (homologyMap (singularCochainsToOpenSheafSections Q X (U f V)) n ≫ ·) h₁

/-- A coefficient-level norm operator for the actual finite map induces
descent of invariant singular classes in every degree. -/
theorem exists_singular_pullback_of_invariant {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    {ι : Type} [Fintype ι] [Nonempty ι] (r : ι → (X ⟶ X)) (hr : ∀ i, r i ≫ f = f)
    (tr : (F f).obj (LC X) ⟶ LC Y)
    (htr : tr ≫ lcRestriction f = ∑ i, mapOverLC (r i) f f (hr i))
    (V : Opens Y) (n : ℕ) (a : Basic.singularCohomology Q (TopCat.of (U f V)) n)
    (ha : ∀ i, Functor.singularCohomologyPullback Q (mapOverOpen (r i) f f (hr i) V) n a = a) :
    ∃ b : Basic.singularCohomology Q (TopCat.of V) n,
      Functor.singularCohomologyPullback Q (inverseImageOpenMap f V) n b = a := by
  let E := finiteCochainIso f hf hfin V n
  let F₀ := openCochainIso Y V n
  let H := resolutionCohomology V n
  let a₀ := E.hom a
  let c : ℚ := Fintype.card ι
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hI (i : ι) : (H.map (mapOverLC (r i) f f (hr i))) a₀ = a₀ := by
    have e := ConcreteCategory.congr_hom (finiteCochainIso_mapOver (r i) f f (hr i)
      hf hfin hf hfin V n) a
    change E.hom (Functor.singularCohomologyPullback Q (mapOverOpen (r i) f f (hr i) V) n a)
      = (H.map (mapOverLC (r i) f f (hr i))) a₀ at e
    rw [ha] at e
    exact e.symm
  have hs : (H.map (lcRestriction f)) ((H.map tr) a₀) = c • a₀ := by
    have e : H.map (tr ≫ lcRestriction f) = ∑ i, H.map (mapOverLC (r i) f f (hr i)) := by
      rw [htr, Functor.map_sum]
    rw [H.map_comp] at e
    apply (ConcreteCategory.congr_hom e a₀).trans
    have hz : ((∑ i, H.map (mapOverLC (r i) f f (hr i))).hom) =
        ∑ i, (H.map (mapOverLC (r i) f f (hr i))).hom := by simp
    change ((∑ i, H.map (mapOverLC (r i) f f (hr i))).hom) a₀ = _
    rw [hz, LinearMap.sum_apply]
    change (∑ i, ((H.map (mapOverLC (r i) f f (hr i)))) a₀) = _
    simp only [hI, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ]
    rfl
  let b₀ := c⁻¹ • (H.map tr) a₀
  refine ⟨F₀.inv b₀, ?_⟩
  apply (ModuleCat.mono_iff_injective E.hom).mp inferInstance
  have e := ConcreteCategory.congr_hom (finiteCochainIso_pullback f hf hfin V n) (F₀.inv b₀)
  change E.hom (Functor.singularCohomologyPullback Q (inverseImageOpenMap f V) n (F₀.inv b₀))
    = (H.map (lcRestriction f)) (F₀.hom (F₀.inv b₀)) at e
  rw [show F₀.hom (F₀.inv b₀) = b₀ from ConcreteCategory.congr_hom F₀.inv_hom_id b₀] at e
  refine e.trans ?_
  change (H.map (lcRestriction f)).hom (c⁻¹ • (H.map tr) a₀) = a₀
  rw [map_smul, show (H.map (lcRestriction f)).hom ((H.map tr) a₀) = c • a₀ from hs,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

#print axioms finiteCochainIso_pullback
#print axioms finiteCochainIso_mapOver
#print axioms exists_singular_pullback_of_invariant

private def ontoWhole {X : TopCat.{0}} (V : Opens X) (hV : ∀ x : X, x ∈ V) :
    TopCat.of V ≅ X where
  hom := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  inv := TopCat.ofHom ⟨fun x => ⟨x, hV x⟩, continuous_id.subtype_mk _⟩
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

private abbrev H (X : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q X n
private abbrev pull {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : H Z n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

private theorem pull_id (X : TopCat.{0}) (n : ℕ) (a : H X n) : pull (𝟙 X) n a = a :=
  ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_id Q X n) a

/-- The invariant descent statement for the entire source and target. -/
theorem exists_singular_global_pullback_of_invariant {X Y : TopCat.{0}} [T2Space X]
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
    (f : X ⟶ Y) (hf : IsClosedMap f) (hfin : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    {ι : Type} [Fintype ι] [Nonempty ι] (r : ι → (X ⟶ X)) (hr : ∀ i, r i ≫ f = f)
    (tr : (F f).obj (LC X) ⟶ LC Y)
    (htr : tr ≫ lcRestriction f = ∑ i, mapOverLC (r i) f f (hr i))
    (n : ℕ) (a : H X n) (ha : ∀ i, pull (r i) n a = a) : ∃ b : H Y n, pull f n b = a := by
  let V : Opens Y := ⊤
  let e := ontoWhole (U f V) (fun _ => trivial)
  let e' := ontoWhole V (fun _ => trivial)
  let t := inverseImageOpenMap f V
  have hresp (i : ι) : mapOverOpen (r i) f f (hr i) V ≫ e.hom = e.hom ≫ r i := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact mapOverOpen_apply _ _ _ _ _
  have ha' (i : ι) : pull (mapOverOpen (r i) f f (hr i) V) n (pull e.hom n a) = pull e.hom n a := by
    rw [pull_comp, hresp, ← pull_comp, ha]
  obtain ⟨b, hb⟩ := exists_singular_pullback_of_invariant f hf hfin r hr tr htr V n (pull e.hom n a) ha'
  have hq : t ≫ e'.hom = e.hom ≫ f := rfl
  refine ⟨pull e'.inv n b, ?_⟩
  have hinj : Function.Injective (pull e.hom n) := by
    intro x y h
    have he := congrArg (pull e.inv n) h
    rw [pull_comp e.inv e.hom n x, pull_comp e.inv e.hom n y, e.inv_hom_id, pull_id, pull_id] at he
    exact he
  apply hinj
  rw [pull_comp e.hom f, ← hq, ← pull_comp t e'.hom,
    pull_comp e'.hom e'.inv n b, e'.hom_inv_id, pull_id]
  exact hb

#print axioms exists_singular_global_pullback_of_invariant

end

end MumfordUpstream.RationalFiniteCochainTransfer
