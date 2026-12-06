import MumfordUpstream.ComplexPointPullback
import MumfordUpstream.ProperOpenPushPull

/-! The image of compact Betti cohomology on a common open is
unchanged by a marked proper modification. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.BettiPushforwardOpen MumfordUpstream.ProperOpenPushPull
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev H (A : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q A n
private abbrev pull {A B : TopCat.{0}} (f : A ⟶ B) (n : ℕ) :=
  Functor.singularCohomologyPullback Q f n
private abbrev points {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

private theorem pull_comp {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) (a : H C n) :
    pull f n (pull g n a) = pull (f ≫ g) n a :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g n) a).symm

private theorem pull_id (A : TopCat.{0}) (n : ℕ) (a : H A n) : pull (𝟙 A) n a = a :=
  ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_id Q A n) a

private theorem pull_iso_injective {A B : TopCat.{0}} (e : A ≅ B) (n : ℕ) :
    Function.Injective (pull e.hom n) := by
  intro a b h
  have he := congrArg (pull e.inv n) h
  rw [pull_comp e.inv e.hom n a, pull_comp e.inv e.hom n b, e.inv_hom_id] at he
  simpa only [pull_id] using he

private def chartIso {A B : TopCat.{0}} (j : A ⟶ B) (hj : IsOpenEmbedding j)
    (U : Opens B) (hU : range j = (U : Set _)) : A ≅ TopCat.of U :=
  TopCat.isoOfHomeo (hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hU))

private theorem chartIso_comp {A B : TopCat.{0}} (j : A ⟶ B) (hj : IsOpenEmbedding j)
    (U : Opens B) (hU : range j = (U : Set _)) :
    (chartIso j hj U hU).hom ≫ U.inclusion' = j := rfl

/-- Restriction of the normalized pushforward along a proper modification
agrees with restriction on the marked open. -/
theorem restriction_eq_normalized_pushforward_of_marked_properModification
    {X Y : Variety} {S : CS}
    (f : X.toOver ⟶ Y.toOver) (i : S ⟶ X.toOver) (j : S ⟶ Y.toOver)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (hSquare : IsPullback (𝟙 S.left) i.left j.left f.left) (hProper : IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (hDegree : f.left.residueDegree (genericPoint X.carrier) ≠ 0)
    (n m : ℕ) (hX : n + m = 2 * X.complexDimension) (hY : n + m = 2 * Y.complexDimension)
    (x : X.rationalCohomology n) :
    pull (points j) n ((f.left.residueDegree (genericPoint X.carrier) : ℚ)⁻¹ •
      pushforward f n n m hX hY x) = pull (points i) n x := by
  have hcomp : i ≫ f = j := Over.OverMorphism.ext (hSquare.w.symm.trans (Category.id_comp _))
  let M := TopCat.of X.analyticSpace
  let N := TopCat.of Y.analyticSpace
  let T := schemeComplexPointsFunctor.obj S
  let i' : T ⟶ M := points i
  let j' : T ⟶ N := points j
  let f' : M ⟶ N := pointsMap f
  have hi' : IsOpenEmbedding i' := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i
  have hj' : IsOpenEmbedding j' := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j
  have hPoints : i' ≫ f' = j' := by
    change points i ≫ points f = points j
    rw [← schemeComplexPointsFunctor.map_comp, hcomp]
  let V : Opens N := ⟨range j', hj'.isOpen_range⟩
  let U : Opens M := (Opens.map f').obj V
  let a : TopCat.of U ⟶ TopCat.of V := inverseImageOpenMap f' V
  have hU : range i' = U.1 := complexPoint_range_eq_preimage_of_pullback (𝟙 S) i j f hSquare
  let e := chartIso i' hi' U hU
  let e' := chartIso j' hj' V rfl
  have he : e.hom ≫ U.inclusion' = i' := chartIso_comp i' hi' U hU
  have he' : e'.hom ≫ V.inclusion' = j' := chartIso_comp j' hj' V rfl
  let z := pull e'.inv n (pull i' n x)
  have hz : pull e'.hom n z = pull i' n x := by
    change pull e'.hom n (pull e'.inv n _) = _
    rw [pull_comp, e'.hom_inv_id, pull_id]
  have hLift : e.hom ≫ a = e'.hom := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hPoints u
  have hlift : pull U.inclusion' n x = pull a n z := by
    apply pull_iso_injective e n
    exact (pull_comp e.hom U.inclusion' n x).trans ((congrArg (fun g => pull g n x) he).trans
      (hz.symm.trans ((congrArg (fun g => pull g n z) hLift.symm).trans (pull_comp e.hom a n z).symm)))
  let x' := (f.left.residueDegree (genericPoint X.carrier) : ℚ)⁻¹ • pushforward f n n m hX hY x
  have hx' : pull V.inclusion' n x' = z :=
    restrict_normalized_pushforward_of_openLift f V (pointsMap f).hom.continuous.isProperMap
      (inverseImageOpenMap_isProperMap_of_compact (pointsMap f) V) hProper hη n m hX hY hDegree x z hlift
  exact (congrArg (fun g => pull g n x') he'.symm).trans
    ((pull_comp e'.hom V.inclusion' n x').symm.trans ((congrArg (pull e'.hom n) hx').trans hz))

theorem restriction_range_eq_of_marked_properModification {X Y : Variety} {S : CS}
    (f : X.toOver ⟶ Y.toOver) (i : S ⟶ X.toOver) (j : S ⟶ Y.toOver)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (hSquare : IsPullback (𝟙 S.left) i.left j.left f.left) (hProper : IsProper f.left)
    (hη : f.left (genericPoint X.carrier) = genericPoint Y.carrier)
    (hDegree : f.left.residueDegree (genericPoint X.carrier) ≠ 0)
    (n m : ℕ) (hX : n + m = 2 * X.complexDimension) (hY : n + m = 2 * Y.complexDimension) :
    (pull (points i) n).hom.range = (pull (points j) n).hom.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, restriction_eq_normalized_pushforward_of_marked_properModification f i j hSquare
      hProper hη hDegree n m hX hY x⟩
  · rintro _ ⟨y,rfl⟩
    refine ⟨pullback f n y,?_⟩
    have hcomp : i ≫ f = j := Over.OverMorphism.ext (hSquare.w.symm.trans (Category.id_comp _))
    have hPoints : points i ≫ points f = points j := by
      rw [← schemeComplexPointsFunctor.map_comp, hcomp]
    exact (pull_comp (points i) (points f) n y).trans (congrArg (fun z => pull z n y) hPoints)

#print axioms restriction_eq_normalized_pushforward_of_marked_properModification
#print axioms restriction_range_eq_of_marked_properModification

end
end Mumford.Betti
