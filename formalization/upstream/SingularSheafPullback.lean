import MumfordUpstream.RelativeSupportPullback
import OAI.AlgebraicTopology.Cohomology.Singular.OpenSheafComparison

/-! # Pullback on the actual singular-cochain sheaf and its open sections -/

namespace MumfordUpstream.SingularSheafPullback

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : Type} [Ring R] (M : ModuleCat.{0} R) {X Y : TopCat.{0}} (f : X ⟶ Y)

private abbrev C := ModuleCat.{0} R
private abbrev pre (T : TopCat.{0}) (n : ℕ) := singularCochainDegreePresheaf M T n
private abbrev s (T : TopCat.{0}) := SheafQuasiIso.sheafifiedCochainComplex (singularPresheafComplex M T)
private abbrev F (T : Type) [Ring T] := TopCat.Sheaf.pushforward (ModuleCat.{0} T) f

/-- Literal singular-cochain pullback on the inverse images of opens. -/
def singularPresheafDegreePullback (n : ℕ) : pre M Y n ⟶ (TopCat.Presheaf.pushforward C f).obj (pre M X n) where
  app V := (Functor.singularPullback M (inverseImageOpenMap f V.unop)).f n
  naturality U V a := by
    let U₀ := U.unop
    let V₀ := V.unop
    let g := (Opens.toTopCat Y).map a.unop
    let h := (Opens.toTopCat X).map ((Opens.map f).map a.unop)
    let e := inverseImageOpenMap f U₀
    let e' := inverseImageOpenMap f V₀
    change (Functor.singularPullback M g).f n ≫ (Functor.singularPullback M e').f n =
      (Functor.singularPullback M e).f n ≫ (Functor.singularPullback M h).f n
    have s : e' ≫ g = h ≫ e := rfl
    exact congrArg (fun z => z.f n)
      ((Functor.singularPullback_comp M e' g).symm.trans
        ((congrArg (Functor.singularPullback M) s).trans (Functor.singularPullback_comp M h e)))

/-- The actual singular-cochain sheaf pulls back by maps of spaces. -/
def singularSheafDegreePullback (n : ℕ) : (s M Y).X n ⟶ (F f R).obj ((s M X).X n) := by
  let J := Opens.grothendieckTopology Y
  let d := singularPresheafDegreePullback M f n
  exact ⟨sheafifyLift J (d ≫ (TopCat.Presheaf.pushforward C f).map
    (toSheafify (Opens.grothendieckTopology X) (pre M X n))) ((F f R).obj ((s M X).X n)).property⟩

/-- The degreewise pullback is normalized by the actual sheafification units. -/
theorem singularSheafDegreePullback_unit (n : ℕ) :
    toSheafify (Opens.grothendieckTopology Y) (pre M Y n) ≫ (singularSheafDegreePullback M f n).hom =
      singularPresheafDegreePullback M f n ≫ (TopCat.Presheaf.pushforward C f).map
        (toSheafify (Opens.grothendieckTopology X) (pre M X n)) :=
  toSheafify_sheafifyLift _ _ _

private instance pushforward_additive : (F f R).Additive where
  map_add := by intros; rfl

private theorem singularPresheafPullback_d (i j : ℕ) :
    (singularPresheafComplex M Y).d i j ≫ singularPresheafDegreePullback M f j =
      singularPresheafDegreePullback M f i ≫ (TopCat.Presheaf.pushforward C f).map ((singularPresheafComplex M X).d i j) := by
  apply NatTrans.ext
  funext V
  exact ((Functor.singularPullback M (inverseImageOpenMap f V.unop)).comm i j).symm

private theorem singularSheafPullback_d (i j : ℕ) :
    (s M Y).d i j ≫ singularSheafDegreePullback M f j =
      singularSheafDegreePullback M f i ≫ (F f R).map ((s M X).d i j) := by
  let J := Opens.grothendieckTopology Y
  let J' := Opens.grothendieckTopology X
  let P := TopCat.Presheaf.pushforward (ModuleCat.{0} R) f
  let d := (singularPresheafComplex M Y).d i j
  let d' := (singularPresheafComplex M X).d i j
  let q := singularPresheafDegreePullback M f i
  let r := singularPresheafDegreePullback M f j
  let u := toSheafify J (pre M Y i)
  let v := toSheafify J (pre M Y j)
  let u' := toSheafify J' (pre M X i)
  let v' := toSheafify J' (pre M X j)
  let a := (singularSheafDegreePullback M f i).hom
  let b := (singularSheafDegreePullback M f j).hom
  let h := ((s M Y).d i j).hom
  let h' := ((s M X).d i j).hom
  have ha : u ≫ a = q ≫ P.map u' := singularSheafDegreePullback_unit M f i
  have hb : v ≫ b = r ≫ P.map v' := singularSheafDegreePullback_unit M f j
  have hu : u ≫ h = d ≫ v := (toSheafify_naturality J d).symm
  have hv : P.map (d' ≫ v') = P.map (u' ≫ h') := congrArg P.map (toSheafify_naturality J' d')
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  apply sheafify_hom_ext
  · exact ((F f R).obj ((s M X).X j)).property
  change u ≫ (h ≫ b) = u ≫ (a ≫ P.map h')
  calc
    _ = (u ≫ h) ≫ b := (Category.assoc _ _ _).symm
    _ = (d ≫ v) ≫ b := congrArg (· ≫ b) hu
    _ = d ≫ (v ≫ b) := Category.assoc _ _ _
    _ = d ≫ r ≫ P.map v' := congrArg (d ≫ ·) hb
    _ = q ≫ P.map d' ≫ P.map v' := by rw [← Category.assoc, singularPresheafPullback_d M f i j, Category.assoc]
    _ = q ≫ P.map (d' ≫ v') := congrArg (q ≫ ·) (P.map_comp _ _).symm
    _ = q ≫ P.map (u' ≫ h') := congrArg (q ≫ ·) hv
    _ = (q ≫ P.map u') ≫ P.map h' := (congrArg (q ≫ ·) (P.map_comp _ _)).trans (Category.assoc _ _ _).symm
    _ = (u ≫ a) ≫ P.map h' := congrArg (· ≫ P.map h') ha.symm
    _ = _ := Category.assoc _ _ _

/-- Pullback on the full genuine singular-cochain sheaf complex. -/
def singularSheafComplexPullback : (s M Y) ⟶ ((F f R).mapHomologicalComplex (.up ℕ)).obj (s M X) where
  f n := singularSheafDegreePullback M f n
  comm' i j _ := (singularSheafPullback_d M f i j).symm

/-- The actual open-section pullback on the sheafified singular cochain complex. -/
def singularSheafSectionsPullback (W : Opens Y) : OpenSheafComparison.singularSheafSections M Y W ⟶
    OpenSheafComparison.singularSheafSections M X ((Opens.map f).obj W) :=
  ((OpenSheafComparison.sheafSectionsFunctor (R := R) Y W).mapHomologicalComplex (.up ℕ)).map (singularSheafComplexPullback M f)

/-- The open-section comparison with actual singular cochains is natural for
all continuous maps, with the same inverse-image open on both sides. -/
theorem singularSheafSectionsPullback_unit (W : Opens Y) :
    OpenSheafComparison.singularCochainsToOpenSheafSections M Y W ≫ singularSheafSectionsPullback M f W =
      Functor.singularPullback M (inverseImageOpenMap f W) ≫
        OpenSheafComparison.singularCochainsToOpenSheafSections M X ((Opens.map f).obj W) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact congrArg (fun x => x.app (op W)) (singularSheafDegreePullback_unit M f n)

/-- Pullback on actual open sections commutes with open restriction. -/
theorem singularSheafSectionsPullback_naturality {V W : Opens Y} (i : V ⟶ W) :
    OpenSheafComparison.singularSheafSectionsRestriction M Y i ≫ singularSheafSectionsPullback M f V =
      singularSheafSectionsPullback M f W ≫
        OpenSheafComparison.singularSheafSectionsRestriction M X ((Opens.map f).map i) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact (singularSheafDegreePullback M f n).hom.naturality i.op

#print axioms singularSheafSectionsPullback_unit
#print axioms singularSheafSectionsPullback_naturality

end

end MumfordUpstream.SingularSheafPullback
