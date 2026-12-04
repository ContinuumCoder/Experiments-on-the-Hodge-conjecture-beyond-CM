import MumfordUpstream.SingularCochainCoefficientNaturality
import Mumford.RationalCoefficientSheaves

/-! # Coefficient comparison for the sheafified singular cochain pullback -/

namespace MumfordUpstream.SingularCochainSheafCoefficientPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.RationalCoefficientSheaves
open MumfordUpstream.SingularSheafPullback MumfordUpstream.SingularCochainCoefficientNaturality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev UZ : ModuleCat.{0} ℤ ⥤ Ab := forget₂ _ _
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev P (X : TopCat.{0}) (n : ℕ) := singularCochainDegreePresheaf Q X n
private abbrev PAb (X : TopCat.{0}) (n : ℕ) := SheafCochain.singularCochainPresheaf ℚ X n
private abbrev S (X : TopCat.{0}) (n : ℕ) := (presheafToSheaf (J X) C).obj (P X n)
private abbrev SAb (X : TopCat.{0}) (n : ℕ) := SheafCochain.singularCochainSheaf ℚ X n
private abbrev SQ (X : TopCat.{0}) := SheafQuasiIso.sheafifiedCochainComplex (singularPresheafComplex Q X)
private abbrev SA (X : TopCat.{0}) := SheafCochain.singularCochainSheafComplex ℚ X

local instance : UQ.IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom ℚ)).comp UZ.asEquivalence.toAdjunction).isLeftAdjoint

local instance : UQ.IsRightAdjoint :=
  (UZ.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ))).isRightAdjoint

private abbrev compareToForget (X : TopCat.{0}) (n : ℕ) :=
  (sheafComposeNatIso (J X) UQ (sheafificationAdjunction (J X) C) (sheafificationAdjunction (J X) Ab)).app (P X n)

/-- Forgetting rational scalars commutes with the sheafified chain-duality comparison. -/
def singularCochainSheafForgetIso (X : TopCat.{0}) (n : ℕ) :
    (rationalSheafForget X).obj (S X n) ≅ SAb X n :=
  (compareToForget X n).symm ≪≫ (presheafToSheaf (J X) Ab).mapIso (singularCochainPresheafForgetIso X n)

private abbrev unit (X : TopCat.{0}) (n : ℕ) := Functor.whiskerRight (toSheafify (J X) (P X n)) UQ

/-- The coefficient comparison preserves the normalized cochain sheafification unit. -/
theorem singularCochainSheafForgetIso_unit (X : TopCat.{0}) (n : ℕ) :
    unit X n ≫ (singularCochainSheafForgetIso X n).hom.hom =
      (singularCochainPresheafForgetIso X n).hom ≫ toSheafify (J X) (PAb X n) := by
  let e := compareToForget X n
  let p := (singularCochainPresheafForgetIso X n).hom
  let u := toSheafify (J X) (P X n ⋙ UQ)
  let a := e.hom.hom
  let b := e.inv.hom
  let c := ((presheafToSheaf (J X) Ab).map p).hom
  have h₀ : u ≫ a = unit X n :=
    sheafComposeNatTrans_fac (J X) UQ (sheafificationAdjunction (J X) C) (sheafificationAdjunction (J X) Ab) (P X n)
  have h₁ : a ≫ b = 𝟙 _ := congrArg (TopCat.Sheaf.forget Ab X).map e.hom_inv_id
  have h₂ : p ≫ toSheafify (J X) (PAb X n) = u ≫ c := toSheafify_naturality (J X) p
  change unit X n ≫ (b ≫ c) = _
  calc
    _ = (u ≫ a) ≫ (b ≫ c) := congrArg (· ≫ (b ≫ c)) h₀.symm
    _ = u ≫ ((a ≫ b) ≫ c) := by simp only [Category.assoc]
    _ = u ≫ c := congrArg (u ≫ ·) ((congrArg (· ≫ c) h₁).trans (Category.id_comp c))
    _ = _ := h₂.symm

private theorem maps_from_forgottenSingularSheaf_ext {X : TopCat.{0}} (n : ℕ) {T : X.Sheaf Ab}
    {g h : (rationalSheafForget X).obj (S X n) ⟶ T}
    (e : unit X n ≫ g.hom = unit X n ≫ h.hom) : g = h := by
  let d := compareToForget X n
  let u := toSheafify (J X) (P X n ⋙ UQ)
  have hu : u ≫ d.hom.hom = unit X n :=
    sheafComposeNatTrans_fac (J X) UQ (sheafificationAdjunction (J X) C) (sheafificationAdjunction (J X) Ab) (P X n)
  apply (cancel_epi d.hom).1
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  apply sheafify_hom_ext
  · exact T.property
  change u ≫ (d.hom.hom ≫ g.hom) = u ≫ (d.hom.hom ≫ h.hom)
  rw [← Category.assoc, ← Category.assoc, hu, e]

/-- The module-valued and additive sheafified singular pullbacks agree on the
actual cochains after forgetting the rational scalar structure. -/
theorem singularCochainSheafForgetIso_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (rationalSheafForget Y).map (singularSheafDegreePullback Q f n) ≫
      (TopCat.Sheaf.pushforward Ab f).map (singularCochainSheafForgetIso X n).hom =
    (singularCochainSheafForgetIso Y n).hom ≫ SheafCochainRestriction.singularRestrictionSheaf ℚ f n := by
  let A := TopCat.Presheaf.pushforward Ab f
  let a := Functor.whiskerRight (singularPresheafDegreePullback Q f n) UQ
  let b := (singularCochainPresheafForgetIso X n).hom
  let c := (singularCochainPresheafForgetIso Y n).hom
  let d := SheafCochainRestriction.singularRestrictionToRawPushforward ℚ f n
  let u := unit Y n
  let v := unit X n
  let p := Functor.whiskerRight (singularSheafDegreePullback Q f n).hom UQ
  let q := (singularCochainSheafForgetIso X n).hom.hom
  let r := (singularCochainSheafForgetIso Y n).hom.hom
  let s := (SheafCochainRestriction.singularRestrictionSheaf ℚ f n).hom
  let w := toSheafify (J X) (PAb X n)
  let z := toSheafify (J Y) (PAb Y n)
  have h₀ : u ≫ p = a ≫ A.map v :=
    congrArg (fun x => Functor.whiskerRight x UQ) (singularSheafDegreePullback_unit Q f n)
  have h₁ : v ≫ q = b ≫ w := singularCochainSheafForgetIso_unit X n
  have h₂ : a ≫ A.map b = c ≫ d := singularCochainPresheafForgetIso_pullback f n
  have h₃ : z ≫ s = d ≫ A.map w := SheafCochainRestriction.toSheafify_comp_singularRestrictionSheaf ℚ f n
  have h₄ : u ≫ r = c ≫ z := singularCochainSheafForgetIso_unit Y n
  apply maps_from_forgottenSingularSheaf_ext n
  change u ≫ (p ≫ A.map q) = u ≫ (r ≫ s)
  calc
    _ = (u ≫ p) ≫ A.map q := (Category.assoc _ _ _).symm
    _ = (a ≫ A.map v) ≫ A.map q := congrArg (· ≫ A.map q) h₀
    _ = a ≫ A.map (v ≫ q) := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (A.map_comp _ _).symm)
    _ = a ≫ A.map (b ≫ w) := congrArg (fun x => a ≫ A.map x) h₁
    _ = (a ≫ A.map b) ≫ A.map w := (congrArg (a ≫ ·) (A.map_comp b w)).trans (Category.assoc _ _ _).symm
    _ = (c ≫ d) ≫ A.map w := congrArg (· ≫ A.map w) h₂
    _ = c ≫ (d ≫ A.map w) := Category.assoc _ _ _
    _ = c ≫ (z ≫ s) := congrArg (c ≫ ·) h₃.symm
    _ = (c ≫ z) ≫ s := (Category.assoc _ _ _).symm
    _ = (u ≫ r) ≫ s := congrArg (· ≫ s) h₄.symm
    _ = _ := Category.assoc _ _ _

private theorem singularCochainSheafForgetIso_d (X : TopCat.{0}) (i j : ℕ) :
    (rationalSheafForget X).map ((SQ X).d i j) ≫ (singularCochainSheafForgetIso X j).hom =
      (singularCochainSheafForgetIso X i).hom ≫ (SA X).d i j := by
  by_cases hij : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : j = i + 1 := hij.symm
    let d := Functor.whiskerRight ((singularPresheafComplex Q X).d i (i + 1)) UQ
    let e := (SheafCochain.singularCochainPresheafComplex ℚ X).d i (i + 1)
    let a := (singularCochainPresheafForgetIso X i).hom
    let b := (singularCochainPresheafForgetIso X (i + 1)).hom
    let u := unit X i
    let v := unit X (i + 1)
    let p := ((rationalSheafForget X).map ((SQ X).d i (i + 1))).hom
    let q := (singularCochainSheafForgetIso X (i + 1)).hom.hom
    let r := (singularCochainSheafForgetIso X i).hom.hom
    let s := ((SA X).d i (i + 1)).hom
    let w := toSheafify (J X) (PAb X i)
    let z := toSheafify (J X) (PAb X (i + 1))
    have h₀ : u ≫ p = d ≫ v := congrArg (fun x => Functor.whiskerRight x UQ)
      (toSheafify_naturality (J X) ((singularPresheafComplex Q X).d i (i + 1))).symm
    have h₁ : v ≫ q = b ≫ z := singularCochainSheafForgetIso_unit X (i + 1)
    have h₂ : d ≫ b = a ≫ e := singularCochainPresheafForgetIso_d X i (i + 1)
    have h₃ : w ≫ s = e ≫ z := by
      exact (SheafCochain.singularCochainSheafificationUnit ℚ X).comm i (i + 1)
    have h₄ : u ≫ r = a ≫ w := singularCochainSheafForgetIso_unit X i
    apply maps_from_forgottenSingularSheaf_ext i
    change u ≫ (p ≫ q) = u ≫ (r ≫ s)
    calc
      _ = (u ≫ p) ≫ q := (Category.assoc _ _ _).symm
      _ = (d ≫ v) ≫ q := congrArg (· ≫ q) h₀
      _ = d ≫ (v ≫ q) := Category.assoc _ _ _
      _ = d ≫ (b ≫ z) := congrArg (d ≫ ·) h₁
      _ = (d ≫ b) ≫ z := (Category.assoc _ _ _).symm
      _ = (a ≫ e) ≫ z := congrArg (· ≫ z) h₂
      _ = a ≫ (e ≫ z) := Category.assoc _ _ _
      _ = a ≫ (w ≫ s) := congrArg (a ≫ ·) h₃.symm
      _ = (a ≫ w) ≫ s := (Category.assoc _ _ _).symm
      _ = (u ≫ r) ≫ s := congrArg (· ≫ s) h₄.symm
      _ = _ := Category.assoc _ _ _
  · rw [(SQ X).shape i j hij, (SA X).shape i j hij, Functor.map_zero, zero_comp, comp_zero]

/-- Chain duality, sheafification, and forgetting rational scalars identify the two
entire singular-cochain sheaf complexes. -/
def singularCochainComplexForgetIso (X : TopCat.{0}) :
    ((rationalSheafForget X).mapHomologicalComplex (.up ℕ)).obj (SQ X) ≅ SA X :=
  HomologicalComplex.Hom.isoOfComponents (singularCochainSheafForgetIso X)
    (fun i j _ => (singularCochainSheafForgetIso_d X i j).symm)

#print axioms singularCochainSheafForgetIso_pullback
#print axioms singularCochainComplexForgetIso

end

end MumfordUpstream.SingularCochainSheafCoefficientPullback
