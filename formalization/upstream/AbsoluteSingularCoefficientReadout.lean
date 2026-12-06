import MumfordUpstream.RelativeSheafRationalComplex
import MumfordUpstream.RelativeBettiDerivedOpenRestriction
import MumfordUpstream.ConstantModuleAcyclic
import MumfordUpstream.ExactHomologyComposition
import MumfordUpstream.ComplexCochainScalar
import OAI.AlgebraicGeometry.Comparison.Betti.SingularInjective

/-! The coefficient map on absolute additive singular sheaves preserves
the ordinary rational-to-complex map in global Betti cohomology. -/

namespace MumfordUpstream

open CategoryTheory HomologicalComplex TopologicalSpace Opposite
open FlasqueSectionTruncation RelativeBettiDerivedOpenRestriction RelativeSheafRationalComplex
open ExactHomologyComposition
open ComplexCochainScalar
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Sheaf
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev U (K : Type) [Field K] : ModuleCat.{0} K ⥤ Ab := forget₂ _ _
private abbrev Z (K : Type) [Field K] (X : TopCat.{0}) :=
  SheafQuasiIso.sheafifiedCochainComplex (singularPresheafComplex (ModuleCat.of K K) X)
private abbrev Uₛ (K : Type) [Field K] (X : TopCat.{0}) := sheafCompose (Opens.grothendieckTopology X) (U K)
local instance absoluteForgetAdditive (K : Type) [Field K] (X : TopCat.{0}) : (Uₛ K X).Additive :=
  ⟨by intros; rfl⟩
private abbrev z := ComplexShape.up ℕ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev L (K : Type) [Field K] (X : TopCat.{0}) := ((Uₛ K X).mapHomologicalComplex z).obj (Z K X)
local instance absoluteSingularSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance absoluteSingularAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab
private abbrev D (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev Top (X : TopCat.{0}) := TopCat.of (⊤ : Opens X)
private abbrev O (K : Type) [Field K] (X : TopCat.{0}) := Basic.singularCochains (ModuleCat.of K K) (Top X)
private abbrev F (K : Type) [Field K] := (U K).mapHomologicalComplex z

variable (X : TopCat.{0})

abbrev absoluteAdditiveSingularComplex (K : Type) [Field K] : CochainComplex.Plus (A X) :=
  ⟨(L K X).extend e,⟨0,inferInstance⟩⟩

abbrev absoluteAdditiveSingularCoefficient :
    absoluteAdditiveSingularComplex X ℚ ⟶ absoluteAdditiveSingularComplex X ℂ :=
  ⟨extendMap (rationalToComplexSingularSheafMap X) e⟩

variable [MetrizableSpace X]

private theorem flasque (K : Type) [Field K] (i : ℤ) :
    ((absoluteAdditiveSingularComplex X K).obj.X i).IsFlasque := by
  apply FlasqueExtendNat.TopCat.extendNat_term_isFlasque
  intro n
  let h := SheafFlasque.sheafifiedSingularCochains_isFlasque_of_metrizable (ModuleCat.of K K) X n
  constructor
  intro V W f
  change Epi ((U K).map (((Z K X).X n).presheaf.map f))
  letI : Epi (((Z K X).X n).presheaf.map f) := h.epi f
  infer_instance

/-- The additive singular cochain model is termwise flasque on a
metrizable space. -/
theorem absoluteAdditiveSingularComplex_isFlasque (K : Type) [Field K] (i : ℤ) :
    ((absoluteAdditiveSingularComplex X K).obj.X i).IsFlasque :=
  flasque X K i

private abbrev q (K : Type) [Field K] := OpenSheafComparison.singularCochainsToOpenSheafSections (ModuleCat.of K K) X ⊤

private theorem qQ : QuasiIso (q X ℚ) := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact Mumford.ConstantModuleAcyclic.openQuasiIso (ModuleCat.of ℚ ℚ) X ⊤

private theorem qC : QuasiIso (q X ℂ) := by
  let : MetricSpace X := metrizableSpaceMetric X
  let f := q X ℂ
  let i := OpenSheafComparison.singularSheafOpenSectionsIso (ModuleCat.of ℂ ℂ) X ⊤
  have h : QuasiIso (f ≫ i.hom) := by
    rw [show f ≫ i.hom = _ from OpenSheafComparison.singularSheafOpenSectionsIso_unit (ModuleCat.of ℂ ℂ) X ⊤]
    exact ParacompactComparison.quasiIso_singularCochainsToSheafSections_of_paracompact ℂ (Top X)
  exact quasiIso_of_comp_right f i.hom

private abbrev p (K : Type) [Field K] := (F K).map (q X K)
private abbrev E (K : Type) [Field K] := mapExtendCanonicalIso (Γ X) (L K X) e
private abbrev T (K : Type) [Field K] := ((Γ X).mapHomologicalComplex z).obj (L K X)

private abbrev rawToSupport (K : Type) [Field K] :=
  extendMap (p X K) e ≫ (E X K).inv

private abbrev extendedReadout (K : Type) [Field K] (n : ℕ) :=
  (((O K X).sc n).mapHomologyIso (U K)).symm ≪≫ (((F K).obj (O K X)).extendHomologyIso e (j := n) rfl).symm

def absoluteBettiToAdditiveSingular (K : Type) [Field K] (hq : QuasiIso (q X K)) (n : ℕ) :
    (U K).obj (Basic.singularCohomology (ModuleCat.of K K) (Top X) n) ≅
      (D X n).obj ((Q X).obj (absoluteAdditiveSingularComplex X K)) := by
  let : QuasiIso (p X K) := inferInstanceAs (QuasiIso ((F K).map (q X K)))
  let : QuasiIso (rawToSupport X K) := inferInstance
  exact extendedReadout X K n ≪≫ isoOfQuasiIsoAt (rawToSupport X K) (n : ℤ) ≪≫
    (sectionComparison X (absoluteAdditiveSingularComplex X K) (n : ℤ) 0 (flasque X K)).symm

abbrev rationalBettiToAdditiveSingular (n : ℕ) := absoluteBettiToAdditiveSingular X ℚ (qQ X) n
abbrev complexBettiToAdditiveSingular (n : ℕ) := absoluteBettiToAdditiveSingular X ℂ (qC X) n

/-- The ordinary cochain map into the actual additive global sections,
retaining the cochain degree and the forgetful comparison. -/
def absoluteOrdinaryCochainToGlobal (K : Type) [Field K] (n : ℕ) :
    (U K).obj (Basic.singularCohomology (ModuleCat.of K K) (Top X) n) ⟶
      (((Γ X).mapCochainComplexPlus.obj (absoluteAdditiveSingularComplex X K)).obj).homology (n : ℤ) :=
  (extendedReadout X K n).hom ≫ homologyMap (rawToSupport X K) (n : ℤ)

theorem absoluteBettiToAdditiveSingular_lift (K : Type) [Field K] (hq : QuasiIso (q X K)) (n : ℕ)
    {J : CochainComplex.Plus (A X)} (f : absoluteAdditiveSingularComplex X K ⟶ J)
    [J.obj.IsStrictlyGE 0] (hJ : ∀ p, (J.obj.X p).IsFlasque) :
    (absoluteBettiToAdditiveSingular X K hq n).hom ≫ (D X n).map ((Q X).map f) ≫
        (sectionComparison X J (n : ℤ) 0 hJ).hom =
      absoluteOrdinaryCochainToGlobal X K n ≫ homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) (n : ℤ) := by
  let v := sectionComparison X (absoluteAdditiveSingularComplex X K) (n : ℤ) 0 (flasque X K)
  let w := sectionComparison X J (n : ℤ) 0 hJ
  let b := absoluteOrdinaryCochainToGlobal X K n
  let d := (D X n).map ((Q X).map f)
  let u := homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) (n : ℤ)
  have hv : d ≫ w.hom = v.hom ≫ u :=
    flasqueSectionComparison_naturality f (n : ℤ) 0 (flasque X K) hJ
  change (b ≫ v.inv) ≫ d ≫ w.hom = b ≫ u
  calc
    _ = (b ≫ v.inv) ≫ v.hom ≫ u := congrArg ((b ≫ v.inv) ≫ ·) hv
    _ = b ≫ (v.inv ≫ v.hom ≫ u) := Category.assoc _ _ _
    _ = _ := congrArg (b ≫ ·) (v.inv_hom_id_assoc u)

#print axioms absoluteBettiToAdditiveSingular_lift

private abbrev Γm (K : Type) [Field K] :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj (op (⊤ : Opens X))

local instance absoluteModuleSectionsAdditive (K : Type) [Field K] : (Γm X K).Additive :=
  ⟨by intros; rfl⟩

private abbrev Γn (K : Type) [Field K] := (Γm X K).mapHomologicalComplex z

/-- Comparison with the coefficient-linear cochain sections of any chosen
nonnegative resolution. -/
theorem absoluteOrdinaryCochainToGlobal_lift (K : Type) [Field K]
    {I : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℕ} (g : Z K X ⟶ I) (n : ℕ) :
    let J := ((Uₛ K X).mapHomologicalComplex z).obj I
    let J₀ : CochainComplex.Plus (A X) := ⟨J.extend e,⟨0,inferInstance⟩⟩
    let f : absoluteAdditiveSingularComplex X K ⟶ J₀ := ⟨extendMap (((Uₛ K X).mapHomologicalComplex z).map g) e⟩
    let W := (Γn X K).obj I
    let W₀ := (F K).obj W
    absoluteOrdinaryCochainToGlobal X K n ≫ homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) (n : ℤ) =
      (U K).map (homologyMap (q X K ≫ (Γn X K).map g) n) ≫
        ((W.sc n).mapHomologyIso (U K)).inv ≫
        (W₀.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
        homologyMap (mapExtendCanonicalIso (Γ X) J e).inv (n : ℤ) := by
  dsimp only
  let J := ((Uₛ K X).mapHomologicalComplex z).obj I
  let f := ((Uₛ K X).mapHomologicalComplex z).map g
  let G := Γ X
  let Gz := G.mapHomologicalComplex (.up ℤ)
  let i := mapExtendCanonicalIso G J e
  let j := E X K
  let r := q X K ≫ (Γn X K).map g
  let W := (Γn X K).obj I
  let W₀ := (F K).obj W
  let u := ((O K X).sc n).mapHomologyIso (U K)
  let v := (W.sc n).mapHomologyIso (U K)
  let a := ((F K).obj (O K X)).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  let b := W₀.extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  have hΓ : j.inv ≫ Gz.map (extendMap f e) = extendMap ((G.mapHomologicalComplex z).map f) e ≫ i.inv := by
    apply (cancel_mono i.hom).mp
    have h := mapExtendCanonicalIso_naturality G (L K X) e f
    rw [Category.assoc, h, j.inv_hom_id_assoc, Category.assoc, i.inv_hom_id,Category.comp_id]
  have hm : (G.mapHomologicalComplex z).map f = (F K).map ((Γn X K).map g) := rfl
  have hf : p X K ≫ (G.mapHomologicalComplex z).map f = (F K).map r :=
    (congrArg (p X K ≫ ·) hm).trans (((F K).map_comp (q X K) ((Γn X K).map g)).symm)
  have hraw : rawToSupport X K ≫ Gz.map (extendMap f e) = extendMap ((F K).map r) e ≫ i.inv := by
    change (extendMap (p X K) e ≫ j.inv) ≫ Gz.map (extendMap f e) = _
    rw [Category.assoc, hΓ, ← Category.assoc, ← extendMap_comp, hf]
  have hh : a.inv ≫ homologyMap (extendMap ((F K).map r) e) (n : ℤ) =
      homologyMap ((F K).map r) n ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    have h := extendHomologyIso_hom_naturality ((F K).map r) e (j := n) (j' := (n : ℤ)) rfl
    rw [Category.assoc,h,a.inv_hom_id_assoc,Category.assoc,b.inv_hom_id,Category.comp_id]
  have hk : u.inv ≫ homologyMap ((F K).map r) n = (U K).map (homologyMap r n) ≫ v.inv := by
    apply (cancel_mono v.hom).mp
    have h : homologyMap ((F K).map r) n ≫ v.hom = u.hom ≫ (U K).map (homologyMap r n) :=
      ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor (ModuleCat.{0} K) z n).map r) (U K)
    rw [Category.assoc,h,u.inv_hom_id_assoc,Category.assoc,v.inv_hom_id]
    exact (Category.comp_id _).symm
  change (u.inv ≫ a.inv) ≫ homologyMap (rawToSupport X K) (n : ℤ) ≫
    homologyMap (Gz.map (extendMap f e)) (n : ℤ) = _
  rw [← homologyMap_comp, hraw, homologyMap_comp]
  let b' := homologyMap i.inv (n : ℤ)
  let v' := (U K).map (homologyMap r n)
  have h₀ : (u.inv ≫ a.inv) ≫ homologyMap (extendMap ((F K).map r) e) (n : ℤ) =
      v' ≫ v.inv ≫ b.inv :=
    (Category.assoc _ _ _).trans
      ((congrArg (u.inv ≫ ·) hh).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.inv) hk).trans (Category.assoc _ _ _))))
  calc
    _ = ((u.inv ≫ a.inv) ≫ homologyMap (extendMap ((F K).map r) e) (n : ℤ)) ≫ b' :=
      (Category.assoc _ _ _).symm
    _ = (v' ≫ v.inv ≫ b.inv) ≫ b' := congrArg (· ≫ b') h₀
    _ = v' ≫ v.inv ≫ b.inv ≫ b' := (Category.assoc _ _ _).trans
      (congrArg (v' ≫ ·) (Category.assoc _ _ _))
    _ = _ := rfl

#print axioms absoluteOrdinaryCochainToGlobal_lift

/-- Ordinary complex cohomology through the corresponding integer-indexed
additive singular cochain complex. -/
def complexSingularExtendCohomologyIso (Y : TopCat.{0}) (n : ℕ) :
    (U ℂ).obj (Basic.singularCohomology (ModuleCat.of ℂ ℂ) Y n) ≅
      (((F ℂ).obj (Basic.singularCochains (ModuleCat.of ℂ ℂ) Y)).extend e).homology (n : ℤ) :=
  (((Basic.singularCochains (ModuleCat.of ℂ ℂ) Y).sc n).mapHomologyIso (U ℂ)).symm ≪≫
    (((F ℂ).obj (Basic.singularCochains (ModuleCat.of ℂ ℂ) Y)).extendHomologyIso e (j := n) rfl).symm

theorem complexSingularExtendCohomologyIso_natural {Y Z : TopCat.{0}} (f : Y ⟶ Z) (n : ℕ) :
    (U ℂ).map (Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ) f n) ≫
      (complexSingularExtendCohomologyIso Y n).hom =
    (complexSingularExtendCohomologyIso Z n).hom ≫
      homologyMap (extendMap ((F ℂ).map (Functor.singularPullback (ModuleCat.of ℂ ℂ) f)) e) (n : ℤ) := by
  let c (X : TopCat.{0}) := Basic.singularCochains (ModuleCat.of ℂ ℂ) X
  let a := Functor.singularPullback (ModuleCat.of ℂ ℂ) f
  let b := (F ℂ).map a
  let t (X : TopCat.{0}) := ((c X).sc n).mapHomologyIso (U ℂ)
  let s (X : TopCat.{0}) := ((F ℂ).obj (c X)).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  have h₀ : homologyMap b n ≫ (t Y).hom = (t Z).hom ≫ (U ℂ).map (homologyMap a n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor (ModuleCat.{0} ℂ) z n).map a) (U ℂ)
  have h₁ : homologyMap (extendMap b e) (n : ℤ) ≫ (s Y).hom = (s Z).hom ≫ homologyMap b n :=
    extendHomologyIso_hom_naturality b e (j := n) (j' := (n : ℤ)) rfl
  let d := (U ℂ).map (homologyMap a n)
  have ht : d ≫ (t Y).inv = (t Z).inv ≫ homologyMap b n := by
    apply (cancel_mono (t Y).hom).mp
    calc
      _ = d := (Category.assoc d (t Y).inv (t Y).hom).trans
        ((congrArg (d ≫ ·) (t Y).inv_hom_id).trans (Category.comp_id d))
      _ = _ := ((Category.assoc (t Z).inv (homologyMap b n) (t Y).hom).trans
        ((congrArg ((t Z).inv ≫ ·) h₀).trans ((t Z).inv_hom_id_assoc d))).symm
  have hs : homologyMap b n ≫ (s Y).inv = (s Z).inv ≫ homologyMap (extendMap b e) (n : ℤ) := by
    apply (cancel_mono (s Y).hom).mp
    let v := homologyMap b n
    let w := homologyMap (extendMap b e) (n : ℤ)
    calc
      _ = v := (Category.assoc v (s Y).inv (s Y).hom).trans
        ((congrArg (v ≫ ·) (s Y).inv_hom_id).trans (Category.comp_id v))
      _ = _ := ((Category.assoc (s Z).inv w (s Y).hom).trans
        ((congrArg ((s Z).inv ≫ ·) h₁).trans ((s Z).inv_hom_id_assoc v))).symm
  change d ≫ (t Y).inv ≫ (s Y).inv =
    ((t Z).inv ≫ (s Z).inv) ≫ homologyMap (extendMap b e) (n : ℤ)
  rw [← Category.assoc d,ht,Category.assoc,hs,Category.assoc]

/-- The usual absolute singular comparison, expressed on the actual
global sections rather than on an independent resolution. -/
theorem complexBettiToAdditiveSingular_sections (n : ℕ) :
    (complexBettiToAdditiveSingular X n).hom ≫
      (sectionComparison X (absoluteAdditiveSingularComplex X ℂ) (n : ℤ) 0 (flasque X ℂ)).hom =
    (complexSingularExtendCohomologyIso (Top X) n).hom ≫ homologyMap (rawToSupport X ℂ) (n : ℤ) := by
  let p := sectionComparison X (absoluteAdditiveSingularComplex X ℂ) (n : ℤ) 0 (flasque X ℂ)
  change ((complexSingularExtendCohomologyIso (Top X) n).hom ≫
      homologyMap (rawToSupport X ℂ) (n : ℤ) ≫ p.inv) ≫ p.hom = _
  simp only [Category.assoc,p.inv_hom_id]
  exact congrArg ((complexSingularExtendCohomologyIso (Top X) n).hom ≫ ·)
    (Category.comp_id (homologyMap (rawToSupport X ℂ) (n : ℤ)))

#print axioms complexSingularExtendCohomologyIso_natural
#print axioms complexBettiToAdditiveSingular_sections

private abbrev k : (F ℚ).obj (O ℚ X) ⟶ (F ℂ).obj (O ℂ X) :=
  (F ℚ).map (rationalToComplexCochain (Top X))

private theorem raw_coefficient :
    rawToSupport X ℚ ≫ ((Γ X).mapCochainComplexPlus.map (absoluteAdditiveSingularCoefficient X)).hom =
      extendMap (k X) e ≫ rawToSupport X ℂ := by
  let G := Γ X
  let a := rationalToComplexSingularSheafMap X
  let m := (G.mapHomologicalComplex (.up ℤ)).map (extendMap a e)
  let b := (G.mapHomologicalComplex z).map a
  have h : m ≫ (E X ℂ).hom = (E X ℚ).hom ≫ extendMap b e :=
    mapExtendCanonicalIso_naturality G (L ℚ X) e a
  have h₀ : (E X ℚ).inv ≫ m = extendMap b e ≫ (E X ℂ).inv := by
    apply (cancel_mono (E X ℂ).hom).mp
    rw [Category.assoc,h,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have h₁ : p X ℚ ≫ b = k X ≫ p X ℂ := absoluteSheafification_coefficient X ⊤
  change (extendMap (p X ℚ) e ≫ (E X ℚ).inv) ≫ m = _
  rw [Category.assoc,h₀,← Category.assoc,← extendMap_comp,h₁,extendMap_comp,Category.assoc]

private theorem absoluteOrdinaryToAdditive_coefficient (n : ℕ) :
    (U ℚ).map (rationalToComplexCohomology (Top X) n) ≫
      ((O ℂ X).sc n |>.mapHomologyIso (U ℂ)).inv =
    ((O ℚ X).sc n |>.mapHomologyIso (U ℚ)).inv ≫ homologyMap (k X) n := by
  let f := rationalToComplexCochain (Top X)
  let S := (O ℂ X).sc n
  let Uc : ModuleCat.{0} ℂ ⥤ Ab := restrictToRational ⋙ U ℚ
  let a := (S.map restrictToRational).mapHomologyIso (U ℚ)
  let b := S.mapHomologyIso restrictToRational
  let c := S.mapHomologyIso Uc
  let t := ((O ℚ X).sc n).mapHomologyIso (U ℚ)
  have h : c.hom = a.hom ≫ (U ℚ).map b.hom := mapHomologyIso_comp S restrictToRational (U ℚ)
  have hf : homologyMap (k X) n ≫ a.hom = t.hom ≫ (U ℚ).map (homologyMap f n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor (ModuleCat.{0} ℚ) z n).map f) (U ℚ)
  have hu : rationalToComplexCohomology (Top X) n = homologyMap f n ≫ b.hom :=
    rationalToComplexCohomology_eq (Top X) n
  rw [hu]
  let d : (U ℚ).obj ((O ℚ X).homology n) ⟶ Uc.obj S.homology := (U ℚ).map (homologyMap f n ≫ b.hom)
  change d ≫ c.inv = t.inv ≫ homologyMap (k X) n
  apply (cancel_mono c.hom).mp
  rw [Category.assoc,c.inv_hom_id,Category.comp_id,Category.assoc,h,
    reassoc_of% hf,t.inv_hom_id_assoc,← (U ℚ).map_comp]

theorem absoluteBettiToAdditiveSingular_coefficient (n : ℕ) :
    (rationalBettiToAdditiveSingular X n).hom ≫ (D X n).map ((Q X).map (absoluteAdditiveSingularCoefficient X)) =
      (U ℚ).map (rationalToComplexCohomology (Top X) n) ≫ (complexBettiToAdditiveSingular X n).hom := by
  let b (K : Type) [Field K] := sectionComparison X (absoluteAdditiveSingularComplex X K) (n : ℤ) 0 (flasque X K)
  let c := (absoluteAdditiveSingularCoefficient X)
  let a (K : Type) [Field K] := extendedReadout X K n
  let v (K : Type) [Field K] := ((F K).obj (O K X)).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  let m := (U ℚ).map (rationalToComplexCohomology (Top X) n)
  let k' := homologyMap (extendMap (k X) e) (n : ℤ)
  let g := homologyMap (((Γ X).mapCochainComplexPlus.map c).hom) (n : ℤ)
  have h₁ : (D X n).map ((Q X).map c) ≫ (b ℂ).hom = (b ℚ).hom ≫ g :=
    flasqueSectionComparison_naturality c (n : ℤ) 0 (flasque X ℚ) (flasque X ℂ)
  have h₂ : homologyMap (rawToSupport X ℚ) (n : ℤ) ≫ g =
      k' ≫ homologyMap (rawToSupport X ℂ) (n : ℤ) := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun f => homologyMap f (n : ℤ)) (raw_coefficient X)
  have h₃ : (v ℚ).inv ≫ k' = homologyMap (k X) n ≫ (v ℂ).inv := by
    apply (cancel_mono (v ℂ).hom).mp
    have h := extendHomologyIso_hom_naturality (k X) e (j := n) (j' := (n : ℤ)) rfl
    rw [Category.assoc,h,(v ℚ).inv_hom_id_assoc,Category.assoc,(v ℂ).inv_hom_id,Category.comp_id]
  have h₄ : (a ℚ).hom ≫ k' = m ≫ (a ℂ).hom := by
    change ((O ℚ X).sc n |>.mapHomologyIso (U ℚ)).inv ≫ (v ℚ).inv ≫ k' =
      m ≫ ((O ℂ X).sc n |>.mapHomologyIso (U ℂ)).inv ≫ (v ℂ).inv
    rw [h₃,← Category.assoc,← absoluteOrdinaryToAdditive_coefficient X n,Category.assoc]
  apply (cancel_mono (b ℂ).hom).mp
  change ((a ℚ).hom ≫ homologyMap (rawToSupport X ℚ) (n : ℤ) ≫ (b ℚ).inv) ≫
      (D X n).map ((Q X).map c) ≫ (b ℂ).hom =
    (m ≫ (a ℂ).hom ≫ homologyMap (rawToSupport X ℂ) (n : ℤ) ≫ (b ℂ).inv) ≫ (b ℂ).hom
  simp only [Category.assoc,h₁,(b ℚ).inv_hom_id_assoc,(b ℂ).inv_hom_id]
  rw [h₂,← Category.assoc (a ℚ).hom,h₄,Category.assoc]
  exact congrArg (m ≫ (a ℂ).hom ≫ ·) (Category.comp_id _).symm

#print axioms rationalBettiToAdditiveSingular
#print axioms complexBettiToAdditiveSingular
#print axioms absoluteBettiToAdditiveSingular_coefficient

private abbrev scalarSheafCochains (a : ℂ) :=
  ((Uₛ ℂ X).mapHomologicalComplex z).map (complexSheafComplexScalar X (Z ℂ X) a)

/-- Multiplication on complex-valued singular cochains in the
underlying additive complex. -/
def absoluteAdditiveSingularScalar (a : ℂ) :
    absoluteAdditiveSingularComplex X ℂ ⟶ absoluteAdditiveSingularComplex X ℂ :=
  ⟨extendMap (scalarSheafCochains X a) e⟩

private abbrev scalarRaw (a : ℂ) := (F ℂ).map (a • 𝟙 (O ℂ X))

private theorem raw_scalar (a : ℂ) :
    rawToSupport X ℂ ≫ ((Γ X).mapCochainComplexPlus.map (absoluteAdditiveSingularScalar X a)).hom =
      extendMap (scalarRaw X a) e ≫ rawToSupport X ℂ := by
  let G := Γ X
  let g := scalarSheafCochains X a
  let m := (G.mapHomologicalComplex (.up ℤ)).map (extendMap g e)
  let b := (G.mapHomologicalComplex z).map g
  have h : m ≫ (E X ℂ).hom = (E X ℂ).hom ≫ extendMap b e :=
    mapExtendCanonicalIso_naturality G (L ℂ X) e g
  have h₀ : (E X ℂ).inv ≫ m = extendMap b e ≫ (E X ℂ).inv := by
    apply (cancel_mono (E X ℂ).hom).mp
    rw [Category.assoc,h,Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have h₁ : p X ℂ ≫ b = scalarRaw X a ≫ p X ℂ := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (U ℂ).map ((q X ℂ).f n) ≫ (U ℂ).map (a • 𝟙 _) =
      (U ℂ).map (a • 𝟙 _) ≫ (U ℂ).map ((q X ℂ).f n)
    exact ((U ℂ).map_comp _ _).symm.trans
      ((congrArg (U ℂ).map (moduleScalar_comm ((q X ℂ).f n) a)).trans ((U ℂ).map_comp _ _))
  change (extendMap (p X ℂ) e ≫ (E X ℂ).inv) ≫ m = _
  rw [Category.assoc,h₀,← Category.assoc,← extendMap_comp,h₁,extendMap_comp,Category.assoc]

/-- Scalar multiplication on the additive Betti model acts by the
original complex scalar in ordinary singular cohomology. -/
theorem absoluteBettiToAdditiveSingular_scalar (n : ℕ) (a : ℂ) :
    (complexBettiToAdditiveSingular X n).hom ≫
      (D X n).map ((Q X).map (absoluteAdditiveSingularScalar X a)) =
    (U ℂ).map (a • 𝟙 _) ≫ (complexBettiToAdditiveSingular X n).hom := by
  let K := absoluteAdditiveSingularComplex X ℂ
  let b := sectionComparison X K (n : ℤ) 0 (flasque X ℂ)
  let c := absoluteAdditiveSingularScalar X a
  let d := extendedReadout X ℂ n
  let v := ((F ℂ).obj (O ℂ X)).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  let t := ((O ℂ X).sc n).mapHomologyIso (U ℂ)
  let m := (U ℂ).map (a • 𝟙 ((O ℂ X).homology n))
  let k := scalarRaw X a
  let k' := homologyMap (extendMap k e) (n : ℤ)
  let g := homologyMap (((Γ X).mapCochainComplexPlus.map c).hom) (n : ℤ)
  have h₁ : (D X n).map ((Q X).map c) ≫ b.hom = b.hom ≫ g :=
    flasqueSectionComparison_naturality c (n : ℤ) 0 (flasque X ℂ) (flasque X ℂ)
  have h₂ : homologyMap (rawToSupport X ℂ) (n : ℤ) ≫ g =
      k' ≫ homologyMap (rawToSupport X ℂ) (n : ℤ) := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun f => homologyMap f (n : ℤ)) (raw_scalar X a)
  have h₃ : v.inv ≫ k' = homologyMap k n ≫ v.inv := by
    apply (cancel_mono v.hom).mp
    have h := extendHomologyIso_hom_naturality k e (j := n) (j' := (n : ℤ)) rfl
    rw [Category.assoc,h,v.inv_hom_id_assoc,Category.assoc,v.inv_hom_id,Category.comp_id]
  have h₄ : homologyMap k n ≫ t.hom = t.hom ≫ m := by
    have h := ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor (ModuleCat.{0} ℂ) z n).map (a • 𝟙 (O ℂ X))) (U ℂ)
    change homologyMap k n ≫ t.hom =
      t.hom ≫ (U ℂ).map (homologyMap (a • 𝟙 (O ℂ X)) n) at h
    rw [complexCochainHomology_scalar] at h
    exact h
  have h₅ : d.hom ≫ k' = m ≫ d.hom := by
    have ht : t.inv ≫ homologyMap k n = m ≫ t.inv := by
      apply (cancel_mono t.hom).mp
      rw [Category.assoc,h₄,t.inv_hom_id_assoc,Category.assoc,t.inv_hom_id]
      exact (Category.comp_id m).symm
    change (t.inv ≫ v.inv) ≫ k' = m ≫ (t.inv ≫ v.inv)
    rw [Category.assoc,h₃,← Category.assoc,ht,Category.assoc]
  apply (cancel_mono b.hom).mp
  change ((d.hom ≫ homologyMap (rawToSupport X ℂ) (n : ℤ) ≫ b.inv) ≫
      (D X n).map ((Q X).map c)) ≫ b.hom =
    (m ≫ (d.hom ≫ homologyMap (rawToSupport X ℂ) (n : ℤ) ≫ b.inv)) ≫ b.hom
  simp only [Category.assoc,h₁,b.inv_hom_id_assoc,b.inv_hom_id]
  rw [h₂,← Category.assoc d.hom,h₅,Category.assoc]
  exact congrArg (m ≫ d.hom ≫ ·) (Category.comp_id _).symm

#print axioms absoluteBettiToAdditiveSingular_scalar

end
end MumfordUpstream
