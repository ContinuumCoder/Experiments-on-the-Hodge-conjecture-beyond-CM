import MumfordUpstream.ComplexRelativeGlobalSections
import MumfordUpstream.OrdinaryLocalizationGlobalReadout
import MumfordUpstream.DerivedSingleTransportCohomology
import MumfordUpstream.ComplexSupportNormalSheafReadout

/-! Forgetting scalar multiplication transports the complex normal
orientation to the unshifted ordinary additive support complex. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open CategoryTheory.Functor
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedSingleTransportCohomology
open Mumford.SingleDegreeNormalization
open MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev S (X : TopCat.{0}) := Sheaf (J X) C
private abbrev A (X : TopCat.{0}) := Sheaf (J X) B
private abbrev U := complexSheafUnderlying
private abbrev CΓ (X : TopCat.{0}) : S X ⥤ C := Sheaf.Γ (J X) C
private abbrev AΓ (X : TopCat.{0}) : A X ⥤ B := Sheaf.Γ (J X) B
private abbrev EΓ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance orientationModuleSheafDerived (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance orientationAdditiveSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance orientationTopCatSheafDerived (X : TopCat.{0}) : HasDerivedCategory (TopCat.Sheaf B X) :=
  HasDerivedCategory.standard _
local instance orientationModuleDerived : HasDerivedCategory C := HasDerivedCategory.standard _
local instance orientationGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance orientationModuleGlobalAdditive (X : TopCat.{0}) : (CΓ X).Additive :=
  (constantSheafΓAdj (J X) C).right_adjoint_additive
local instance orientationGroupGlobalAdditive (X : TopCat.{0}) : (AΓ X).Additive :=
  (constantSheafΓAdj (J X) B).right_adjoint_additive

local instance orientationTopGlobalAdditive (X : TopCat.{0}) : (EΓ X).Additive :=
  ⟨by intros; rfl⟩

private abbrev SΓ (X : TopCat.{0}) (n : ℤ) :=
  (CΓ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C n
private abbrev TΓ (X : TopCat.{0}) (n : ℤ) :=
  (EΓ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n
private abbrev D (X : TopCat.{0}) := (U X).rightDerivedFunctorPlus

/-- The complex and additive hypercohomology comparisons agree already
on the full bounded-below derived category. -/
def complexDerivedGlobalUnderlyingNatIso (X : TopCat.{0}) (n : ℤ) :
    SΓ X n ⋙ UC ≅ D X ⋙ TΓ X n := by
  letI : (EΓ X).Additive := orientationTopGlobalAdditive X
  let e := (derivedExactCohomologyNatIso UC n).symm
  let B₀ := DerivedCategory.Plus.homologyFunctor B n
  let g : AΓ X ≅ EΓ X := Sheaf.ΓNatIsoSheafSections (J X) B isTerminalTop
  let h := Mumford.DeligneIntersectionComplex.rightDerivedNatIso g
  exact isoWhiskerLeft (CΓ X).rightDerivedFunctorPlus e ≪≫
    isoWhiskerRight (forgetDerivedSectionsIso X ≪≫
      isoWhiskerLeft (D X) h) B₀

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev Q₀ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev CS (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (S X) 2
private abbrev AS (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A X) 2

private def complexSingleToUnderlying (X : TopCat.{0}) (L : S X) :
    (AS X).obj ((U X).obj L) ≅ (D X).obj ((CS X).obj L) := by
  let Z : CochainComplex.Plus (S X) := ⟨(CochainComplex.singleFunctor (S X) 2).obj L,⟨2,inferInstance⟩⟩
  let W : CochainComplex.Plus (A X) :=
    ⟨(CochainComplex.singleFunctor (A X) 2).obj ((U X).obj L),⟨2,inferInstance⟩⟩
  let e : (U X).mapCochainComplexPlus.obj Z ≅ W :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
      ((singleMapHomologicalComplex (U X) (.up ℤ) 2).app L)
  exact (Q₀ X).mapIso e.symm ≪≫
    @asIso _ _ _ _ ((U X).rightDerivedFunctorPlusUnit.app Z) (isIso_rightDerivedUnit_of_exact _ _)

variable {Z X : TopCat.{0}} [MetrizableSpace X] [StronglyLocallyContractibleSpace X]
  (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i)
  (V : Opens X) (hV : (V : Set X) = (Set.range i)ᶜ)
  (N : ∀ x : Z, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
    Nonempty (ImmersionNormalPair E ℂ i x))
  (θ : (relativeCohomologyPresheaf k X (V : Set X) 2).obj (op ⊤))
  (hθ : ∀ z : Z, (relativeCohomologyPresheaf k X (V : Set X) 2).germ ⊤ (i z)
    (by trivial) θ ≠ 0)

private abbrev L := (TopCat.Sheaf.pushforward C i).obj (fieldConstantSheaf ℂ Z)
private abbrev m := regularComplexModuleSupportOrientation i V hV N hi θ hθ
private abbrev c := complexSingleToUnderlying X (L i)
private abbrev d := complexRelativeSupportUnderlyingIso X V ≪≫ derivedComplexSingularSupportToInjective X V

private theorem complexSingleToUnderlying_symm_hom_eq (X : TopCat.{0}) (L : S X) :
    (complexSingleToUnderlying X L).inv =
      (rightDerivedSingleTransport (U X) (Iso.refl ((U X).obj L)) 2).hom := by
  let Z : CochainComplex.Plus (S X) :=
    ⟨(CochainComplex.singleFunctor (S X) 2).obj L,⟨2,inferInstance⟩⟩
  let W : CochainComplex.Plus (A X) :=
    ⟨(CochainComplex.singleFunctor (A X) 2).obj ((U X).obj L),⟨2,inferInstance⟩⟩
  let p : (U X).mapCochainComplexPlus.obj Z ≅ W :=
    (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
      ((singleMapHomologicalComplex (U X) (.up ℤ) 2).app L)
  let q := @asIso _ _ _ _ ((U X).rightDerivedFunctorPlusUnit.app Z)
    (isIso_rightDerivedUnit_of_exact _ _)
  change ((Q₀ X).mapIso p.symm ≪≫ q).inv = _
  unfold rightDerivedSingleTransport
  simp only [Iso.trans_inv,Iso.trans_hom,Functor.mapIso_inv,Functor.mapIso_hom,Iso.symm_inv]
  apply congrArg (q.inv ≫ ·)
  apply congrArg (Q₀ X).map
  apply (CochainComplex.Plus.ι (A X)).map_injective
  change ((singleMapHomologicalComplex (U X) (.up ℤ) 2).app L).hom =
    (((singleMapHomologicalComplex (U X) (.up ℤ) 2).app L) ≪≫
      (CochainComplex.singleFunctor (A X) 2).mapIso (Iso.refl ((U X).obj L))).hom
  simp only [Functor.mapIso_refl,Iso.trans_hom,Iso.refl_hom]
  exact (Category.comp_id _).symm

/-- The unshifted orientation on the actual injective support of the
ordinary complex-constant localization sequence. -/
def regularComplexAdditiveUnshiftedOrientation :
    (AS X).obj ((U X).obj (L i)) ≅ (Q₀ X).obj (relativeSupportComplex X V) :=
  c i ≪≫ (D X).mapIso (m i hi V hV N θ hθ) ≪≫ d (X := X) V

open MumfordUpstream.ComplexSingularSupportDerived in
theorem regularComplexAdditiveUnshiftedOrientation_homology :
    (singleCohomologyIso (A X) 2).inv.app ((U X).obj (L i)) ≫
      (DerivedCategory.Plus.homologyFunctor (A X) 2).map
        (regularComplexAdditiveUnshiftedOrientation i hi V hV N θ hθ).hom ≫
      (DerivedCategory.homologyFunctorFactors (A X) 2).hom.app (relativeSupportComplex X V).obj =
    (U X).map (regularComplexOrientationLineIso_of_normalCharts i hi V hV θ N hθ).hom ≫
      (complexSingularSupportedCohomologyIso X V 2).hom := by
  let P := DerivedCategory.Plus.homologyFunctor (S X) 2
  let H := DerivedCategory.Plus.homologyFunctor (A X) 2
  let q := derivedExactCohomologyNatIso (U X) 2
  let L := L i
  let e := (singleCohomologyIso (A X) 2).app ((U X).obj L)
  let f := (singleCohomologyIso (S X) 2).app L
  let g := c i
  let B := (CS X).obj L
  let K := (Q X).obj (regularComplexModuleSupport V)
  let m := m i hi V hV N θ hθ
  let n := (regularComplexModuleSupport_homology V 2).hom
  have hS : H.map g.inv ≫ e.hom = q.hom.app B ≫ (U X).map f.hom := by
    rw [complexSingleToUnderlying_symm_hom_eq]
    have hp : H.map (rightDerivedSingleTransport (U X) (Iso.refl ((U X).obj L)) 2).hom ≫ e.hom =
        q.hom.app B ≫ (U X).map f.hom ≫ 𝟙 ((U X).obj L) :=
      rightDerivedSingleTransport_cohomology (U X) (Iso.refl ((U X).obj L)) 2
    exact hp.trans (congrArg (q.hom.app B ≫ ·) (Category.comp_id _))
  have hS' : e.inv ≫ H.map g.hom ≫ q.hom.app B = (U X).map f.inv := by
    apply (cancel_mono ((U X).map f.hom)).mp
    simp only [Category.assoc, ← hS, ← H.map_comp_assoc, g.hom_inv_id, H.map_id, Category.id_comp,
      e.inv_hom_id, ← (U X).map_comp, f.inv_hom_id, (U X).map_id]
    erw [H.map_id, Category.id_comp,e.inv_hom_id]
    rfl
  have hM : H.map ((D X).map m.hom) ≫ q.hom.app K =
    q.hom.app B ≫ (U X).map (P.map m.hom) := q.hom.naturality m.hom
  have hm : f.inv ≫ P.map m.hom ≫ n =
      (regularComplexOrientationLineIso_of_normalCharts i hi V hV θ N hθ).hom :=
    regularComplexModuleSupportOrientation_homology i V hV N hi θ hθ
  change e.inv ≫ H.map (g.hom ≫ (D X).map m.hom ≫ (d V).hom) ≫ _ = _
  simp only [H.map_comp,Category.assoc]
  have hT := complexSupportToInjective_normal_homology X V
  erw [hT, reassoc_of% hM, reassoc_of% hS', ← (U X).map_comp_assoc,
    ← (U X).map_comp_assoc, Category.assoc, hm]

def regularComplexOrientationSourceGlobalUnderlying (n : ℤ) :
    UC.obj ((SΓ X n).obj ((CS X).obj (L i))) ≅
      (TΓ X n).obj ((AS X).obj ((U X).obj (L i))) :=
  (complexDerivedGlobalUnderlyingNatIso X n).app _ ≪≫ (TΓ X n).mapIso (c i).symm

private def orientationDegreeTwoSingle (L : S X) : CochainComplex.Plus (S X) :=
  ⟨(CochainComplex.singleFunctor (S X) 2).obj L,⟨2,inferInstance⟩⟩

private def orientationAdditiveDegreeTwoSingle (L : A X) : CochainComplex.Plus (A X) :=
  ⟨(CochainComplex.singleFunctor (A X) 2).obj L,⟨2,inferInstance⟩⟩

private def complexForgetTwoTermSingleIso (L : S X) :
    (U X).mapCochainComplexPlus.obj (orientationDegreeTwoSingle L) ≅
      orientationAdditiveDegreeTwoSingle ((U X).obj L) :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    ((singleMapHomologicalComplex (U X) (.up ℤ) 2).app L)

private def orientationDerivedGlobalTop (X : TopCat.{0}) :
    (AΓ X).rightDerivedFunctorPlus ≅ (EΓ X).rightDerivedFunctorPlus :=
  Mumford.DeligneIntersectionComplex.rightDerivedNatIso
    (show AΓ X ≅ EΓ X from Sheaf.ΓNatIsoSheafSections (J X) B isTerminalTop)

/-- The degree-two orientation source uses the ordinary scalar
comparison of the same single complex. -/
theorem regularComplexOrientationSourceGlobalUnderlying_cochain (n : ℤ) :
    regularComplexOrientationSourceGlobalUnderlying i n =
      complexUnderlyingHypercohomologyIso X (orientationDegreeTwoSingle (L i)) n ≪≫
        ((AΓ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n).mapIso
          ((Q₀ X).mapIso (complexForgetTwoTermSingleIso (L i))) ≪≫
        (DerivedCategory.Plus.homologyFunctor B n).mapIso
          ((orientationDerivedGlobalTop X).app ((AS X).obj ((U X).obj (L i)))) := by
  apply Iso.ext
  let K := orientationDegreeTwoSingle (L i)
  let A₀ := (AΓ X).rightDerivedFunctorPlus
  let T₀ := (EΓ X).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor B n
  let u := @asIso _ _ _ _ ((U X).rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact _ _)
  let s := (Q₀ X).mapIso (complexForgetTwoTermSingleIso (L i))
  let t := orientationDerivedGlobalTop X
  let L₀ := (Q X).obj K
  let β := ((derivedExactCohomologyNatIso UC n).inv.app ((CΓ X).rightDerivedFunctorPlus.obj L₀))
  let g := (forgetDerivedSectionsIso X).hom.app L₀
  have hn := t.hom.naturality (u.inv ≫ s.hom)
  change A₀.map (u.inv ≫ s.hom) ≫ t.hom.app _ =
    t.hom.app ((D X).obj L₀) ≫ T₀.map (u.inv ≫ s.hom) at hn
  change (β ≫ H.map (g ≫ t.hom.app ((D X).obj L₀))) ≫ H.map (T₀.map (u.inv ≫ s.hom)) =
    (β ≫ H.map (g ≫ A₀.map u.inv)) ≫ H.map (A₀.map s.hom) ≫ H.map (t.hom.app _)
  simp only [Category.assoc]
  rw [← H.map_comp, ← H.map_comp, ← H.map_comp]
  apply congrArg (fun k => β ≫ H.map k)
  rw [Category.assoc,← hn,Functor.map_comp,Category.assoc]
  simp only [Category.assoc]

#print axioms regularComplexOrientationSourceGlobalUnderlying_cochain

def regularComplexOrientationTargetGlobalUnderlying (n : ℤ) :
    UC.obj ((SΓ X n).obj ((Q X).obj (regularComplexModuleSupport V))) ≅
      (TΓ X n).obj ((Q₀ X).obj (relativeSupportComplex X V)) :=
  (complexDerivedGlobalUnderlyingNatIso X n).app _ ≪≫ (TΓ X n).mapIso (d (X := X) V)

/-- The literal additive orientation induces the underlying map of the
complex-linear orientation on derived global cohomology. -/
theorem regularComplexAdditiveUnshiftedOrientation_global (n : ℤ) :
    UC.map ((SΓ X n).map (m i hi V hV N θ hθ).hom) ≫
      (regularComplexOrientationTargetGlobalUnderlying V n).hom =
    (regularComplexOrientationSourceGlobalUnderlying i n).hom ≫ (TΓ X n).map
      (regularComplexAdditiveUnshiftedOrientation i hi V hV N θ hθ).hom := by
  let z := m i hi V hV N θ hθ
  let t := TΓ X n
  let g := (complexDerivedGlobalUnderlyingNatIso X n).hom
  let h := g.naturality z.hom
  change UC.map ((SΓ X n).map z.hom) ≫ g.app _ =
    g.app _ ≫ t.map ((D X).map z.hom) at h
  change UC.map ((SΓ X n).map z.hom) ≫ (g.app _ ≫ t.map (d (X := X) V).hom) =
    (g.app _ ≫ t.map (c i).inv) ≫ t.map ((c i).hom ≫ (D X).map z.hom ≫ (d (X := X) V).hom)
  rw [← Category.assoc, h]
  simp only [Category.assoc, ← t.map_comp, (c i).inv_hom_id_assoc] <;> rfl

/-- The forgetful comparison reads the actual singular support and then
its normalized injective realization. -/
theorem regularComplexOrientationTargetGlobalUnderlying_eq (n : ℤ) :
    regularComplexOrientationTargetGlobalUnderlying V n =
      complexRelativeSupportGlobalUnderlyingIso X V n ≪≫
        (TΓ X n).mapIso (derivedComplexSingularSupportToInjective X V) := by
  apply Iso.ext
  let K := (Q X).obj (regularComplexModuleSupport V)
  let L₀ := MumfordUpstream.RelativeSheafRationalComplex.derivedSingularSupport ℂ X V
  let T := derivedComplexSingularSupportToInjective X V
  let H₀ := DerivedCategory.Plus.homologyFunctor B n
  let R := (AΓ X).rightDerivedFunctorPlus
  let E := (EΓ X).rightDerivedFunctorPlus
  let g : AΓ X ≅ EΓ X := Sheaf.ΓNatIsoSheafSections (J X) B isTerminalTop
  letI : (EΓ X).Additive := orientationTopGlobalAdditive X
  let p := Mumford.DeligneIntersectionComplex.rightDerivedNatIso g
  let b := (complexRelativeSupportUnderlyingIso X V).hom
  let α := (forgetDerivedSectionsIso X).hom.app K
  let M := (CΓ X).rightDerivedFunctorPlus.obj K
  let β := (derivedExactCohomologyNatIso UC n).inv.app M
  have h : p.hom.app ((D X).obj K) ≫ E.map b = R.map b ≫ p.hom.app L₀ :=
    (p.hom.naturality b).symm
  have hL :
      (regularComplexOrientationTargetGlobalUnderlying V n).hom =
        β ≫ H₀.map (α ≫ p.hom.app ((D X).obj K) ≫ E.map b ≫ E.map T.hom) := by
    change (β ≫ H₀.map (α ≫ p.hom.app ((D X).obj K))) ≫ H₀.map (E.map (b ≫ T.hom)) = _
    rw [Category.assoc, ← H₀.map_comp, E.map_comp, Category.assoc]
  have hR :
      (complexRelativeSupportGlobalUnderlyingIso X V n ≪≫ (TΓ X n).mapIso T).hom =
        β ≫ H₀.map (α ≫ R.map b ≫ p.hom.app L₀ ≫ E.map T.hom) := by
    simp only [complexRelativeSupportGlobalUnderlyingIso, complexUnderlyingHypercohomologyIso,
      complexRelativeSupportUnderlyingIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.comp_map, Category.assoc]
    change β ≫ H₀.map (α ≫ R.map _) ≫ H₀.map (R.map _) ≫
      H₀.map (p.hom.app L₀) ≫ H₀.map (E.map T.hom) = _
    erw [← H₀.map_comp, ← H₀.map_comp, ← H₀.map_comp]
    simp only [Category.assoc]
    erw [← R.map_comp_assoc]
    rfl
  rw [hL,hR,reassoc_of% h]

#print axioms regularComplexOrientationTargetGlobalUnderlying_eq
#print axioms regularComplexAdditiveUnshiftedOrientation_homology
#print axioms regularComplexAdditiveUnshiftedOrientation
#print axioms regularComplexAdditiveUnshiftedOrientation_global

end
end MumfordUpstream.ComplexRegularSupportLine
