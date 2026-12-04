import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction
import OAI.AlgebraicTopology.Cohomology.Singular.StalkRestrictionIso
import Mumford.DeligneIntersectionComplex
import Mumford.SimplyConnectedLocalSheaf
import MumfordUpstream.ConstantModuleAcyclic

/-!
# Restriction of rational section cohomology

The sections of an ambient injective resolution on an open compute the
cohomology of the restricted rational sheaf. If that restriction is
constant and the open is contractible, those sections are exact in every
positive degree.
-/

namespace Mumford.RestrictedRationalSections

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalOpenCochainComparison Mumford.ConstantModuleAcyclic
open Mumford.SimplyConnectedLocalSheaf TopCat.Presheaf
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

namespace OpenRestrict
  export OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction.IntrinsicCech
    (restrict flasque_of_restrict restrictPushforwardAdjunction)
end OpenRestrict

/-- Restriction of a rational sheaf to the actual open subspace. -/
abbrev restrict {X : TopCat.{0}} (U : Opens X) :
    RationalSheaves X ⥤ RationalSheaves (TopCat.of U) :=
  OpenRestrict.restrict Coeff U.isOpenEmbedding

local instance {X : TopCat.{0}} (U : Opens X) : (restrict U).Additive where
  map_add := by intros; apply CategoryTheory.Sheaf.hom_ext; rfl

local instance {X : TopCat.{0}} (U : Opens X) : (restrict U).IsLeftAdjoint :=
  (OpenRestrict.restrictPushforwardAdjunction Coeff U.isOpenEmbedding).isLeftAdjoint

local instance {X : TopCat.{0}} (U : Opens X) : PreservesFiniteLimits (restrict U) := by
  let R := restrict U
  let F := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) Coeff
  let G := sheafToPresheaf (Opens.grothendieckTopology X) Coeff
  let H := (Functor.whiskeringLeft _ _ Coeff).obj U.isOpenEmbedding.functor.op
  have : PreservesFiniteLimits (R ⋙ F) := by
    change PreservesFiniteLimits (G ⋙ H)
    exact comp_preservesFiniteLimits G H
  constructor
  intro J _ _
  let hF : ReflectsLimitsOfShape J F :=
    inferInstanceAs (ReflectsLimitsOfShape J (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) Coeff))
  exact @preservesLimitsOfShape_of_reflects_of_preserves _ _ _ _ _ _ _ _ R F inferInstance hF

private def restrictedSectionsIso {X : TopCat.{0}} (U : Opens X) (K : CochainComplex (RationalSheaves X) ℕ) :
    rationalSheafSectionsComplex (⊤ : Opens (TopCat.of U))
      (((restrict U).mapHomologicalComplex (.up ℕ)).obj K) ≅ rationalSheafSectionsComplex U K := by
  change rationalSheafSectionsComplex (U.isOpenEmbedding.functor.obj ⊤) K ≅ _
  rw [Opens.isOpenEmbedding_obj_top U]

/-- The germ-chart condition restricts to every actual open subspace. -/
theorem restrict_hasLocalGermCharts {X : TopCat.{0}} (U : Opens X) (F : RationalSheaves X)
    (hF : HasLocalGermBasis F) : HasLocalGermCharts ((restrict U).obj F) := by
  let A := U.isOpenEmbedding.functor
  let B := Opens.map U.inclusion'
  let P : X.Presheaf Coeff := F.1
  let R : (TopCat.of U).Presheaf Coeff := ((restrict U).obj F).1
  have hA (W : Opens X) (hW : W ≤ U) : A.obj (B.obj W) = W := by
    change U.isOpenEmbedding.isOpenMap.functor.obj (B.obj W) = W
    rw [Opens.functor_obj_map_obj, Opens.isOpenEmbedding_obj_top, inf_eq_right.mpr hW]
  have hmem (Z : Opens (TopCat.of U)) (z : U) (hz : z ∈ Z) : z.val ∈ A.obj Z :=
    ⟨z, hz, rfl⟩
  have hpre (W : Opens X) (Z : Opens (TopCat.of U)) (h : W ≤ A.obj Z) : B.obj W ≤ Z := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := h hz
    exact (Subtype.ext hwz : w = z) ▸ hw
  intro x
  obtain ⟨W, hxW, hWU, hW⟩ := hF x.val U x.property
  let W' := B.obj W
  refine ⟨W', hxW, fun y hy => ?_⟩
  change Function.Bijective (R.germ W' y hy).hom
  have hG : IsIso (R.germ W' y hy) := StalkRestrictionIso.germ_isIso_of_cofinal_restrictions R
    y W' hy (fun Z hz => by
      obtain ⟨T, hyT, hT, hTg⟩ := hF y.val (W ⊓ A.obj Z) ⟨hy, hmem Z y hz⟩
      have hTW := hT.trans inf_le_left
      let T' := B.obj T
      have hT'W' : T' ≤ W' := (B.map (homOfLE hTW)).le
      have hT'Z : T' ≤ Z := hpre T Z (hT.trans inf_le_right)
      refine ⟨T', hyT, hT'W', hT'Z, ?_⟩
      let r := A.map (homOfLE hT'W')
      let g := P.germ (A.obj T') y.val (hmem T' y hyT)
      let h := P.germ (A.obj W') y.val (hmem W' y hy)
      have transport {L L' : Opens X} (e : L = L') (hyL : y.val ∈ L) (hyL' : y.val ∈ L')
          (hG : Function.Bijective (P.germ L' y.val hyL').hom) :
          Function.Bijective (P.germ L y.val hyL).hom := by
        subst L
        exact hG
      have hg : Function.Bijective g.hom :=
        transport (hA T (hTW.trans hWU)) (hmem T' y hyT) hyT (hTg y.val hyT)
      have hh : Function.Bijective h.hom :=
        transport (hA W hWU) (hmem W' y hy) hy (hW y.val hy)
      have w := P.germ_res r y.val (hmem T' y hyT)
      change IsIso (P.map r.op)
      apply (ConcreteCategory.isIso_iff_bijective _).2
      refine ⟨fun a b hab => hh.injective ?_, fun a => ?_⟩
      · have wa := ConcreteCategory.congr_hom w a
        have wb := ConcreteCategory.congr_hom w b
        exact wa.symm.trans ((congrArg g hab).trans wb)
      · obtain ⟨b, hb⟩ := hh.surjective (g a)
        exact ⟨b, hg.injective ((ConcreteCategory.congr_hom w b).trans hb)⟩)
  exact ConcreteCategory.bijective_of_isIso (R.germ W' y hy)

/-- If restriction is constant on a contractible open, the actual ambient
injective resolution's sections there are exact in each positive degree. -/
theorem sectionComplex_exactAt_of_constantRestriction {X : TopCat.{0}} (U : Opens X)
    [ContractibleSpace U] [LocallyPathConnectedSpace U] [StronglyLocallyContractibleSpace U] [MetrizableSpace U]
    {F : RationalSheaves X} (I : InjectiveResolution F) (M : Coeff)
    (e : constantModule (TopCat.of U) M ≅ (restrict U).obj F) (n : ℕ) (hn : n ≠ 0) :
    (rationalSheafSectionsComplex U I.cocomplex).ExactAt n := by
  let R := restrict U
  let L := ResolutionExactImage.exactImage (ResolutionExactImage.ofInjective I) R
  let K := ResolutionExactImage.changeSource L e
  let J := injectiveResolution (constantModule (TopCat.of U) M)
  let f := ResolutionExactImage.toInjective K J
  have hf : QuasiIso f := ResolutionExactImage.toInjective_quasiIso K J
  have hfl (i : ℕ) : TopCat.Sheaf.IsFlasque (K.complex.X i) := by
    let : Injective (I.cocomplex.X i) := I.injective i
    let : TopCat.Sheaf.IsFlasque (I.cocomplex.X i) := injective_isFlasque _
    exact OpenRestrict.flasque_of_restrict Coeff (I.cocomplex.X i) U.isOpenEmbedding
  let T := rationalSheafSections (⊤ : Opens (TopCat.of U))
  let : T.Additive := { map_add := rfl }
  let : T.PreservesZeroMorphisms := inferInstance
  let Tf := (T.mapHomologicalComplex (.up ℕ)).map f
  have hg : QuasiIso Tf :=
    natSections_quasiIso f hfl (fun i => by let := J.injective i; exact injective_isFlasque _) ⊤
  let E := (HomologicalComplex.homologyMapIso (restrictedSectionsIso U I.cocomplex) n).symm ≪≫
    isoOfQuasiIsoAt Tf n
  let Z := TopCat.of U
  let eu := (Functor.singularCohomologyFunctor M n).mapIso (Opens.inclusionTopIso Z).op
  let h := Contractible.isZero_singularCohomology_of_contractible M Z n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact h.of_iso (E ≪≫ sectionHomologyIso M J ⊤ n ≪≫ eu.symm)

/-- The homology of the actual ambient injective resolution's top sections
is the native bounded-below derived rational cohomology of its source. -/
def topSectionHomologyIso {X : TopCat.{0}} {F : RationalSheaves X}
    (I : InjectiveResolution F) (n : ℕ) :
    rationalSheafCohomology X (n : ℤ) F ≅
      (rationalSheafSectionsComplex (⊤ : Opens X) I.cocomplex).homology n := by
  let e := ComplexShape.embeddingUpNat
  let K := I.cocomplex.extend e
  have hK (q : ℤ) : Injective (K.X q) := by
    by_cases hq : ∃ k : ℕ, (k : ℤ) = q
    · obtain ⟨k, rfl⟩ := hq
      exact Injective.of_iso (I.cocomplex.extendXIso e (i := k) rfl).symm (I.injective k)
    · exact (I.cocomplex.isZero_extend_X e q (fun k hk => hq ⟨k, hk⟩)).injective
  let L : CochainComplex (InjectiveObject (RationalSheaves X)) ℤ := HomologicalComplex.liftObjectProperty _ K hK
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    change CochainComplex.IsStrictlyGE K 0
    dsimp [K, e]
    infer_instance
  let J : CochainComplex.Plus (InjectiveObject (RationalSheaves X)) := ⟨L, 0, hL⟩
  let J' := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj J
  let α := (HomologicalComplex.extendSingleIso e F 0 0 rfl).inv ≫ HomologicalComplex.extendMap I.ι e
  have : QuasiIso (HomologicalComplex.extendMap I.ι e) :=
    (HomologicalComplex.quasiIso_extendMap_iff I.ι e).mpr I.quasiIso
  have : QuasiIso α := by dsimp only [α]; infer_instance
  let β : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor (RationalSheaves X) 0).obj F :=
    (asIso (DerivedCategory.Q.map α)).symm ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (RationalSheaves X) 0).app F).symm
  let γ : DerivedCategory.Plus.Q.obj J' ≅ (DerivedCategory.Plus.singleFunctor (RationalSheaves X) 0).obj F :=
    DerivedCategory.Plus.ι.preimageIso (β ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso (RationalSheaves X) 0).app F).symm)
  let G := rationalGlobalSections X
  let H := DerivedCategory.Plus.homologyFunctor Coeff (n : ℤ)
  let p := asIso (G.rightDerivedFunctorPlusUnit.app J') ≪≫ (derivedRationalGlobalSections X).mapIso γ
  let a := H.mapIso p.symm ≪≫ (DerivedCategory.homologyFunctorFactors Coeff (n : ℤ)).app _
  let b := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso G I.cocomplex e
  let c := (((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso
    e (j := n) (j' := (n : ℤ)) rfl)
  let T := (sheafSections (Opens.grothendieckTopology X) Coeff).obj (op (⊤ : Opens X))
  letI : T.Additive := inferInstanceAs ((rationalSheafSections (⊤ : Opens X)).Additive)
  let d := (NatIso.mapHomologicalComplex (F := G) (G := T) (rationalGlobalSections_topIso X) (.up ℕ)).app I.cocomplex
  exact a ≪≫ HomologicalComplex.homologyMapIso b (n : ℤ) ≪≫ c ≪≫ HomologicalComplex.homologyMapIso d n

#print axioms sectionComplex_exactAt_of_constantRestriction
#print axioms topSectionHomologyIso
#print axioms restrict_hasLocalGermCharts

end

end Mumford.RestrictedRationalSections
