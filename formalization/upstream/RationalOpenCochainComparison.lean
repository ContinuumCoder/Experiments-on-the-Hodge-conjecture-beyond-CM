import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
import OAI.AlgebraicGeometry.Crystalline.Cohomology.SheafInjective
import OAI.AlgebraicGeometry.DivisorClass.Chern.Rational.SheafZeroIso
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SingularSheafZeroResolution
import OAI.AlgebraicTopology.Cohomology.Singular.OpenSheafComparison
import OAI.AlgebraicTopology.Cohomology.Singular.SheafFlasque
import OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
import OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
import OAI.AlgebraicTopology.Sheaf.FlasqueExtendNat
import OAI.AlgebraicTopology.Support.FlasqueComparison
import OAI.Algebra.Homology.MapExtend
import OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence

/-!
# Rational Betti cochains on all opens of one injective model

The natural map starts with singular cochains, sheafifies them and then
uses one augmentation-preserving map to the constant rational sheaf's
injective resolution. The same map computes cohomology on every open.
-/

namespace Mumford.RationalOpenCochainComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace Opposite
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev RationalSheaf (X : TopCat.{0}) := TopCat.Sheaf Coeff X
private abbrev constantQ (X : TopCat.{0}) : RationalSheaf X :=
  (constantSheaf (Opens.grothendieckTopology X) Coeff).obj Q
private abbrev locallyConstantQ := DivisorClass.Chern.Rational.ConstantSheaf.RationalCech.locallyConstantRationalSheaf
private abbrev localPresheaf := DivisorClass.Chern.Cech.Obj.RationalCech.locallyConstantPresheaf

local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private def constantsToFunctions (X : TopCat.{0}) :
    (Functor.const (Opens X)ᵒᵖ).obj Q ⟶ localPresheaf X where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ (X := U.unop) ℚ)
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply LocallyConstant.ext
    intro x
    rfl

private instance constantsToFunctions_locallyInjective (X : TopCat.{0}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (constantsToFunctions X) where
  equalizerSieve_mem {U} a b hab := by
    intro x hx
    have heq : a = b := congrArg (fun f : LocallyConstant U.unop ℚ => f ⟨x, hx⟩) hab
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    exact heq

private instance constantsToFunctions_locallySurjective (X : TopCat.{0}) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (constantsToFunctions X) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff (constantsToFunctions X)).2
  intro U f x hx
  let g : LocallyConstant U ℚ := f
  obtain ⟨V, hVU, hxV, hV⟩ :=
    DeRham.Comparison.ConstantLocallyConstant.locallyConstant_exists_constant_neighborhood U g ⟨x, hx⟩
  refine ⟨V, hVU, ⟨g ⟨x, hx⟩, ?_⟩, hxV⟩
  apply LocallyConstant.ext
  intro y
  exact (hV y).symm

/-- Mathlib's constant rational sheaf is the actual sheaf of
locally constant rational-valued functions. -/
def constantQIso (X : TopCat.{0}) : constantQ X ≅ locallyConstantQ X := by
  let J := Opens.grothendieckTopology X
  let f := (presheafToSheaf J Coeff).map (constantsToFunctions X)
  have : IsIso f := (J.W_iff (constantsToFunctions X)).mp (J.W_of_isLocallyBijective (constantsToFunctions X))
  exact asIso f ≪≫ (sheafificationIso (locallyConstantQ X)).symm

theorem constantQIso_hom_toSheafify (X : TopCat.{0}) (V : Opens X) (a : ℚ) :
    ((constantQIso X).hom.hom.app (op V))
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj Q)).app
        (op V) a) = LocallyConstant.const V a := by
  let J := Opens.grothendieckTopology X
  let u := constantsToFunctions X
  let Y := locallyConstantQ X
  have h : CategoryTheory.toSheafify J ((Functor.const (Opens X)ᵒᵖ).obj Q) ≫
      (constantQIso X).hom.hom = u := by
    change CategoryTheory.toSheafify J _ ≫ (sheafifyMap J u ≫ (isoSheafify J Y.property).inv) = _
    rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]
    have hId : toSheafify J (localPresheaf X) ≫ (isoSheafify J Y.property).inv =
        𝟙 (localPresheaf X) := (isoSheafify J Y.property).hom_inv_id
    rw [hId, Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) a

private abbrev singularComplex (X : TopCat.{0}) := Cohomology.Singular.SheafQuasiIso.sheafifiedCochainComplex
  (DeRham.Comparison.SingularPresheaf.singularPresheafComplex Q X)

private def singularResolution (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] :
    Comparison.Betti.ResolutionExactImage.Data (constantQ X) := by
  let K := singularComplex X
  let e : constantQ X ≅ K.cycles 0 := constantQIso X ≪≫
    DivisorClass.Chern.Rational.SheafZeroIso.RationalCech.locallyConstantRationalSheafZeroIso X ≪≫ K.isoHomologyπ₀.symm
  let a := e.hom ≫ K.iCycles 0
  have h : a ≫ K.d 0 1 = 0 := by simp [a, Category.assoc, K.iCycles_d 0 1]
  have hker := K.cyclesIsKernel 0 1 ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
  refine ⟨K, a, h, IsLimit.ofIsoLimit hker (Fork.ext e.symm ?_), ?_⟩
  · exact e.inv_hom_id_assoc _
  · exact HodgeConjecture.DegreeTwo.SingularSheafZeroResolution.Constructions.rationalSingularSheaf_positive_exact X

/-- An injective rational sheaf is flasque on actual topological opens. -/
theorem injective_isFlasque {X : TopCat.{0}} (F : RationalSheaf X) [Injective F] :
    TopCat.Sheaf.IsFlasque F where
  epi {U V} i := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    let a : Q ⟶ F.obj.obj V := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (F.obj.obj V) s)
    obtain ⟨b, hb⟩ := Crystalline.Cohomology.SheafInjective.SheafInjectiveRestrictions.exists_extension
      (Opens.grothendieckTopology X) i.unop Q F a
    refine ⟨b 1, ?_⟩
    exact (congrArg (fun f => f 1) hb).trans (one_smul ℚ s)

private def toInjective {X : TopCat.{0}} [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (I : InjectiveResolution (constantQ X)) : singularComplex X ⟶ I.cocomplex :=
  Comparison.Betti.ResolutionExactImage.toInjective (singularResolution X) I

abbrev openCochainSingularResolution (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] := singularResolution X

theorem openCochainSingularResolution_augmentation (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] :
    (openCochainSingularResolution X).augmentation =
      (constantQIso X).hom ≫ (sheafificationIso (locallyConstantQ X)).hom ≫
        (presheafToSheaf (Opens.grothendieckTopology X) Coeff).map
          (DivisorClass.Chern.Cech.Obj.RationalCech.locallyConstantSingularAugmentation X) := by
  let K := DeRham.Comparison.SingularPresheaf.singularPresheafComplex Q X
  let F := presheafToSheaf (Opens.grothendieckTopology X) Coeff
  let L := singularComplex X
  let A := DivisorClass.Chern.Cech.Obj.RationalCech.locallyConstantSingularAugmentation X
  let T := DivisorClass.Chern.Rational.SheafZeroIso.RationalCech.locallyConstantRationalAugmentation_kernel X
  let U := K.cyclesIsKernel 0 1 ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
  let e := T.conePointUniqueUpToIso U
  let z := (K.sc 0).mapHomologyIso F
  have hP : e.hom ≫ K.iCycles 0 = A := IsLimit.conePointUniqueUpToIso_hom_comp T U WalkingParallelPair.zero
  let C := (K.sc 0).mapCyclesIso F
  have hc : C.hom ≫ F.map (K.iCycles 0) = L.iCycles 0 := ShortComplex.mapCyclesIso_hom_iCycles (K.sc 0) F
  have hp : L.isoHomologyπ₀.hom ≫ z.hom = C.hom ≫ F.map K.isoHomologyπ₀.hom :=
    OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence.homologyComparison_cycles (K.sc 0) F
  have hz : F.map K.isoHomologyπ₀.hom ≫ z.inv ≫ L.isoHomologyπ₀.inv = C.inv := by
    apply (cancel_mono (L.isoHomologyπ₀.hom ≫ z.hom)).mp
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    calc
      _ = C.inv ≫ C.hom ≫ F.map K.isoHomologyπ₀.hom := (C.inv_hom_id_assoc _).symm
      _ = C.inv ≫ L.isoHomologyπ₀.hom ≫ z.hom := congrArg (C.inv ≫ ·) hp.symm
      _ = _ := (Category.assoc C.inv _ _).symm
  have h : F.map (K.isoHomologyπ₀.hom) ≫ z.inv ≫ L.isoHomologyπ₀.inv ≫ L.iCycles 0 = F.map (K.iCycles 0) := by
    calc
      _ = (F.map K.isoHomologyπ₀.hom ≫ z.inv ≫ L.isoHomologyπ₀.inv) ≫ L.iCycles 0 := by
        simp only [Category.assoc]
      _ = _ := by rw [hz, ← hc, Iso.inv_hom_id_assoc]
  change (constantQIso X).hom ≫ (sheafificationIso (locallyConstantQ X)).hom ≫
    F.map (e.hom ≫ K.isoHomologyπ₀.hom) ≫ z.inv ≫ L.isoHomologyπ₀.inv ≫ L.iCycles 0 = _
  simp only [F.map_comp, Category.assoc]
  rw [h, ← F.map_comp, hP]

/-- Evaluation on any open preserves a quasi-isomorphism between
bounded-below termwise flasque rational complexes. -/
theorem natSections_quasiIso {X : TopCat.{0}}
    {K L : CochainComplex (RationalSheaf X) ℕ} (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ n, TopCat.Sheaf.IsFlasque (K.X n)) (hL : ∀ n, TopCat.Sheaf.IsFlasque (L.X n)) (U : Opens X) :
    QuasiIso (((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map f) := by
  let F := rationalSheafForget X
  let J := (F.mapHomologicalComplex (.up ℕ)).map f
  let P := rationalSheafForgetComplex K
  let R := rationalSheafForgetComplex L
  let e := ComplexShape.embeddingUpNat
  have hJ : QuasiIso J := HomologicalComplex.quasiIso_map_of_preservesHomology f F
  have he : QuasiIso (HomologicalComplex.extendMap J e) :=
    (HomologicalComplex.quasiIso_extendMap_iff J e).mpr hJ
  have hP (n : ℕ) : (P.X n).IsFlasque := by
    have := hK n
    exact rationalSheafForget_isFlasque (K.X n)
  have hR (n : ℕ) : (R.X n).IsFlasque := by
    have := hL n
    exact rationalSheafForget_isFlasque (L.X n)
  have hsections := Support.FlasqueComparison.TopCat.Sheaf.supportEvaluation_map_quasiIso_of_flasque X U
    (HomologicalComplex.extendMap J e) 0 0
    (fun n => OAI.AlgebraicTopology.Sheaf.FlasqueExtendNat.TopCat.extendNat_term_isFlasque P hP n)
    (fun n => OAI.AlgebraicTopology.Sheaf.FlasqueExtendNat.TopCat.extendNat_term_isFlasque R hR n)
  let G := additiveSheafSections U
  let E := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso G P e
  let E' := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso G R e
  let g₁ := ((G.mapHomologicalComplex (.up ℤ)).map (HomologicalComplex.extendMap J e))
  let g₂ := HomologicalComplex.extendMap ((G.mapHomologicalComplex (.up ℕ)).map J) e
  let EI : Arrow.mk g₁ ≅ Arrow.mk g₂ := Arrow.isoMk E E' (by
    change E.hom ≫ g₂ = g₁ ≫ E'.hom
    exact (OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_naturality G P e J).symm)
  have hn : QuasiIso (((G.mapHomologicalComplex (.up ℕ)).map J)) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ e).mp
      ((quasiIso_iff_of_arrow_mk_iso _ _ EI).mp hsections)
  let g := ((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map f
  let g' := (rationalForget.mapHomologicalComplex (.up ℕ)).map g
  let e' : Arrow.mk ((G.mapHomologicalComplex (.up ℕ)).map J) ≅ Arrow.mk g' :=
    Arrow.isoMk (rationalSheafForgetSectionsComplexIso U K) (rationalSheafForgetSectionsComplexIso U L)
      (rationalSheafForgetSectionsComplexIso_naturality U f).symm
  have hg : QuasiIso g' := (quasiIso_iff_of_arrow_mk_iso _ _ e').mp hn
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology g rationalForget).mp hg

/-- The rational Betti cochains of an actual open map to that open's
sections of the same, ambient injective resolution. -/
def openToInjective {X : TopCat.{0}} [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (I : InjectiveResolution (constantQ X)) (U : Opens X) :
    Cohomology.Singular.Basic.singularCochains Q (TopCat.of U) ⟶ rationalSheafSectionsComplex U I.cocomplex :=
  Cohomology.Singular.OpenSheafComparison.singularCochainsToOpenSheafSections Q X U ≫
    ((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map (toInjective I)

theorem openToInjective_from_augmented {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] (I : InjectiveResolution (constantQ X)) (U : Opens X) :
    openToInjective I U = Cohomology.Singular.OpenSheafComparison.singularCochainsToOpenSheafSections Q X U ≫
      ((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map
        (Comparison.Betti.ResolutionExactImage.toInjective (openCochainSingularResolution X) I) := rfl

/-- For metrizable, strongly locally contractible ambient spaces, this
is a quasi-isomorphism on every open, over the rational field. -/
theorem openToInjective_quasiIso {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantQ X)) (U : Opens X) : QuasiIso (openToInjective I U) := by
  let : MetricSpace X := metrizableSpaceMetric X
  have hcompare : QuasiIso (Cohomology.Singular.OpenSheafComparison.singularCochainsToOpenSheafSections Q X U) :=
    Cohomology.Singular.OpenSheafComparison.quasiIso_singularCochainsToOpenSheafSections_of_paracompact ℚ X U
  have hres : QuasiIso (toInjective I) :=
    Comparison.Betti.ResolutionExactImage.toInjective_quasiIso (singularResolution X) I
  have hsec : QuasiIso (((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map (toInjective I)) :=
    natSections_quasiIso (toInjective I)
      (Cohomology.Singular.SheafFlasque.sheafifiedSingularCochains_isFlasque_of_metrizable Q X)
      (fun n => by have := I.injective n; exact injective_isFlasque _) U
  exact quasiIso_comp _ _ (hφ := hcompare) (hφ' := hsec)

private def sectionsRestrict {X : TopCat.{0}} {U V : Opens X} (r : U ⟶ V) :
    rationalSheafSections V ⟶ rationalSheafSections U :=
  Functor.whiskerLeft (TopCat.Sheaf.forget Coeff X) ((evaluation (Opens X)ᵒᵖ Coeff).map r.op)

/-- All the local comparisons are induced by one map of cochain
presheaves. In particular they commute with actual restriction maps. -/
theorem openToInjective_naturality {X : TopCat.{0}} [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (I : InjectiveResolution (constantQ X)) {U V : Opens X} (r : U ⟶ V) :
    Cohomology.Singular.Functor.singularPullback Q ((Opens.toTopCat X).map r) ≫ openToInjective I U =
      openToInjective I V ≫ ((sectionsRestrict r).mapHomologicalComplex (.up ℕ)).app I.cocomplex := by
  dsimp only [openToInjective]
  simp only [← Category.assoc]
  rw [Cohomology.Singular.OpenSheafComparison.singularCochainsToOpenSheafSections_naturality]
  simp only [Category.assoc]
  congr 1
  exact ((sectionsRestrict r).mapHomologicalComplex (.up ℕ)).naturality (toInjective I) |>.symm

#print axioms constantQIso
#print axioms openToInjective_quasiIso
#print axioms openToInjective_naturality

end

end Mumford.RationalOpenCochainComparison
