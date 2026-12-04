import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeUniversalCoefficientNaturality
import OAI.AlgebraicTopology.Support.RelativeCohomologySheaf
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
import Mathlib.Topology.Sheaves.Sheafify

/-! # Comparison of the two relative singular cohomology presheaves -/

namespace MumfordUpstream.RelativeCohomologyComparison

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular
open OAI.AlgebraicGeometry.CycleClass.Geometric

noncomputable section

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ AddCommGrpCat.{0} := forget₂ _ _

private def cohomologyIso (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    RelativeSequence.relativeSingularCohomology Q X A n ≅
      Singular.Cohomology.RelativeCohomology ℚ (TopPair.ofSubset (X := X) A) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (.up ℕ) n).mapIso
    (RelativeChainD.Cycles.relativeScalarCochainDualIso ℚ X A)

private abbrev catPresheaf (X : TopCat.{0}) (S : Set X) (n : ℕ) :=
  RelativeOpenSupport.relativeCohomologyPresheaf Q X Sᶜ n ⋙ UQ

private def supportComponent (X : TopCat.{0}) (S : Set X) (n : ℕ) (V : (Opens X)ᵒᵖ) :
    (catPresheaf X S n).obj V ≅ (supportRelativeCohomologyPresheaf X S n).obj V :=
  UQ.mapIso (cohomologyIso (TopCat.of V.unop) (RelativeOpenSupport.relativeOpenSubspace Sᶜ V.unop) n)

set_option backward.isDefEq.respectTransparency false in
private theorem supportComponent_naturality (X : TopCat.{0}) (S : Set X) (n : ℕ)
    {V W : (Opens X)ᵒᵖ} (a : V ⟶ W) :
    (catPresheaf X S n).map a ≫ (supportComponent X S n W).hom =
      (supportComponent X S n V).hom ≫ (supportRelativeCohomologyPresheaf X S n).map a := by
      let f : TopCat.of W.unop ⟶ TopCat.of V.unop := (Opens.toTopCat X).map a.unop
      let A : Set (TopCat.of W.unop) := RelativeOpenSupport.relativeOpenSubspace Sᶜ W.unop
      let B : Set (TopCat.of V.unop) := RelativeOpenSupport.relativeOpenSubspace Sᶜ V.unop
      let h : Set.MapsTo f A B := fun _ hx => hx
      let p : TopPair.ofSubset (X := TopCat.of W.unop) A ⟶ TopPair.ofSubset (X := TopCat.of V.unop) B :=
        LocalHomology.NormalProjectionCoclass.Singular.neighborhoodSupportInclusionPairMap
        (leOfHom a.unop) S
      have hp : (Singular.Cohomology.relativeChainFunctor ℚ).map p =
          RelativeScalarChains.Cycles.relativeScalarChainsMap ℚ f h := by
        apply (cancel_epi (RelativeScalarChains.Cycles.relativeScalarChainProjection ℚ (TopCat.of W.unop) A)).mp
        rw [RelativeScalarChains.Cycles.relativeScalarChainProjection_naturality]
        let F := Singular.Cohomology.chainPairFunctor ℚ
        exact ((Limits.coker.π _).naturality (F.map p)).symm
      have hc : Singular.Cohomology.relativeCochainComplexMap ℚ p =
          DualComplexUniversalCoefficient.Cycles.linearHomCochainMap
            (RelativeScalarChains.Cycles.relativeScalarChainsMap ℚ f h) Q := by
        change OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap
          ((Singular.Cohomology.relativeChainFunctor ℚ).map p) = _
        rw [hp]
        rfl
      have e := RelativeUniversalCoefficientNaturality.Cycles.relativeCochainDualIso_homology_naturality Q f h n
      change UQ.map (RelativeSequence.relativeSingularCohomologyMap Q f h n) ≫
          UQ.map (HomologicalComplex.homologyMap (RelativeChainD.Cycles.relativeCochainDualIso Q _ A).hom n) =
        UQ.map (HomologicalComplex.homologyMap (RelativeChainD.Cycles.relativeCochainDualIso Q _ B).hom n) ≫
          UQ.map (HomologicalComplex.homologyMap (Singular.Cohomology.relativeCochainComplexMap ℚ p) n)
      rw [hc, ← UQ.map_comp, ← UQ.map_comp, e]

/-- The kernel-of-restriction and dual-of-relative-chains constructions give
the same relative rational cohomology presheaf after forgetting scalars. -/
def supportRelativePresheafIso (X : TopCat.{0}) (S : Set X) (n : ℕ) :
    catPresheaf X S n ≅ supportRelativeCohomologyPresheaf X S n :=
  NatIso.ofComponents (supportComponent X S n) (supportComponent_naturality X S n)

/-- The sheaf of relative singular cohomology has the actual rational relative
cohomology stalks, viewed as additive groups. -/
def supportRelativeStalkIso (X : TopCat.{0}) (S : Set X) (n : ℕ) (x : X) :
    TopCat.Presheaf.stalk (supportRelativeCohomologySheaf X S n).obj x ≅
      UQ.obj (TopCat.Presheaf.stalk (RelativeOpenSupport.relativeCohomologyPresheaf Q X Sᶜ n) x) := by
  let P := RelativeOpenSupport.relativeCohomologyPresheaf Q X Sᶜ n
  let F := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
  let e := toSheafify (Opens.grothendieckTopology X) (supportRelativeCohomologyPresheaf X S n)
  have he : IsIso (F.map e) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x
    AddCommGrpCat.{0} (supportRelativeCohomologyPresheaf X S n)
  exact (@asIso _ _ _ _ (F.map e) he).symm ≪≫ (F.mapIso (supportRelativePresheafIso X S n)).symm ≪≫
    (preservesColimitIso UQ ((OpenNhds.inclusion x).op ⋙ P)).symm

end

end MumfordUpstream.RelativeCohomologyComparison
