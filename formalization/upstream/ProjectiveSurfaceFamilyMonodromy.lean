import MumfordUpstream.ProjectiveSurfaceFibreCup
import MumfordUpstream.FibreTopDegreeFiniteMonodromy
import MumfordUpstream.CurveTestFamilyCompactEdge

/-! The fourth Betti direct image of a projective smooth surface family
over a punctured projective line has finite monodromy. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.FamilyBettiPullback MumfordUpstream.FiniteCoverLocalSystem
open MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.GaussianWeierstrassGraphComparison
open Mumford.Betti
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Powers.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveScheme.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback
open OAI.PiExponent

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B := Over.mk (ProjectiveLine.structureMap ℂ)
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X Y : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (f : X ⟶ Y) := schemeComplexPointsFunctor.map f
private abbrev pb := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev Op {S : TopCat.{0}} (U : Opens S) := (Opens.toTopCat S).obj U

local instance projectiveSurfaceMonodromySeparated : IsSeparated B.hom :=
  inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))

variable (W : Variety) (f : W.toOver ⟶ B) (V : Opens (top B))

private abbrev R := restrictedMap (map f) V
private abbrev j := ((Opens.map (map f)).obj V).inclusion'
private abbrev K : RationalSheaves (Op V) :=
  letI : HasDerivedCategory (RationalSheaves (Op V)) := HasDerivedCategory.standard _
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves (Op V)) 4).obj (directImageConstant (R W f V))

/-- The global square supplies the literal cup isomorphism on the
topological fibre of the actual restricted smooth family. -/
theorem projectiveSurfaceFamily_fibreCup_isIso (hf : IsDominant f.left) (hW : W.complexDimension = 3)
    (t : V) (h : Smooth (actualComplexFibre f t.val).hom) :
    IsIso (globalClassCupOnFibre (R W f V) (pb (j W f V) 4 (fubiniStudyPowerQ W 2)) t) := by
  let r := R W f V
  let x := j W f V
  let e : top (actualComplexFibre f t.val) ≅ fiberSpace r t :=
    TopCat.isoOfHomeo (scalarFibreHomeomorph f V t)
  let p := fiberInclusion r t
  let q := map (complexFibreProjection f t.val)
  let a := fubiniStudyPowerQ W 2
  have hMap : e.hom ≫ p ≫ x = q := by
    apply TopCat.ext
    intro y
    rfl
  have hPB : pb e.hom 4 (pb p 4 (pb x 4 a)) = pb q 4 a := by
    have h₁ := Functor.singularCohomologyPullback_comp Q p x 4
    have h₂ := Functor.singularCohomologyPullback_comp Q e.hom (p ≫ x) 4
    rw [hMap] at h₂
    exact (congrArg (fun y => pb e.hom 4 y) (ConcreteCategory.congr_hom h₁ a).symm).trans
      (ConcreteCategory.congr_hom h₂ a).symm
  let L := globalClassCupOnFibre r (pb x 4 a) t
  let M := ModuleCat.ofHom (singularCohomologyCup (top (actualComplexFibre f t.val)) 4 0 (pb q 4 a))
  have hCup : L ≫ pb e.hom 4 = pb e.hom 0 ≫ M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hh := singularCohomologyCup_pullback e.hom 4 0 (pb p 4 (pb x 4 a)) z
    rw [hPB] at hh
    exact hh
  let _ : IsIso M := scalarFibre_fubiniStudySquareCup_isIso W f t.val h hf hW
  let _ : IsIso (pb e.hom 0) := ((Functor.singularCohomologyFunctor Q 0).mapIso e.op).isIso_hom
  let _ : IsIso (pb e.hom 4) := ((Functor.singularCohomologyFunctor Q 4).mapIso e.op).isIso_hom
  let _ : IsIso (L ≫ pb e.hom 4) := hCup.symm ▸ inferInstanceAs (IsIso (pb e.hom 0 ≫ M))
  exact IsIso.of_isIso_comp_right L (pb e.hom 4)

#print axioms projectiveSurfaceFamily_fibreCup_isIso

private def finiteStalkMonodromy {S : TopCat.{0}} {s : S}
    (frame : StalkMonodromyFullFaithful S s) (L : RationalSheaves S) : Prop :=
  ∃ hL : HasLocalGermBasis L, (Set.range (frame.representation L hL)).Finite

/-- The actual fourth direct image over any smooth parameter open of
a projective threefold has finite monodromy. -/
theorem projectiveSurfaceFamily_fourthDirectImage_finiteMonodromy
    (hf : IsDominant f.left) (hW : W.complexDimension = 3)
    (U : B.left.Opens) (hU : Smooth (f.left ∣_ U))
    (hV : V = schemeAnalyticOpen B U) (s : V) [LocallyConnectedSpace (Op V)]
    (frame : StalkMonodromyFullFaithful (Op V) s)
    (finite : FiniteCoverMonodromy (S := Op V) s frame) :
    finiteStalkMonodromy frame (K W f V) := by
  let r := R W f V
  let X := (Opens.map (map f)).obj V
  have smoothFibre (t : V) := smooth_complexProjectiveFibre_of_restriction f t.val U (hV ▸ t.property) hU
  let _ : ∀ t : V, CompactSpace (fiberSpace r t) := fun t => by
    let _ : CompactSpace (schemeComplexPoints (actualComplexFibre f t.val)) :=
      (complexProjectiveFibre_presentation f t.val).compactSpace_complexPoints
    exact (scalarFibreHomeomorph f V t).compactSpace
  let _ : ∀ t : V, LocallyConnectedSpace (fiberSpace r t) := fun t => by
    let P := smoothScalarFibrePresentation W f t.val (smoothFibre t)
    let _ : ∀ C : irreducibleComponents P.carrier, LocallyPathConnectedSpace (P.componentVariety C).analyticSpace :=
      fun C => ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace
        (P.componentVariety C).analyticModel (P.componentVariety C).analyticSpace
    let e := P.componentPointsHomeomorph.trans (scalarFibreHomeomorph f V t)
    let _ : LocallyPathConnectedSpace (Σ C : irreducibleComponents P.carrier, (P.componentVariety C).analyticSpace) :=
      inferInstance
    exact e.symm.isOpenEmbedding.locallyConnectedSpace
  let _ : LocallyPathConnectedSpace (top W.toOver) :=
    ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace W.analyticModel W.analyticSpace
  let _ : LocallyPathConnectedSpace (Op X) := X.isOpen.locallyPathConnectedSpace
  let _ : StronglyLocallyContractibleSpace (top W.toOver) :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace W.analyticModel W.analyticSpace
  let _ : StronglyLocallyContractibleSpace (Op X) := X.isOpen.stronglyLocallyContractibleSpace
  let _ : MetrizableSpace (top W.toOver) := inferInstanceAs (MetrizableSpace W.analyticSpace)
  let _ : MetrizableSpace (Op X) := X.isOpenEmbedding.isEmbedding.metrizableSpace
  let I := injectiveResolution (constantRationalSheaf (Op X))
  obtain ⟨hBasis,hProd⟩ := hV.symm ▸ projectiveSmoothParameter_productCharts W f U hU
  have hb (t : Op V) (A : Opens (Op V)) (ht : t ∈ A) :
      ∃ (A' : Opens (Op V)) (ht' : t ∈ A'), A' ≤ A ∧ Nonempty (ProductChart r t A' ht') := by
    obtain ⟨A',ht',hLe,_,hA'⟩ := hBasis t A ht
    exact ⟨A',ht',hLe,hA' t ht'⟩
  exact fourthDirectImage_finiteMonodromy_of_globalCup r I s frame finite hProd hb
    (pb (j W f V) 4 (fubiniStudyPowerQ W 2))
    (fun t => projectiveSurfaceFamily_fibreCup_isIso W f V hf hW t (smoothFibre t))

#print axioms projectiveSurfaceFamily_fourthDirectImage_finiteMonodromy

end
end MumfordUpstream.PrincipalCurveFibre
