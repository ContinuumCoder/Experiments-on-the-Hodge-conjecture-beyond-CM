import MumfordUpstream.ConnectedOpenCompactLeray
import MumfordUpstream.ProjectiveSmoothFibreBettiBound
import MumfordUpstream.ProjectiveSNCIsotopyProof

/-! A compact projective threefold test family with a normal crossings
complement has zero degree-five compact Leray edge. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open Mumford.Betti Mumford.CurveConstantExtension Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open Mumford.DeligneIntersectionComplex Mumford.LerayFiberRestriction
open MumfordUpstream.ConnectedOpenBetti MumfordUpstream.PrincipalCurveFibre
open MumfordUpstream.CompactPunctureGerms MumfordUpstream.RationalDirectImageOpenBaseChange
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicTopology.Cohomology.Singular OAI.PiExponent

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev B := compactPeriodParameterLine
private abbrev topo := schemeComplexPointsFunctor.obj
private abbrev map {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (S : TopCat.{0}) (n : ℕ) := Basic.singularCohomology Q S n

private def emptyBoundary (W : Variety) : CompactSNCBoundary W (𝟙 W.toOver) where
  count := 0
  component a := Fin.elim0 a
  inclusion a := Fin.elim0 a
  closedInclusion a := Fin.elim0 a
  codimOne a := Fin.elim0 a
  boundary := by
    rw [Set.iUnion_of_empty, Over.id_left]
    change (range (id : W.carrier → W.carrier))ᶜ = ∅
    rw [Set.range_id, Set.compl_univ]
  intersections s h := Fin.elim0 h.choose

/-- Smooth projective restrictions over the curve have both the local
product chart basis and base-preserving product charts. -/
theorem projectiveSmoothParameter_productCharts (W : Variety)
    (f : W.toOver ⟶ B) (U : B.left.Opens) (h : Smooth (f.left ∣_ U)) :
    ContractibleProductChartBasis (restrictedMap (map f) (schemeAnalyticOpen B U)) ∧
      HasBasePreservingProductCharts (restrictedMap (map f) (schemeAnalyticOpen B U)) := by
  let _ : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  let _ : IsProper (f.left ≫ B.hom) := f.w.symm ▸ W.presentation.isProper
  let _ : IsProper f.left := IsProper.of_comp f.left B.hom
  have hProper : IsProper (f.left ∣_ U) := MorphismProperty.of_isPullback
    (P := @IsProper) (isPullback_morphismRestrict f.left U).flip inferInstance
  have hp := projectiveSNCIsotopy_proved W f (𝟙 _) (by infer_instance) (emptyBoundary W)
    U (schemeAnalyticOpen B U) rfl h hProper (fun j => Fin.elim0 j)
    (fun _ h _ => Fin.elim0 h.choose)
  exact ⟨hp.1,hp.2.2⟩

theorem projectiveSmoothParameter_productChartBasis (W : Variety)
    (f : W.toOver ⟶ B) (U : B.left.Opens) (h : Smooth (f.left ∣_ U)) :
    ContractibleProductChartBasis (restrictedMap (map f) (schemeAnalyticOpen B U)) :=
  (projectiveSmoothParameter_productCharts W f U h).1

private def imageOpen {S : TopCat.{0}} {V : Opens S} (T : Opens ((Opens.toTopCat S).obj V)) : Opens S :=
  ⟨V.inclusion' '' (T : Set ((Opens.toTopCat S).obj V)), V.isOpenEmbedding.isOpenMap _ T.isOpen⟩

private def openPreimageHomeomorph {X S : TopCat.{0}} (f : X ⟶ S)
    (V : Opens S) (T : Opens ((Opens.toTopCat S).obj V)) :
    ((Opens.map f).obj (imageOpen T)) ≃ₜ ((Opens.map (restrictedMap f V)).obj T) := by
  let F := (Opens.map f).obj V
  let A := (Opens.map f).obj (imageOpen T)
  let C := (Opens.map (restrictedMap f V)).obj T
  have h₁ (x : A) : f x.val ∈ V := by
    obtain ⟨t,_,ht⟩ := x.property
    exact ht ▸ t.property
  have h₂ (x : A) : restrictedMap f V (⟨x.val,h₁ x⟩ : F) ∈ T := by
    obtain ⟨t,ht,hEq⟩ := x.property
    have h : restrictedMap f V (⟨x.val,h₁ x⟩ : F) = t := Subtype.ext hEq.symm
    rwa [h]
  have h₃ (y : C) : f y.val.val ∈ imageOpen T :=
    ⟨restrictedMap f V y.val, y.property, rfl⟩
  exact
    { toFun := fun x => ⟨⟨x.val,h₁ x⟩,h₂ x⟩
      invFun := fun y => ⟨y.val.val,h₃ y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

/-- Vanishing on the fibre of a product chart over the selected open
also kills the corresponding germ on the original compact base. -/
theorem bettiNeighborhoodGerm_zero_of_restricted_product {X S : TopCat.{0}} (f : X ⟶ S)
    (V : Opens S) (s : V) (T : Opens ((Opens.toTopCat S).obj V)) (hs : s ∈ T)
    (C : ProductChart (restrictedMap f V) s T hs)
    (n : ℕ) (hz : IsZero (H (fiberSpace (restrictedMap f V) s) n))
    (x : H X n) : bettiNeighborhoodGerm f n s.val x = 0 := by
  let A := imageOpen T
  let F := Functor.singularCohomologyFunctor Q n
  let e : (Opens.toTopCat X).obj ((Opens.map f).obj A) ≅
      (Opens.toTopCat _).obj ((Opens.map (restrictedMap f V)).obj T) :=
    TopCat.isoOfHomeo (openPreimageHomeomorph f V T)
  let z := Functor.singularCohomologyPullback Q (fiberToOpen (restrictedMap f V) s T hs) n
  let _ : IsIso z := fiberToOpen_isIso C n
  let h₀ := hz.of_iso (asIso z)
  have hA : IsZero (H ((Opens.toTopCat X).obj ((Opens.map f).obj A)) n) := h₀.of_iso (F.mapIso e.op.symm)
  refine (bettiNeighborhoodGerm_eq_zero_iff f n s.val x).mpr ⟨A,⟨s,hs,rfl⟩,?_⟩
  exact (ModuleCat.subsingleton_of_isZero hA).elim _ _

/-- Compactly supported extension controls the omitted fibres, and the
dimension of the actual projective surface fibres controls all retained
fibres. Both statements concern the canonical Betti Leray edge. -/
theorem compactThreefoldFamily_degreeFive_germs_zero (W : Variety)
    (hW : W.complexDimension = 3) (f : W.toOver ⟶ B) (hf : IsDominant f.left)
    (U : B.left.Opens) (hSmooth : Smooth (f.left ∣_ U))
    (hBasis : HasConnectedPreimageBasis ((Opens.map (map f)).obj (schemeAnalyticOpen B U)).inclusion')
    (x : W.rationalCohomology 5) : ∀ s : topo B, bettiNeighborhoodGerm (map f) 5 s x = 0 := by
  let V := schemeAnalyticOpen B U
  let R := restrictedMap (map f) V
  let _ : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  let _ : T2Space (topo B) := compactPeriodParameterLine_t2Space
  let _ : StronglyLocallyContractibleSpace W.analyticSpace :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace W.analyticModel W.analyticSpace
  let _ : MetrizableSpace W.analyticSpace := inferInstance
  let I := injectiveResolution (constantRationalSheaf (TopCat.of W.analyticSpace))
  intro s
  by_cases hs : s ∈ V
  · let t : V := ⟨s,hs⟩
    obtain ⟨T,hT,_,_,hCharts⟩ := projectiveSmoothParameter_productChartBasis W f U hSmooth t ⊤ trivial
    obtain ⟨C⟩ := hCharts t hT
    have hF := smooth_complexProjectiveFibre_of_restriction f s U hs hSmooth
    have hZ := smoothScalarFibre_betti_isZero W f hf s hF 5 (by omega)
    let e : topo (actualComplexFibre f s) ≅ fiberSpace R t :=
      TopCat.isoOfHomeo (scalarFibreHomeomorph f V t)
    let F := Functor.singularCohomologyFunctor Q 5
    exact bettiNeighborhoodGerm_zero_of_restricted_product (map f) V t T hT C 5
      (hZ.of_iso (F.mapIso e.op)) x
  · have h := interiorExtension_surjective_of_connectedBasis W.complexDimension I
      ((Opens.map (map f)).obj V) 5 (by omega) hBasis
    exact bettiNeighborhoodGerm_zero_of_interiorExtension W.complexDimension (map f) V 5 x (h x) s hs

#print axioms projectiveSmoothParameter_productChartBasis
#print axioms compactThreefoldFamily_degreeFive_germs_zero

end

end MumfordUpstream.GaussianWeierstrassGraphComparison

