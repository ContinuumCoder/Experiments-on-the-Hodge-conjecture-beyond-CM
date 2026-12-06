import MumfordUpstream.CurveLefschetzInvariantCorrection
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Projective.Approximation
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Smooth.Normal
import OAI.AlgebraicGeometry.CycleClass.Thom.PrincipalDivisor
import OAI.AlgebraicGeometry.Foundations.Scheme.SupportDimensionDrop

/-! A rational divisor class raises coniveau one to coniveau two. The
divisor is moved as a rational cycle before taking the cup product. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open Mumford.Coniveau
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Thom.IntersectionGeometry
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem dimensionCodimension_strictAnti (X : Variety) :
    StrictAnti (dimensionCodimension X) := by
  intro A B hAB
  have h := SupportDimensionDrop.supportTranscendenceDimension_strictMono X.structureMap hAB
  change SupportDimension.supportTranscendenceDimension A X.structureMap <
    SupportDimension.supportTranscendenceDimension B X.structureMap at h
  have hA := supportDimension_add_dimensionCodimension X A
  have hB := supportDimension_add_dimensionCodimension X B
  omega

private theorem divisorSupportPoint_coheight_one {X : Variety} (D : DimensionCycleSupport X 1) :
    Order.coheight (supportPoint D.val) = 1 := by
  apply le_antisymm
  · have h := coheight_le_coheight_apply_of_strictMono
      (fun B : IrreducibleCloseds X.carrier => OrderDual.toDual (dimensionCodimension X B))
      (dimensionCodimension_strictAnti X) D.val
    simpa only [supportPoint, coheight_orderIso, coheight_toDual, height_nat, D.property,
      Nat.cast_one] using h
  · let B : IrreducibleCloseds X.carrier :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    let i := reducedSupportι B
    have hSurj : Function.Surjective i := by
      rw [← Set.range_eq_univ, range_reducedSupportι]
      rfl
    let : Surjective i := ⟨hSurj⟩
    let : IsIso i := isIso_of_isClosedImmersion_of_surjective i
    have hB : dimensionCodimension X B = 0 := by
      change TranscendenceDimension.schemeTranscendenceDimension X.structureMap -
        TranscendenceDimension.schemeTranscendenceDimension (i ≫ X.structureMap) = 0
      rw [OpenFunctionField.schemeTranscendenceDimension_openImmersion i, Nat.sub_self]
    have hLt : D.val < B := lt_of_le_of_ne (fun _ _ => Set.mem_univ _) (fun h => by
      have he := congrArg (dimensionCodimension X) h
      rw [D.property, hB] at he
      omega)
    rw [supportPoint, coheight_orderIso]
    exact (le_add_self : (1 : ℕ∞) ≤ Order.coheight B + 1).trans (coheight_add_one_le hLt)

private theorem move_rationalDivisor (X : Variety) (S : Finset (DimensionCycleSupport X 1))
    (a : RationalDimensionCycle X 1) :
    ∃ b : RationalDimensionCycle X 1, X.rationalCycleClass 1 b = X.rationalCycleClass 1 a ∧
      ∀ D ∈ S, b D = 0 := by
  classical
  let x (D : S) : X.carrier := supportPoint D.val.val
  have hx : Function.Injective x := fun D E h =>
    Subtype.ext (Subtype.ext (irreducibleSetEquivPoints.injective h))
  have hPrincipal (D : S) : ∃ b : RationalDimensionCycle X 1,
      X.rationalCycleClass 1 b = 0 ∧ ∀ E : S, b E.val = if E = D then 1 else 0 := by
    obtain ⟨g, hg, hOrder⟩ := Projective.Approximation.exists_orders X.presentation.projective
      (OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Smooth.Normal.stalk_integrallyClosed
        X.structureMap) x
      (fun E => divisorSupportPoint_coheight_one E.val) hx (fun E => if E = D then 1 else 0)
    let b := CycleClass.Thom.PrincipalDivisor.Constructions.rationalFunctionDivisor X g
    refine ⟨b, ?_, fun E => ?_⟩
    · rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
      exact CycleClass.Thom.PrincipalDivisor.Constructions.rationalFunctionDivisor_geometricClass_zero X g hg
    · rw [CycleClass.Thom.PrincipalDivisor.Constructions.rationalFunctionDivisor_apply]
      change ((X.carrier.ord g (x E) : ℤ) : ℚ) = _
      rw [hOrder E]
      split_ifs <;> norm_num
  choose b hb hCoeff using hPrincipal
  let c := ∑ D : S, a D.val • b D
  refine ⟨a - c, ?_, fun E hE => ?_⟩
  · simp only [map_sub, c, map_sum, map_smul, hb, smul_zero, Finset.sum_const_zero, sub_zero]
  · change a E - c E = 0
    simp only [c, Finsupp.finsetSum_apply, Finsupp.smul_apply]
    have h (D : S) : b D E = if (⟨E, hE⟩ : S) = D then 1 else 0 := hCoeff D ⟨E, hE⟩
    simp only [h, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp

private theorem intersectDivisor_support {X : Variety} (Z : Support X 1)
    (D : DimensionCycleSupport X 1) (hDistinct : ∀ i, D.val ≠ (Z.component i).val) :
    ∃ W : Support X 2, Z.points ∩ Set.range D.analyticInclusion ⊆ W.points := by
  let S (i : Z.index) : Closeds X.carrier :=
    ⟨(Z.component i).val ∩ (D.val : Set X.carrier), (Z.component i).val.isClosed.inter D.val.isClosed⟩
  let : ∀ i, NoetherianSpace (S i) := fun _ => NoetherianSpace.set _
  let : ∀ i, Finite (irreducibleComponents (S i)) := fun _ =>
    (NoetherianSpace.finite_irreducibleComponents (α := S _)).to_subtype
  let I := Σ i, irreducibleComponents (S i)
  let C (a : I) := closedComponentSupport X.carrier (S a.1) a.2
  have hCodim (a : I) : 2 ≤ dimensionCodimension X (C a) := by
    have hSub : (C a : Set X.carrier) ⊆ S a.1 := by rintro _ ⟨y, _, rfl⟩; exact y.property
    have hCD : C a ≤ D.val := fun _ h => (hSub h).2
    have hZ : C a ≤ (Z.component a.1).val := fun _ h => (hSub h).1
    have hNe : C a ≠ D.val := by
      intro hEq
      have hDZ : D.val ≤ (Z.component a.1).val := hEq ▸ hZ
      have hStrict := dimensionCodimension_strictAnti X (lt_of_le_of_ne hDZ (hDistinct a.1))
      rw [D.property, (Z.component a.1).property] at hStrict
      have hGe := Z.codimension_ge a.1
      omega
    have h := dimensionCodimension_strictAnti X (lt_of_le_of_ne hCD hNe)
    rw [D.property] at h
    exact h
  let W : Support X 2 := ⟨I, fun a => dimensionCodimension X (C a), hCodim, fun a => ⟨C a, rfl⟩⟩
  refine ⟨W, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.1
  have hxZ := (Set.ext_iff.mp (Z.component i).range_analyticInclusion) x |>.mp hi
  have hxD := (Set.ext_iff.mp D.range_analyticInclusion) x |>.mp hx.2
  let y : S i := ⟨X.analyticUnderlying x, hxZ, hxD⟩
  let yC : irreducibleComponents (S i) := ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  let a : I := ⟨i, yC⟩
  have hxC : X.analyticUnderlying x ∈ C a := ⟨y, mem_irreducibleComponent, rfl⟩
  exact Set.mem_iUnion.mpr ⟨a, by rw [(W.component a).range_analyticInclusion]; exact hxC⟩

theorem cup_rationalDivisor_mem_coniveau_two {X : Variety} (Z : Support X 1)
    (a : RationalDimensionCycle X 1) {x : X.rationalCohomology 3}
    (hx : x ∈ supportedCohomology X Z.points 3) :
    cupAmple X (X.rationalCycleClass 1 a) x ∈ geometricConiveau X 2 5 := by
  classical
  let J := {i : Z.index // Z.codimension i = 1}
  let : Fintype J := Fintype.ofFinite J
  let d (i : J) : DimensionCycleSupport X 1 := i.property ▸ Z.component i.val
  have hd (i : J) : (d i).val = (Z.component i.val).val := by
    have h {m n : ℕ} (e : m = n) (v : DimensionCycleSupport X m) :
        (e ▸ v : DimensionCycleSupport X n).val = v.val := by cases e; rfl
    exact h i.property (Z.component i.val)
  let A := Finset.univ.image d
  obtain ⟨b, hb, hAvoid⟩ := move_rationalDivisor X A a
  rw [← hb]
  let f := singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) 3 2 x
  change f (X.rationalCycleClass 1 b) ∈ geometricConiveau X 2 5
  rw [X.rationalCycleClass_apply]
  unfold Finsupp.sum
  rw [map_sum]
  apply Submodule.sum_mem
  intro D hD
  have hDistinct (i : Z.index) : D.val ≠ (Z.component i).val := by
    intro h
    have hdeg : Z.codimension i = 1 := (Z.component i).property.symm.trans (h.symm ▸ D.property)
    let j : J := ⟨i, hdeg⟩
    have hEq : d j = D := Subtype.ext ((hd j).trans h.symm)
    have hmem : D ∈ A := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq⟩
    exact (Finsupp.mem_support_iff.mp hD) (hAvoid D hmem)
  obtain ⟨W, hW⟩ := intersectDivisor_support Z D hDistinct
  rw [map_smul]
  exact (geometricConiveau X 2 5).smul_mem _ (cup_divisor_mem_geometricConiveau Z D W hW hx)

theorem cup_algebraicDivisor_mem_coniveau_two {X : Variety} (L : X.rationalCohomology 2)
    (hL : L ∈ X.rationalAlgebraicClasses 1) {x : X.rationalCohomology 3}
    (hx : x ∈ geometricConiveau X 1 3) : cupAmple X L x ∈ geometricConiveau X 2 5 := by
  obtain ⟨a, rfl⟩ := (X.mem_rationalAlgebraicClasses_iff 1 L).mp hL
  obtain ⟨Z, hZ⟩ := (mem_geometricConiveau_iff X 1 3 x).mp hx
  apply cup_rationalDivisor_mem_coniveau_two Z a
  rwa [supportedCohomology_eq_ker, LinearMap.mem_ker]

#print axioms cup_algebraicDivisor_mem_coniveau_two

end
end Mumford.Betti
