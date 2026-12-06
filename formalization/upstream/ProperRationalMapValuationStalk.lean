import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field

/-! A rational map to a proper scheme is defined at every valuation
stalk of its integral source. The proof uses the actual maximal domain
and the field map of the same rational map. -/

namespace MumfordUpstream.ProperRationalMapValuationStalk

open AlgebraicGeometry CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

universe u

variable {X Y S : Scheme.{u}} [IsIntegral X]

private abbrev fieldInclusion (x : X) : Spec X.functionField ⟶ Spec (X.presheaf.stalk x) :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))

private theorem fieldInclusion_toSource (x : X) :
    fieldInclusion x ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)

private theorem partialMap_fieldInclusion (g : X.PartialMap Y) {x : X} (hx : x ∈ g.domain) :
    fieldInclusion x ≫ g.fromSpecStalkOfMem hx = g.fromFunctionField := by
  let U := g.domain
  have hη : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.2 hx
  change fieldInclusion x ≫ U.fromSpecStalkOfMem x hx ≫ g.hom =
    U.fromSpecStalkOfMem (genericPoint X) hη ≫ g.hom
  have h : fieldInclusion x ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem (genericPoint X) hη := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, U.fromSpecStalkOfMem_ι, U.fromSpecStalkOfMem_ι, fieldInclusion_toSource]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) h)

/-- The valuative lift spreads out to a representative of the same map on
an actual source open containing the valuation stalk. -/
theorem mem_rationalDomain_of_valuationStalk
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY] (f : X.RationalMap Y)
    (hS : f.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.domain := by
  let R := X.presheaf.stalk x
  let K := X.functionField
  let s := X.fromSpecStalk x ≫ sX
  have hp : ValuativeCriterion sY := by
    have h : IsProper sY := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let sq : ValuativeCommSq sY :=
    { R := R
      K := K
      i₁ := f.fromFunctionField
      i₂ := s
      commSq := ⟨by
        change f.fromFunctionField ≫ sY = fieldInclusion x ≫ X.fromSpecStalk x ≫ sX
        rw [← Category.assoc,fieldInclusion_toSource]
        exact hS⟩ }
  obtain ⟨φ,hφ,hbase⟩ := (hp.existence sq).exists_lift
  let g := Scheme.PartialMap.ofFromSpecStalk sX sY φ hbase
  have hx := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY φ hbase
  apply Scheme.RationalMap.mem_domain.mpr
  refine ⟨g,hx,?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap, ← partialMap_fieldInclusion g hx,
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
  exact hφ

/-- Height-one prime localizations of a normal Noetherian domain are DVRs. -/
theorem heightOne_isDiscreteValuationRing {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime]
    (hP : P.height = 1) : IsDiscreteValuationRing (Localization.AtPrime P) := by
  let A := Localization.AtPrime P
  have hS : P.primeCompl ≤ nonZeroDivisors R := by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun he => hx (he ▸ P.zero_mem))
  let normalPrimeClosure : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A P.primeCompl hS
  have hdim : ringKrullDim A = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P A, hP]
    rfl
  let normalPrimeDimension : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdim.le
  let normalPrimeDimensionOne : Ring.DimensionLEOne A :=
    ⟨fun hn hp => hp.isMaximal_of_ne_bot hn⟩
  let normalPrimeDedekind : IsDedekindDomain A :=
    { toIsDomain := inferInstance
      toIsDedekindRing :=
        { toIsNoetherian := inferInstance
          toDimensionLEOne := inferInstance
          toIsIntegralClosure := inferInstance } }
  have hfield : ¬ IsField A := by
    intro hf
    have he := (ringKrullDim_eq_zero_of_isField hf).symm.trans hdim
    exact (by decide : (0 : WithBot ℕ∞) ≠ 1) he
  exact ((IsDiscreteValuationRing.TFAE A hfield).out 1 3).mpr normalPrimeDedekind

/-- For a normal affine source, every height-one point belongs to the
maximal domain of a rational map to a proper target over the given base. -/
theorem mem_rationalDomain_of_heightOne
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (sX : Spec (.of R) ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (f : (Spec (.of R)).RationalMap Y)
    (hS : f.fromFunctionField ≫ sY = (Spec (.of R)).fromSpecStalk
      (genericPoint (Spec (.of R))) ≫ sX)
    (x : PrimeSpectrum R) (hx : x.asIdeal.height = 1) : x ∈ f.domain := by
  let hDVR : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
    heightOne_isDiscreteValuationRing x.asIdeal hx
  let e : Localization.AtPrime x.asIdeal ≃+* (Spec (.of R)).presheaf.stalk x :=
    (StructureSheaf.stalkIso R x).toRingEquiv
  let hVal : ValuationRing ((Spec (.of R)).presheaf.stalk x) := by
    refine { cond' := ?_ }
    intro a b
    obtain ⟨c, hc⟩ := PreValuationRing.cond' (e.symm a) (e.symm b)
    exact ⟨e c, hc.imp (fun h => by simpa using congrArg e h)
      (fun h => by simpa using congrArg e h)⟩
  exact mem_rationalDomain_of_valuationStalk sX sY f hS x

#print axioms mem_rationalDomain_of_valuationStalk
#print axioms mem_rationalDomain_of_heightOne

end
end MumfordUpstream.ProperRationalMapValuationStalk
