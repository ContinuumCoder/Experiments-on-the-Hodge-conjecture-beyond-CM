import OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle
import OAI.AlgebraicGeometry.Divisors.LineBundles.Integral.FiberFundamentalCycle
import OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization

/-! Fundamental cycles of Hilbert subschemes on the actual ambient
schemes, with their generic local lengths. -/

namespace MumfordUpstream.CurveFlatFamilyFundamentalCycle

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev CS := Over ProjectiveSpace.complexBase

variable (X : CS) (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]

abbrev componentPoint (C : irreducibleComponents I.subscheme) : X.left :=
  I.subschemeι (componentGenericPoint I.subscheme C)

abbrev componentMultiplicity (C : irreducibleComponents I.subscheme) : ℚ :=
  (Module.length (I.subscheme.presheaf.stalk (componentGenericPoint I.subscheme C))
    (I.subscheme.presheaf.stalk (componentGenericPoint I.subscheme C))).toNat

private def componentCycle (d : ℕ) (C : irreducibleComponents I.subscheme) :
    SchemeDimensionCyclePoint X.hom d →₀ ℚ := by
  classical
  exact if h : SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm (componentPoint X I C)) X.hom = d then
        Finsupp.single ⟨componentPoint X I C,h⟩ (componentMultiplicity X I C)
      else 0

/-- The usual fundamental cycle on the specified dimension grade. The
coefficient of each component is the length at its actual generic point. -/
def subschemeCycle (d : ℕ) : SchemeDimensionCyclePoint X.hom d →₀ ℚ := by
  classical
  let := (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).fintype
  exact ∑ C : irreducibleComponents I.subscheme, componentCycle X I d C

/-- The reduced integral support of a basis surface occurs with
multiplicity one in the native fundamental cycle of its closed family. -/
theorem subschemeCycle_of_integral [IsIntegral I.subscheme] (d : ℕ)
    (h : SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (I.subschemeι (genericPoint I.subscheme))) X.hom = d) :
    subschemeCycle X I d = Finsupp.single ⟨I.subschemeι (genericPoint I.subscheme),h⟩ 1 := by
  classical
  let s := I.subscheme
  let C : irreducibleComponents s := ⟨Set.univ, by simp [irreducibleComponents_eq_singleton]⟩
  let : Unique (irreducibleComponents s) := ⟨⟨C⟩, fun D => Subtype.ext (by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using D.property)⟩
  have hPoint : componentPoint X I C = I.subschemeι (genericPoint I.subscheme) :=
    congrArg I.subschemeι (Integral.FiberFundamentalCycle.BundleCycles.componentGenericPoint_eq_genericPoint s C)
  have hMult : componentMultiplicity X I C = 1 :=
    congrArg (fun n : ℕ∞ => (n.toNat : ℚ)) (componentGenericPoint_length_one_of_reduced s C)
  have hGrade : SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm (componentPoint X I C)) X.hom = d := by rw [hPoint]; exact h
  let := (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).fintype
  change (∑ D : irreducibleComponents s, componentCycle X I d D) = _
  rw [Finset.sum_eq_single C
    (fun D _ hDC => (hDC (Subsingleton.elim _ _)).elim)
    (fun hC => (hC (Finset.mem_univ C)).elim)]
  unfold componentCycle
  rw [dite_eq_left hGrade, hMult]
  exact congrArg (fun x : SchemeDimensionCyclePoint X.hom d => Finsupp.single x (1 : ℚ))
    (Subtype.ext hPoint)

#print axioms subschemeCycle_of_integral

end
end MumfordUpstream.CurveFlatFamilyFundamentalCycle
