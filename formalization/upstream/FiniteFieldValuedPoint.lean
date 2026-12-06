import MumfordUpstream.AffineCountableAvoidance
import Mathlib.AlgebraicGeometry.Fiber
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineSectionFiniteType

/-! A nonempty locally finite-type scheme over a field has a point
over a finite field extension, also in the specified scheme fibre. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem exists_finiteExtension_point {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [Nonempty X] :
    ∃ (L : Type) (_ : Field L) (e : K →+* L) (x : Spec (.of L) ⟶ X),
      e.Finite ∧ x ≫ f = Spec.map (CommRingCat.ofHom e) := by
  classical
  let t : X := Classical.choice ‹Nonempty X›
  obtain ⟨U, hU, htU, _⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := ⊤) (by trivial)
  let A := Γ(X, U)
  let : Nonempty U := ⟨⟨t, htU⟩⟩
  let : Nontrivial A := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h
    have h' := congrArg (X.presheaf.germ U t htU) h
    exact zero_ne_one (by simpa only [map_zero, map_one] using h')
  let : Algebra K A := SpecScalarTransport.specSectionScalarAlgebra f U
  let : Algebra.FiniteType K A := AffineSectionFiniteType.specSectionScalarAlgebra_finiteType f U hU
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  let : I.IsMaximal := hI
  let L := A ⧸ I
  let : Field L := Ideal.Quotient.field I
  let p : A →ₐ[K] L := Ideal.Quotient.mkₐ K I
  let : Algebra.FiniteType K L := Algebra.FiniteType.of_surjective p Ideal.Quotient.mk_surjective
  let : Algebra.IsIntegral K L := finiteType_field_isIntegral K L
  have hFinite : (algebraMap K L).Finite :=
    RingHom.finite_algebraMap.mpr Algebra.IsIntegral.finite
  let x := Spec.map (CommRingCat.ofHom p.toRingHom) ≫ hU.fromSpec
  refine ⟨L, inferInstance, algebraMap K L, x, hFinite, ?_⟩
  have hScalar : p.toRingHom.comp (SpecScalarTransport.specSectionScalarMap f U) = algebraMap K L :=
    RingHom.ext (fun c => p.commutes c)
  change (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ hU.fromSpec) ≫ f =
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  rw [Category.assoc, ← SpecScalarTransport.specSectionScalarMap_fromSpec f U hU, ← Spec.map_comp]
  exact congrArg (fun e : K →+* L => Spec.map (CommRingCat.ofHom e)) hScalar

theorem exists_finiteExtension_point_over {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (y : Y) (hy : y ∈ Set.range f) :
    ∃ (L : Type) (_ : Field L) (e : Y.residueField y →+* L) (x : Spec (.of L) ⟶ X),
      e.Finite ∧ x ≫ f = Spec.map (CommRingCat.ofHom e) ≫ Y.fromSpecResidueField y := by
  obtain ⟨x, hx⟩ := hy
  let : Nonempty (f.fiber y) := ⟨(f.fiberHomeo y).symm ⟨x, hx⟩⟩
  let : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  obtain ⟨L, hL, e, z, he, hz⟩ := exists_finiteExtension_point (f.fiberToSpecResidueField y)
  refine ⟨L, hL, e, z ≫ f.fiberι y, he, ?_⟩
  rw [Category.assoc, f.fiber_fac, ← Category.assoc, hz]

#print axioms exists_finiteExtension_point
#print axioms exists_finiteExtension_point_over

end
end Mumford.Betti
