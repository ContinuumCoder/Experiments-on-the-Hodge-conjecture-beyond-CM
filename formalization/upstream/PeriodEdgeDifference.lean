import MumfordUpstream.CyclicPeriodSingularWords

/-! If a deck map fixes both endpoints, its difference on an actual
singular edge gives a closed rational chain. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

variable {R : Type} [CommRing R] {X : TopCat}

private abbrev C := Evaluation.singularScalarChains (R := R) X
private abbrev K := TopCat.toSSet.obj X

def periodEdge (a : TopCat.I ⟶ X) : (C (R := R) (X := X)).X 1 :=
  ChainDual.simplexChain (R := R) K (TopCat.toSSetObj₁Equiv.symm a)

theorem periodEdge_boundary (a : TopCat.I ⟶ X) :
    (C (R := R)).d 1 0 (periodEdge (R := R) a) =
      ChainDual.simplexChain (R := R) K (TopCat.toSSetObj₀Equiv.symm (a 1)) -
      ChainDual.simplexChain (R := R) K (TopCat.toSSetObj₀Equiv.symm (a 0)) := by
  rw [periodEdge, ChainDual.simplexChain_boundary (n := 0), Fin.sum_univ_two]
  simp [sub_eq_add_neg]

def periodPathsDifference (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) :
    ChainRepresentatives.chainCycles (C (R := R) (X := X)) 1 :=
  ⟨periodEdge (R := R) c - periodEdge (R := R) a, by
    apply (ChainRepresentatives.mem_chainCycles_iff_succ _ 0 _).mpr
    rw [map_sub, periodEdge_boundary, periodEdge_boundary,h₁,h₀,sub_self]⟩

abbrev periodEdgeDifference (a : TopCat.I ⟶ X) (d : X ⟶ X)
    (h₀ : d (a 0) = a 0) (h₁ : d (a 1) = a 1) :
    ChainRepresentatives.chainCycles (C (R := R) (X := X)) 1 :=
  periodPathsDifference a (a ≫ d) h₀ h₁

#print axioms periodEdgeDifference

end

end MumfordUpstream
