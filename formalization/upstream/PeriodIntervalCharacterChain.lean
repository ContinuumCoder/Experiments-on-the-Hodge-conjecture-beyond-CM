import MumfordUpstream.PeriodEdgeDifference
import MumfordUpstream.PeriodTwoStepAverage

/-! The literal finite sum of lifted interval edges is a compact
singular cycle with the primitive character weights. -/

namespace MumfordUpstream

open CategoryTheory Function Finset
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

variable {K : Type} [Field K] {X : TopCat}

private abbrev C := Evaluation.singularScalarChains (R := K) X

def periodEdgeIterate (a : TopCat.I ⟶ X) (d : X ⟶ X) (k : ℕ) : TopCat.I ⟶ X :=
  TopCat.ofHom ⟨fun t => (d.hom^[k]) (a t), (d.hom.continuous.iterate k).comp a.hom.continuous⟩

/-- Regularization in the compact cover. Both boundary sums vanish
before passing to homology, by the periodicity of the two endpoint orbits. -/
def primitiveIntervalCharacterCycle (a : TopCat.I ⟶ X) (d : X ⟶ X) (z : K) (n : ℕ)
    (hz : z^2 ≠ 1) (hOrder : z^(2*n) = 1)
    (h₀ : d (d (a 0)) = a 0) (h₁ : d (d (a 1)) = a 1) :
    ChainRepresentatives.chainCycles (C (K := K) (X := X)) 1 := by
  refine ⟨((2*n : ℕ) : K)⁻¹ • ∑ k ∈ range (2*n), z^k •
    periodEdge (R := K) (periodEdgeIterate a d k), ?_⟩
  apply (ChainRepresentatives.mem_chainCycles_iff_succ _ 0 _).mpr
  let vert (x : X) : (C (K := K) (X := X)).X 0 :=
    ChainDual.simplexChain (R := K) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm x)
  let edgeEnd (t : TopCat.I) (k : ℕ) : (C (K := K) (X := X)).X 0 :=
    vert ((d.hom^[k]) (a t))
  have hStep (t : TopCat.I) (ht : d (d (a t)) = a t) (k : ℕ) :
      edgeEnd t (k+2) = edgeEnd t k := by
    dsimp only [edgeEnd]
    rw [iterate_add_apply]
    have he : (d.hom^[2]) (a t) = a t := ht
    rw [he]
  have hB (k : ℕ) :
      (C (K := K) (X := X)).d 1 0 (periodEdge (R := K) (periodEdgeIterate a d k)) =
        edgeEnd 1 k - edgeEnd 0 k := periodEdge_boundary (periodEdgeIterate a d k)
  rw [map_smul, map_sum]
  simp_rw [map_smul, hB, smul_sub, sum_sub_distrib]
  rw [twoStep_primitive_sum_eq_zero z (edgeEnd 1) (hStep 1 h₁) n hz hOrder,
    twoStep_primitive_sum_eq_zero z (edgeEnd 0) (hStep 0 h₀) n hz hOrder, sub_self, smul_zero]

#print axioms primitiveIntervalCharacterCycle

end

end MumfordUpstream
