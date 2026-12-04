import Mumford.CyclicPeriodFunctionals
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import OAI.AlgebraicTopology.Cohomology.Singular.ChainRepresentatives
import OAI.AlgebraicTopology.Cohomology.Singular.Evaluation

/-! Closed words of period paths give literal singular cycles. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Set Mumford.Cubic
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

variable {b : CoverType} {p : IncidenceIndex → ℂ}

private theorem unitParameter_mem (t : TopCat.I) : t.down.val ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one]
  exact t.down.property

def CoverIntervalPath.toTopPath (P : CoverIntervalPath b p) :
    TopCat.I ⟶ TopCat.of (unbranchedCover b p) := by
  have hbase : Continuous (fun t : unitInterval => P.base t.val) :=
    (continuousOn_iff_continuous_domRestrict.mp (by
      simpa only [uIcc_of_le zero_le_one] using P.continuous_base))
  have hlift : Continuous (fun t : unitInterval => P.lift t.val) :=
    (continuousOn_iff_continuous_domRestrict.mp (by
      simpa only [uIcc_of_le zero_le_one] using P.continuous_lift))
  refine TopCat.ofHom ⟨fun t => ⟨(P.base t.down.val, P.lift t.down.val),
    P.avoids_branches _ (unitParameter_mem t), P.covering_eq _ (unitParameter_mem t)⟩, ?_⟩
  exact ((hbase.prodMk hlift).comp continuous_uliftDown).subtype_mk _

theorem CoverIntervalPath.toTopPath_zero (P : CoverIntervalPath b p) :
    P.toTopPath 0 = P.start := by
  apply Subtype.ext
  change (P.base 0, P.lift 0) = _
  exact P.start_eq

theorem CoverIntervalPath.toTopPath_one (P : CoverIntervalPath b p) :
    P.toTopPath 1 = P.finish := by
  apply Subtype.ext
  change (P.base 1, P.lift 1) = _
  exact P.finish_eq

variable {R : Type} [CommRing R] {X : TopCat}

private abbrev K := TopCat.toSSet.obj X
private abbrev C := Evaluation.singularScalarChains (R := R) X

private def vertex (x : X) : (C (R := R) (X := X)).X 0 :=
  ChainDual.simplexChain (R := R) K (TopCat.toSSetObj₀Equiv.symm x)

private def CoverIntervalPath.singularEdge (P : CoverIntervalPath b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) : Basic.singularSimplices X 1 :=
  TopCat.toSSetObj₁Equiv.symm (P.toTopPath ≫ j)

private theorem CoverIntervalPath.singularEdge_boundary (P : CoverIntervalPath b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) :
    (C (R := R)).d 1 0 (ChainDual.simplexChain (R := R) K (P.singularEdge j)) =
      vertex (j P.finish) - vertex (j P.start) := by
  rw [ChainDual.simplexChain_boundary (n := 0), Fin.sum_univ_two]
  have h0 : P.toTopPath.hom 0 = P.start := P.toTopPath_zero
  have h1 : P.toTopPath.hom 1 = P.finish := P.toTopPath_one
  simp [CoverIntervalPath.singularEdge, h0, h1, vertex, sub_eq_add_neg]

def CoverPeriodWord.singularChain (j : TopCat.of (unbranchedCover b p) ⟶ X)
    {x y : unbranchedCover b p} : CoverPeriodWord x y → (C (R := R) (X := X)).X 1
  | .nil _ => 0
  | .segment P => ChainDual.simplexChain (R := R) K (P.singularEdge j)
  | .append P Q => P.singularChain j + Q.singularChain j
  | .reverse P => -P.singularChain j

theorem CoverPeriodWord.singularChain_boundary (j : TopCat.of (unbranchedCover b p) ⟶ X)
    {x y : unbranchedCover b p} (W : CoverPeriodWord x y) :
    (C (R := R)).d 1 0 (W.singularChain (R := R) j) = vertex (j y) - vertex (j x) := by
  induction W with
  | nil x => simp [singularChain]
  | segment P => exact P.singularEdge_boundary j
  | append P Q hP hQ =>
    simp only [singularChain, map_add, hP, hQ]
    abel
  | reverse P hP =>
    simp only [singularChain, map_neg, hP]
    abel

/-- The cycle uses a positively oriented singular edge for each path
segment and negative coefficients for a reversed segment. -/
def ClosedPeriodWord.singularCycle (W : ClosedPeriodWord b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) :
    ChainRepresentatives.chainCycles (C (R := R) (X := X)) 1 :=
  ⟨W.2.singularChain j, (ChainRepresentatives.mem_chainCycles_iff_succ _ 0 _).mpr
    ((W.2.singularChain_boundary j).trans (sub_self _))⟩

def ClosedPeriodWord.singularClass (W : ClosedPeriodWord b p)
    (j : TopCat.of (unbranchedCover b p) ⟶ X) : (C (R := R) (X := X)).homology 1 :=
  ChainRepresentatives.chainClass _ 1 (W.singularCycle j)

#print axioms CoverPeriodWord.singularChain_boundary
#print axioms ClosedPeriodWord.singularClass

end

end Mumford.CyclicPeriodField
