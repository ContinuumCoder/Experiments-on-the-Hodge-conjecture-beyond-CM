import Mumford.CubicToricBlowupChartIso
import OAI.AlgebraicGeometry.Resolution.Blowups.GeneratedBlowupCover

/-! The native blowup is covered by the vertex charts. Additional
edge generators give the primitive affine coordinates and their
homogeneous powers give no additional opens. -/

namespace Mumford.Cubic.Toric

open CategoryTheory AlgebraicGeometry MvPolynomial
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 11000000

abbrev AmpleBlowupScheme := ReesGrading.Construction.affineBlowup ampleMonomialIdeal

def ampleGeneratorElement (g : AmpleGeneratorIndex) : ampleMonomialIdeal :=
  ⟨ampleGeneratorMonomial g,ampleGeneratorMonomial_mem g⟩

abbrev ampleReesGenerator (g : AmpleGeneratorIndex) : reesAlgebra ampleMonomialIdeal :=
  Blowup.Charts.Construction.reesGenerator ampleMonomialIdeal (ampleGeneratorElement g)

def ampleVertexBasicOpen (a : Fin 29) : AmpleBlowupScheme.Opens :=
  Proj.basicOpen (ReesGrading.Construction.reesGrade ampleMonomialIdeal) (ampleReesGenerator (Sum.inl a))

private theorem ampleEdgeCertificate (a : Fin 29) (i : Fin 5) :
    match ampleEdgeVertex a i with
    | none => ∀ j, 0 ≤ primitiveChartCharacter a i j
    | some (b,n) => 1 ≤ n.val ∧ ∀ j,
        (n.val : ℤ) * ampleEdgeCharacter a i j =
          (n.val - 1 : ℕ) * ampleVertexCharacter a j + ampleVertexCharacter b j :=
  ampleEdge_radical_certificate a i

private theorem ampleEdgeMonomial_eq_mul (a : Fin 29) (i : Fin 5)
    (h : ∀ j, 0 ≤ primitiveChartCharacter a i j) :
    ampleGeneratorMonomial (Sum.inr (a,i)) =
      ampleGeneratorMonomial (Sum.inl a) * ambientCharacterMonomial (primitiveChartCharacter a i) := by
  apply ambientToLaurent_injective
  rw [map_mul,ambientToLaurent_ampleGenerator,ambientToLaurent_ampleGenerator,
    ambientToLaurent_characterMonomial _ h,AddMonoidAlgebra.single_mul_single,one_mul]
  rfl

private theorem ampleEdgeMonomial_pow (a b : Fin 29) (i : Fin 5) (n : ℕ)
    (hs : ∀ j, (n : ℤ) * ampleEdgeCharacter a i j =
      ((n-1 : ℕ) : ℤ)*ampleVertexCharacter a j+ampleVertexCharacter b j) :
    (ampleGeneratorMonomial (Sum.inr (a,i)))^n =
      (ampleGeneratorMonomial (Sum.inl a))^(n-1) * ampleGeneratorMonomial (Sum.inl b) := by
  apply ambientToLaurent_injective
  simp only [map_mul,map_pow,ambientToLaurent_ampleGenerator,AddMonoidAlgebra.single_pow,one_pow,
    AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  funext j
  exact hs j

private theorem ampleReesEdge_factor (a : Fin 29) (i : Fin 5) (h : ∀ j, 0 ≤ primitiveChartCharacter a i j) :
    ampleReesGenerator (Sum.inl a) ∣ ampleReesGenerator (Sum.inr (a,i)) := by
  refine ⟨algebraMap NewtonAmbientRing (reesAlgebra ampleMonomialIdeal)
    (ambientCharacterMonomial (primitiveChartCharacter a i)),Subtype.ext ?_⟩
  change Polynomial.monomial 1 (ampleGeneratorMonomial (Sum.inr (a,i))) =
    Polynomial.monomial 1 (ampleGeneratorMonomial (Sum.inl a)) *
      Polynomial.C (ambientCharacterMonomial (primitiveChartCharacter a i))
  rw [ampleEdgeMonomial_eq_mul a i h,← Polynomial.monomial_zero_left,Polynomial.monomial_mul_monomial,Nat.add_zero]

private theorem ampleReesEdge_pow (a b : Fin 29) (i : Fin 5) (n : ℕ) (hn : 1 ≤ n)
    (hs : ∀ j, (n : ℤ) * ampleEdgeCharacter a i j =
      ((n-1 : ℕ) : ℤ)*ampleVertexCharacter a j+ampleVertexCharacter b j) :
    (ampleReesGenerator (Sum.inr (a,i)))^n =
      (ampleReesGenerator (Sum.inl a))^(n-1) * ampleReesGenerator (Sum.inl b) := by
  apply Subtype.ext
  change (Polynomial.monomial 1 (ampleGeneratorMonomial (Sum.inr (a,i))))^n =
    (Polynomial.monomial 1 (ampleGeneratorMonomial (Sum.inl a)))^(n-1) *
      Polynomial.monomial 1 (ampleGeneratorMonomial (Sum.inl b))
  simp only [Polynomial.monomial_pow,Polynomial.monomial_mul_monomial,one_mul,mul_one]
  rw [Nat.sub_add_cancel hn,ampleEdgeMonomial_pow a b i n hs]

theorem ampleVertexBasicOpen_cover : (⨆ a : Fin 29, ampleVertexBasicOpen a) = ⊤ := by
  apply le_antisymm le_top
  rw [← GeneratedBlowupCover.Construction.affineBlowup_generator_chart_cover ampleMonomialIdeal ampleGeneratorElement rfl]
  apply iSup_le
  intro g
  cases g with
  | inl a => exact le_iSup ampleVertexBasicOpen a
  | inr bi =>
    obtain ⟨a,i⟩ := bi
    change Proj.basicOpen (ReesGrading.Construction.reesGrade ampleMonomialIdeal)
      (ampleReesGenerator (Sum.inr (a,i))) ≤ _
    have hs := ampleEdgeCertificate a i
    cases he : ampleEdgeVertex a i with
    | none =>
      rw [he] at hs
      exact (Proj.basicOpen_mono _ _ _ (ampleReesEdge_factor a i hs)).trans
        (le_iSup ampleVertexBasicOpen a)
    | some bf =>
      obtain ⟨b,n⟩ := bf
      rw [he] at hs
      rcases hs with ⟨hn,hEq⟩
      rw [← Proj.basicOpen_pow _ _ n.val hn,ampleReesEdge_pow a b i n.val hn hEq]
      exact (Proj.basicOpen_mono _ _ _ (dvd_mul_left _ _)).trans
        (le_iSup ampleVertexBasicOpen b)

def ampleBlowupGeneratorCover : AmpleBlowupScheme.AffineOpenCover :=
  GeneratedBlowupCover.Construction.affineBlowupGeneratorAffineCover
    ampleMonomialIdeal ampleGeneratorElement rfl

abbrev ampleBlowupVertexOpen (a : Fin 29) : Spec (CommRingCat.of (AmpleBlowupChart a)) ⟶ AmpleBlowupScheme :=
  ampleBlowupGeneratorCover.f (Sum.inl a)

instance (a : Fin 29) : IsOpenImmersion (ampleBlowupVertexOpen a) :=
  ampleBlowupGeneratorCover.map_prop (Sum.inl a)

theorem ampleBlowupVertexOpen_range (a : Fin 29) :
    (ampleBlowupVertexOpen a).opensRange = ampleVertexBasicOpen a := by
  change (Proj.awayι (ReesGrading.Construction.reesGrade ampleMonomialIdeal)
    (ampleReesGenerator (Sum.inl a)) _ _).opensRange = _
  exact Proj.opensRange_awayι _ _ _ _

def ampleBlowupVertexCover : AmpleBlowupScheme.AffineOpenCover where
  I₀ := Fin 29
  X a := .of (AmpleBlowupChart a)
  f a := ampleBlowupVertexOpen a
  idx x := (TopologicalSpace.Opens.mem_iSup.mp (ampleVertexBasicOpen_cover.ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (ampleBlowupVertexOpen _).opensRange
    rw [ampleBlowupVertexOpen_range]
    exact (TopologicalSpace.Opens.mem_iSup.mp (ampleVertexBasicOpen_cover.ge (Set.mem_univ x))).choose_spec

#print axioms ampleVertexBasicOpen_cover
#print axioms ampleBlowupVertexCover

end
end Mumford.Cubic.Toric
