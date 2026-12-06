import MumfordUpstream.CartierLogSheafComplex
import MumfordUpstream.TwoTermInitialProjection
import OAI.AlgebraicGeometry.Comparison.Betti.Brutal
import OAI.AlgebraicGeometry.Comparison.Betti.BrutalComplexMap

/-! The first two retained degrees of the logarithmic filtration. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.HodgeFiltrationD
open MumfordUpstream.TwoTermResidueSequence

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {Z : Over complexBase} {I : Z.left.IdealSheafData}

private abbrev H := Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private abbrev Basis := Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z I => U.U.1))
private abbrev C := TopCat.Sheaf AddCommGrpCat.{0} Z.left
private abbrev emb := ComplexShape.embeddingUpIntGE 0

variable (h : H (I := I)) (hB : Basis (Z := Z) (I := I)) (r : ℕ)

private abbrev K := cartierLogSheafComplex h hB
private abbrev B := HodgeFiltration.brutal (K h hB) (r : ℤ)
private abbrev E := (B h hB r).extend emb

theorem cartierLogFiltered_isStrictlyGE : CochainComplex.IsStrictlyGE (E h hB r) (r : ℤ) := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro i hlt
  by_cases he : ∃ j : ℕ, emb.f j = i
  · obtain ⟨j,hj⟩ := he
    have hj' : (j : ℤ) < r := by
      have heq : (j : ℤ) = i := by simpa [emb,ComplexShape.embeddingUpIntGE] using hj
      omega
    exact (Brutal.Complex.brutal_isZero_X_below (K h hB) (r : ℤ) j hj').of_iso
      ((B h hB r).extendXIso emb hj)
  · exact (B h hB r).isZero_extend_X emb i (fun j hj => he ⟨j,hj⟩)

def cartierLogFilteredPlus : CochainComplex.Plus (C (Z := Z)) :=
  ⟨E h hB r,⟨r,cartierLogFiltered_isStrictlyGE h hB r⟩⟩

def cartierLogFilteredRetainedTermIso (q : ℕ) (hq : r ≤ q) : (E h hB r).X q ≅ (K h hB).X q :=
  (B h hB r).extendXIso emb (i := q) (i' := q) (by simp [emb,ComplexShape.embeddingUpIntGE]) ≪≫
    BrutalComplexMap.Hodge.brutalRetainedTermIso (K h hB) (r : ℤ) q (by exact_mod_cast hq)

private abbrev retained := cartierLogFilteredRetainedTermIso (Z := Z) (I := I)

private theorem retained_comm :
    (retained h hB r r le_rfl).hom ≫ (K h hB).d r (r+1) =
      (E h hB r).d (r : ℤ) (↑(r+1) : ℤ) ≫ (retained h hB r (r+1) (by omega)).hom := by
  let Q := B h hB r
  let j := HodgeFiltration.inclusion (K h hB) (r : ℤ)
  have h₀ := BrutalComplexMap.Hodge.brutalRetainedTermIso_inclusion (K h hB) (r : ℤ) r (by omega)
  have h₁ := BrutalComplexMap.Hodge.brutalRetainedTermIso_inclusion (K h hB) (r : ℤ) (r+1) (by omega)
  have h₀' : emb.f r = (r : ℤ) := by simp [emb,ComplexShape.embeddingUpIntGE]
  have h₁' : emb.f (r+1) = (↑(r+1) : ℤ) := by simp [emb,ComplexShape.embeddingUpIntGE]
  rw [Q.extend_d_eq emb h₀' h₁']
  simp only [Q,retained,cartierLogFilteredRetainedTermIso,Iso.trans_hom,Category.assoc,Iso.inv_hom_id_assoc]
  rw [h₀,h₁]
  exact congrArg ((Q.extendXIso emb h₀').hom ≫ ·) (j.comm r (r+1))

def cartierLogFilteredFirstTwo (r' : ℤ) (hr' : r' = (r : ℤ) + 1) :
    cartierLogFilteredPlus h hB r ⟶ Mumford.TwoTermHypercohomology.twoTerm
      (cartierLogDifferentialOnBasis h r hB) r' := by
  subst r'
  have hcast : (r : ℤ) + 1 - 1 = r := by omega
  have hcast' : (r : ℤ) + 1 = (↑(r+1) : ℤ) := by simp
  let : (cartierLogFilteredPlus h hB r).obj.IsStrictlyGE ((r : ℤ) + 1 - 1) :=
    hcast.symm ▸ cartierLogFiltered_isStrictlyGE h hB r
  let e := (E h hB r).XIsoOfEq hcast ≪≫ retained h hB r r le_rfl
  let e' := (E h hB r).XIsoOfEq hcast' ≪≫ retained h hB r (r+1) (by omega)
  apply initialTwoTermProjection _ _ e.hom e'.hom
  have hD : (K h hB).d r (r+1) = cartierLogDifferentialOnBasis h r hB := by
    unfold K cartierLogSheafComplex
    simp only [CochainComplex.of_d]
  rw [← hD]
  change e.hom ≫ (K h hB).d r (r+1) = (E h hB r).d _ _ ≫ e'.hom
  simp only [e,e',Iso.trans_hom,Category.assoc,retained_comm,XIsoOfEq_hom_comp_d_assoc,
    d_comp_XIsoOfEq_hom_assoc]

theorem cartierLogFilteredFirstTwo_f_isIso (r' : ℤ) (hr' : r' = (r : ℤ) + 1)
    (i : ℤ) (hi : i = r' - 1 ∨ i = r') :
    IsIso ((cartierLogFilteredFirstTwo h hB r r' hr').hom.f i) := by
  subst r'
  letI : (cartierLogFilteredPlus h hB r).obj.IsStrictlyGE ((r : ℤ) + 1 - 1) :=
    (show (r : ℤ) + 1 - 1 = r by omega).symm ▸ cartierLogFiltered_isStrictlyGE h hB r
  unfold cartierLogFilteredFirstTwo
  apply initialTwoTermProjection_f_isIso
  exact hi

theorem cartierLogFilteredFirstTwo_f_previous (r' : ℤ) (hr' : r' = (r : ℤ) + 1) :
    (cartierLogFilteredFirstTwo h hB r r' hr').hom.f (r'-1) ≫
      (twoTermPreviousTermIso (cartierLogDifferentialOnBasis h r hB) r').hom =
    ((E h hB r).XIsoOfEq (show r' - 1 = (r : ℤ) by omega)).hom ≫
      (cartierLogFilteredRetainedTermIso h hB r r le_rfl).hom := by
  subst r'
  letI : (cartierLogFilteredPlus h hB r).obj.IsStrictlyGE ((r : ℤ) + 1 - 1) :=
    (show (r : ℤ) + 1 - 1 = r by omega).symm ▸ cartierLogFiltered_isStrictlyGE h hB r
  unfold cartierLogFilteredFirstTwo
  exact initialTwoTermProjection_f_previous _ _ _ _ _

theorem cartierLogFilteredFirstTwo_f_last (r' : ℤ) (hr' : r' = (r : ℤ) + 1) :
    (cartierLogFilteredFirstTwo h hB r r' hr').hom.f r' ≫
      (twoTermLastTermIso (cartierLogDifferentialOnBasis h r hB) r').hom =
    ((E h hB r).XIsoOfEq (show r' = (↑(r+1) : ℤ) by omega)).hom ≫
      (cartierLogFilteredRetainedTermIso h hB r (r+1) (by omega)).hom := by
  subst r'
  letI : (cartierLogFilteredPlus h hB r).obj.IsStrictlyGE ((r : ℤ) + 1 - 1) :=
    (show (r : ℤ) + 1 - 1 = r by omega).symm ▸ cartierLogFiltered_isStrictlyGE h hB r
  unfold cartierLogFilteredFirstTwo
  exact initialTwoTermProjection_f_last _ _ _ _ _

#print axioms cartierLogFiltered_isStrictlyGE
#print axioms cartierLogFilteredFirstTwo
#print axioms cartierLogFilteredFirstTwo_f_isIso
#print axioms cartierLogFilteredFirstTwo_f_previous
#print axioms cartierLogFilteredFirstTwo_f_last

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
