import Mumford.CubicToricAmpleCertificate
import Mumford.CubicToricIdealLaurent
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.Charts

/-! A monomial ideal with the certified Newton fan. Its vertex
denominators and edge ratios are actual polynomial and Laurent
elements. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section
set_option maxHeartbeats 7000000

abbrev NewtonAmbientRing := MvPolynomial (Fin 5) ℂ

def integerCharacterOfExponents : (Fin 5 →₀ ℕ) →+ LatticeCharacter where
  toFun d := fun j => (d j : ℤ)
  map_zero' := rfl
  map_add' d e := funext fun j => Int.natCast_add (d j) (e j)

def ambientToLaurent : NewtonAmbientRing →+* LaurentRing :=
  AddMonoidAlgebra.mapDomainRingHom ℂ integerCharacterOfExponents

theorem ambientToLaurent_injective : Function.Injective ambientToLaurent :=
  AddMonoidAlgebra.mapDomain_injective (by
    intro d e h
    ext i
    exact Int.ofNat_inj.mp (congrFun h i))

def ambientCharacterMonomial (u : LatticeCharacter) : NewtonAmbientRing :=
  monomial (Finsupp.equivFunOnFinite.symm (fun j => (u j).toNat)) 1

theorem ambientToLaurent_characterMonomial (u : LatticeCharacter) (h : ∀ j, 0 ≤ u j) :
    ambientToLaurent (ambientCharacterMonomial u) = AddMonoidAlgebra.single u 1 := by
  change AddMonoidAlgebra.mapDomain (integerCharacterOfExponents)
    (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun j => (u j).toNat) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  funext j
  exact Int.toNat_of_nonneg (h j)

abbrev AmpleGeneratorIndex := Fin 29 ⊕ (Fin 29 × Fin 5)

def ampleGeneratorCharacter : AmpleGeneratorIndex → LatticeCharacter
  | .inl a => ampleVertexCharacter a
  | .inr (a,i) => ampleEdgeCharacter a i

theorem ampleGeneratorCharacter_nonneg (g : AmpleGeneratorIndex) (j : Fin 5) :
    0 ≤ ampleGeneratorCharacter g j := by
  cases g with
  | inl a => exact ampleVertexCharacter_nonneg a j
  | inr u => exact ampleEdgeCharacter_nonneg u.1 u.2 j

def ampleGeneratorMonomial (g : AmpleGeneratorIndex) : NewtonAmbientRing :=
  ambientCharacterMonomial (ampleGeneratorCharacter g)

def ampleMonomialIdeal : Ideal NewtonAmbientRing := Ideal.span (Set.range ampleGeneratorMonomial)

theorem ampleGeneratorMonomial_mem (g : AmpleGeneratorIndex) : ampleGeneratorMonomial g ∈ ampleMonomialIdeal :=
  Ideal.subset_span ⟨g,rfl⟩

def ampleVertexGenerator (a : Fin 29) : ampleMonomialIdeal :=
  ⟨ampleGeneratorMonomial (Sum.inl a),ampleGeneratorMonomial_mem (Sum.inl a)⟩

theorem ambientToLaurent_ampleGenerator (g : AmpleGeneratorIndex) :
    ambientToLaurent (ampleGeneratorMonomial g) = AddMonoidAlgebra.single (ampleGeneratorCharacter g) 1 :=
  ambientToLaurent_characterMonomial _ (ampleGeneratorCharacter_nonneg g)

private theorem laurentCharacter_isUnit (u : LatticeCharacter) :
    IsUnit (AddMonoidAlgebra.single u (1 : ℂ)) := by
  have h : AddMonoidAlgebra.single u (1 : ℂ) * AddMonoidAlgebra.single (-u) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]
    rfl
  exact ⟨Units.mkOfMulEqOne _ _ h,rfl⟩

theorem ampleVertexToLaurent_isUnit (a : Fin 29) : IsUnit (ambientToLaurent (ampleVertexGenerator a).val) := by
  change IsUnit (ambientToLaurent (ampleGeneratorMonomial (Sum.inl a)))
  rw [ambientToLaurent_ampleGenerator]
  exact laurentCharacter_isUnit _

theorem ambientToLaurent_factor (S : NewtonFace) :
    (rayRingToLaurent S).comp (ambientRingToFace S) = ambientToLaurent := by
  unfold rayRingToLaurent ambientRingToFace ambientToLaurent
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

#print axioms ambientToLaurent_ampleGenerator
#print axioms ampleVertexToLaurent_isUnit

end
end Mumford.Cubic.Toric
