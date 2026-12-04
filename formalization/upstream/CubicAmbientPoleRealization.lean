import MumfordUpstream.CubicAmbientPoleComplex
import Mumford.TwoTermRealization

/-! # The actual pole complex maps to holomorphic forms on the complement -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev ambientSheafify := presheafToSheaf (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)

/-- The de Rham presheaf taking an ambient open to the actual complex of
holomorphic forms on its intersection with the complement. -/
def ambientComplementPresheafDeRham := Complex.Transpose.transpose
  (intersectWithAmbientComplement.op ⋙ Holomorphic.Presheaf.presheafOfComplexes AmbientModel CompactAmbient)

def ambientComplementDeRhamOnAmbientNat : CochainComplex AmbientComplexSheaves ℕ :=
  (ambientSheafify.mapHomologicalComplex (.up ℕ)).obj ambientComplementPresheafDeRham

def ambientComplementDeRhamOnAmbient : CochainComplex AmbientComplexSheaves ℤ :=
  ambientComplementDeRhamOnAmbientNat.extend (ComplexShape.embeddingUpIntGE 0)

private theorem ambientPresheafPoleDifferential_square :
    ambientPoleFormsInclusion 4 1 ∅ ≫ ambientComplementPresheafDeRham.d 4 5 =
      ambientPolePresheafDifferential ≫ ambientPoleFormsInclusion 5 2
        (witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints) := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro form
  change (((Holomorphic.DeRhamComplex.complex AmbientModel (↥(W.unop ⊓ ambientComplement))).d 4 5)
    form.val) = _
  rw [Holomorphic.DeRhamComplex.complex_d]
  rfl

private def inclusionNat (p k : ℕ) (S : Set CompactAmbient) :
    ambientPoleForms p k S ⟶ ambientComplementDeRhamOnAmbientNat.X p :=
  ambientSheafify.map (ambientPoleFormsInclusion p k S)

abbrev extendXAt (p : ℕ) : ambientComplementDeRhamOnAmbient.X (p : ℤ) ≅
    ambientComplementDeRhamOnAmbientNat.X p :=
  ambientComplementDeRhamOnAmbientNat.extendXIso (ComplexShape.embeddingUpIntGE 0) (i := p) (i' := (p : ℤ)) (by simp)

private def inclusionInt (p k : ℕ) (S : Set CompactAmbient) :
    ambientPoleForms p k S ⟶ ambientComplementDeRhamOnAmbient.X (p : ℤ) := inclusionNat p k S ≫ (extendXAt p).inv

theorem ambientPoleDifferential_square :
    inclusionInt 4 1 ∅ ≫ ambientComplementDeRhamOnAmbient.d 4 5 = ambientPoleDifferential ≫
      inclusionInt 5 2 (witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints) := by
  have hde : ambientComplementDeRhamOnAmbient.d 4 5 =
      (extendXAt 4).hom ≫ ambientComplementDeRhamOnAmbientNat.d 4 5 ≫ (extendXAt 5).inv :=
    ambientComplementDeRhamOnAmbientNat.extend_d_eq (ComplexShape.embeddingUpIntGE 0)
      (i := (4 : ℕ)) (j := (5 : ℕ)) (by decide) (by decide)
  have hsq : inclusionNat 4 1 ∅ ≫ ambientComplementDeRhamOnAmbientNat.d 4 5 = ambientPoleDifferential ≫
      inclusionNat 5 2 (witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints) := by
    change (ambientSheafify.map (ambientPoleFormsInclusion 4 1 ∅) ≫
      ambientSheafify.map (ambientComplementPresheafDeRham.d 4 5)) =
      (ambientSheafify.map ambientPolePresheafDifferential ≫ ambientSheafify.map (ambientPoleFormsInclusion 5 2 _))
    rw [← Functor.map_comp, ← Functor.map_comp, ambientPresheafPoleDifferential_square]
  unfold inclusionInt
  rw [hde]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using congrArg (fun t => t ≫ (extendXAt 5).inv) hsq

/-- The two-term native pole complex maps by inclusion to the complement de Rham complex. -/
def ambientPoleToComplementDeRham (h6 : IsZero (ambientComplementDeRhamOnAmbient.X 6)) :
    ambientPoleComplex.obj ⟶ ambientComplementDeRhamOnAmbient :=
  Mumford.TwoTermHypercohomology.toCochainComplex ambientPoleDifferential 5 ambientComplementDeRhamOnAmbient
    (inclusionInt 4 1 ∅) (inclusionInt 5 2 (witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints))
    ambientPoleDifferential_square (h6.eq_zero_of_tgt _)

/-- Normalization of the top component on the actual last term of the
pole complex. -/
theorem ambientPoleToComplementDeRham_lastTerm_f (h6 : IsZero (ambientComplementDeRhamOnAmbient.X 6)) :
    ((Mumford.TwoTermHypercohomology.lastTermInclusion ambientPoleDifferential 5).hom ≫
      ambientPoleToComplementDeRham h6).f 5 =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 5 ambientDoublePoleFiveForms).hom ≫
      ambientSheafify.map (ambientPoleFormsInclusion 5 2
        (witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints)) ≫ (extendXAt 5).inv := by
  exact Mumford.TwoTermHypercohomology.lastTermInclusion_toCochainComplex_f _ _ _ _ _ _ _

#print axioms ambientPoleDifferential_square
#print axioms ambientPoleToComplementDeRham
#print axioms ambientPoleToComplementDeRham_lastTerm_f

end

end MumfordUpstream.CubicAmbientTopology
