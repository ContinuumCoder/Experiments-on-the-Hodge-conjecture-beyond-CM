import MumfordUpstream.CubicPoleGermCriterion
import MumfordUpstream.CubicAmbientPoleRealization

/-! The germwise filtered de Rham terms, when realized inside holomorphic
complement forms, factor through the actual native pole complex. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev AmbientFormPresheaves := (Opens CompactAmbient)ᵒᵖ ⥤ ModuleCat.{0} ℂ

/-- The actual termwise factorization obtained from the local germ test. -/
def germTestedPoleFactor {F : AmbientFormPresheaves} {p k : ℕ} {S : Set CompactAmbient}
    (hS : S.Finite) (i : F ⟶ ambientComplementFormPresheaf p)
    (h : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : F.obj W),
      PoleNumeratorGermTest p k S W.unop (i.app W x)) :
    F ⟶ ambientPolePresheaf p k S where
  app W := ModuleCat.ofHom ((i.app W).hom.codRestrict _ (fun x =>
    (ambientPoleFormsOnOpen_iff_germTest p k S hS W.unop (i.app W x)).mpr (h W x)))
  naturality W V u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun v : F.obj W ⟶ (ambientComplementFormPresheaf p).obj V => v x) (i.naturality u)

@[reassoc]
theorem germTestedPoleFactor_inclusion {F : AmbientFormPresheaves} {p k : ℕ} {S : Set CompactAmbient}
    (hS : S.Finite) (i : F ⟶ ambientComplementFormPresheaf p)
    (h : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : F.obj W),
      PoleNumeratorGermTest p k S W.unop (i.app W x)) :
    germTestedPoleFactor hS i h ≫ ambientPoleFormsInclusion p k S = i := by
  ext W x
  rfl

/-- A term whose sections are exactly the realizable germs identifies
canonically with the native pole presheaf. -/
def germTestedPoleIso {F : AmbientFormPresheaves} {p k : ℕ} {S : Set CompactAmbient}
    (hS : S.Finite) (i : F ⟶ ambientComplementFormPresheaf p)
    (hInj : ∀ W, Function.Injective (i.app W))
    (h : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : (ambientComplementFormPresheaf p).obj W),
      PoleNumeratorGermTest p k S W.unop x ↔ ∃ y : F.obj W, i.app W y = x) :
    F ≅ ambientPolePresheaf p k S := by
  let φ := germTestedPoleFactor hS i (fun W x => (h W (i.app W x)).mpr ⟨x,rfl⟩)
  let E (W) := LinearEquiv.ofBijective (φ.app W).hom
    ⟨fun _ _ hxy => hInj W (congrArg Subtype.val hxy), fun y => by
      obtain ⟨x,hx⟩ := (h W y.val).mp
        ((ambientPoleFormsOnOpen_iff_germTest p k S hS W.unop y.val).mp y.property)
      exact ⟨x,Subtype.ext hx⟩⟩
  exact NatIso.ofComponents (fun W => (E W).toModuleIso) (fun f => φ.naturality f)

private abbrev markedPoints : Set CompactAmbient :=
  witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints

private theorem markedPoints_finite : markedPoints.Finite :=
  ((finite_singleton MumfordUpstream.CubicProjectiveTopology.compactWitnessPoint1).insert
    MumfordUpstream.CubicProjectiveTopology.compactWitnessPoint0).image witnessInclusion

/-- The factors in degrees four and five commute with the actual pole
differential whenever their realizations commute with exterior derivative. -/
theorem germTestedPoleFactor_differential
    {F₄ F₅ : AmbientFormPresheaves}
    (d : F₄ ⟶ F₅) (i₄ : F₄ ⟶ ambientComplementFormPresheaf 4)
    (i₅ : F₅ ⟶ ambientComplementFormPresheaf 5)
    (h₄ : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : F₄.obj W),
      PoleNumeratorGermTest 4 1 ∅ W.unop (i₄.app W x))
    (h₅ : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : F₅.obj W),
      PoleNumeratorGermTest 5 2 markedPoints W.unop (i₅.app W x))
    (hD : i₄ ≫ ambientComplementPresheafDeRham.d 4 5 = d ≫ i₅) :
    germTestedPoleFactor finite_empty i₄ h₄ ≫ ambientPolePresheafDifferential =
      d ≫ germTestedPoleFactor markedPoints_finite i₅ h₅ := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx := congrArg (fun f : F₄.obj W ⟶ (ambientComplementFormPresheaf 5).obj W => f x)
    (NatTrans.congr_app hD W)
  change Holomorphic.DeRhamComplex.differential AmbientModel (↥(W.unop ⊓ ambientComplement)) 4
    (i₄.app W x) = i₅.app W (d.app W x)
  change ((Holomorphic.DeRhamComplex.complex AmbientModel (↥(W.unop ⊓ ambientComplement))).d 4 5)
    (i₄.app W x) = i₅.app W (d.app W x) at hx
  rw [Holomorphic.DeRhamComplex.complex_d] at hx
  exact hx

#print axioms germTestedPoleIso
#print axioms germTestedPoleFactor_differential

end
end MumfordUpstream.CubicAmbientTopology

