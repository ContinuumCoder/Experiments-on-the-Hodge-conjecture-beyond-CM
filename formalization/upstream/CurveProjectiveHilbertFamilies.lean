import MumfordUpstream.CurveVeryGeneralParameters
import MumfordUpstream.CurveRelativeClosedProduct
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.PolynomialRepresentation
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.RepresentationProjectiveReduction

/-! The projective relative Hilbert schemes supply the proper families
used to spread a surface class from a very general fibre. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open Hilbert.PolynomialSubfunctor.Core
open Mumford.GenericMultisection
open MumfordUpstream.CurveRelativeClosedProduct
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {S : Scheme.{0}} {X : Over S}
variable (B : Has.Core.ProjectivePresentation X)

/-- One Hilbert-polynomial component of the native Hilbert functor,
including its projective representing scheme. -/
structure ProjectiveHilbertFamily (P : Polynomial ℚ) where
  parameter : Over S
  presentation : Has.Core.ProjectivePresentation parameter
  representation : yoneda.obj parameter ≅ (hilbertPolynomialSubfunctor B P).toFunctor

namespace ProjectiveHilbertFamily

variable {B} {P : Polynomial ℚ}

def universal (C : ProjectiveHilbertFamily B P) : Hilbert.Functor.Family X C.parameter :=
  ((C.representation.hom.app (op C.parameter)) (𝟙 C.parameter)).val

/-- The universal subscheme is an actual flat proper family of closed
subschemes of the projective ambient family. -/
theorem universal_isFamily (C : ProjectiveHilbertFamily B P) :
    Hilbert.Functor.IsFamily X C.universal.val :=
  C.universal.property

theorem universal_hilbertPolynomial (C : ProjectiveHilbertFamily B P) :
    Has.Core.HasFiberHilbertPolynomial B C.universal P :=
  ((C.representation.hom.app (op C.parameter)) (𝟙 C.parameter)).property

/-- Pulling back the universal family gives the family classified by
the chosen morphism to the projective parameter scheme. -/
theorem universal_pullback_eq (C : ProjectiveHilbertFamily B P) {T : Over S} (a : T ⟶ C.parameter) :
    Hilbert.Functor.pullbackFamily X a C.universal =
      ((C.representation.hom.app (op T)) a).val := by
  let φ := C.representation.hom
  have hn := ConcreteCategory.congr_hom (φ.naturality a.op) (𝟙 C.parameter)
  have h := congrArg Subtype.val hn
  change ((φ.app (op T)) (a ≫ 𝟙 C.parameter)).val =
    Hilbert.Functor.pullbackFamily X a C.universal at h
  simpa only [Category.comp_id] using h.symm

theorem exists_classifying_morphism (C : ProjectiveHilbertFamily B P) {T : Over S}
    (F : Hilbert.Functor.Family X T) (hF : Has.Core.HasFiberHilbertPolynomial B F P) :
    ∃ a : T ⟶ C.parameter, Hilbert.Functor.pullbackFamily X a C.universal = F := by
  let x : ((hilbertPolynomialSubfunctor B P).toFunctor).obj (op T) := ⟨F,hF⟩
  let a := (C.representation.inv.app (op T)) x
  have ha : ((C.representation.hom.app (op T)) a).val = F := by
    exact congrArg Subtype.val (ConcreteCategory.congr_hom (Iso.inv_hom_id_app C.representation (op T)) x)
  exact ⟨a, (C.universal_pullback_eq a).trans ha⟩

end ProjectiveHilbertFamily

/-- Each Hilbert polynomial has a projective representing scheme for
the actual projective ambient morphism. -/
def projectiveHilbertFamily [IsLocallyNoetherian S] (P : Polynomial ℚ) :
    ProjectiveHilbertFamily B P := by
  classical
  let h := Hilbert.PolynomialRepresentation.GradedHilbert.exists_projectiveSpace_hilbert_representation
    S B.dimension P
  let H := h.choose
  let BH := h.choose_spec.1.some
  let eH := h.choose_spec.2.some
  let hZ := Hilbert.RepresentationProjectiveReduction.Core.hilbert_representation_of_projective_space
    B P H BH eH
  exact ⟨hZ.choose, hZ.choose_spec.1.some, hZ.choose_spec.2.some⟩

namespace ProjectiveHilbertFamily

variable {B} {P : Polynomial ℚ} (C : ProjectiveHilbertFamily B P)

abbrev Components := {Z : Set C.parameter.left // Z ∈ irreducibleComponents C.parameter.left}

def componentSupport (Z : C.Components) : IrreducibleCloseds C.parameter.left :=
  ⟨Z.val, Z.property.1, isClosed_of_mem_irreducibleComponents Z.val Z.property⟩

def componentMap (Z : C.Components) : reducedSupportScheme (C.componentSupport Z) ⟶ S :=
  reducedSupportι (C.componentSupport Z) ≫ C.parameter.hom

def componentToParameter (Z : C.Components) : Over.mk (C.componentMap Z) ⟶ C.parameter :=
  Over.homMk (reducedSupportι (C.componentSupport Z)) rfl

/-- The family on the reduced component is obtained by the native
ideal-sheaf base change of the universal subscheme. -/
def componentFamily (Z : C.Components) : Hilbert.Functor.Family X (Over.mk (C.componentMap Z)) :=
  Hilbert.Functor.pullbackFamily X (C.componentToParameter Z) C.universal

/-- Pulling the family back from its specified Hilbert component gives
a closed subscheme of the absolute parameter–ambient product. -/
def componentFamilyEmbedding {K : Scheme.{0}} (s : S ⟶ K) {T : Over S}
    (Z : C.Components) (a : T ⟶ Over.mk (C.componentMap Z)) :
    (Hilbert.Functor.pullbackFamily X a (C.componentFamily Z)).val.subscheme ⟶
      (Over.mk (T.hom ≫ s) ⨯ Over.mk (X.hom ≫ s)).left :=
  familyClosedEmbedding s T X (Hilbert.Functor.pullbackFamily X a (C.componentFamily Z)).val

instance {K : Scheme.{0}} (s : S ⟶ K) [IsSeparated s] {T : Over S}
    (Z : C.Components) (a : T ⟶ Over.mk (C.componentMap Z)) :
    IsClosedImmersion (C.componentFamilyEmbedding s Z a) := by
  unfold componentFamilyEmbedding
  infer_instance

instance (Z : C.Components) : IsProper (C.componentMap Z) := by
  let : IsProper C.parameter.hom := C.presentation.proper
  change IsProper (reducedSupportι (C.componentSupport Z) ≫ C.parameter.hom)
  infer_instance

instance [IsNoetherian S] : Finite C.Components := by
  let : IsProper C.parameter.hom := C.presentation.proper
  let : IsLocallyNoetherian C.parameter.left := C.presentation.locallyNoetherian
  let : CompactSpace C.parameter.left := QuasiCompact.compactSpace_of_compactSpace C.parameter.hom
  let : IsNoetherian C.parameter.left := ⟨⟩
  exact finite_irreducibleComponents_of_isNoetherian (X := C.parameter.left)

end ProjectiveHilbertFamily

/-- A very general point of any prescribed principal open lies in the
image of a component only if that very component dominates the base.
The components are those of the actual projective Hilbert schemes. -/
theorem exists_only_dominating_projectiveHilbertComponents
    {Y : Over (Spec (.of ℂ[X]))} (B : Has.Core.ProjectivePresentation Y)
    (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ z : ℂ, g.eval z ≠ 0 ∧
      ∀ (P : Polynomial ℚ) (Z : (projectiveHilbertFamily B P).Components),
        complexParameter z ∈ Set.range ((projectiveHilbertFamily B P).componentMap Z) →
          genericPoint (Spec (.of ℂ[X])) ∈ Set.range ((projectiveHilbertFamily B P).componentMap Z) := by
  let C (P : Polynomial ℚ) := projectiveHilbertFamily B P
  let I := Σ P : Polynomial ℚ, (C P).Components
  let : Countable (Polynomial ℚ) :=
    (AddMonoidAlgebra.coeff_injective.comp
      (Polynomial.toFinsupp_injective (R := ℚ))).countable
  let : ∀ P : Polynomial ℚ, Countable ((C P).Components) := fun P => by infer_instance
  let : Countable I := inferInstanceAs (Countable (Σ P : Polynomial ℚ, (C P).Components))
  let M (i : I) := reducedSupportScheme ((C i.1).componentSupport i.2)
  let f (i : I) : M i ⟶ Spec (.of ℂ[X]) := (C i.1).componentMap i.2
  let : ∀ i, IsProper (f i) := fun i => inferInstanceAs (IsProper ((C i.1).componentMap i.2))
  obtain ⟨z,hz,h⟩ := exists_complexParameter_in_only_dominating_families M f g hg
  exact ⟨z,hz,fun P Z => h ⟨P,Z⟩⟩

/-- A dominating Hilbert parameter yields a finite étale multisection.
The subscheme over the multisection is the actual pullback of the
universal closed subscheme. -/
theorem exists_hilbert_component_multisection [IsIntegral S] [IsLocallyNoetherian S]
    {P : Polynomial ℚ} (C : ProjectiveHilbertFamily B P) (g : S ⟶ Spec (.of ℂ))
    (Z : C.Components)
    (hd : genericPoint S ∈ Set.range (C.componentMap Z)) :
    ∃ (T : IrreducibleCloseds (reducedSupportScheme (C.componentSupport Z))) (W : S.Opens),
      genericPoint S ∈ W ∧
      IsFinite ((reducedSupportι T ≫ C.componentMap Z) ∣_ W) ∧
      Etale ((reducedSupportι T ≫ C.componentMap Z) ∣_ W) ∧
      Function.Surjective ((reducedSupportι T ≫ C.componentMap Z) ∣_ W) :=
  exists_finiteEtale_multisection (C.componentMap Z) g hd

#print axioms projectiveHilbertFamily
#print axioms ProjectiveHilbertFamily.universal_pullback_eq
#print axioms exists_only_dominating_projectiveHilbertComponents
#print axioms exists_hilbert_component_multisection

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
