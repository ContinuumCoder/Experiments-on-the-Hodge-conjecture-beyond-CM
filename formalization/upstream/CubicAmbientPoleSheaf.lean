import MumfordUpstream.CubicAmbientPolePullback

/-! # Pole terms of the native de Rham complex on the compact ambient space -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A local representation of a complement form by a holomorphic numerator. -/
structure LocalPoleRepresentation (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (W : Opens CompactAmbient) (ω : HolomorphicFormsOnAmbientComplementOpen W p) (x : AmbientModel) where
  domain : Opens AmbientModel
  point_mem : x ∈ domain
  le_preimage : domain ≤ chartPreimageOpen a W
  numerator : vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) domain
  pullback_eq : ambientPoleChartPullback a p W domain le_preimage ω = affinePoleOnOpen a p k domain numerator.val

namespace LocalPoleRepresentation

variable {a : AmbientChartIndex} {p k : ℕ} {S : Set CompactAmbient} {W : Opens CompactAmbient}
  {ω : HolomorphicFormsOnAmbientComplementOpen W p} {x : AmbientModel}

def refine (r : LocalPoleRepresentation a p k S W ω x) (V : Opens AmbientModel)
    (hV : V ≤ r.domain) (hx : x ∈ V) : LocalPoleRepresentation a p k S W ω x where
  domain := V
  point_mem := hx
  le_preimage := hV.trans r.le_preimage
  numerator := ⟨holomorphicOpenRestriction hV p r.numerator.val, vanishingFormsOnOpen_restrict p _ hV r.numerator⟩
  pullback_eq := by
    rw [ambientPoleChartPullback_restrictChart a p W hV r.le_preimage, r.pullback_eq,
      affinePoleOnOpen_natural]

private def restrictAmbient (r : LocalPoleRepresentation a p k S W ω x) {W' : Opens CompactAmbient}
    (hW : W' ≤ W) (hx : x ∈ chartPreimageOpen a W') :
    LocalPoleRepresentation a p k S W' (holomorphicOpenRestriction (inf_le_inf_right ambientComplement hW) p ω) x where
  domain := r.domain ⊓ chartPreimageOpen a W'
  point_mem := ⟨r.point_mem, hx⟩
  le_preimage := inf_le_right
  numerator := ⟨holomorphicOpenRestriction inf_le_left p r.numerator.val,
    vanishingFormsOnOpen_restrict p _ inf_le_left r.numerator⟩
  pullback_eq := by
    rw [ambientPoleChartPullback_restrict a p hW inf_le_left r.le_preimage inf_le_right, r.pullback_eq,
      affinePoleOnOpen_natural]

end LocalPoleRepresentation

/-- Complement forms with the indicated local pole order and prescribed numerator vanishings. -/
def ambientPoleFormsOnOpen (p k : ℕ) (S : Set CompactAmbient) (W : Opens CompactAmbient) :
    Submodule ℂ (HolomorphicFormsOnAmbientComplementOpen W p) where
  carrier := {ω | ∀ a x, x ∈ chartPreimageOpen a W → Nonempty (LocalPoleRepresentation a p k S W ω x)}
  zero_mem' a x hx := by
    refine ⟨⟨chartPreimageOpen a W, hx, le_rfl, 0, ?_⟩⟩
    simp
  add_mem' {ω ξ} hω hξ a x hx := by
    obtain ⟨r⟩ := hω a x hx
    obtain ⟨s⟩ := hξ a x hx
    let V := r.domain ⊓ s.domain
    have hx' : x ∈ V := ⟨r.point_mem, s.point_mem⟩
    let q := r.refine V inf_le_left hx'
    let t := s.refine V inf_le_right hx'
    let qn : vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) V := q.numerator
    let tn : vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) V := t.numerator
    refine ⟨⟨V, hx', q.le_preimage, qn + tn, ?_⟩⟩
    simp only [map_add, Submodule.coe_add]
    exact congrArg₂ (· + ·) q.pullback_eq t.pullback_eq
  smul_mem' c _ hω a x hx := by
    obtain ⟨r⟩ := hω a x hx
    refine ⟨⟨r.domain, r.point_mem, r.le_preimage, c • r.numerator, ?_⟩⟩
    simp only [map_smul, Submodule.coe_smul]
    rw [r.pullback_eq]

theorem ambientPoleFormsOnOpen_restrict (p k : ℕ) (S : Set CompactAmbient) {W W' : Opens CompactAmbient}
    (h : W' ≤ W) (ω : ambientPoleFormsOnOpen p k S W) :
    holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p ω.val ∈ ambientPoleFormsOnOpen p k S W' := by
  intro a x hx
  obtain ⟨r⟩ := ω.property a x (h hx)
  exact ⟨r.restrictAmbient h hx⟩

def intersectWithAmbientComplement : Opens CompactAmbient ⥤ Opens CompactAmbient where
  obj W := W ⊓ ambientComplement
  map h := homOfLE (inf_le_inf_right _ (leOfHom h))

abbrev ambientComplementFormPresheaf (p : ℕ) : (Opens CompactAmbient)ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  intersectWithAmbientComplement.op ⋙ (Holomorphic.Presheaf.presheafComplex AmbientModel CompactAmbient).X p

/-- The local numerator condition with its actual holomorphic restriction maps. -/
def ambientPolePresheaf (p k : ℕ) (S : Set CompactAmbient) : (Opens CompactAmbient)ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj W := ModuleCat.of ℂ (ambientPoleFormsOnOpen p k S W.unop)
  map {W W'} h := ModuleCat.ofHom (((ambientComplementFormPresheaf p).map h).hom.comp
    (ambientPoleFormsOnOpen p k S W.unop).subtype |>.codRestrict (ambientPoleFormsOnOpen p k S W'.unop)
      (ambientPoleFormsOnOpen_restrict p k S (leOfHom h.unop)))
  map_id W := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    exact congrArg (fun g => g ω.val) ((ambientComplementFormPresheaf p).map_id W)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    exact congrArg (fun t => t ω.val) ((ambientComplementFormPresheaf p).map_comp f g)

def ambientPoleFormsInclusion (p k : ℕ) (S : Set CompactAmbient) :
    ambientPolePresheaf p k S ⟶ ambientComplementFormPresheaf p where
  app W := ModuleCat.ofHom (ambientPoleFormsOnOpen p k S W.unop).subtype
  naturality _ _ _ := rfl

/-- The sheaf obtained from local holomorphic pole representations on the ambient space. -/
def ambientPoleForms (p k : ℕ) (S : Set CompactAmbient) : TopCat.Sheaf (ModuleCat.{0} ℂ) ambientTop :=
  (presheafToSheaf (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).obj (ambientPolePresheaf p k S)

def ambientSimplePoleFourForms : TopCat.Sheaf (ModuleCat.{0} ℂ) ambientTop := ambientPoleForms 4 1 ∅

def ambientDoublePoleFiveForms : TopCat.Sheaf (ModuleCat.{0} ℂ) ambientTop :=
  ambientPoleForms 5 2 (witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints)

#print axioms ambientPoleFormsOnOpen_restrict
#print axioms ambientSimplePoleFourForms
#print axioms ambientDoublePoleFiveForms

end

end MumfordUpstream.CubicAmbientTopology
