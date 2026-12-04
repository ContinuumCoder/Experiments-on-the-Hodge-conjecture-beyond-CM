import MumfordUpstream.CubicFamilyDeligne
import MumfordUpstream.CubicSupportDeligneComparison

/-! The moving compact cubic and its smooth stratum form a closed/open
square in the actual ambient projective bundle. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set TopologicalSpace Topology
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.RationalTopologicalDirectImage

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : T2Space CompactAmbient := compactAmbient_t2Space

def cubicFamilyClosedInclusion (q : CubicPlaneParameter) : cubicFamilyTop q ⟶ ambientTop :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem cubicFamilyClosedInclusion_isClosedEmbedding (q : CubicPlaneParameter) :
    IsClosedEmbedding (cubicFamilyClosedInclusion q) := (isClosed_cubicAnalyticLocus _).isClosedEmbedding_subtypeVal

def cubicFamilyAmbientRegular (q : CubicPlaneParameter) : Opens ambientTop :=
  ⟨(range (movingSectionAmbientPoint q.rows q.2))ᶜ, (finite_range _).isClosed.isOpen_compl⟩

abbrev cubicFamilyAmbientRegularTop (q : CubicPlaneParameter) := (Opens.toTopCat ambientTop).obj (cubicFamilyAmbientRegular q)
abbrev cubicFamilyRegularTop (q : CubicPlaneParameter) := (Opens.toTopCat (cubicFamilyTop q)).obj (cubicFamilyOpen q)

def cubicFamilyRegularClosedInclusion (q : CubicPlaneParameter) : cubicFamilyRegularTop q ⟶ cubicFamilyAmbientRegularTop q :=
  TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem cubicFamilyRegularClosedInclusion_isClosedEmbedding (q : CubicPlaneParameter) :
    IsClosedEmbedding (cubicFamilyRegularClosedInclusion q) := by
  refine ⟨IsEmbedding.of_comp (cubicFamilyRegularClosedInclusion q).hom.continuous continuous_subtype_val ?_, ?_⟩
  · change IsEmbedding ((cubicFamilyClosedInclusion q : CubicFamilyFibre q → CompactAmbient) ∘
      (Subtype.val : cubicFamilyOpen q → CubicFamilyFibre q))
    exact (cubicFamilyClosedInclusion_isClosedEmbedding q).isEmbedding.comp IsEmbedding.subtypeVal
  · have hr : range (cubicFamilyRegularClosedInclusion q) =
        Subtype.val ⁻¹' cubicAnalyticLocus (coefficients q.rows q.2) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact y.val.property
      · intro hx
        exact ⟨⟨⟨x.val,hx⟩,x.property⟩,Subtype.ext rfl⟩
    rw [hr]
    exact (isClosed_cubicAnalyticLocus _).preimage continuous_subtype_val

theorem cubicFamilyRegularInclusion_square (q : CubicPlaneParameter) :
    cubicFamilyRegularClosedInclusion q ≫ (cubicFamilyAmbientRegular q).inclusion' =
      cubicFamilyOpenInclusion q ≫ cubicFamilyClosedInclusion q := rfl

/-- The moving cubic's intrinsic Deligne complex is the ambient lower
direct image of its regular constants in the complex normal degree. -/
def cubicFamilyRegularDeligneIso (q : CubicPlaneParameter) :=
  rationalDeligneIsoOfRegularSquare (cubicFamilyRegularClosedInclusion q) (cubicFamilyAmbientRegular q).inclusion'
    (cubicFamilyOpenInclusion q) (cubicFamilyClosedInclusion q) (cubicFamilyOpenInclusion_isOpenEmbedding q)
    (cubicFamilyRegularClosedInclusion_isClosedEmbedding q) (cubicFamilyClosedInclusion_isClosedEmbedding q)
    (cubicFamilyRegularInclusion_square q)

#print axioms cubicFamilyRegularClosedInclusion_isClosedEmbedding
#print axioms cubicFamilyRegularDeligneIso

end

end MumfordUpstream.CubicAmbientTopology
