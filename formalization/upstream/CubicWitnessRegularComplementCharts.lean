import MumfordUpstream.CubicWitnessRegularComplementScheme
import MumfordUpstream.CubicWitnessRegularCartierCharts
import MumfordUpstream.AffineCartierComplementLift

/-! The regular witness complement also agrees as an open of the
original algebraic ambient before taking complex points. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open MumfordUpstream.AlgebraicExteriorModuleSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev W := witnessRegularAmbientOver
private abbrev U := witnessModelOutside
private abbrev i := witnessRegularDivisorInclusion
private abbrev j := witnessOriginalComplementInRegular
private abbrev p := witnessRegularAmbientInclusion
private abbrev d := compactWitnessSchemeInclusion
private abbrev C := witnessOriginalAlgebraicComplement

theorem witnessComplementScheme_range :
    Set.range j.left = (Set.range i.left)ᶜ := by
  have hJ : Set.range j.left = p.left ⁻¹' Set.range C.ι := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,(congrArg (fun f : witnessOriginalComplementOver ⟶ compactAmbientSchemeOver =>
        f.left z) witnessOriginalComplementInRegular_comp).symm⟩
    · rintro ⟨z,hz⟩
      refine ⟨z,p.left.isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun f : witnessOriginalComplementOver ⟶ compactAmbientSchemeOver => f.left z)
        witnessOriginalComplementInRegular_comp).trans hz
  have hI : Set.range i.left = p.left ⁻¹' Set.range d.left := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨witnessOriginalRegularInclusion.left z,
        (congrArg (fun f : witnessOriginalRegularOver ⟶ compactAmbientSchemeOver => f.left z)
          witnessRegularDivisorInclusion_square).symm⟩
    · rintro ⟨z,hz⟩
      let a : witnessOriginalRegularOver.left := ⟨z,show d.left z ∈ U by rw [hz]; exact x.property⟩
      have ha : witnessOriginalRegularInclusion.left a = z := rfl
      refine ⟨a,p.left.isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun f : witnessOriginalRegularOver ⟶ compactAmbientSchemeOver => f.left a)
        witnessRegularDivisorInclusion_square).trans ((congrArg d.left ha).trans hz)
  have hC : Set.range C.ι = (Set.range d.left)ᶜ := by
    rw [← Scheme.Hom.coe_opensRange,C.opensRange_ι]
    rfl
  rw [hJ,hI,hC,Set.preimage_compl]

#print axioms witnessComplementScheme_range

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

