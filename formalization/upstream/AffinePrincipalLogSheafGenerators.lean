import MumfordUpstream.AlgebraicAffineLogSheafificationUnit
import MumfordUpstream.PrincipalLogNumeratorGenerators
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.ModuleExact
import Mathlib.CategoryTheory.Functor.EpiMono

/-! Ordinary-form and logarithmic normal generators on the actual
principal Cartier module and its analytic stalks. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Mumford.Cubic KaehlerDifferential Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]

private abbrev R := CommRingCat.of A
private abbrev Z := affineComplexScheme A
private abbrev G (q : ℕ) := ModuleCat.of A ((⋀[A]^q Ω[A⁄ℂ]) × (⋀[A]^(q+1) Ω[A⁄ℂ]))
private abbrev L (q : ℕ) (g : A) (hg : IsRegular g) := affineCartierLogModule A (q+1) g hg

private def generatorSections (q : ℕ) (g : A) (hg : IsRegular g) :
    G A q ⟶ moduleSpecΓFunctor.obj (L A q g hg) :=
  ModuleCat.ofHom (principalLogNumeratorGenerators q g) ≫
    (affineLogNumeratorSpecSectionsIso A (q+1) g hg).hom

/-- The algebraic generators as one morphism of actual module sheaves. -/
def affinePrincipalLogSheafGenerators (q : ℕ) (g : A) (hg : IsRegular g) :
    (tilde.functor (R A)).obj (G A q) ⟶ L A q g hg :=
  (tilde.adjunction (R := R A)).homEquiv _ _ |>.symm (generatorSections A q g hg)

theorem affinePrincipalLogSheafGenerators_sections (q : ℕ) (g : A) (hg : IsRegular g) :
    (tilde.adjunction (R := R A)).homEquiv _ _ (affinePrincipalLogSheafGenerators A q g hg) =
      generatorSections A q g hg := Equiv.apply_symm_apply _ _

theorem affinePrincipalLogSheafGenerators_epi {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄ℂ]) (j : ι) (q : ℕ) (g : A) (hg : IsRegular g) (h : D ℂ A g = b j) :
    Epi (affinePrincipalLogSheafGenerators A q g hg) := by
  let S := generatorSections A q g hg
  let e := affineLogNumeratorSpecSectionsIso A (q+1) g hg
  let a : G A q ⟶ ModuleCat.of A (logNumeratorLattice (K := ℂ) (q+1) g) :=
    ModuleCat.ofHom (principalLogNumeratorGenerators q g)
  have hS : Epi S := by
    let : Epi a := (ModuleCat.epi_iff_surjective a).mpr
      (principalLogNumeratorGenerators_surjective b j q g h)
    exact epi_comp a e.hom
  let : (tilde.functor (R A)).IsLeftAdjoint := (tilde.adjunction (R := R A)).isLeftAdjoint
  let : Epi ((tilde.functor (R A)).map S) := (tilde.functor (R A)).map_epi S
  let : IsIso (L A q g hg).fromTildeΓ := affineCartierLogModule_fromTilde_isIso A (q+1) g hg
  rw [affinePrincipalLogSheafGenerators, Adjunction.homEquiv_counit]
  exact epi_comp ((tilde.functor (R A)).map S) (L A q g hg).fromTildeΓ

variable [IsIntegral (Z A).left] [Smooth (Z A).hom]

private abbrev F := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)
private abbrev T := ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints (Z A)
private abbrev S (x : T A) := StalkPointModuleAdjunction.Local.sheafRingModuleStalk
  (X := TopCat.of (T A)) (Holomorphic.StructureMorphism.analyticHolomorphicStructureSheaf (Z A)) x

/-- Every element of the actual analytified Cartier stalk is obtained
from the analytification of the ordinary-form and normal generators. -/
theorem analyticPrincipalLogStalkGenerators_surjective {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄ℂ]) (j : ι) (q : ℕ) (g : A) (hg : IsRegular g) (h : D ℂ A g = b j)
    (x : T A) : Function.Surjective
      ((F A ⋙ S A x).map (affinePrincipalLogSheafGenerators A q g hg)) := by
  let f := affinePrincipalLogSheafGenerators A q g hg
  let : Epi f := affinePrincipalLogSheafGenerators_epi A b j q g hg h
  let : (F A).PreservesEpimorphisms := Functor.preservesEpimorphisms_of_adjunction
    (Holomorphic.StructureMorphism.holomorphicModuleAnalytificationAdjunction (Z A))
  let : (S A x).PreservesEpimorphisms := Functor.preservesEpimorphisms_of_adjunction
    (StalkPointModuleAdjunction.Local.stalkPointModuleSheafAdjunction
      (X := TopCat.of (T A)) (Holomorphic.StructureMorphism.analyticHolomorphicStructureSheaf (Z A)) x)
  let : Epi ((F A).map f) := (F A).map_epi f
  exact (ModuleCat.epi_iff_surjective _).mp ((S A x).map_epi ((F A).map f))

#print axioms affinePrincipalLogSheafGenerators_sections
#print axioms analyticPrincipalLogStalkGenerators_surjective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
