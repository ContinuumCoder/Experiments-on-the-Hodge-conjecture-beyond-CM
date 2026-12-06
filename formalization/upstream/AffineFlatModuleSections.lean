import MumfordUpstream.AffineFlatModuleCohomology
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.DegreeZero

/-! Degree-zero flat base change with the actual modules of global sections. -/

namespace MumfordUpstream.AffineFlatModuleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Coefficient.GlobalSectionsFunctor
open CoefficientCohomology.DegreeZero.ZariskiCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

def flatAffineModuleSectionsIso
    {X Y S T : Scheme.{0}} [IsAffine S] [IsAffine T] [X.IsSeparated] [CompactSpace X]
    {a : Y ⟶ X} {π : X ⟶ S} {ρ : Y ⟶ T} {g : T ⟶ S} [Flat g]
    (H : IsPullback a ρ π g) (M : X.Modules) [M.IsQuasicoherent] :
    (ModuleCat.extendScalars g.appTop.hom).obj ((coefficientGlobalSectionsFunctor π.appTop.hom).obj M) ≅
      (coefficientGlobalSectionsFunctor ρ.appTop.hom).obj ((Scheme.Modules.pullback a).obj M) := by
  let F := ModuleCat.extendScalars g.appTop.hom
  let N := (Scheme.Modules.pullback a).obj M
  let h := (Line.Bundles.LineBundle.trivial X).exists_finite_affine_frames
  let V := h.choose_spec.choose
  have hV := h.choose_spec.choose_spec.1
  have hAff := h.choose_spec.choose_spec.2.2
  have hCover : IsOpenCover V := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr (hAff x)
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
  have hf : Module.Flat Γ(S, ⊤) Γ(T, ⊤) := RingHom.flat_algebraMap_iff.mp g.flat_appTop
  exact F.mapIso (coefficientCohomologyZeroSectionsEquiv π.appTop.hom M).symm.toModuleIso ≪≫
    flatAffineModuleCohomologyIso H M V hCover hV hf 0 ≪≫
    (coefficientCohomologyZeroSectionsEquiv ρ.appTop.hom N).toModuleIso

#print axioms flatAffineModuleSectionsIso

end
end MumfordUpstream.AffineFlatModuleCohomology
