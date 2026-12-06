import OAI.AlgebraicGeometry.Quotients.FiniteDescent.CechAffineBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ordered.BaseCechCoefficientCohomology
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.BaseChangeHomology
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Scalar.FunctorComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CechIntersections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.MorphismQuasicoherentPullback
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.Frames
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Flat base change for quasicoherent cohomology, obtained by combining
the existing affine Čech comparison with flat homology base change. -/

namespace MumfordUpstream.AffineFlatModuleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective.OrderedBaseCech
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyFunctor.ZariskiCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {X Y S T : Scheme.{0}} [IsAffine S] [IsAffine T] [X.IsSeparated]
  {a : Y ⟶ X} {π : X ⟶ S} {ρ : Y ⟶ T} {g : T ⟶ S} (H : IsPullback a ρ π g)
  (M : X.Modules) [M.IsQuasicoherent]
  {I : Type} [LinearOrder I] [Finite I] (U : I → X.Opens) (hU : IsOpenCover U) (ha : ∀ i, IsAffineOpen (U i))

private abbrev C := coefficientCohomologyFunctor π.appTop.hom
private abbrev D := coefficientCohomologyFunctor ρ.appTop.hom
private abbrev N := (Scheme.Modules.pullback a).obj M

def flatAffineModuleCohomologyIso
    (hflat : let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra; Module.Flat Γ(S, ⊤) Γ(T, ⊤)) (n : ℕ) :
    (ModuleCat.extendScalars g.appTop.hom).obj ((C (π := π) n).obj M) ≅ (D (ρ := ρ) n).obj (N (a := a) M) := by
  let : IsAffineHom a := isAffineHom_isStableUnderBaseChange.of_isPullback H.flip inferInstance
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from a]; infer_instance⟩
  let : (N (a := a) M).IsQuasicoherent := Affine.MorphismQuasicoherentPullback.quasicoherent_pullback_of_isAffineHom a M
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
  let : Module.Flat Γ(S, ⊤) Γ(T, ⊤) := hflat
  let F := ModuleCat.extendScalars g.appTop.hom
  let E := Scalar.FunctorComparison.ScalarFunctorComparison.isoOfHom Γ(S, ⊤) Γ(T, ⊤) g.appTop.hom
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_natIso E
  have : PreservesFiniteColimits F := inferInstanceAs (PreservesFiniteColimits (ModuleCat.extendScalars g.appTop.hom))
  let G := HomologicalComplex.homologyFunctor (ModuleCat Γ(T, ⊤)) (.up ℕ) n
  let K := Scheme.Modules.orderedBaseCechComplex π M U
  let U' := fun i => a ⁻¹ᵁ U i
  have hU' : IsOpenCover U' := by
    change (⨆ i, a ⁻¹ᵁ U i) = ⊤
    rw [← a.preimage_iSup, show (⨆ i, U i) = ⊤ from hU, a.preimage_top]
  let e₀ := Ordered.BaseCechCoefficientCohomology.orderedBaseCechCoefficientCohomologyLinearEquiv π M U hU ha n
  let e₁ := Ordered.BaseCechCoefficientCohomology.orderedBaseCechCoefficientCohomologyLinearEquiv
    ρ (N (a := a) M) U' hU' (fun i => (ha i).preimage a) n
  let u := CechBaseTmul.Construction.CechBaseChangeMap.map a π ρ g H.w M U
  have : IsIso u := CechAffineBaseChange.Construction.CechBaseChangeMap.isIso_of_affine_intersections
    a π ρ g H M U (fun q i => Affine.CechIntersections.affine_cechIntersection U ha q i.1)
  exact F.mapIso e₀.toModuleIso.symm ≪≫ ((K.sc n).mapHomologyIso F).symm ≪≫ G.mapIso (asIso u) ≪≫ e₁.toModuleIso

include H U hU ha in
theorem faithfullyFlatAffineModuleCohomology_vanish_iff
    (hf : let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra; Module.FaithfullyFlat Γ(S, ⊤) Γ(T, ⊤))
    (n : ℕ) :
    Subsingleton ((D (ρ := ρ) n).obj (N (a := a) M)) ↔ Subsingleton ((C (π := π) n).obj M) := by
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
  let : Module.FaithfullyFlat Γ(S, ⊤) Γ(T, ⊤) := hf
  let e := flatAffineModuleCohomologyIso H M U hU ha (inferInstance : Module.Flat Γ(S, ⊤) Γ(T, ⊤)) n
  exact e.toLinearEquiv.toEquiv.subsingleton_congr.symm.trans
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right Γ(S, ⊤) Γ(T, ⊤))

#print axioms faithfullyFlatAffineModuleCohomology_vanish_iff

private theorem exists_affineCohomologyCover (Z : Scheme.{0}) [CompactSpace Z] :
    ∃ k : ℕ, ∃ V : Fin k → Z.Opens, IsOpenCover V ∧ (∀ i, IsAffineOpen (V i)) := by
  obtain ⟨k,V,hV,_,hCover⟩ := (Line.Bundles.LineBundle.trivial Z).exists_finite_affine_frames
  refine ⟨k,V,?_,hV⟩
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr (hCover x)

omit I U hU ha in
include H in
/-- Over affine bases, a flat surjective morphism detects vanishing of
quasicoherent cohomology on a quasi-compact separated scheme. -/
theorem affineSchemeCohomology_isZero_of_flat_surjective [CompactSpace X] [Flat g] [Surjective g]
    (n : ℕ) (h : IsZero ((Sheaf.functorH (Opens.grothendieckTopology Y) n).obj
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj (N (a := a) M)))) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) n).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) := by
  obtain ⟨k,V,hU,hV⟩ := exists_affineCohomologyCover X
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
  have hf : Module.FaithfullyFlat Γ(S, ⊤) Γ(T, ⊤) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp ⟨inferInstance,inferInstance⟩)
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  exact (faithfullyFlatAffineModuleCohomology_vanish_iff H M V hU hV hf n).mp
    (AddCommGrpCat.isZero_iff_subsingleton.mp h)

#print axioms affineSchemeCohomology_isZero_of_flat_surjective

omit I U hU ha in
include H in
theorem affineSchemeCohomology_isZero_after_flat [CompactSpace X] [Flat g]
    (n : ℕ) (h : IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) n).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M))) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology Y) n).obj
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj (N (a := a) M))) := by
  obtain ⟨k,V,hU,hV⟩ := exists_affineCohomologyCover X
  let F := ModuleCat.extendScalars g.appTop.hom
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
  have hf : Module.Flat Γ(S, ⊤) Γ(T, ⊤) := RingHom.flat_algebraMap_iff.mp g.flat_appTop
  have hh : IsZero ((C (π := π) n).obj M) :=
    ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h)
  have hY : IsZero ((D (ρ := ρ) n).obj (N (a := a) M)) :=
    (F.map_isZero hh).of_iso (flatAffineModuleCohomologyIso H M V hU hV hf n).symm
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp hY)

#print axioms affineSchemeCohomology_isZero_after_flat

end
end MumfordUpstream.AffineFlatModuleCohomology
