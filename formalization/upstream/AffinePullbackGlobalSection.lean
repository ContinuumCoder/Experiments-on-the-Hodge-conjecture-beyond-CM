import MumfordUpstream.AffinePresentedPullbackNormalization

/-! The section operation attached to the actual affine pullback,
with its naturality and pure tensor normalization. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {A B : CommRingCat.{0}} (f : A ⟶ B)

private abbrev P := Scheme.Modules.pullback (Spec.map f)
private abbrev ΓA := moduleSpecΓFunctor (R := A)
private abbrev ΓB := moduleSpecΓFunctor (R := B)
private abbrev R := ModuleCat.restrictScalars f.hom

/-- An actual section on the source affine scheme defines the
corresponding pullback section on the target affine scheme. -/
abbrev affineModuleSectionPullback (M : (Spec A).Modules) :
    ΓA.obj M ⟶ ((ΓB (B := B)) ⋙ R f).obj ((P f).obj M) :=
  (affinePullbackSections f).app M

theorem affineModuleSectionPullback_naturality {M N : (Spec A).Modules} (g : M ⟶ N) :
    ΓA.map g ≫ affineModuleSectionPullback f N =
      affineModuleSectionPullback f M ≫ ((ΓB (B := B)) ⋙ R f).map ((P f).map g) :=
  (affinePullbackSections f).naturality g

theorem affineModuleSectionPullback_natural_apply {M N : (Spec A).Modules} (g : M ⟶ N)
    (x : ΓA.obj M) :
    affineModuleSectionPullback f N (ΓA.map g x) =
      ΓB.map ((P f).map g) (affineModuleSectionPullback f M x) :=
  ConcreteCategory.congr_hom (affineModuleSectionPullback_naturality f g) x

/-- Evaluation of the comparison between an affine pullback and
extension of scalars on the literal pullback of a section. -/
theorem affineModuleSectionPullback_pure (M : ModuleCat A) (w : M) :
    ΓB.map ((pullbackTildeIso f).hom.app M)
      (affineModuleSectionPullback f ((tilde.functor A).obj M)
        ((tilde.adjunction (R := A)).unit.app M w)) =
    (tilde.adjunction (R := B)).unit.app ((ModuleCat.extendScalars f.hom).obj M)
      (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom w) := by
  change ΓB.map ((pullbackTildeIso f).hom.app M)
    ((affinePullbackSections f).app _ ((tilde.adjunction (R := A)).unit.app M w)) = _
  rw [affinePullbackSections_app]
  exact pullbackTildeIso_pureSection f M w

/-- The affine section unit and the affine sheafification counit
read a module element as its specified section. -/
theorem affineTildeSectionMap_unit {M : ModuleCat A} {N : (Spec A).Modules}
    (g : M ⟶ ΓA.obj N) (w : M) :
    ΓA.map ((tilde.functor A).map g ≫ N.fromTildeΓ)
        ((tilde.adjunction (R := A)).unit.app M w) = g w := by
  let a := tilde.adjunction (R := A)
  have h : g ≫ a.unit.app (ΓA.obj N) =
      a.unit.app M ≫ ΓA.map ((tilde.functor A).map g) := a.unit.naturality g
  have hTri : a.unit.app (ΓA.obj N) ≫ ΓA.map N.fromTildeΓ = 𝟙 _ := a.right_triangle_components N
  have hh : a.unit.app M ≫ ΓA.map ((tilde.functor A).map g ≫ N.fromTildeΓ) = g := by
    rw [Functor.map_comp, ← Category.assoc, ← h, Category.assoc, hTri]
    exact Category.comp_id g
  exact ConcreteCategory.congr_hom hh w

#print axioms affineModuleSectionPullback_naturality
#print axioms affineModuleSectionPullback_pure
#print axioms affineTildeSectionMap_unit

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
