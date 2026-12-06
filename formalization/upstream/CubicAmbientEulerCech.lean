import MumfordUpstream.CubicAlgebraicAmbient
import MumfordUpstream.CubicRelativeEuler
import MumfordUpstream.CubicSimplePoleCech
import OAI.AlgebraicGeometry.SheafCohomology.AffineTwo

/-! # The single local comparison required by the ambient Čech argument -/

namespace MumfordUpstream.CubicAmbientEulerCech

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicRelativeEuler CubicSimplePoleCech
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section

structure EulerModel (R : Type) [CommRing R] (N : (relativeProjectiveFour R).Modules) where
  sequence : ShortComplex (relativeProjectiveFour R).Modules
  exactness : sequence.ShortExact
  left : sequence.X₁ ≅ relativeEulerCokernel R
  middle : sequence.X₂ ≅ N
  right : sequence.X₃ ≅ relativeTwist R (-2)

private theorem EulerModel.acyclic {R : Type} [CommRing R] {N : (relativeProjectiveFour R).Modules}
    (C : EulerModel R N) (n : ℕ) : Subsingleton (AffineH.Projective.H N n) := by
  let F := AffineH.Projective.zariskiFunctor (relativeProjectiveFour R) n
  let : Subsingleton (F.obj C.sequence.X₂) := relativeEulerExtension_acyclic R C.exactness C.left C.right n
  exact ⟨fun a b => (ConcreteCategory.bijective_of_isIso (F.mapIso C.middle).inv).1 (Subsingleton.elim _ _)⟩

private theorem cohomologyOfModuleIso_transport {X Y : Scheme.{0}} (e : X ≅ Y) (M : X.Modules)
    (n : ℕ) (h : Subsingleton (AffineH.Projective.H ((Scheme.Modules.pushforward e.hom).obj M) n)) :
    Subsingleton (AffineH.Projective.H M n) := by
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let G := (TopCat.Sheaf.pushforward AddCommGrpCat.{0} e.hom.base).obj F
  let : Subsingleton (CategoryTheory.Sheaf.H G n) := h
  exact AffineTwo.Projective.sheafH_subsingleton_of_iso e F n

/-- The global simple-pole vanishing follows from the three local relative
Euler comparisons for the specified sheaf, transported to the two base charts
and their Laurent overlap through the actual scheme isomorphisms. -/
theorem ambientAcyclic_of_relativeEulerModels (M : cubicAmbientScheme.Modules)
    (hcharts : ∀ j : Bool, EulerModel chartBase
      ((Scheme.Modules.pushforward (baseOpenIso j).inv).obj (M.restrict (chartImmersion j).opensRange.ι)))
    (hoverlap : EulerModel overlapBase
      ((Scheme.Modules.pushforward overlapOpenIso.inv).obj (M.restrict (finiteOpen ⊓ infinityOpen).ι)))
    (n : ℕ) : Subsingleton (AffineH.Projective.H M n) := by
  apply sheafAcyclic_of_twoOpens M finiteOpen infinityOpen baseOpens_cover _ _ _ n
  · intro a
    exact cohomologyOfModuleIso_transport (baseOpenIso false).symm _ a ((hcharts false).acyclic a)
  · intro a
    exact cohomologyOfModuleIso_transport (baseOpenIso true).symm _ a ((hcharts true).acyclic a)
  · intro a
    exact cohomologyOfModuleIso_transport overlapOpenIso.symm _ a (hoverlap.acyclic a)

#print axioms ambientAcyclic_of_relativeEulerModels

end

end MumfordUpstream.CubicAmbientEulerCech
