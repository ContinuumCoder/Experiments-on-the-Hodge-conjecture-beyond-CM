import MumfordUpstream.ConormalKernelPullbackAffineIso
import MumfordUpstream.AffineCartierKernelFrame
import MumfordUpstream.AlgebraicCartierLogQuasicoherent
import MumfordUpstream.CartierKernelPullbackAffineGeometry
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

/-! The global conormal-kernel comparison is an isomorphism,
as tested on the verified principal affine charts. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8000

attribute [local instance] sectionAlgebra

private abbrev I {X E : Scheme.{0}} (c : E ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev S {Z : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Z.left) (q : ℕ) :=
  (PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)).obj (kernel (conormalWedgePresheaf Z i q))

/-- The global map of conormal kernels is an isomorphism under
étale base change of the Cartier divisor. -/
theorem conormalKernelSheafPullback_isIso
    {X Y : Over complexBase} {E E' : Scheme.{0}}
    (c : E ⟶ Y.left) (d : E' ⟶ X.left) (f : X ⟶ Y) (g : E' ⟶ E)
    [IsClosedImmersion c] [IsClosedImmersion d] [Etale f.left] [Smooth X.hom] [Smooth Y.hom]
    (H : IsPullback d g f.left c)
    (hc : Invertible.Scheme.Modules.IsInvertible (I c))
    (hd : Invertible.Scheme.Modules.IsInvertible (I d))
    (hCover : ∀ y : Y.left, ∃ (U : Y.left.affineOpens) (t : Γ(Y.left,U.1)), y ∈ U.1 ∧
      IsRegular t ∧ conormalIdeal Y c (op U.1) = Ideal.span {t} ∧
      Module.Free Γ(Y.left,U.1) Ω[Γ(Y.left,U.1)⁄ℂ])
    (q : ℕ) :
    IsIso (conormalKernelSheafPullback c d f g H.w.symm q) := by
  let K := conormalKernelSheafPullback c d f g H.w.symm q
  let : (S c q).IsQuasicoherent := conormalKernelSheaf_isQuasicoherent Y c q hc
  let : (S d q).IsQuasicoherent := conormalKernelSheaf_isQuasicoherent X d q hd
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally K
  intro x
  obtain ⟨U,t,hU,ht,hI,hFree⟩ := hCover (f.left x)
  let : Module.Free Γ(Y.left,U.1) Ω[Γ(Y.left,U.1)⁄ℂ] := hFree
  have hx : x ∈ f.left ⁻¹ᵁ U.1 := hU
  obtain ⟨W,hW,hxW,hWU⟩ := exists_isAffineOpen_mem_and_subset hx
  let V : X.left.affineOpens := ⟨W,hW⟩
  obtain ⟨he,hs,hJ⟩ := etaleCartierChart_pullbackPrincipal c d f g H U V hWU t ht hI
  let A := Γ(Y.left,U.1)
  let B := Γ(X.left,V.1)
  let v := conormalChartCoefficient f hWU
  let : Algebra A B := v.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (v.commutes z).symm)
  let : Algebra.Etale A B := he.toAlgebra
  let : Module.Free B Ω[B⁄ℂ] := (KaehlerDifferential.isBaseChange_of_formallyEtale ℂ A B).free
  let : ((Scheme.Modules.pullback U.2.fromSpec).obj (S c q)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback U.2.fromSpec).app (S c q))
      (inferInstanceAs (((Scheme.Modules.restrictFunctor U.2.fromSpec).obj (S c q)).IsQuasicoherent))
  let : ((Scheme.Modules.pullback V.2.fromSpec).obj (S d q)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec B).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback V.2.fromSpec).app (S d q))
      (inferInstanceAs (((Scheme.Modules.restrictFunctor V.2.fromSpec).obj (S d q)).IsQuasicoherent))
  let Kᵥ := (Scheme.Modules.pullback V.2.fromSpec).map K
  let hBV := conormalKernelSheafFrame_bijective X d V q (v t) hJ hs
  let hBU := conormalKernelSheafFrame_bijective Y c U q t hI ht
  let : IsIso Kᵥ :=
    conormalKernelSheafPullback_isIso_affineChart c d f g H.w.symm U V hWU q t hI ht hJ hs he hBU hBV
  let e := V.2.fromSpec
  let : IsOpenImmersion e := inferInstanceAs (IsOpenImmersion V.2.fromSpec)
  have hRange : Set.range V.1.ι ⊆ Set.range e := by
    change (V.1.ι.opensRange : Set X.left) ⊆ (e.opensRange : Set X.left)
    rw [Scheme.Opens.opensRange_ι, V.2.opensRange_fromSpec]
  let i := IsOpenImmersion.lift e V.1.ι hRange
  have hi : i ≫ e = V.1.ι := IsOpenImmersion.lift_fac _ _ _
  let p := Scheme.Modules.pullbackComp i e ≪≫ Scheme.Modules.pullbackCongr hi
  refine ⟨V.1,hxW,(NatIso.isIso_map_iff p K).mp ?_⟩
  change IsIso ((Scheme.Modules.pullback i).map Kᵥ)
  infer_instance

#print axioms conormalKernelSheafPullback_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
