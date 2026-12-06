import MumfordUpstream.ModuleSheafificationOpenRestriction

/-! Bijectivity of the sheafification unit can be checked after
an actual open-affine comparison of presheaves. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]

private abbrev Sh (Y : Scheme.{0}) := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
private abbrev Adj (Y : Scheme.{0}) := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)

/-- A bijective unit on an affine chart transfers to the unit on
the corresponding actual open of the ambient scheme. -/
theorem moduleSheafificationUnit_bijective_of_openComparison (P : X.PresheafOfModules)
    (Q : Y.PresheafOfModules) (e : (openPresheafModulesRestrict f).obj P ≅ Q)
    (U : Y.Opens)
    (hQ : Function.Bijective (((Adj Y).unit.app Q).app (op U))) :
    Function.Bijective (((Adj X).unit.app P).app (op (f ''ᵁ U))) := by
  let D := (openPresheafModulesRestrict f).obj P
  let d := (Sh Y).mapIso e
  let g := restrictModuleSheafificationIso f P
  let η := (Adj Y).unit
  let G := (Adj X).unit
  let i := op U
  let h₁ := (η.app D).app i
  let h₂ := (η.app Q).app i
  let h₃ := g.hom.val.app i
  let a := e.hom.app i
  let b := d.hom.val.app i
  let E := SheafOfModules.evaluation Y.ringCatSheaf i
  let F := PresheafOfModules.evaluation (R := Y.ringCatSheaf.obj) i
  have hb : Function.Bijective b := ConcreteCategory.bijective_of_isIso (E.mapIso d).hom
  have ha : Function.Bijective a := ConcreteCategory.bijective_of_isIso (F.mapIso e).hom
  have hg : Function.Bijective h₃ := ConcreteCategory.bijective_of_isIso (E.mapIso g).hom
  have h : Function.Bijective h₁ := by
    have hn (x : D.obj i) : b (h₁ x) = h₂ (a x) := by
      have hnat := congrArg (fun k => k.app i x) (η.naturality e.hom)
      exact hnat.symm
    constructor
    · intro x y hxy
      apply ha.injective
      apply hQ.injective
      exact (hn x).symm.trans ((congrArg b hxy).trans (hn y))
    · intro y
      obtain ⟨x,hx⟩ := hQ.surjective (b y)
      obtain ⟨z,hz⟩ := ha.surjective x
      exact ⟨z, hb.injective ((hn z).trans ((congrArg h₂ hz).trans hx))⟩
  have he (x : D.obj i) : h₃ (h₁ x) = (G.app P).app (op (f ''ᵁ U)) x := by
    have heq := congrArg (fun k => k.app i x) (restrictModuleSheafificationIso_unit f P)
    exact heq
  have hc : (fun x : D.obj i => (G.app P).app (op (f ''ᵁ U)) x) = h₃ ∘ h₁ :=
    funext (fun x => (he x).symm)
  change Function.Bijective (fun x : D.obj i => (G.app P).app (op (f ''ᵁ U)) x)
  rw [hc]
  exact hg.comp h

#print axioms moduleSheafificationUnit_bijective_of_openComparison

end
end MumfordUpstream
