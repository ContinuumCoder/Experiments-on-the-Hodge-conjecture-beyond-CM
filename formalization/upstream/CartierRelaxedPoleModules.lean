import MumfordUpstream.CartierLogEtaleBaseChange
import MumfordUpstream.AlgebraicCartierLogQuasicoherent

/-! A pole along a strict divisor is kept separate from the logarithmic
condition along the exceptional boundary. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.Divisors.LineBundles OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance relaxedMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev Cartier {X E : Scheme.{0}} (c : E ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c
private abbrev H {X : Scheme.{0}} (I : X.IdealSheafData) := Invertible.Scheme.Modules.IsInvertible
  (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)

def cartierRelaxedPoleModule (X : Over complexBase) (E G : X.left.IdealSheafData)
    (hE : H E) (q : ℕ) : X.left.Modules :=
  cartierLogModule X E.subschemeι q hE ⊗ poleLine X G.subschemeι

theorem cartierRelaxedPoleModule_isQuasicoherent (X : Over complexBase) [Smooth X.hom]
    (E G : X.left.IdealSheafData) (hE : H E) (hG : H G) (q : ℕ) :
    (cartierRelaxedPoleModule X E G hE q).IsQuasicoherent := by
  let : (cartierLogModule X E.subschemeι q hE).IsQuasicoherent :=
    cartierLogModule_isQuasicoherent X E.subschemeι q hE
  have hP : Invertible.Scheme.Modules.IsInvertible (poleLine X G.subschemeι) := hG.dual
  exact hP.tensorObj_isQuasicoherent

theorem cartierRelaxedPoleModules_sameEtaleDivisors
    {X Y Z : Over complexBase} (f : Z ⟶ X) (g : Z ⟶ Y)
    [Etale f.left] [Etale g.left] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
    (E G : X.left.IdealSheafData) (E' G' : Y.left.IdealSheafData)
    (hE : Cartier E.subschemeι) (hE' : Cartier E'.subschemeι)
    (hG : Cartier G.subschemeι) (hG' : Cartier G'.subschemeι)
    (h₀ : H E) (h₁ : H E') (hExceptional : E.comap f.left = E'.comap g.left)
    (hStrict : G.comap f.left = G'.comap g.left) (q : ℕ) :
    Nonempty ((Scheme.Modules.pullback f.left).obj (cartierRelaxedPoleModule X E G h₀ q) ≅
      (Scheme.Modules.pullback g.left).obj (cartierRelaxedPoleModule Y E' G' h₁ q)) := by
  let F := Scheme.Modules.pullback f.left
  let F' := Scheme.Modules.pullback g.left
  let : F.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal f.left
  let : F'.Monoidal := PullbackTensorGeneral.Scheme.Modules.pullbackMonoidal g.left
  obtain ⟨e⟩ := cartierLogModules_sameEtaleBoundary f g E E' hE hE' h₀ h₁ hExceptional q
  obtain ⟨p⟩ := cartierPoleModules_sameEtaleDivisor f g G G' hG hG' hStrict
  exact ⟨(Functor.Monoidal.μIso F _ _).symm ≪≫ (e ⊗ᵢ p) ≪≫ Functor.Monoidal.μIso F' _ _⟩

#print axioms cartierRelaxedPoleModule_isQuasicoherent
#print axioms cartierRelaxedPoleModules_sameEtaleDivisors

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
