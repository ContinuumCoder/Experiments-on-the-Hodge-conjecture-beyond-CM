import MumfordUpstream.AffinePrincipalLogSheafGenerators
import MumfordUpstream.AnalyticFiniteFreeStalkImage
import Mathlib.LinearAlgebra.Basis.Prod

/-! Analytic logarithmic germs in the actual adapted affine Cartier module
are holomorphic combinations of the original exterior-form generators. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Mumford.Cubic KaehlerDifferential Module
open MumfordUpstream.HolomorphicFreeModuleGenerators
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]

private abbrev R := CommRingCat.of A
private abbrev Z := affineComplexScheme A
private abbrev G (q : ℕ) := ModuleCat.of A ((⋀[A]^q Ω[A⁄ℂ]) × (⋀[A]^(q+1) Ω[A⁄ℂ]))
private abbrev Gₛ (q : ℕ) := (tilde.functor (R A)).obj (G A q)
private abbrev M (q : ℕ) (g : A) (hg : IsRegular g) := affineCartierLogModule A (q+1) g hg

private theorem affinePrincipalLogGenerator_apply (q : ℕ) (g : A) (hg : IsRegular g)
    (s : (G A q)) :
    (affinePrincipalLogSheafGenerators A q g hg).val.app (op ⊤)
      ((tilde.adjunction (R := R A)).unit.app (G A q) s) =
    affineLogNumeratorSection A (q+1) g hg (principalLogNumeratorGenerators q g s) := by
  let J := tilde.adjunction (R := R A)
  let f := affinePrincipalLogSheafGenerators A q g hg
  have h := congrArg (fun F => F s) ((J.homEquiv_unit _ _ f).symm.trans
    (affinePrincipalLogSheafGenerators_sections A q g hg))
  change f.val.app (op ⊤) (J.unit.app (G A q) s) =
    (affineLogNumeratorSpecSectionsIso A (q+1) g hg).hom (principalLogNumeratorGenerators q g s) at h
  exact h.trans (affineLogNumeratorSpecSectionsIso_hom A (q+1) g hg _)

variable [IsIntegral (Z A).left] [Smooth (Z A).hom]

private abbrev T : TopCat.{0} := TopCat.of (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints (Z A))
private abbrev H := Holomorphic.StructureMorphism.analyticHolomorphicStructureSheaf (Z A)
private abbrev L := Holomorphic.StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)
private abbrev P (q : ℕ) (g : A) (hg : IsRegular g) : (T A).Presheaf AddCommGrpCat.{0} :=
  ((SheafOfModules.toSheaf.{0} (H A)).obj ((L A).obj (M A q g hg))).obj

/-- At an actual point of an adapted affine Cartier chart, the analytic
germ is a finite holomorphic combination of literal numerator sections
`dg ∧ η + g • α` coming from the algebraic coefficient ring. -/
theorem analyticPrincipalLogStalk_expansion {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄ℂ]) (j : ι) (q : ℕ) (g : A) (hg : IsRegular g) (hd : D ℂ A g = b j)
    (x : T A) (w : (P A q g hg).stalk x) :
    ∃ (V : Opens (T A)) (hx : x ∈ V)
      (c : (Set.powersetCard ι q ⊕ Set.powersetCard ι (q+1)) → (H A).obj.obj (op V))
      (v : (Set.powersetCard ι q ⊕ Set.powersetCard ι (q+1)) → G A q),
        (P A q g hg).germ V x hx
          (∑ i, c i • analyticUnitSectionOn (Z A) V
            (affineLogNumeratorSection A (q+1) g hg (principalLogNumeratorGenerators q g (v i)))) = w := by
  classical
  let I := Set.powersetCard ι q ⊕ Set.powersetCard ι (q+1)
  let B := (b.exteriorPower q).prod (b.exteriorPower (q+1))
  let Tilde := tilde.functor (R A)
  let e : Gₛ A q ≅ SheafOfModules.free (R := (Z A).left.ringCatSheaf) I :=
    Tilde.mapIso B.repr.toModuleIso ≪≫ tildeFinsupp (R := R A) I
  let f := affinePrincipalLogSheafGenerators A q g hg
  let : Epi f := affinePrincipalLogSheafGenerators_epi A b j q g hg hd
  obtain ⟨V,hV,c,hc⟩ := analyticFiniteFreeStalkImage (Z A) e f x w
  let J := tilde.adjunction (R := R A)
  let a := J.unit.app (G A q)
  let : IsIso J.unit := show IsIso (tilde.toTildeΓNatIso (R := R A)).hom from inferInstance
  let : IsIso a := NatIso.isIso_app_of_isIso J.unit (G A q)
  have hS : Function.Surjective a := (ConcreteCategory.bijective_of_isIso a).2
  let g₀ (i : I) := e.inv.val.app (op ⊤) ((SheafOfModules.freeSection i).val (op ⊤))
  choose v hv using fun i : I => hS (g₀ i)
  refine ⟨V,hV,c,v,?_⟩
  refine (congrArg ((P A q g hg).germ V x hV) (Finset.sum_congr rfl (fun i _ => ?_))).trans hc
  apply congrArg (c i • ·)
  rw [← affinePrincipalLogGenerator_apply A q g hg (v i)]
  exact congrArg (fun y => analyticUnitSectionOn (Z A) V (f.val.app (op ⊤) y)) (hv i)

#print axioms analyticPrincipalLogStalk_expansion

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
