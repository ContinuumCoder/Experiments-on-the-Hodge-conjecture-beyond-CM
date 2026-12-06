import MumfordUpstream.ComplexRelativeSingularSequence
import MumfordUpstream.ComplexConnectingForget
import MumfordUpstream.ConnectingExtendNat
import MumfordUpstream.ComplexSingularSupportDerived

/-! The connecting on the literal top-open pair reads through the actual
ambient singular sheaf sequence with no change of sign or coefficients. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexConnectingForget MumfordUpstream.ConnectingExtendNat
open MumfordUpstream.ComplexSingularSupportForget MumfordUpstream.ComplexSingularSupportDerived
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Uc : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _
private abbrev F := Uc.mapHomologicalComplex (.up ℕ)
private abbrev e := ComplexShape.embeddingUpNat
private abbrev ex := ComplexShape.Embedding.extendFunctor e B
private abbrev top (X : TopCat.{0}) : Opens X := ⊤

variable (X : TopCat.{0}) (U : Opens X)

private abbrev W := relativeOpenSubspace (U : Set X) (top X)
private abbrev raw := relativeCochainSequence C (TopCat.of (top X)) (W X U)
private abbrev K := ((sheafForget X).mapHomologicalComplex (.up ℕ)).obj (SheafResolution.singularSheafComplex X)
private abbrev ambient := supportRestrictionSectionsComplexShortComplex X U (top X) ((K X).extend e)

private theorem rawShortExact : (raw X U).ShortExact :=
  relativeCochainSequence_shortExact C (TopCat.of (top X)) (W X U)

private theorem rawForgetShortExact : ((raw X U).map F).ShortExact := (rawShortExact X U).map_of_exact F

private theorem rawExtendShortExact : (((raw X U).map F).map ex).ShortExact :=
  shortExact_extendNat _ (rawForgetShortExact X U)

variable [MetrizableSpace X]

private theorem ambientSingularFlasque (n : ℤ) : (((K X).extend e).X n).IsFlasque := by
  apply FlasqueExtendNat.TopCat.extendNat_term_isFlasque
  intro q
  let S := SheafResolution.singularSheafComplex X
  let : TopCat.Sheaf.IsFlasque (S.X q) := SheafFlasque.sheafifiedSingularCochains_isFlasque_of_metrizable C X q
  exact sheafForgetFlasque (S.X q)

theorem ambientSingularSequence_shortExact : (ambient X U).ShortExact :=
  FlasqueComparison.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque
    X U (top X) _ (ambientSingularFlasque X)

/-- The canonical map from the original complex-vector-space cohomology
onto the additive, integer-indexed cochain realization. -/
def complexOrdinaryCohomologyExtendIso (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) (n : ℕ) :
    Uc.obj (K.homology n) ≅ ((F.obj K).extend e).homology (n:ℤ) :=
  ((K.sc n).mapHomologyIso Uc).symm ≪≫ ((F.obj K).extendHomologyIso e (j := n) (j' := (n:ℤ)) rfl).symm

private theorem inverse_square {S T S' T' : B} (a : S ≅ S') (b : T ≅ T')
    (x : S ⟶ T) (y : S' ⟶ T') (h : a.hom ≫ y = x ≫ b.hom) : y ≫ b.inv = a.inv ≫ x := by
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc,h,Category.assoc,b.hom_inv_id,Category.comp_id,a.hom_inv_id_assoc]

private theorem complexConnecting_extendForget (n : ℕ) :
    Uc.map ((rawShortExact X U).δ n (n+1) rfl) ≫ (complexOrdinaryCohomologyExtendIso (raw X U).X₁ (n+1)).hom =
      (complexOrdinaryCohomologyExtendIso (raw X U).X₃ n).hom ≫
        (rawExtendShortExact X U).δ (n:ℤ) ((n:ℤ)+1) rfl := by
  let S := raw X U
  let T := S.map F
  let D := T.map ex
  let v₁ := (S.X₁.sc (n+1)).mapHomologyIso Uc
  let v₃ := (S.X₃.sc n).mapHomologyIso Uc
  let w₁ := T.X₁.extendHomologyIso e (j := n+1) (j' := ((n+1:ℕ):ℤ)) rfl
  let w₃ := T.X₃.extendHomologyIso e (j := n) (j' := (n:ℤ)) rfl
  let δ₀ := Uc.map ((rawShortExact X U).δ n (n+1) rfl)
  let δ₁ := (rawForgetShortExact X U).δ n (n+1) rfl
  let δ₂ := (rawExtendShortExact X U).δ (n:ℤ) ((n:ℤ)+1) rfl
  have h₁ : v₃.hom ≫ δ₀ = δ₁ ≫ v₁.hom :=
    forgetComplexConnecting S (rawShortExact X U) (rawForgetShortExact X U) n (n+1) rfl
  have h₂ : δ₂ ≫ w₁.hom = w₃.hom ≫ δ₁ :=
    connecting_extendNat T (rawForgetShortExact X U) (rawExtendShortExact X U) n
  have hv : δ₀ ≫ v₁.inv = v₃.inv ≫ δ₁ := inverse_square v₃ v₁ δ₁ δ₀ h₁
  have hw : δ₁ ≫ w₁.inv = w₃.inv ≫ δ₂ := inverse_square w₃ w₁ δ₂ δ₁ h₂.symm
  change δ₀ ≫ (v₁.inv ≫ w₁.inv) = (v₃.inv ≫ w₃.inv) ≫ δ₂
  erw [← Category.assoc,hv,Category.assoc,hw,Category.assoc]

/-- The raw connecting, followed by the relative-to-supported map, is
the actual connecting on sections of the ambient singular sheaf complex. -/
theorem complexOrdinaryRelativeConnecting_toAmbient (n : ℕ) :
    let b := relativeTopSingularSequenceMap X U
    Uc.map (relativeCohomologyConnecting C (TopCat.of (top X)) (W X U) n) ≫
      (complexOrdinaryCohomologyExtendIso (raw X U).X₁ (n+1)).hom ≫ homologyMap b.τ₁ ((n:ℤ)+1) =
    (complexOrdinaryCohomologyExtendIso (raw X U).X₃ n).hom ≫ homologyMap b.τ₃ (n:ℤ) ≫
      (ambientSingularSequence_shortExact X U).δ (n:ℤ) ((n:ℤ)+1) rfl := by
  intro b
  have h := HomologicalComplex.HomologySequence.δ_naturality b (rawExtendShortExact X U)
    (ambientSingularSequence_shortExact X U) (n:ℤ) ((n:ℤ)+1) rfl
  change Uc.map ((rawShortExact X U).δ n (n+1) rfl) ≫
    (complexOrdinaryCohomologyExtendIso (raw X U).X₁ (n+1)).hom ≫ homologyMap b.τ₁ ((n:ℤ)+1) = _
  erw [reassoc_of% (complexConnecting_extendForget X U n),h]

#print axioms complexOrdinaryRelativeConnecting_toAmbient

end
end MumfordUpstream.ComplexSupportInjective
