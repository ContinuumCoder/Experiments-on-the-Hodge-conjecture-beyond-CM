import MumfordUpstream.ClosedAnalyticResidueRestriction
import MumfordUpstream.CubicWitnessRegularClosedAnalyticPushforward
import MumfordUpstream.AnalyticCartierResidueScalar
import MumfordUpstream.AnalyticCartierStandardScalar
import MumfordUpstream.AbsoluteHolomorphicBettiCoefficients

/-! The concrete closed coefficient descent and the forgetful comparison
transport the same holomorphic scalar through positive extension. -/

namespace MumfordUpstream.ClosedZariskiHypercohomology

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev A (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}
private abbrev P {X Y : TopCat.{0}} (i : X ⟶ Y) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} i
local instance closedResidueScalarPushAdd {X Y : TopCat.{0}} (i : X ⟶ Y) : (P i).Additive :=
  ⟨by intros; rfl⟩
private abbrev Pc {X Y : TopCat.{0}} (i : X ⟶ Y) := (P i).mapCochainComplexPlus

theorem closedAnalyticResidueDescentIso_comm {X Y : TopCat.{0}} (i : X ⟶ Y)
    {K : CochainComplex.Plus (A Y)} {L : CochainComplex.Plus (A X)}
    (e : K ≅ (Pc i).obj L) (u : K ⟶ K) (v : L ⟶ L)
    (h : u ≫ e.hom = e.hom ≫ (Pc i).map v) :
    u⟦(-1 : ℤ)⟧' ≫ (closedAnalyticResidueDescentIso i e).hom =
      (closedAnalyticResidueDescentIso i e).hom ≫ (Pc i).map (v⟦(-1 : ℤ)⟧') := by
  let k := (Pc i).commShiftIso (-1 : ℤ)
  let T := shiftFunctor (CochainComplex.Plus (A Y)) (-1 : ℤ)
  have h' : T.map u ≫ T.map e.hom = T.map e.hom ≫ T.map ((Pc i).map v) :=
    (T.map_comp _ _).symm.trans ((congrArg T.map h).trans (T.map_comp _ _))
  have hk : T.map ((Pc i).map v) ≫ k.inv.app L =
      k.inv.app L ≫ (Pc i).map (v⟦(-1 : ℤ)⟧') := k.inv.naturality v
  change T.map u ≫ (T.map e.hom ≫ k.inv.app L) =
    (T.map e.hom ≫ k.inv.app L) ≫ (Pc i).map (v⟦(-1 : ℤ)⟧')
  rw [← Category.assoc, h', Category.assoc, hk, Category.assoc]

#print axioms closedAnalyticResidueDescentIso_comm

end
end MumfordUpstream.ClosedZariskiHypercohomology

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.ComplexCochainScalar
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev D := witnessOriginalRegularOver
private abbrev Y := witnessRegularAmbientOver
private abbrev V := schemeComplexPointsFunctor.obj D
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev E := RegularSmoothness.NativeModel D
private abbrev i := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev b := ComplexShape.embeddingUpIntGE 0
local instance residueClosedScalarChart : ChartedSpace E V :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints D))
local instance residueClosedScalarManifold : IsManifold 𝓘(ℂ,E) ∞ V :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints D))
local instance residueClosedScalarPushAdd : P.Additive := ⟨by intros; rfl⟩
local instance residueClosedScalarPushZero : P.PreservesZeroMorphisms := ⟨by intros; rfl⟩
private abbrev H := Holomorphic.SheafComplex.sheafComplex E V
private abbrev F := complexSheafUnderlying V
local instance residueClosedScalarForgetAdd : F.Additive := complexSheafUnderlying_additive V
local instance residueClosedScalarForgetZero : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev L := additiveHolomorphicPlus V E
private abbrev L₀ := positiveComplex (analyticOrdinaryHolomorphicCochains D)
private abbrev Pc := P.mapCochainComplexPlus

abbrev witnessClosedHolomorphicLinearScalar (s : ℂ) : holomorphicPlus V E ⟶ holomorphicPlus V E :=
  ⟨extendMap (complexSheafComplexScalar V H s) b⟩

abbrev witnessRegularAnalyticClosedScalar (s : ℂ) : K ⟶ K :=
  analyticClosedOrdinaryScalar witnessRegularDivisorInclusion s

theorem witnessRegularClosedHolomorphicPlusIso_scalar (s : ℂ) :
    positiveComplexMap (witnessRegularAnalyticClosedScalar s) ≫ witnessRegularClosedHolomorphicPlusIso.hom =
      witnessRegularClosedHolomorphicPlusIso.hom ≫
        Pc.map ((F.mapCochainComplexPlus).map (witnessClosedHolomorphicLinearScalar s)) := by
  let U := CochainComplex.Plus.ι (W.Sheaf Ab)
  let Pz := P.mapHomologicalComplex (.up ℤ)
  let Pn := P.mapHomologicalComplex (.up ℕ)
  let Fz := F.mapHomologicalComplex (.up ℤ)
  let Fn := F.mapHomologicalComplex (.up ℕ)
  let k := complexSheafComplexScalar V H s
  let f := Fn.map k
  let a := Complex.Extension.mapExtendIso P b (Fn.obj H)
  let c := Complex.Extension.mapExtendIso F b H
  have ha : Pz.map (extendMap f b) ≫ a.hom = a.hom ≫ extendMap (Pn.map f) b :=
    Complex.Extension.mapExtendIso_naturality P b f
  have hc : Fz.map (extendMap k b) ≫ c.hom = c.hom ≫ extendMap f b :=
    Complex.Extension.mapExtendIso_naturality F b k
  have ha' : extendMap (Pn.map f) b ≫ a.inv = a.inv ≫ Pz.map (extendMap f b) := by
    apply (cancel_epi a.hom).mp
    rw [← Category.assoc,← ha,Category.assoc,a.hom_inv_id,Category.comp_id,a.hom_inv_id_assoc]
  have hc' : extendMap f b ≫ c.inv = c.inv ≫ Fz.map (extendMap k b) := by
    apply (cancel_epi c.hom).mp
    rw [← Category.assoc,← hc,Category.assoc,c.hom_inv_id,Category.comp_id,c.hom_inv_id_assoc]
  have he : U.map witnessRegularClosedHolomorphicPlusIso.hom = a.inv ≫ Pz.map c.inv :=
    (CochainComplex.Plus.fullyFaithfulι (W.Sheaf Ab)).map_preimage _
  apply U.map_injective
  rw [U.map_comp,U.map_comp,he]
  change extendMap (Pn.map f) b ≫ (a.inv ≫ Pz.map c.inv) =
    (a.inv ≫ Pz.map c.inv) ≫ Pz.map (Fz.map (extendMap k b))
  rw [← Category.assoc,ha',Category.assoc,← Pz.map_comp,hc',Pz.map_comp,Category.assoc]

theorem witnessRegularHolomorphicUnderlyingPositiveIso_scalar (s : ℂ) :
    (F.mapCochainComplexPlus).map (witnessClosedHolomorphicLinearScalar s) ≫
      (holomorphicUnderlyingPositiveIso V E).hom =
    (holomorphicUnderlyingPositiveIso V E).hom ≫ positiveComplexMap (analyticOrdinaryHolomorphicScalar D s) := by
  let U := CochainComplex.Plus.ι (V.Sheaf Ab)
  let k := complexSheafComplexScalar V H s
  have he : U.map (holomorphicUnderlyingPositiveIso V E).hom = (mapExtendCanonicalIso F H b).hom :=
    (CochainComplex.Plus.fullyFaithfulι (V.Sheaf Ab)).map_preimage _
  apply U.map_injective
  rw [U.map_comp,U.map_comp,he]
  exact OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_naturality F H b k

#print axioms witnessRegularClosedHolomorphicPlusIso_scalar
#print axioms witnessRegularHolomorphicUnderlyingPositiveIso_scalar

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
