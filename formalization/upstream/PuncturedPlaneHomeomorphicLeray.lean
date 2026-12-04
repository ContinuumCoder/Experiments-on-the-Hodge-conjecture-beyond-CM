import MumfordUpstream.PuncturedPlaneLocalSystem
import Mumford.RationalLerayEdgeNaturality

/-! Affine Leray vanishing on an actual parameter open, using its
homeomorphism with the slit-and-strip punctured-plane model. -/

namespace Mumford.PuncturedPlaneLocalSystem

open CategoryTheory Limits TopologicalSpace
open Mumford.AffinePunctureCover Mumford.AffineSheafMayerVietoris
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveAffineVanishing
open Mumford.RestrictedRationalSections Mumford.SimplyConnectedLocalSheaf
open Mumford.FiberBettiStalk Mumford.FiberLocalSystem Mumford.RationalLerayEdgeNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private abbrev Q := ModuleCat.{0} ℚ
local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Q := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Q) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _

variable {ι : Type} (P : Punctures ι) {S : TopCat.{0}}
  (e : S ≃ₜ puncturedPlane P)

private def eMap : S ⟶ TopCat.of (puncturedPlane P) := TopCat.ofHom ⟨e,e.continuous⟩
private abbrev j := Opens.map (eMap P e)

private theorem j_iSup {I : Type} (W : I → Opens (puncturedPlane P)) :
    (j P e).obj (iSup W) = iSup (fun i => (j P e).obj (W i)) := by
  ext x
  change e x ∈ iSup W ↔ x ∈ iSup (fun i => (j P e).obj (W i))
  rw [Opens.mem_iSup,Opens.mem_iSup]
  rfl

private theorem j_inf (U V : Opens (puncturedPlane P)) :
    (j P e).obj (U ⊓ V) = (j P e).obj U ⊓ (j P e).obj V := rfl

private theorem j_sup (U V : Opens (puncturedPlane P)) :
    (j P e).obj (U ⊔ V) = (j P e).obj U ⊔ (j P e).obj V := rfl

private theorem j_disjoint {U V : Opens (puncturedPlane P)} (h : Disjoint U V) :
    Disjoint ((j P e).obj U) ((j P e).obj V) := by
  rw [disjoint_iff,← j_inf,disjoint_iff.mp h]
  rfl

private def openHomeo (U : Opens (puncturedPlane P)) : ((j P e).obj U) ≃ₜ U :=
  e.subtype (fun _ => Iff.rfl)

variable [Finite ι]

include e in
/-- Reparametrization by a homeomorphism preserves the affine bound for
the actual rational local systems on the parameter open. -/
theorem sheafCohomology_isZero_of_ge_two_of_homeomorph
    [LocallyPathConnectedSpace S] [StronglyLocallyContractibleSpace S]
    (F : RationalSheaves S) (hF : HasLocalGermBasis F) (n : ℤ) (hn : 2 ≤ n) :
    IsZero (rationalSheafCohomology S n F) := by
  have hn' : 0 ≤ n := by omega
  rw [← Int.toNat_of_nonneg hn']
  let : MetrizableSpace S := e.isEmbedding.metrizableSpace
  let I := injectiveResolution F
  let U := (j P e).obj (slitOpen P)
  let T (i : ι) := (j P e).obj (stripOpen P i)
  let O (i : ι ⊕ ι) := (j P e).obj (overlapOpen P i)
  let V := iSup T
  have hfl (m : ℕ) : TopCat.Sheaf.IsFlasque (I.cocomplex.X m) := by
    let : Injective (I.cocomplex.X m) := I.injective m
    exact Mumford.RationalOpenCochainComparison.injective_isFlasque _
  have hpos (W : Opens S) (hW : ContractibleSpace W) (k : ℕ) (hk : k ≠ 0) :
      (sectionComplex I.cocomplex W).ExactAt k := by
    let : ContractibleSpace W := hW
    let : SimplyConnectedSpace W := SimplyConnectedSpace.ofContractible W
    let : LocallyPathConnectedSpace W := W.isOpen.locallyPathConnectedSpace
    let : StronglyLocallyContractibleSpace W := W.isOpen.stronglyLocallyContractibleSpace
    let : MetrizableSpace W := W.isOpenEmbedding.isEmbedding.metrizableSpace
    let z := constantIso ((restrict W).obj F) (restrict_hasLocalGermCharts W F hF)
    exact sectionComplex_exactAt_of_constantRestriction W I _ z k hk
  have ho (W : Opens (puncturedPlane P)) (hW : ContractibleSpace W) :
      ContractibleSpace ((j P e).obj W) := by
    exact (openHomeo P e W).contractibleSpace_iff.mpr hW
  have hU := hpos U (ho (slitOpen P) (slitOpen_contractible P)) n.toNat (by omega)
  have hT : Pairwise fun i j => Disjoint (T i) (T j) := fun i j h =>
    j_disjoint P e (stripOpen_pairwise_disjoint P h)
  have hV := sectionComplex_disjointUnion_exactAt I.cocomplex T hT n.toNat
    (fun i => hpos (T i) (ho (stripOpen P i) (stripOpen_contractible P i)) n.toNat (by omega))
  have hO : Pairwise fun i j => Disjoint (O i) (O j) := fun i j h =>
    j_disjoint P e (overlapOpen_pairwise_disjoint P h)
  have hUV : (sectionComplex I.cocomplex (U ⊓ V)).ExactAt (n.toNat - 1) := by
    change (sectionComplex I.cocomplex ((j P e).obj (slitOpen P) ⊓ iSup T)).ExactAt _
    rw [show iSup T = (j P e).obj (iSup (stripOpen P)) from (j_iSup P e _).symm,
      ← j_inf,slitOpen_inf_strips,j_iSup]
    exact sectionComplex_disjointUnion_exactAt I.cocomplex O hO (n.toNat - 1)
      (fun i => hpos (O i) (ho (overlapOpen P i) (overlapOpen_contractible P i)) _ (by omega))
  have hSup : U ⊔ V = ⊤ := by
    change (j P e).obj (slitOpen P) ⊔ iSup T = ⊤
    rw [show iSup T = (j P e).obj (iSup (stripOpen P)) from (j_iSup P e _).symm,
      ← j_sup,slitOpen_sup_strips]
    rfl
  have hsucc : n.toNat - 1 + 1 = n.toNat := by omega
  have h := sectionComplex_union_exactAt_succ I.cocomplex U V hfl (n.toNat - 1)
    (hsucc.symm ▸ hU) (hsucc.symm ▸ hV) hUV
  rw [hsucc,hSup] at h
  exact h.isZero_homology.of_iso (topSectionHomologyIso I n.toNat)

include e in
/-- Actual complex-point families over a principal open apply the
native first-Leray comparison using their local product charts. -/
theorem affineFirstStep_isIso_of_homeomorph [LocallyPathConnectedSpace S]
    [StronglyLocallyContractibleSpace S] {X : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (q : ℕ) (hq : 1 ≤ q)
    (hChart : ∀ (t : S) (V : Opens S), t ∈ V → ∃ (U : Opens S), t ∈ U ∧ U ≤ V ∧
      _root_.IsPreconnected (U : Set S) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)) :
    IsIso ((firstStepToDegreeOne S (q : ℤ)).app (directImageConstant f)) := by
  have h := lowerTailAt_isZero_of_dimensionOne f (q + 1) (by omega) (fun m _ r hr =>
    sheafCohomology_isZero_of_ge_two_of_homeomorph P e _
      (directImage_hasLocalGermBasis f I m hChart) r hr)
  have hq' : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
  unfold lowerDirectImageTailAt at h
  rw [hq'] at h
  push_cast at h
  exact firstStepToDegreeOne_isIso S (q : ℤ) (directImageConstant f) h.1 h.2

#print axioms affineFirstStep_isIso_of_homeomorph

end
end Mumford.PuncturedPlaneLocalSystem
