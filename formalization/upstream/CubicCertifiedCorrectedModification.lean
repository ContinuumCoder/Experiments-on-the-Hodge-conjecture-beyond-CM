import MumfordUpstream.CubicRelativeCorrectedAmbient
import MumfordUpstream.CubicRelativeAffineFrame
import MumfordUpstream.CubicRelativeCenterSign
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block

/-! The two certified affine frames define a proper modification of the relative compact ambient. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Matrix AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open Mumford.Cubic Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option maxRecDepth 6800

local notation "R" => CertifiedFrameRing
private abbrev M := Matrix (Fin 5) (Fin 5) R

private def branchBlock {A : Type} [CommRing A] (m : Matrix (Fin 4) (Fin 4) A) : Matrix (Fin 5) (Fin 5) A :=
  Matrix.reindexAlgEquiv A A (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin 5)
    (Matrix.fromBlocks m 0 0 (1 : Matrix (Fin 1) (Fin 1) A))

private theorem branchBlock_mul {A : Type} [CommRing A] (m n : Matrix (Fin 4) (Fin 4) A) :
    branchBlock m * branchBlock n = branchBlock (m * n) := by
  unfold branchBlock
  rw [← map_mul,Matrix.fromBlocks_multiply]
  simp

private theorem branchBlock_one {A : Type} [CommRing A] : branchBlock (1 : Matrix (Fin 4) (Fin 4) A) = 1 := by
  simp [branchBlock,Matrix.fromBlocks_one]

private def toNewtonOrder : Fin 5 ≃ Fin 5 where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

private def relativeFrameMatrix (j : Fin 2) : M :=
  branchBlock ((chartFrameInverse j).map frameToCertified)

private def relativeFrameMatrixInverse (j : Fin 2) : M :=
  branchBlock ((chartFrame j).map frameToCertified)

private theorem branchBlocks_mul_eq_one {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {x y : Matrix (Fin 4) (Fin 4) A} (h : x * y = 1) :
    branchBlock (x.map f) * branchBlock (y.map f) = 1 := by
  rw [branchBlock_mul,← Matrix.map_mul,h,Matrix.map_one,branchBlock_one]
  all_goals first | exact map_zero f | exact map_one f

private theorem relativeFrameMatrix_mul_inv (j : Fin 2) : relativeFrameMatrix j * relativeFrameMatrixInverse j = 1 := by
  exact branchBlocks_mul_eq_one frameToCertified (chartFrameInverse_mul j)

private theorem relativeFrameMatrix_inv_mul (j : Fin 2) : relativeFrameMatrixInverse j * relativeFrameMatrix j = 1 := by
  exact branchBlocks_mul_eq_one frameToCertified (chartFrame_mul_inverse j)

def certifiedRelativeCenter (j : Fin 2) : Fin 5 → R := frameToCertified ∘ framedCentre j

def certifiedRelativeOppositeCenterEquation (j : Fin 2) : RelativeNewtonCoordinates R :=
  X 0 - C (certifiedRelativeCenter (1-j) 0)

theorem certifiedRelativeOppositeCenterEquation_eval (j : Fin 2) :
    eval (certifiedRelativeCenter (1-j)) (certifiedRelativeOppositeCenterEquation j) = 0 := by
  rw [certifiedRelativeOppositeCenterEquation,map_sub,eval_X,eval_C,sub_self]

theorem certifiedRelativeOppositeCenterEquation_isUnit (j : Fin 2) :
    IsUnit (eval (certifiedRelativeCenter j) (certifiedRelativeOppositeCenterEquation j)) := by
  have h := frameToCertified_cubic_isUnit 1
  rw [framedCubic,if_neg (by decide : (1 : Fin 2) ≠ 0),map_mul,map_mul] at h
  have hRoot : IsUnit (frameToCertified (frameChartMap universalSecondSectionRoot)) :=
    isUnit_of_mul_isUnit_right h
  have h₀ : certifiedRelativeCenter 0 0 = 0 := by
    change frameToCertified 0 = 0
    exact map_zero frameToCertified
  have h₁ : certifiedRelativeCenter 1 0 = frameToCertified (frameChartMap universalSecondSectionRoot) := rfl
  rw [certifiedRelativeOppositeCenterEquation,map_sub,eval_X,eval_C]
  fin_cases j
  · change IsUnit (certifiedRelativeCenter 0 0 - certifiedRelativeCenter 1 0)
    rw [h₀,h₁,zero_sub]
    exact hRoot.neg
  · change IsUnit (certifiedRelativeCenter 1 0 - certifiedRelativeCenter 0 0)
    rw [h₀,h₁,sub_zero]
    exact hRoot

private def appendNewtonOrder {A : Type} [CommRing A] (E : RelativeNewtonCoordinates A ≃ₐ[A] RelativeNewtonCoordinates A) :
    RelativeNewtonCoordinates A ≃ₐ[A] RelativeNewtonCoordinates A := E.trans (renameEquiv A toNewtonOrder)

set_option backward.isDefEq.respectTransparency true in
private def certifiedRelativeUnpermutedFrame (j : Fin 2) : MvPolynomial (Fin 5) R ≃ₐ[R] MvPolynomial (Fin 5) R :=
  relativeAffineMatrixEquiv (relativeFrameMatrix j) (relativeFrameMatrixInverse j)
    (relativeFrameMatrix_mul_inv j) (relativeFrameMatrix_inv_mul j) (certifiedRelativeCenter j)

set_option backward.isDefEq.respectTransparency true in
def certifiedRelativeFrameEquiv (j : Fin 2) : MvPolynomial (Fin 5) R ≃ₐ[R] MvPolynomial (Fin 5) R :=
  appendNewtonOrder (A := R) (certifiedRelativeUnpermutedFrame j)

private theorem frameAfterRename_origin {A : Type} [CommRing A] (σ : Fin 5 ≃ Fin 5)
    (E : RelativeNewtonCoordinates A ≃ₐ[A] RelativeNewtonCoordinates A) (p : Fin 5 → A)
    (h : (eval 0).comp E.toRingHom = eval p) :
    (eval 0).comp (E.trans (renameEquiv A σ)).toRingHom = eval p := by
  apply RingHom.ext
  intro F
  change eval 0 (rename σ (E F)) = eval p F
  rw [eval_rename]
  exact RingHom.congr_fun h F

theorem certifiedRelativeFrameEquiv_origin (j : Fin 2) :
    (eval 0).comp (certifiedRelativeFrameEquiv j).toRingHom = eval (certifiedRelativeCenter j) := by
  unfold certifiedRelativeFrameEquiv appendNewtonOrder certifiedRelativeUnpermutedFrame
  exact frameAfterRename_origin toNewtonOrder _ _ (relativeAffineMatrixEquiv_origin _ _ _ _ _)

/-- The original finite frame, specialized at a certified complex point. -/
def certifiedRelativeFrameAt (q : CertifiedCubicPlaneParameter) (j : Fin 2) :
    RelativeNewtonCoordinates ℂ ≃ₐ[ℂ] RelativeNewtonCoordinates ℂ :=
  appendNewtonOrder (A := ℂ) (specializedAffineMatrixEquiv (certifiedFrameEval q)
    (relativeFrameMatrix j) (relativeFrameMatrixInverse j)
    (relativeFrameMatrix_mul_inv j) (relativeFrameMatrix_inv_mul j) (certifiedRelativeCenter j))

private theorem frameAfterRename_specializes {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (σ : Fin 5 ≃ Fin 5)
    (E : RelativeNewtonCoordinates A ≃ₐ[A] RelativeNewtonCoordinates A)
    (F : RelativeNewtonCoordinates B ≃ₐ[B] RelativeNewtonCoordinates B)
    (h : (MvPolynomial.map f).comp E.toRingHom = F.toRingHom.comp (MvPolynomial.map f)) :
    (MvPolynomial.map f).comp (E.trans (renameEquiv A σ)).toRingHom =
      (F.trans (renameEquiv B σ)).toRingHom.comp (MvPolynomial.map f) := by
  apply RingHom.ext
  intro p
  have hp : (MvPolynomial.map f) (E p) = F ((MvPolynomial.map f) p) := RingHom.congr_fun h p
  change (MvPolynomial.map f) (rename σ (E p)) = rename σ (F ((MvPolynomial.map f) p))
  rw [MvPolynomial.map_rename,hp]

theorem certifiedRelativeFrameEquiv_specializes (q : CertifiedCubicPlaneParameter) (j : Fin 2) :
    let f := MvPolynomial.map (σ := Fin 5) (certifiedFrameEval q)
    f.comp (certifiedRelativeFrameEquiv j).toRingHom = (certifiedRelativeFrameAt q j).toRingHom.comp f := by
  dsimp only [certifiedRelativeFrameEquiv,certifiedRelativeFrameAt,appendNewtonOrder,certifiedRelativeUnpermutedFrame]
  exact frameAfterRename_specializes (certifiedFrameEval q) toNewtonOrder _ _
    (relativeAffineMatrixEquiv_specializes (certifiedFrameEval q) _ _ _ _ _)

theorem certifiedRelativeCenter_specializes (q : CertifiedCubicPlaneParameter) (j : Fin 2) :
    certifiedFrameEval q ∘ certifiedRelativeCenter j = actualFramedCenter q.val.rows q.val.2 j := by
  refine (funext fun i => certifiedFrameEval_frameToCertified q (framedCentre j i)).trans ?_
  exact (certifiedFramePoint_geometry q j).2.1

private abbrev inverseBranchMatrix (j : Fin 2) := (chartFrameInverse j).map frameToCertified

private theorem framedAxis_apply (j : Fin 2) (i k : Fin 4) :
    frameToCertified (framedAxis j k i.castSucc) = inverseBranchMatrix j i k := by
  have h : ((chartFrameInverse j).mulVec (Pi.single k 1)) i = chartFrameInverse j i k := by
    classical
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  have hv : framedAxis j k i.castSucc = ((chartFrameInverse j).mulVec (Pi.single k 1)) i := by
    fin_cases i <;> rfl
  rw [hv,h]
  rfl

private theorem branchBlock_apply_branch {A : Type} [CommRing A] (m : Matrix (Fin 4) (Fin 4) A) (i k : Fin 4) :
    branchBlock m i.castSucc k.castSucc = m i k := by
  fin_cases i <;> fin_cases k <;> rfl

private theorem branchBlock_apply_z {A : Type} [CommRing A] (m : Matrix (Fin 4) (Fin 4) A) (i : Fin 5) :
    branchBlock m i (Fin.last 4) = if i = Fin.last 4 then 1 else 0 := by
  fin_cases i <;> rfl

private theorem branchBlock_apply_z_left {A : Type} [CommRing A] (m : Matrix (Fin 4) (Fin 4) A) (i : Fin 5) :
    branchBlock m (Fin.last 4) i = if i = Fin.last 4 then 1 else 0 := by
  fin_cases i <;> rfl

private theorem branchNewtonIndex_eq_rotation (i : Fin 4) : branchNewtonIndex i = toNewtonOrder i.castSucc := by
  fin_cases i <;> rfl

private def branchAffineCoordinate (j : Fin 2) (i : Fin 5) : BranchPolynomial R :=
  C (certifiedRelativeCenter j i) + ∑ k, C (frameToCertified (framedAxis j k i)) * X k

private theorem rename_affineCombination {A : Type} [CommRing A] {I J K : Type} [Fintype K]
    (f : I → J) (u : K → I) (c : A) (v : K → A) :
    rename f (C c + ∑ k, C (v k) * X (u k)) = C c + ∑ k, C (v k) * X (f (u k)) := by
  simp only [map_add,rename_C,map_sum,map_mul,rename_X]

private theorem certifiedRelativeFrameEquiv_X_branch (j : Fin 2) (i : Fin 4) :
    certifiedRelativeFrameEquiv j (X i.castSucc) = rename branchNewtonIndex (branchAffineCoordinate j i.castSucc) := by
  change rename toNewtonOrder (relativeAffineMatrixSubstitution (relativeFrameMatrix j) (certifiedRelativeCenter j) (X i.castSucc)) = _
  rw [relativeAffineMatrixSubstitution_X,branchAffineCoordinate,Fin.sum_univ_castSucc]
  have hZ : relativeFrameMatrix j i.castSucc (Fin.last 4) = 0 := by
    exact (branchBlock_apply_z (inverseBranchMatrix j) i.castSucc).trans (if_neg (Fin.castSucc_ne_last i))
  rw [hZ,map_zero,zero_mul,add_zero]
  have h₁ := rename_affineCombination toNewtonOrder Fin.castSucc (certifiedRelativeCenter j i.castSucc)
    (fun k => relativeFrameMatrix j i.castSucc k.castSucc)
  have h₂ := rename_affineCombination branchNewtonIndex (fun k : Fin 4 => k) (certifiedRelativeCenter j i.castSucc)
    (fun k => frameToCertified (framedAxis j k i.castSucc))
  rw [h₁,h₂]
  simp only [branchNewtonIndex_eq_rotation]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change C (branchBlock (inverseBranchMatrix j) i.castSucc k.castSucc) * X (toNewtonOrder k.castSucc) = _
  rw [branchBlock_apply_branch,framedAxis_apply]

private theorem certifiedRelativeFrameEquiv_X_z (j : Fin 2) :
    certifiedRelativeFrameEquiv j (X (Fin.last 4)) = X 0 := by
  change rename toNewtonOrder (relativeAffineMatrixSubstitution (relativeFrameMatrix j) (certifiedRelativeCenter j) (X (Fin.last 4))) = _
  rw [relativeAffineMatrixSubstitution_X,Fin.sum_univ_castSucc]
  have hp : certifiedRelativeCenter j (Fin.last 4) = 0 := by
    fin_cases j <;> simp [certifiedRelativeCenter,framedCentre]
  have h (k : Fin 4) : relativeFrameMatrix j (Fin.last 4) k.castSucc = 0 := by
    exact (branchBlock_apply_z_left (inverseBranchMatrix j) k.castSucc).trans (if_neg (Fin.castSucc_ne_last k))
  have hZ : relativeFrameMatrix j (Fin.last 4) (Fin.last 4) = 1 := by
    exact (branchBlock_apply_z (inverseBranchMatrix j) (Fin.last 4)).trans (if_pos rfl)
  simp only [hp,h,hZ,map_zero,zero_mul,Finset.sum_const_zero,zero_add,map_one,one_mul,rename_X]
  rfl

private theorem branchAffineCoordinate_z (j : Fin 2) : branchAffineCoordinate j (Fin.last 4) = 0 := by
  have hp : certifiedRelativeCenter j (Fin.last 4) = 0 := by
    fin_cases j <;> simp [certifiedRelativeCenter,framedCentre]
  have ha (k : Fin 4) : frameToCertified (framedAxis j k (Fin.last 4)) = 0 := by
    rw [show framedAxis j k (Fin.last 4) = 0 from rfl,map_zero]
  rw [branchAffineCoordinate,hp]
  simp only [ha,map_zero,zero_mul,Finset.sum_const_zero,add_zero]

/-- The dehomogenized equation on the actual relative finite ambient chart. -/
def certifiedRelativeFiniteEquation : RelativeNewtonCoordinates R :=
  finiteEquation ((framedCoefficients.map frameToCertified).map C) (X 0) 1 (X 1) (X 2) (X 3) (X 4)

set_option backward.isDefEq.respectTransparency true in
/-- The original relative finite equation has the required framed equation
before applying the relative quadratic correction. -/
theorem certifiedRelativeFrameEquiv_equation (j : Fin 2) :
    certifiedRelativeFrameEquiv j certifiedRelativeFiniteEquation =
      X 0 ^ 2 + rename branchNewtonIndex (certifiedRelativeFramedBranch j) := by
  let A := framedCoefficients.map frameToCertified
  let E := certifiedRelativeFrameEquiv j
  let C₅ : R →+* MvPolynomial (Fin 5) R := C
  let C₄ : R →+* BranchPolynomial R := C
  let b := branchAffineCoordinate j
  let r : BranchPolynomial R →ₐ[R] MvPolynomial (Fin 5) R := rename branchNewtonIndex
  have hE : (A.map C₅).map E.toRingHom = A.map C₅ := by
    change A.map (E.toRingHom.comp C₅) = _
    congr 1
    ext a : 1
    exact E.commutes a
  have hR : (A.map C₄).map r.toRingHom = A.map C₅ := by
    change A.map (r.toRingHom.comp C₄) = _
    congr 1
    ext a : 1
    exact rename_C _ _
  have hF : certifiedRelativeFramedBranch j = finiteEquation (A.map C₄) (b 0) 1 (b 1) (b 2) (b 3) 0 := by
    rw [certifiedRelativeFramedBranch,equationInFrame_eq_finiteEquation]
    change finiteEquation (A.map C₄) (b 0) 1 (b 1) (b 2) (b 3) (b (Fin.last 4)) = _
    have hz : b (Fin.last 4) = 0 := branchAffineCoordinate_z j
    rw [hz]
  change E.toRingHom (finiteEquation (A.map C₅) (X 0) 1 (X 1) (X 2) (X 3) (X 4)) =
    X 0 ^ 2 + r.toRingHom (certifiedRelativeFramedBranch j)
  rw [hF]
  let t : MvPolynomial (Fin 5) R →+* MvPolynomial (Fin 5) R := E.toRingHom
  let s : BranchPolynomial R →+* MvPolynomial (Fin 5) R := r.toRingHom
  change t (finiteEquation (A.map C₅) (X 0) 1 (X 1) (X 2) (X 3) (X 4)) =
    X 0 ^ 2 + s (finiteEquation (A.map C₄) (b 0) 1 (b 1) (b 2) (b 3) 0)
  have ht := @map_finiteEquation (MvPolynomial (Fin 5) R) _ (MvPolynomial (Fin 5) R) _
    t (A.map C₅) (X 0) 1 (X 1) (X 2) (X 3) (X 4)
  have hs := @map_finiteEquation (BranchPolynomial R) _ (MvPolynomial (Fin 5) R) _
    s (A.map C₄) (b 0) 1 (b 1) (b 2) (b 3) 0
  rw [ht,hs]
  change finiteEquation ((A.map C₅).map E.toRingHom) (E.toRingHom (X 0)) (E.toRingHom 1) (E.toRingHom (X 1))
    (E.toRingHom (X 2)) (E.toRingHom (X 3)) (E.toRingHom (X 4)) =
      X 0 ^ 2 + finiteEquation ((A.map C₄).map r.toRingHom) (r.toRingHom (b 0)) (r.toRingHom 1)
        (r.toRingHom (b 1)) (r.toRingHom (b 2)) (r.toRingHom (b 3)) (r.toRingHom 0)
  rw [hE,hR,E.toRingHom.map_one,r.toRingHom.map_one,r.toRingHom.map_zero]
  have h₀ : E.toRingHom (X 0) = r.toRingHom (b 0) := certifiedRelativeFrameEquiv_X_branch j 0
  have h₁ : E.toRingHom (X 1) = r.toRingHom (b 1) := certifiedRelativeFrameEquiv_X_branch j 1
  have h₂ : E.toRingHom (X 2) = r.toRingHom (b 2) := certifiedRelativeFrameEquiv_X_branch j 2
  have h₃ : E.toRingHom (X 3) = r.toRingHom (b 3) := certifiedRelativeFrameEquiv_X_branch j 3
  have h₄ : E.toRingHom (X 4) = X 0 := certifiedRelativeFrameEquiv_X_z j
  rw [h₀,h₁,h₂,h₃,h₄]
  unfold finiteEquation
  ring

/-- The same affine frame identifies the old covering coordinate with
the normalized Newton covering coordinate. -/
theorem certifiedRelativeFrameEquiv_commutes_deck (j : Fin 2) :
    (@relativeDeckRingHom R _ 0).comp (certifiedRelativeFrameEquiv j).toRingHom =
      (certifiedRelativeFrameEquiv j).toRingHom.comp (@relativeDeckRingHom R _ 4) :=
  relativeDeckPolynomial_frame (certifiedRelativeFrameEquiv j) (fun i => branchAffineCoordinate j i.castSucc)
    (certifiedRelativeFrameEquiv_X_z j) (certifiedRelativeFrameEquiv_X_branch j)

instance : Nontrivial R := by
  let q : CertifiedCubicPlaneParameter := ⟨cubicWitnessPlaneParameter,cubicWitnessPlaneParameter_mem_certified⟩
  exact nontrivial_of_ne (0 : R) 1 (fun h => zero_ne_one ((map_zero (certifiedFrameEval q)).symm.trans
    ((congrArg (certifiedFrameEval q) h).trans (map_one (certifiedFrameEval q)))))

def certifiedRelativeCorrectedModification (D : Fin 2 → Fin 4 → BranchPolynomial R)
    (hD : ∀ j i, (D j i).IsHomogeneous 2) : OpenModification (cubicRelativeAmbient R) :=
  cubicRelativeCorrectedModification certifiedRelativeFrameEquiv certifiedRelativeCenter
    certifiedRelativeFrameEquiv_origin D hD

theorem certifiedRelativeCorrectedModification_proper (D : Fin 2 → Fin 4 → BranchPolynomial R)
    (hD : ∀ j i, (D j i).IsHomogeneous 2) : IsProper (certifiedRelativeCorrectedModification D hD).toBase := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  exact cubicRelativeCorrectedModification_proper certifiedRelativeFrameEquiv certifiedRelativeCenter
    certifiedRelativeFrameEquiv_origin D hD

#print axioms certifiedRelativeFrameEquiv_origin
#print axioms certifiedRelativeFrameEquiv_specializes
#print axioms certifiedRelativeFrameEquiv_equation
#print axioms certifiedRelativeFrameEquiv_commutes_deck
#print axioms certifiedRelativeCorrectedModification_proper
#print axioms certifiedRelativeOppositeCenterEquation_isUnit

end
end MumfordUpstream.CubicAmbientTopology
