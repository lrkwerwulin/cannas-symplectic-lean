import CannasHarness.CodexAIGCChapter30NativeSphereConeChartJacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian

/-! True Euclidean volume-preserving pack/product coordinates for
the cone, and the actual endomorphism determinant in those coordinates. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Metric Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

abbrev ConePi (m : ℕ) := Fin ((m*2+1)+1) → ℝ

def sphereConeUnpack (m : ℕ) : ConePi m →L[ℝ] ℝ × SphereModel m :=
  (ContinuousLinearMap.proj (0 : Fin ((m*2+1)+1))).prod
    (((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (m*2+1))).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun j : Fin (m*2+1) => ContinuousLinearMap.proj j.succ))

theorem sphereConeUnpack_apply (m : ℕ) (z : ConePi m) :
    sphereConeUnpack m z = (z 0,WithLp.toLp 2 (fun j => z j.succ)) := rfl

theorem sphereConeUnpack_measurePreserving (m : ℕ) : MeasurePreserving (sphereConeUnpack m) := by
  let I := Fin ((m*2+1)+1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : I => ℝ) (0:I)
  let T := WithLp.toLp 2 (V := Fin (m*2+1) → ℝ)
  have h₁ : MeasurePreserving e := volume_preserving_piFinSuccAbove _ (0:I)
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) T) :=
    MeasurePreserving.prod (MeasurePreserving.id volume) (PiLp.volume_preserving_toLp _)
  have H := h₂.comp h₁
  exact H

theorem sphereConeUnpack_injective (m : ℕ) : Function.Injective (sphereConeUnpack m) := by
  intro a b h
  rw [sphereConeUnpack_apply,sphereConeUnpack_apply] at h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg Prod.fst h
  · exact congrFun (congrArg (fun z => WithLp.ofLp z.2) h) j

theorem sphereConeUnpack_basis_zero (m : ℕ) :
    sphereConeUnpack m (Pi.basisFun ℝ (Fin ((m*2+1)+1)) 0) = (1,0) := by
  rw [sphereConeUnpack_apply]
  apply Prod.ext
  · simp [Pi.basisFun_apply]
  · apply WithLp.ofLp_injective 2
    funext j
    change Pi.basisFun ℝ (Fin ((m*2+1)+1)) 0 j.succ = 0
    simp [Pi.basisFun_apply,Fin.succ_ne_zero]

theorem sphereConeUnpack_basis_succ (m : ℕ) (j : Fin (m*2+1)) :
    sphereConeUnpack m (Pi.basisFun ℝ (Fin ((m*2+1)+1)) j.succ) =
      (0,sphereChartBasis m j) := by
  rw [sphereConeUnpack_apply]
  apply Prod.ext
  · simp [Pi.basisFun_apply,Ne.symm (Fin.succ_ne_zero j)]
  · apply WithLp.ofLp_injective 2
    funext k
    change Pi.basisFun ℝ (Fin ((m*2+1)+1)) j.succ k.succ = (sphereChartBasis m j) k
    change Pi.basisFun ℝ (Fin ((m*2+1)+1)) j.succ k.succ =
      (EuclideanSpace.basisFun (Fin (m*2+1)) ℝ j) k
    rw [EuclideanSpace.basisFun_apply]
    rw [Pi.basisFun_apply,Pi.single_apply]
    simp only [Fin.succ_inj,PiLp.single_apply]

def sphereAmbientOrthonormal (m : ℕ) : OrthonormalBasis (Fin ((m*2+1)+1)) ℝ (Model (m+1)) :=
  ((EuclideanSpace.basisFun (Fin (m+1) × Fin 2) ℝ).reindex finProdFinEquiv).reindex (finCongr (by omega))

theorem sphereAmbientOrthonormal_toBasis (m : ℕ) :
    (sphereAmbientOrthonormal m).toBasis = sphereAmbientBasis m := by
  unfold sphereAmbientOrthonormal sphereAmbientBasis blockBasis
  simp

def sphereAmbientCoordinates (m : ℕ) : Model (m+1) →L[ℝ] ConePi m :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin ((m*2+1)+1))).toContinuousLinearMap.comp
    (sphereAmbientOrthonormal m).repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem sphereAmbientCoordinates_apply (m : ℕ) (z : Model (m+1)) (i : Fin ((m*2+1)+1)) :
    sphereAmbientCoordinates m z i = (sphereAmbientBasis m).repr z i := by
  rw [← sphereAmbientOrthonormal_toBasis]
  exact ((sphereAmbientOrthonormal m).coe_toBasis_repr_apply z i).symm

theorem sphereAmbientCoordinates_measurePreserving (m : ℕ) :
    MeasurePreserving (sphereAmbientCoordinates m) :=
  (PiLp.volume_preserving_ofLp _).comp (sphereAmbientOrthonormal m).measurePreserving_repr

theorem sphereAmbientCoordinates_injective (m : ℕ) : Function.Injective (sphereAmbientCoordinates m) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin ((m*2+1)+1))).injective.comp
    (sphereAmbientOrthonormal m).repr.injective

variable {m : ℕ}

def sphereConePi (p : Sphere m) (z : ConePi m) : ConePi m :=
  sphereAmbientCoordinates m (sphereConeChart p (sphereConeUnpack m z))

def sphereConePiDeriv (p : Sphere m) (z : ConePi m) : ConePi m →L[ℝ] ConePi m :=
  (sphereAmbientCoordinates m).comp
    ((fderiv ℝ (sphereConeChart p) (sphereConeUnpack m z)).comp (sphereConeUnpack m))

theorem sphereConePi_hasFDerivAt (p : Sphere m) {z : ConePi m}
    (hz : (sphereConeUnpack m z).2 ∈ (chartAt (SphereModel m) p).target) :
    HasFDerivAt (sphereConePi p) (sphereConePiDeriv p z) z := by
  let Z := sphereConeUnpack m z
  have he := sphereConeChart_hasFDerivAt p hz Z.1
  have H : HasFDerivAt (sphereConeChart p) (fderiv ℝ (sphereConeChart p) Z) Z := by
    rw [he.fderiv]
    exact he
  have h1 : HasFDerivAt (fun z => sphereConeChart p (sphereConeUnpack m z))
      ((fderiv ℝ (sphereConeChart p) Z).comp (sphereConeUnpack m)) z :=
    HasFDerivAt.comp z (f := (sphereConeUnpack m : ConePi m → ℝ × SphereModel m))
      (g := sphereConeChart p) H (sphereConeUnpack m).hasFDerivAt
  exact (sphereAmbientCoordinates m).hasFDerivAt.comp z h1

theorem sphereConePiDeriv_det (p : Sphere m) (z : ConePi m) :
    (sphereConePiDeriv p z).det =
      sphereConeSignedJacobian p (sphereConeUnpack m z).1 (sphereConeUnpack m z).2 := by
  let b := Pi.basisFun ℝ (Fin ((m*2+1)+1))
  let Z := sphereConeUnpack m z
  let D := fderiv ℝ (sphereConeChart p) Z
  change (sphereConePiDeriv p z).toLinearMap.det =
    sphereAmbientVolume m (Fin.cons (α := fun _ => Model (m+1)) (D (1,0)) (fun j => D (0,sphereChartBasis m j)))
  rw [← LinearMap.det_toMatrix b,sphereAmbientVolume_eval_det,Basis.det_apply]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply,Basis.toMatrix_apply]
  change (Pi.basisFun ℝ (Fin ((m*2+1)+1))).repr ((sphereConePiDeriv p z) (b j)) i =
    (sphereAmbientBasis m).repr ((Fin.cons (α := fun _ => Model (m+1)) (D (1,0)) (fun j => D (0,sphereChartBasis m j))) j) i
  rw [Pi.basisFun_repr]
  change sphereAmbientCoordinates m (D (sphereConeUnpack m (b j))) i = _
  rw [sphereAmbientCoordinates_apply]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [show sphereConeUnpack m (b 0) = (1,0) from sphereConeUnpack_basis_zero m,Fin.cons_zero]
  · rw [show sphereConeUnpack m (b k.succ) = (0,sphereChartBasis m k) from
      sphereConeUnpack_basis_succ m k,Fin.cons_succ]

end CannasHarness.Smooth.NativeHigherWeight
