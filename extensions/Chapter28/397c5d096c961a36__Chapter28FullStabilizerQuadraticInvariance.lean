import CannasHarness.Chapter28CanonicalNativeIsotropyDerivative

/-! Full actual-H intertwining and invariance of the genuinely
constructed quadratic coefficients, including disconnected components.
The original group is commutative; no H Lie atlas, adjoint matching or
quadratic-invariance witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28FullStabilizerQuadraticInvariance
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsMulCommutative G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Literal full-H intertwining of the actual original family, before
differentiation and without throwing away disconnected components. -/
theorem actualKernelIsotropyOperators_full_H (h : ↥(ψ.stabilizer p)) (x : K) (v : E) :
    actualKernelIsotropyOperators F x (stabilizerRepresentation ψ p h v) =
      stabilizerRepresentation ψ p h (actualKernelIsotropyOperators F x v) := by
  let k := actualKernelStabilizerPatch F x
  have hkh : k*h = h*k := by
    apply Subtype.ext
    exact mul_comm' k.val h.val
  calc
    actualKernelIsotropyOperators F x (stabilizerRepresentation ψ p h v) =
        stabilizerRepresentation ψ p (k*h) v := by rw [map_mul]; rfl
    _ = stabilizerRepresentation ψ p (h*k) v := congrArg (fun a ↦ stabilizerRepresentation ψ p a v) hkh
    _ = stabilizerRepresentation ψ p h (actualKernelIsotropyOperators F x v) := by rw [map_mul]; rfl

/-- The actually differentiated original isotropy operator intertwines
EVERY element of the actual full stabilizer. Adjoint matching is not
assumed: commutativity of the original group supplies the identity. -/
theorem actualKernelIsotropyDerivative_full_H (h : ↥(ψ.stabilizer p)) (b : K) (v : E) :
    actualKernelIsotropyDerivative F b (stabilizerRepresentation ψ p h v) =
      stabilizerRepresentation ψ p h (actualKernelIsotropyDerivative F b v) := by
  let A := actualKernelIsotropyDerivative F
  let R := (stabilizerRepresentation ψ p h).toContinuousLinearMap
  have hFun : (fun x : K ↦ actualKernelIsotropyOperators F x (R v)) =
      (fun x : K ↦ R (actualKernelIsotropyOperators F x v)) :=
    funext fun x ↦ actualKernelIsotropyOperators_full_H F h x v
  have hL := actualKernelIsotropyDerivative_apply_hasFDerivAt F (R v)
  have hR := R.hasFDerivAt.comp 0 (actualKernelIsotropyDerivative_apply_hasFDerivAt F v)
  have hRJet := hR.fderiv
  change fderiv ℝ (fun x : K ↦ R (actualKernelIsotropyOperators F x v)) 0 = _ at hRJet
  have hJet := hL.fderiv
  rw [hFun,hRJet] at hJet
  exact (congrArg (fun L : K →L[ℝ] E ↦ L b) hJet).symm

/-- Further genuine differentiation proves the infinitesimal native
operators commute. No Lie-bracket or infinitesimal commutation equation
is supplied. -/
theorem actualKernelIsotropyDerivative_commute (a b : K) (v : E) :
    actualKernelIsotropyDerivative F a (actualKernelIsotropyDerivative F b v) =
      actualKernelIsotropyDerivative F b (actualKernelIsotropyDerivative F a v) := by
  let B := actualKernelIsotropyDerivative F b
  have hFun : (fun x : K ↦ actualKernelIsotropyOperators F x (B v)) =
      (fun x : K ↦ B (actualKernelIsotropyOperators F x v)) := by
    funext x
    exact (actualKernelIsotropyDerivative_full_H F (actualKernelStabilizerPatch F x) b v).symm
  have hL := actualKernelIsotropyDerivative_apply_hasFDerivAt F (B v)
  have hR := B.hasFDerivAt.comp 0 (actualKernelIsotropyDerivative_apply_hasFDerivAt F v)
  have hRJet := hR.fderiv
  change fderiv ℝ (fun x : K ↦ B (actualKernelIsotropyOperators F x v)) 0 = _ at hRJet
  have hJet := hL.fderiv
  rw [hFun,hRJet] at hJet
  exact (congrArg (fun L : K →L[ℝ] E ↦ L a) hJet).symm

/-- Genuine full-H invariance of the constructed positive-sign
quadratic moment coefficients on every actual invariant slice. -/
theorem actualSliceQuadraticMomentum_full_H
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (W : Submodule ℝ E)
    (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
    (h : ↥(ψ.stabilizer p)) (w : W) :
    actualSliceQuadraticMomentum F (omega p) W ⟨stabilizerRepresentation ψ p h w.val,hW h w⟩ =
      actualSliceQuadraticMomentum F (omega p) W w := by
  ext b
  rw [actualSliceQuadraticMomentum_actual,actualSliceQuadraticMomentum_actual,
    actualKernelIsotropyDerivative_full_H F h b]
  have hh := homega h.val (actualKernelIsotropyDerivative F b w.val) w.val
  have hp : ψ.action h.val p = p := h.property
  rw [hp] at hh
  exact congrArg (fun r : ℝ ↦ (1/2 : ℝ)*r) hh

end CannasHarness.Chapter28FullStabilizerQuadraticInvariance
