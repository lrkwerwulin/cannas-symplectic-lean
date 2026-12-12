import CannasHarness.Chapter28CanonicalAnnKernelMatch
import CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry
import CannasHarness.Chapter28ActualClosedBasicReduction

/-! The actually constructed canonical source coupling is basic and its
radical is EXACTLY the actual quotient kernel. No basicness, radical or
matching source tensor is an input. Nonlinear original-form comparison
remains separate from this canonical model construction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalCouplingBasic
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28ActualRelativeLiftBasic
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAnnKernelCurves
open CannasHarness.Chapter28CanonicalAnnKernelMatch
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Chapter28CanonicalTransportedCouplingSymmetry

section TensorRadical
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- A true invertible native tangent transport carries the entire
radical, not only the zero set of the tensor. -/
theorem tensorTwo_radical_precomp_iff (e : V ≃L[ℝ] W)
    (A : W [⋀^Fin 2]→L[ℝ] ℝ) (u : V) :
    (∀ v : V, (A.compContinuousLinearMap e.toContinuousLinearMap) ![u,v] = 0) ↔
      ∀ w : W, A ![e u,w] = 0 := by
  have hEval (v : V) : (A.compContinuousLinearMap e.toContinuousLinearMap) ![u,v] = A ![e u,e v] := by
    apply congrArg A
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h w
    have hw := h (e.symm w)
    rw [hEval,ContinuousLinearEquiv.apply_symm_apply] at hw
    exact hw
  · intro h v
    exact (hEval v).trans (h (e v))
end TensorRadical

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber
local notation "Y" => D×N
local notation "IY" => 𝓘(ℝ,Y)
local instance oldSourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T

omit [IsMulCommutative G] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Exact inverse source-frame relation for the actual quotient map. -/
theorem annProjection_inverse_frame (z : G×normalOpen T) (u : Y) :
    annProjectionDifferential S hn C T ((annProductSourceHomeomorph S hn C T).symm z)
      ((annProductTangent S hn).symm u) = projectionDifferential T z u := by
  let e := annProductSourceHomeomorph S hn C T
  let J := annProductTangent S hn
  have h := annProductProjection_native_jet S hn C T (e.symm z) (J.symm u)
  have hPoint := e.apply_symm_apply z
  have hVec := J.apply_symm_apply u
  exact h.trans (congrArg₂ (fun (q : G×normalOpen T) (v : Y) ↦ projectionDifferential T q v) hPoint hVec)

variable (F : ActualOrbitLocalFactorization ψ p)
  (omega : M → LinearMap.BilinForm ℝ E) (hBp : omega p = B) (ha : B.IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
  (R : UniformOrbitProduct T)

include omega hBp ha homega R in
/-- The transported actual canonical source radical equals the actual
native quotient kernel, on its entire true smaller source. -/
theorem canonicalOldCoupling_radical_iff (z : G×normalOpen T) (u : Y) :
    (∀ v : Y, canonicalOldCouplingTwoForm S hn C T F z ![u,v] = 0) ↔
      projectionDifferential T z u = 0 := by
  rw [canonicalOldCouplingTwoForm_formula S hn C T F z]
  let A : X [⋀^Fin 2]→L[ℝ] ℝ := actualProductCouplingTwoForm S.W F B (annAmbientInverse S hn C T z)
  have hRad := tensorTwo_radical_precomp_iff (V := Y) (W := X) (annProductTangent S hn).symm A u
  have h := canonicalAnnCoupling_radical_iff F S hn C T omega hBp ha homega R
    ((annProductSourceHomeomorph S hn C T).symm z) ((annProductTangent S hn).symm u)
  have hFrame := annProjection_inverse_frame S hn C T z u
  exact hRad.trans (h.trans ⟨fun hu ↦ hFrame.symm.trans hu,fun hu ↦ hFrame.trans hu⟩)

include omega hBp ha homega R in
/-- Basicness of the ACTUAL constructed canonical form; both native
horizontality and full-H invariance are theorems, not supplied data. -/
theorem canonicalOldCoupling_basic : NativeBasicTwo T (canonicalOldCouplingTwoForm S hn C T F) := by
  constructor
  · intro z u v hu
    exact ((canonicalOldCoupling_radical_iff S hn C T F omega hBp ha homega R z u).mpr hu) v
  · intro h z u v
    have hInv := congrFun (canonicalOldCouplingTwoForm_full_H S hn C T F omega hBp homega h) z
    have hJet (w : Y) : (mfderiv IY IY (nativeAssociatedMap T h) z : Y →L[ℝ] Y) w =
        nativeAssociatedDifferential T h z w := by
      rfl
    have hEval := congrArg (fun A : Y [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u,v]) hInv
    change (canonicalOldCouplingTwoForm S hn C T F (nativeAssociatedMap T h z))
      ((mfderiv IY IY (nativeAssociatedMap T h) z : Y →L[ℝ] Y) ∘ ![u,v]) = _ at hEval
    have ht : ((mfderiv IY IY (nativeAssociatedMap T h) z : Y →L[ℝ] Y) ∘ ![u,v]) =
        ![nativeAssociatedDifferential T h z u,nativeAssociatedDifferential T h z v] := by
      funext i
      fin_cases i <;> exact hJet _
    exact (congrArg (canonicalOldCouplingTwoForm S hn C T F (nativeAssociatedMap T h z)) ht).symm.trans hEval

end CannasHarness.Chapter28CanonicalCouplingBasic
