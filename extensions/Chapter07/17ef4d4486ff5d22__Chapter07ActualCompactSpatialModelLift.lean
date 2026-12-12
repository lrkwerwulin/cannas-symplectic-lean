import CannasHarness.Chapter07ActualCompactSpatialCutoff
import CannasHarness.Chapter07ActualManifoldFromModelPullback
import CannasHarness.Chapter07ActualCompactWhitneyRetraction

/-! Compact support for actual native manifold data before extending
time; the model coefficients still need to be smooth only on s.
The transformed coefficients recover exactly the original tensors
under the genuine embedding pullback, not just function values. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualCompactSpatialModelLift
open Chapter07ActualCompactSpatialCutoff Chapter07ActualCompactWhitneyRetraction
open Ch07ActualManifoldFromModelPullback Ch07ActualModelFromManifoldPullback
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
variable {k : ℕ}

/-- Actual compact Hausdorff manifold coefficients lift to an ambient
model with one compact spatial carrier and no artificial time data.
They pull back to the SAME native family at every original time. -/
theorem exists_actual_compact_spatial_model_lift {s : Set ℝ} (A : ℝ→Form F M k)
    (hA : Form.IsSmoothFamily A s) :
    ∃ (n : ℕ) (e : M→EuclideanSpace ℝ (Fin n)) (C : Set (EuclideanSpace ℝ (Fin n)))
      (L : ℝ×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ]ℝ),
      ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ e ∧ IsClosedEmbedding e ∧
      IsCompact C ∧ ContDiffOn ℝ ∞ L (s×ˢuniv) ∧
      (∀t x,x∉C→L (t,x)=0) ∧
      ∀ t∈s,manifoldPullback (F:=F) e (fun x=>L (t,x))=A t := by
  obtain ⟨n,e,W,r,he,hemb,_,hW,hEW,hr,hrl,_⟩ :=
    exists_actual_compact_whitney_retraction (F:=F) (M:=M)
  let E := EuclideanSpace ℝ (Fin n)
  let B : ℝ×E→(E [⋀^Fin k]→L[ℝ]ℝ) := fun z=>modelPullback r (A z.1) z.2
  have hB : ContDiffOn ℝ ∞ B (s×ˢW) := modelPullback_family_smooth hW hr A hA
  obtain ⟨U,C,L,_,hEU,hC,_,hL,hEq,hZ⟩ :=
    exists_actual_relative_family_compact_spatial_support (isCompact_range he.continuous) hW hEW B hB
  refine ⟨n,e,C,L,he,hemb,hC,hL,hZ,?_⟩
  intro t ht
  funext p
  have hEp : (t,e p)∈s×ˢU := ⟨ht,hEU ⟨p,rfl⟩⟩
  change (L (t,e p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) e p)=A t p
  rw [hEq hEp]
  exact congrFun (manifold_modelPullback_retraction he hW hEW hr hrl (A t)) p

#print axioms exists_actual_compact_spatial_model_lift
end CannasHarness.Smooth.Ch07ActualCompactSpatialModelLift
