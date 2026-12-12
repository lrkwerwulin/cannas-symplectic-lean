import CannasHarness.Chapter07ActualCompactSpatialModelLift

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualManifoldFromModelPullback
open CannasHarness.Smooth.Ch07ActualCompactSpatialModelLift

/-- Native degree-one family on the original closed [0,1] is the
actual pullback of genuinely spatially compact model coefficients. -/
theorem ActualCompactSpatialMoserLiftRaw
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
    [T2Space M] [CompactSpace M] [Nonempty M]
    (a : ℝ→Form F M 1) (ha : Form.IsSmoothFamily a (Icc (0:ℝ) 1)) :
    ∃ (n : ℕ) (e : M→EuclideanSpace ℝ (Fin n)) (C : Set (EuclideanSpace ℝ (Fin n)))
      (L : ℝ×EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ]ℝ),
      ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ e ∧ IsClosedEmbedding e ∧
      IsCompact C ∧ ContDiffOn ℝ ∞ L ((Icc (0:ℝ) 1)×ˢuniv) ∧
      (∀t x,x∉C→L (t,x)=0) ∧
      ∀ t∈Icc (0:ℝ) 1,manifoldPullback (F:=F) e (fun x=>L (t,x))=a t :=
  exists_actual_compact_spatial_model_lift a ha

#print axioms ActualCompactSpatialMoserLiftRaw
