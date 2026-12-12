import CannasHarness.Chapter05AllDimensionalVolumeRecurrence

/-! Independent audit with raw tangent tensors and the literal
coordinate integrand. No supplied atlas density, invariant measure,
or chart compatibility is among the inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section
open Set Filter Function Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch05VolumeRecurrence.RAW
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ X]
  [SecondCountableTopology X]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "IX" => 𝓘(ℝ,V)

theorem raw_all_dimensions_volume_recurrence
    (α : Form V X n) (hα : Form.IsSmooth α) (hnz : ∀ p,α p≠0)
    (f : X ≃ₘ⟮IX,IX⟯ X) (hPres : Form.pullback f α=α) :
    let W : NativeVolumeDensity n X := nativeDensityOfSmoothTopForm α hα hnz
    let μ := nativeVolumeMeasure W
    (∀ (p : X) (S : Set X), MeasurableSet S → S⊆(chartAt V p).source →
      μ S = ∫⁻ y in (chartAt V p) '' S,
        ENNReal.ofReal |α ((chartAt V p).symm y)
          (fun i => mfderiv IX IX (chartAt V p).symm y (EuclideanSpace.basisFun (Fin n) ℝ i))| ∂volume) ∧
    (∀ ν : Measure X, HasNativeChartVolume W ν → ν=μ) ∧
    (∀ O : Set X, IsOpen O → O.Nonempty → 0<μ O) ∧
    MeasurePreserving f μ μ ∧
    (μ univ<⊤ → ∀ (p : X) (U : Set X), U∈𝓝 p →
      ∃ q∈U,∃ N : ℕ,0<N ∧ (f : X→X)^[N] q∈U) := by
  let W : NativeVolumeDensity n X := nativeDensityOfSmoothTopForm α hα hnz
  let hV := preservesVolumeDensity_of_signed W (f : X→X) hPres
  refine ⟨fun p S hS hC=>?_,?_,?_,native_volume_measure_preserving W f hV,?_⟩
  · exact nativeVolumeMeasure_chart_formula W p S hS hC
  · intro ν hν
    exact measure_unique_by_native_volume_charts W hν (nativeVolumeMeasure_compatible W)
  · intro O hO hOn
    exact nativeVolumeMeasure_pos_open W hO hOn
  · intro hF p U hU
    exact native_finite_signed_volume_neighborhood_recurrence W f hPres hF p U hU

theorem raw_absolute_density_recurrence
    (α : Form V X n) (hα : Form.IsSmooth α) (hnz : ∀ p,α p≠0)
    (f : X ≃ₘ⟮IX,IX⟯ X)
    (hPres : ∀ x (v : Fin n→TangentSpace IX x),
      |α (f x) (fun i=>mfderiv IX IX f x (v i))|=|α x v|)
    (p : X) (U : Set X) (hU : U∈𝓝 p) :
    let W : NativeVolumeDensity n X := nativeDensityOfSmoothTopForm α hα hnz
    nativeVolumeMeasure W univ<⊤ →
      ∃ q∈U,∃ N : ℕ,0<N ∧ (f : X→X)^[N] q∈U := by
  intro W hF
  exact native_finite_volume_neighborhood_recurrence W f hPres hF p U hU

/-- Density on actual ordered tangent frames; only its local nonzero
alternating representatives are supplied. This includes nonorientable
manifolds and does not require a smooth signed representative. -/
theorem raw_unoriented_volume_density_recurrence
    (ρ : (x : X) → (Fin n→TangentSpace IX x) → ℝ)
    (hRep : ∀ x, ∃ α : TangentSpace IX x [⋀^Fin n]→L[ℝ] ℝ,
      α≠0 ∧ ∀ v,ρ x v=|α v|)
    (hLocal : ∀ p : X, ContinuousOn
      (fun y : V => ρ ((chartAt V p).symm y)
        (fun i => mfderiv IX IX (chartAt V p).symm y (volumeBasis n i)))
      (chartAt V p).target)
    (f : X ≃ₘ⟮IX,IX⟯ X)
    (hPres : ∀ x (v : Fin n→TangentSpace IX x),
      ρ (f x) (fun i=>mfderiv IX IX f x (v i))=ρ x v) :
    ∃ μ : Measure X,
      (∀ (p : X) (S : Set X), MeasurableSet S → S⊆(chartAt V p).source →
        μ S = ∫⁻ y in (chartAt V p) '' S,
          ENNReal.ofReal (ρ ((chartAt V p).symm y)
            (fun i => mfderiv IX IX (chartAt V p).symm y (volumeBasis n i))) ∂volume) ∧
      MeasurePreserving f μ μ ∧
      (μ univ<⊤ → ∀ (p : X) (U : Set X), U∈𝓝 p →
        ∃ q∈U,∃ N : ℕ,0<N ∧ (f : X→X)^[N] q∈U) := by
  classical
  choose α hNZ hEq using hRep
  let W : NativeVolumeDensity n X :=
    ⟨α,hNZ,fun p => (hLocal p).congr (fun y _ => (hEq ((chartAt V p).symm y) _).symm)⟩
  let μ := nativeVolumeMeasure W
  have hV : PreservesVolumeDensity W f := by
    intro x v
    change |α (f x) (fun i=>mfderiv IX IX f x (v i))|=|α x v|
    rw [← hEq (f x),← hEq x]
    exact hPres x v
  refine ⟨μ,?_,native_volume_measure_preserving W f hV,?_⟩
  · intro p S hS hC
    rw [nativeVolumeMeasure_chart_formula W p S hS hC]
    apply setLIntegral_congr_fun (native_volume_chart_image_measurable p hS hC)
    intro y _
    exact congrArg ENNReal.ofReal (hEq ((chartAt V p).symm y) _).symm
  · intro hF p U hU
    exact native_finite_volume_neighborhood_recurrence W f hV hF p U hU

#print axioms raw_all_dimensions_volume_recurrence
#print axioms raw_absolute_density_recurrence
#print axioms raw_unoriented_volume_density_recurrence
end CannasHarness.Smooth.Ch05VolumeRecurrence.RAW
