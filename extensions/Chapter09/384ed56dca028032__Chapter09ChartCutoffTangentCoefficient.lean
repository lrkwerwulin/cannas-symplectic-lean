import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ChartCutoffTangentCoefficient
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual weighted tangent coordinate, extended by zero off the chart.
Its smoothness is derived from the true cutoff support, not supplied. -/
def coefficient (c : M) (ρ : M→ℝ) (u : TangentBundle I M) : E :=
  if u.proj∈(chartAt E c).source then
    ρ u.proj • ((trivializationAt E (TangentSpace I) c) u).2 else 0

def fiberOperator (c : M) (ρ : M→ℝ) (p : M) : E→L[ℝ]E :=
  if p∈(chartAt E c).source then
    ρ p • (show E→L[ℝ]E from
      (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p) else 0

theorem coefficient_zero_of_weight_zero (c : M) (ρ : M→ℝ)
    (u : TangentBundle I M) (hz : ρ u.proj=0) : coefficient c ρ u=0 := by
  by_cases hp : u.proj∈(chartAt E c).source
  · simp only [coefficient,if_pos hp,hz,zero_smul]
  · simp only [coefficient,if_neg hp]

theorem coefficient_fiber (c : M) (ρ : M→ℝ) (p : M) (v : E) :
    coefficient c ρ (⟨p,v⟩ : TangentBundle I M)=fiberOperator c ρ p v := by
  by_cases hp : p∈(chartAt E c).source
  · have hb : p∈(trivializationAt E (TangentSpace I) c).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hp
    simp only [coefficient,fiberOperator,if_pos hp,smul_apply]
    exact congrArg (fun z : E=>ρ p • z)
      ((Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt E (TangentSpace I) c) hb v).symm)
  · simp only [coefficient,fiberOperator,if_neg hp,zero_apply]

theorem coefficient_at_zero (c : M) (ρ : M→ℝ) (p : M) :
    coefficient c ρ (⟨p,0⟩ : TangentBundle I M)=0 := by
  rw [coefficient_fiber,map_zero]

/-- The actual fiber dependence is linear, so the derivative at the
zero vector is computed with no geometric derivative hypothesis. -/
theorem coefficient_fiber_hasFDerivAt (c : M) (ρ : M→ℝ) (p : M) :
    HasFDerivAt (fun v : E=>coefficient c ρ (⟨p,v⟩ : TangentBundle I M))
      (fiberOperator c ρ p) 0 := by
  have heq : (fun v : E=>coefficient c ρ (⟨p,v⟩ : TangentBundle I M))=fiberOperator c ρ p :=
    funext (coefficient_fiber c ρ p)
  rw [heq]
  exact (fiberOperator c ρ p).hasFDerivAt

/-- A cutoff subordinate to the genuine chart gives a genuinely global
smooth tangent-coordinate coefficient, including across chart boundary. -/
theorem coefficient_smooth (c : M) (ρ : M→ℝ)
    (hρ : ContMDiff I IR ∞ ρ) (hs : tsupport ρ⊆(chartAt E c).source) :
    ContMDiff ((I).tangent) I ∞ (coefficient (E := E) c ρ) := by
  intro u
  let e := trivializationAt E (TangentSpace I) c
  by_cases hp : u.proj∈(chartAt E c).source
  · have hu : u∈e.source := by
      simpa only [e,Bundle.Trivialization.mem_source,TangentBundle.trivializationAt_baseSet] using hp
    have he : ContMDiffAt ((I).tangent) ((I).prod I) ∞ e u :=
      e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hu)
    have hf : ContMDiffAt ((I).tangent) I ∞ (fun v : TangentBundle I M=>
        ρ v.proj • (e v).2) u :=
      (hρ.contMDiffAt.comp u (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I)).contMDiffAt).smul he.snd
    have hn : ∀ᶠ v : TangentBundle I M in 𝓝 u,v.proj∈(chartAt E c).source :=
      (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I)).continuous.continuousAt
        ((chartAt E c).open_source.mem_nhds hp)
    exact hf.congr_of_eventuallyEq (hn.mono (fun v hv=>by simp only [coefficient,if_pos hv]; rfl))
  · have hn : u.proj∉tsupport ρ := fun h=>hp (hs h)
    have hv : ∀ᶠ v : TangentBundle I M in 𝓝 u,v.proj∉tsupport ρ :=
      (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I)).continuous.continuousAt
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hn)
    have heq : coefficient c ρ =ᶠ[𝓝 u] (fun _=>0) := hv.mono (fun v hv=>by
      apply coefficient_zero_of_weight_zero c ρ v
      by_contra h
      exact hv (subset_closure h))
    exact contMDiffAt_const.congr_of_eventuallyEq heq

#print axioms coefficient_fiber
#print axioms coefficient_at_zero
#print axioms coefficient_fiber_hasFDerivAt
#print axioms coefficient_smooth
end CannasHarness.Smooth.Ch09ChartCutoffTangentCoefficient
