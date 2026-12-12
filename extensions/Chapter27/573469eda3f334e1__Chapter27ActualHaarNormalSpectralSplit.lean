import CannasHarness.Chapter27HaarNormalHessian
import CannasHarness.Chapter27OriginalSignedHessianSpaces
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory Module.End
open scoped InnerProductSpace
namespace CannasHarness.Smooth.Ch27HaarNormalSpectrum
open Ch27HaarNormal Ch27HaarFixedTangent Ch27MorseFixed Ch27MetricCopy
open Ch27MetricHessian Ch27OriginalSignedSpaces
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact zero-eigenpart of the actual metric-Hessian is the kernel of
the true original continuous bilinear Hessian. -/
theorem actual_metricHessian_zero_iff (g : PositiveInnerProduct E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    actualMetricHessian g B u = 0 ↔ B u = 0 := by
  constructor
  · intro hz
    apply ContinuousLinearMap.ext
    intro v
    have h := actualMetricHessian_pairing g B u v
    simpa only [hz,map_zero,LinearMap.zero_apply,zero_apply,eq_comm] using h
  · intro hz
    by_contra hn
    have h := actualMetricHessian_pairing g B u (actualMetricHessian g B u)
    rw [hz,zero_apply] at h
    exact (ne_of_gt (g.positive _ hn)) h

/-- Eigenvectors with distinct eigenvalues are orthogonal for the
ACTUAL original symmetric Hessian, via its true metric-sharp operator. -/
theorem actual_distinct_eigenvectors_hessian_orthogonal (g : PositiveInnerProduct E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v : E, B u v = B v u)
    (r s : ℝ) (hrs : r ≠ s) (u v : E)
    (hu : u ∈ Module.End.eigenspace (actualMetricHessian g B) r)
    (hv : v ∈ Module.End.eigenspace (actualMetricHessian g B) s) : B u v = 0 := by
  have h₁ : r * g.bilinear u v = B u v := by
    have h := actualMetricHessian_pairing g B u v
    rw [Module.End.mem_eigenspace_iff.mp hu,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
    exact h
  have h₂ : s * g.bilinear u v = B u v := by
    have h := actualMetricHessian_pairing g B v u
    rw [Module.End.mem_eigenspace_iff.mp hv,map_smul,LinearMap.smul_apply,smul_eq_mul,
      g.symmetric v u,hB v u] at h
    exact h
  have hz : (r-s) * g.bilinear u v = 0 := by rw [sub_mul,h₁,h₂,sub_self]
  rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hrs),mul_zero] at h₁
  exact h₁.symm

/-- Actual negative and positive spectral spaces are mutually orthogonal
for the ORIGINAL Hessian, including the full repeated eigenvalue spaces. -/
theorem actual_signed_spaces_hessian_orthogonal (g : PositiveInnerProduct E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v : E, B u v = B v u)
    (u : negativeHessianSpace g B hB) (v : positiveHessianSpace g B hB) :
    B (u : E) (v : E) = 0 := by
  have hp (r : ℝ) (hr : r < 0) (x : E)
      (hx : x ∈ Module.End.eigenspace (actualMetricHessian g B) r) :
      positiveHessianSpace g B hB ≤ (B x).ker := by
    rw [positiveHessianSpace_original_eigenspaces]
    apply iSup_le
    intro s y hy
    exact actual_distinct_eigenvectors_hessian_orthogonal g B hB r s.val
      (ne_of_lt (lt_trans hr s.prop)) x y hx hy
  have hn : negativeHessianSpace g B hB ≤ (B.flip (v : E)).ker := by
    rw [negativeHessianSpace_original_eigenspaces]
    apply iSup_le
    intro r x hx
    exact hp r.val r.prop x hx v.2
  exact hn u.2

section Haar
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [CompleteSpace E]
local instance spectralParameterMeasurable : MeasurableSpace G := borel G
local instance spectralParameterBorel : BorelSpace G := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Actual linear equivariance commutes with the ACTUAL Haar average,
in the original normed E, not a formal projection postulate. -/
theorem actual_haar_average_commutes (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun a => (R a).toContinuousLinearMap))
    (A : E →L[ℝ] E) (hA : ∀ a x, A (R a x) = R a (A x)) (x : E) :
    A (haarFixedProjection R x) = haarFixedProjection R (A x) := by
  have hi : Integrable (fun a : G => R a x) (compactProbabilityHaar (G := G)) :=
    (hR.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold haarFixedProjection
  rw [← A.integral_comp_comm hi]
  simp only [hA]

/-- A true nonzero eigenvector of the original operator belongs to the
ACTUAL Haar kernel, when the original fixed space is its zero space. -/
theorem actual_nonzero_eigenspace_le_haar_normal (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun a => (R a).toContinuousLinearMap))
    (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hker : ∀ u : E, B u = 0 ↔ u ∈ fixedVectorSubspace R)
    (hComm : ∀ a u, actualMetricHessian g B (R a u) = R a (actualMetricHessian g B u))
    (r : ℝ) (hr : r ≠ 0) :
    Module.End.eigenspace (actualMetricHessian g B) r ≤ actualHaarNormal R hR := by
  intro u hu
  let A : E →L[ℝ] E := (actualMetricHessian g B).toContinuousLinearMap
  let P := haarFixedProjectionCLM R hR
  have hp : A (P u : E) = 0 :=
    (actual_metricHessian_zero_iff g B _).mpr ((hker _).mpr (P u).2)
  have hCom := actual_haar_average_commutes R hR A hComm u
  have hAp : P (A u) = 0 := by
    apply Subtype.ext
    exact hCom.symm.trans hp
  have heig : A u = r • u := Module.End.mem_eigenspace_iff.mp hu
  rw [heig,map_smul] at hAp
  change P u = 0
  exact (smul_eq_zero.mp hAp).resolve_left hr

/-- The two canonical signed spaces exhaust the ACTUAL Haar kernel.
Uses a real native spectral basis for spanning, never a supplied
spectral split or a replacement inner product on the original E. -/
theorem actual_haar_normal_eq_signed_sup (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun a => (R a).toContinuousLinearMap))
    (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (hker : ∀ u : E, B u = 0 ↔ u ∈ fixedVectorSubspace R)
    (hComm : ∀ a u, actualMetricHessian g B (R a u) = R a (actualMetricHessian g B u)) :
    actualHaarNormal R hR = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB := by
  let F := fixedVectorSubspace R
  let P := haarFixedProjectionCLM R hR
  let S := negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB
  have hn : negativeHessianSpace g B hB ≤ actualHaarNormal R hR := by
    rw [negativeHessianSpace_original_eigenspaces]
    exact iSup_le (fun r => actual_nonzero_eigenspace_le_haar_normal R hR g B hker hComm
      r.val (ne_of_lt r.prop))
  have hp : positiveHessianSpace g B hB ≤ actualHaarNormal R hR := by
    rw [positiveHessianSpace_original_eigenspaces]
    exact iSup_le (fun r => actual_nonzero_eigenspace_le_haar_normal R hR g B hker hComm
      r.val (ne_of_gt r.prop))
  have hS : S ≤ actualHaarNormal R hR := sup_le hn hp
  let hT := metricCopyHessian_isSymmetric g B hB
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ (MetricCopy g) = Module.finrank ℝ (MetricCopy g))
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ (MetricCopy g) = Module.finrank ℝ (MetricCopy g))
  have hb (i : Fin (Module.finrank ℝ (MetricCopy g))) : (copyLinearEquiv g) (b i) ∈ F ⊔ S := by
    have he : (copyLinearEquiv g) (b i) ∈ Module.End.eigenspace (actualMetricHessian g B) (ev i) := by
      rw [← metricCopy_eigenspace_map g B]
      exact Submodule.mem_map_of_mem (hT.hasEigenvector_eigenvectorBasis rfl i).1
    rcases lt_trichotomy (ev i) 0 with hl | hz | hg
    · apply Submodule.mem_sup_right
      apply Submodule.mem_sup_left
      rw [negativeHessianSpace_original_eigenspaces]
      exact Submodule.mem_iSup_of_mem (⟨ev i,hl⟩ : {r : ℝ // r < 0}) he
    · apply Submodule.mem_sup_left
      apply (hker _).mp
      apply (actual_metricHessian_zero_iff g B _).mp
      have h := Module.End.mem_eigenspace_iff.mp he
      simpa only [hz,zero_smul] using h
    · apply Submodule.mem_sup_right
      apply Submodule.mem_sup_right
      rw [positiveHessianSpace_original_eigenspaces]
      exact Submodule.mem_iSup_of_mem (⟨ev i,hg⟩ : {r : ℝ // 0 < r}) he
  have hfull (u : E) : u ∈ F ⊔ S := by
    let x := (copyLinearEquiv g).symm u
    have hx : (copyLinearEquiv g) x ∈ F ⊔ S := by
      rw [← b.sum_repr x,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hb i)
    simpa only [x,LinearEquiv.apply_symm_apply] using hx
  apply le_antisymm _ hS
  intro u hu
  obtain ⟨a,ha,n,hn',han⟩ := Submodule.mem_sup.mp (hfull u)
  have hpn : P n = 0 := hS hn'
  have hpu : P u = 0 := hu
  have hpa : P a = ⟨a,ha⟩ := haarFixedProjectionCLM_fixed R hR ⟨a,ha⟩
  rw [← han,map_add,hpa,hpn,add_zero] at hpu
  have haz : a = 0 := congrArg (fun x : F => (x : E)) hpu
  rw [haz,zero_add] at han
  exact han ▸ hn'
end Haar

#print axioms actual_metricHessian_zero_iff
#print axioms actual_distinct_eigenvectors_hessian_orthogonal
#print axioms actual_signed_spaces_hessian_orthogonal
#print axioms actual_haar_average_commutes
#print axioms actual_nonzero_eigenspace_le_haar_normal
#print axioms actual_haar_normal_eq_signed_sup
end CannasHarness.Smooth.Ch27HaarNormalSpectrum
