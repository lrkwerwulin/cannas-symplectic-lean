import CannasHarness.Chapter27ActualRealMomentCriticalChart
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualRealClosureCritical
open Ch27ClosedLiftLattice Ch27ActualClosureTorus Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Critical locus of the true native scalar function, with inherited topology. -/
def originalScalarCriticalLocus (f : M → ℝ) : Set M :=
  {p | mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p=0}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual linear local models of the ORIGINAL critical locus force
the original function to be locally constant on its actual critical
subspace. Use ordinary real mean value on the genuine normed subspace
ball (not an ambient non-unique derivative within a thin set). -/
theorem actual_linear_critical_locus_models_force_local_constancy
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hLocal : ∀ p∈originalScalarCriticalLocus (E := E) f,
      ∃ (F : Submodule ℝ E) (c : OpenPartialHomeomorph M E),
        p∈c.source ∧ c p=0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target ∧
        ∀ q∈c.source, q∈originalScalarCriticalLocus (E := E) f ↔ c q∈F) :
    IsLocallyConstant (fun q : originalScalarCriticalLocus (E := E) f => f (q : M)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨F,c,hpc,hc0,hcI,hCrit⟩ := hLocal (p : M) p.2
  have h0 : (0 : E)∈c.target := hc0 ▸ c.map_source hpc
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds h0)
  let i : F →L[ℝ] E := F.subtypeL
  let U := ball (0 : F) r
  let g : F → ℝ := fun y => f (c.symm (i y))
  have hG (y : F) (hy : y∈U) : HasFDerivAt g (0 : F →L[ℝ] ℝ) y := by
    have hyE : i y∈c.target := by
      apply hBall
      change dist ((y : E)) 0<r
      exact hy
    have hq : c.symm (i y)∈c.source := c.map_target hyE
    have hF : c (c.symm (i y))∈F := by
      rw [c.right_inv hyE]
      exact y.property
    have hD : c.symm (i y)∈originalScalarCriticalLocus (E := E) f :=
      (hCrit _ hq).mpr hF
    have hci : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (i y) :=
      (hcI.contMDiffAt (c.open_target.mem_nhds hyE)).mdifferentiableAt (by simp)
    let df : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (c.symm (i y))
    let dc : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (i y)
    have hdf : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (c.symm (i y)) df :=
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt
    have hdc : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (i y) dc := hci.hasMFDerivAt
    have hg : HasFDerivAt g (df.comp (dc.comp i)) y :=
      (hdf.comp y (hdc.comp y i.hasFDerivAt.hasMFDerivAt)).hasFDerivAt
    have hdf0 : df=0 := hD
    rwa [hdf0,ContinuousLinearMap.zero_comp] at hg
  have hgConst (y : F) (hy : y∈U) : g y=g 0 :=
    (convex_ball (0 : F) r).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hG z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hG z hz).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hz))
      hy (mem_ball_self hr)
  let V := c.source ∩ c ⁻¹' ball (0 : E) r
  have hV : IsOpen V := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
  have hpV : (p : M)∈V := ⟨hpc,by change c p∈ball (0 : E) r; rw [hc0]; exact mem_ball_self hr⟩
  refine ⟨Subtype.val ⁻¹' V,hV.preimage continuous_subtype_val,hpV,?_⟩
  intro q hq
  have hqc : (q : M)∈c.source := hq.1
  have hqF : c q∈F := (hCrit (q : M) hqc).mp q.2
  let y : F := ⟨c q,hqF⟩
  have hy : y∈U := hq.2
  have hEq := hgConst y hy
  change f (c.symm (c q))=f (c.symm 0) at hEq
  have hp0 : c.symm 0=p := hc0 ▸ c.left_inv hpc
  simpa only [c.left_inv hqc,hp0] using hEq

variable {I : Type*} [Fintype I] [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]

/-- Locally constant actual critical heights for EVERY original real
component, including irrational ones. No quadratic normal-form or
global constant-value witness is taken as input. -/
theorem actual_original_real_moment_critical_height_locallyConstant :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ X : CircleProductModel I,
        IsLocallyConstant (fun q : originalScalarCriticalLocus (E := E) (fun p => μ p X) =>
          μ (q : M) X) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X
  apply actual_linear_critical_locus_models_force_local_constancy
    (fun p => μ p X) (hμ.smooth.clm_apply contMDiff_const)
  intro p hp
  obtain ⟨F,c,hpc,hc0,_hc,hci,hEq⟩ :=
    actual_original_real_critical_locus_has_open_linear_model ψ w μ hμ X p hp
  exact ⟨F,c,hpc,hc0,hci,hEq⟩

/-- On the compact original manifold the actual set of critical
values of the original arbitrary real component is finite. The
critical locus is truly closed by its actual compact group fixation
identity, not supplied as a finite critical set. -/
theorem actual_original_real_moment_critical_values_finite [CompactSpace M] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ X : CircleProductModel I,
        ((fun p => μ p X) '' originalScalarCriticalLocus (E := E) (fun p => μ p X)).Finite := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ X
  let f : M → ℝ := fun p => μ p X
  let C := originalScalarCriticalLocus (E := E) f
  obtain ⟨_x,n,k,_Y,_hx,_hR,_hY,_hEval,hCrit,_hM⟩ :=
    actual_original_real_moment_critical_iff_parameter_torus_fixed ψ w μ hμ X
  let A : I → Fin n → ℤ := fun i j => k j i
  have hCeq : C = ⋂ a : Fin n → Circle, {q | ψ.action (integerTorusHom A a) q=q} := by
    ext q
    rw [mem_iInter]
    exact hCrit q
  have hC : IsClosed C := by
    rw [hCeq]
    apply isClosed_iInter
    intro a
    exact isClosed_eq (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous continuous_id
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have hLoc : IsLocallyConstant (fun q : C => f (q : M)) :=
    actual_original_real_moment_critical_height_locallyConstant ψ w μ hμ X
  have he : f '' C=range (fun q : C => f (q : M)) := by
    ext a
    constructor
    · rintro ⟨q,hq,he⟩; exact ⟨⟨q,hq⟩,he⟩
    · rintro ⟨q,he⟩; exact ⟨q,q.property,he⟩
  change (f '' C).Finite
  rw [he]
  exact hLoc.range_finite

#print axioms actual_linear_critical_locus_models_force_local_constancy
#print axioms actual_original_real_moment_critical_height_locallyConstant
#print axioms actual_original_real_moment_critical_values_finite
end CannasHarness.Smooth.Ch27ActualRealClosureCritical
