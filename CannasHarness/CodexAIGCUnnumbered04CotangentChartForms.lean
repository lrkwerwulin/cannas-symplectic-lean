import CannasHarness.CodexAIGCCotangent
import CannasHarness.CodexAIGCUnnumbered04MixedHessianOmega
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The actual cotangent forms in the induced bundle chart

Cannas da Silva §§2.2–2.4 and §4.2 (printed p. 23, PDF p. 31,
cannas-lsg-2006:p000031:b015–b018). The actual tautological form has
the standard coefficient on the whole target of its cotangent chart.
At the chart center the actual canonical form is the constant
coordinate canonical form transported by the chart derivative.
-/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth

open scoped ContDiff Manifold
open Filter Topology Bundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem cotangent_isManifold :
    IsManifold 𝓘(ℝ, CotangentModel E) ∞ (CotangentBundle E M) := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ, E)) (F := E →L[ℝ] ℝ) (E := CotangentFiber E M)

private theorem cotangentChart_symm_mdifferentiable_at {V N : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) 1 N]
    {x : N} {y : V} (hy : y ∈ (chartAt V x).target) :
    MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm y := by
  have hyt : y ∈ (extChartAt 𝓘(ℝ, V) x).target := by
    change y ∈ ((chartAt V x).extend 𝓘(ℝ, V)).target
    simpa only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, Set.preimage_id, Set.inter_univ] using hy
  have hh := mdifferentiableWithinAt_extChartAt_symm hyt
  simpa only [extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, mdifferentiableWithinAt_univ, Function.comp_id] using hh

omit [FiniteDimensional ℝ E] in
/-- The actual tautological form has the standard coefficient throughout the induced cotangent chart. -/
theorem tautologicalForm_inCotangentChart (p : CotangentBundle E M)
    {z : CotangentModel E} (hz : z ∈ (chartAt (CotangentModel E) p).target) :
    Form.inChart (tautologicalForm (E := E) (M := M)) p z =
      generatingCoordinateTheta E z := by
  let _ := cotangent_isManifold (E := E) (M := M)
  let C := chartAt (CotangentModel E) p
  let c := chartAt E p.proj
  let q := C.symm z
  let π' : CotangentBundle E M → M := fun r ↦ r.proj
  let first := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
  have hfst (w : CotangentModel E) (hw : w ∈ C.target) :
      π' (C.symm w) = c.symm w.1 := FiberBundle.chartedSpace_chartAt_symm_fst p w hw
  have heC : C =
      (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) p.proj).toOpenPartialHomeomorph ≫ₕ
      c.prod (OpenPartialHomeomorph.refl (E →L[ℝ] ℝ)) := FiberBundle.chartedSpace_chartAt p
  have hsrc : q.proj ∈ c.source := by
    have h := C.map_target hz
    rw [heC] at h
    exact h.2.1
  have hbase : c q.proj = z.1 := by
    have h : (C q).1 = z.1 := congrArg Prod.fst (C.right_inv hz)
    rw [heC] at h
    exact h
  have hzt : z.1 ∈ c.target := hbase ▸ c.map_source hsrc
  have hdq : MDifferentiableAt 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, CotangentModel E) C.symm z :=
    cotangentChart_symm_mdifferentiable_at hz
  have hdc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.1 :=
    cotangentChart_symm_mdifferentiable_at hzt
  have hdpi : MDifferentiableAt 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) π' q := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_proj (CotangentFiber E M) (n := (∞ : WithTop ℕ∞))).mdifferentiable (by simp) q
  have heq : π' ∘ C.symm =ᶠ[𝓝 z] c.symm ∘ first :=
    Filter.eventuallyEq_of_mem (C.open_target.mem_nhds hz) hfst
  have hcomp :
      (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) π' q).comp
        (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, CotangentModel E) C.symm z) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.1).comp first := by
    have hc := heq.mfderiv_eq (I := 𝓘(ℝ, CotangentModel E)) (I' := 𝓘(ℝ, E))
    change (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) (π' ∘ C.symm) z : CotangentModel E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) (c.symm ∘ first) z : CotangentModel E →L[ℝ] E) at hc
    have hf : MDifferentiableAt 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) first z :=
      first.differentiableAt.mdifferentiableAt
    have hleft := mfderiv_comp z hdpi hdq
    have hright := mfderiv_comp z hdc hf
    have hdf : (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) first z :
        CotangentModel E →L[ℝ] E) = first := by
      rw [mfderiv_eq_fderiv, first.fderiv] <;> rfl
    have hright' :
        (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) (c.symm ∘ first) z :
          CotangentModel E →L[ℝ] E) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.1).comp first :=
      hright.trans (congrArg (fun L : CotangentModel E →L[ℝ] E ↦
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.1).comp L) hdf)
    exact hleft.symm.trans (hc.trans hright')
  have hξ : z.2 = q.snd.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.1) := by
    have h : (C q).2 = z.2 := congrArg Prod.snd (C.right_inv hz)
    rw [heC] at h
    change (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) p.proj q).2 = z.2 at h
    change (ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E))
      ℝ (Bundle.Trivial M ℝ) p.proj q.proj p.proj q.proj q.snd :
      E →L[ℝ] ℝ) = z.2 at h
    unfold ContinuousLinearMap.inCoordinates at h
    change ((Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ q.proj).comp
      (q.snd.comp ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj).symmL ℝ q.proj))
      = z.2 at h
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp] at h
    rw [TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hsrc] at h
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id, mfderivWithin_univ, Function.comp_id,
      Function.id_comp] at h
    change q.snd.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c q.proj)) = z.2 at h
    exact h.symm.trans (congrArg (fun L : E →L[ℝ] E ↦ q.snd.comp L)
      (mfderiv_congr_point (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (f := c.symm) hbase))
  ext w
  change q.snd ((mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) π' q)
      ((mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, CotangentModel E) C.symm z) (w 0))) =
    z.2 (w 0).1
  have hh := congrArg (fun L : CotangentModel E →L[ℝ] E ↦ L (w 0)) hcomp
  change _ = _ at hh
  exact (congrArg q.snd hh).trans (congrArg (fun L : E →L[ℝ] ℝ ↦ L (w 0).1) hξ.symm)

omit [FiniteDimensional ℝ E] in
/-- The actual canonical two-form at a cotangent point, computed in its chosen
cotangent chart, is the constant real model form in that chart's tangent coordinates. -/
theorem canonicalCotangentForm_inOwnChart_atCenter (p : CotangentBundle E M) :
    canonicalCotangentForm p = (generatingCoordinateOmega E).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, CotangentModel E)
        (chartAt (CotangentModel E) p) p) := by
  let C := chartAt (CotangentModel E) p
  have hp : C p ∈ C.target := C.map_source (mem_chart_source _ _)
  have heq := extDerivWithin_congr'
    (fun _ hz ↦ tautologicalForm_inCotangentChart p hz) hp
  have hfull : extDerivWithin (generatingCoordinateTheta E) C.target (C p) =
      extDeriv (generatingCoordinateTheta E) (C p) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (C.open_target.mem_nhds hp)]
  change -(extDerivWithin (Form.inChart (tautologicalForm (E := E) (M := M)) p)
    C.target (C p)).compContinuousLinearMap _ = _
  rw [heq, hfull, generatingCoordinateOmega_eq_neg_extDeriv (C p)]
  rfl

#print axioms tautologicalForm_inCotangentChart
#print axioms canonicalCotangentForm_inOwnChart_atCenter

end CannasHarness.Smooth
