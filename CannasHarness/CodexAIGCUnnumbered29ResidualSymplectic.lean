import CannasHarness.CodexAIGCUnnumbered29ResidualSmooth
import CannasHarness.CodexAIGCUnnumbered29GlobalForm

/-!
# The residual Delzant action preserves the actual global symplectic form

Cannas da Silva §29.1. For a fixed residual torus point, in every
actual vertex chart the action is a unit diagonal real-linear map.
Its standard coordinate form invariance transports to the global tensor.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open Filter Topology Set ChartedSpace CannasHarness.Smooth
open scoped ContDiff Manifold BigOperators

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- The literal fixed circle rotation is a real continuous linear map. -/
def ch29UnitDiagonal (a : Fin n → Circle) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.mul ℝ ℂ) (a i : ℂ)).comp (ContinuousLinearMap.proj i)

theorem ch29UnitDiagonal_preserves_stdForm (a : Fin n → Circle) :
    (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap (ch29UnitDiagonal a) =
      delzantCoordinateStdForm (Fin n) := by
  ext w
  change delzantCoordinateStdForm (Fin n) (fun j ↦ ch29UnitDiagonal a (w j)) =
    delzantCoordinateStdForm (Fin n) w
  rw [delzantCoordinateStdForm_apply_hermitian, delzantCoordinateStdForm_apply_hermitian]
  apply Finset.sum_congr rfl
  intro i _
  change (star ((a i : ℂ) * w 0 i) * ((a i : ℂ) * w 1 i)).im =
    (star (w 0 i) * w 1 i).im
  have hunit : star (a i : ℂ) * (a i : ℂ) = 1 := by
    have hc : ((a i)⁻¹ : ℂ) = star (a i : ℂ) := Circle.coe_inv_eq_conj (a i)
    rw [← hc]
    change ((a i)⁻¹ : ℂ) * (a i : ℂ) = 1
    exact congrArg (fun z : Circle ↦ (z : ℂ)) (inv_mul_cancel (a i))
  rw [star_mul]
  have he : star (w 0 i) * star (a i : ℂ) * ((a i : ℂ) * w 1 i) =
      star (w 0 i) * w 1 i := by
    calc
      _ = (star (a i : ℂ) * (a i : ℂ)) * (star (w 0 i) * w 1 i) := by ring
      _ = _ := by rw [hunit, one_mul]
  exact congrArg Complex.im he

/-- Recover the global tensor as pullback by any fixed forward vertex chart
on its entire source (not only at its chosen center). -/
theorem ch29VertexGlobalForm_eq_forwardChart
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (c : Ch29VertexChartData v bounds) (p : ch29KernelOrbitQuotient v bounds)
    (hp : p ∈ (ch29VertexPartialHomeomorph c).source) :
    letI := ch29VertexChartedSpace hD hF
    ch29VertexGlobalForm hD hF p =
      (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ,Fin n → ℂ) 𝓘(ℝ,Fin n → ℂ) (ch29VertexPartialHomeomorph c) p) := by
  letI := ch29VertexChartedSpace hD hF
  let _ := ch29VertexIsManifold hD hF
  let E := Fin n → ℂ
  let I := 𝓘(ℝ,E)
  let M := ch29KernelOrbitQuotient v bounds
  let C := ch29VertexPartialHomeomorph c
  have hma : C ∈ atlas E M := ⟨c,rfl⟩
  have hM : C ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas (I := I) hma
  have hz : C p ∈ C.target := C.map_source hp
  have hC : ContMDiffAt I I ∞ C p := contMDiffAt_of_mem_maximalAtlas hM hp
  have hCi : ContMDiffAt I I ∞ C.symm (C p) := contMDiffAt_symm_of_mem_maximalAtlas hM hz
  have h := ch29VertexGlobalForm_inAtlas hD hF c (C p) hz
  change (ch29VertexGlobalForm hD hF (C.symm (C p))).compContinuousLinearMap
    (mfderiv I I C.symm (C p)) = delzantCoordinateStdForm (Fin n) at h
  have hr : C.symm ∘ C =ᶠ[𝓝 p] id :=
    Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hp) (fun _ ↦ C.left_inv)
  have he := hr.mfderiv_eq (I := I) (I' := I)
  change (mfderiv I I (C.symm ∘ C) p : E →L[ℝ] E) =
    (mfderiv I I id p : E →L[ℝ] E) at he
  have hc := mfderiv_comp p (hCi.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  have hround : (mfderiv I I C.symm (C p)).comp (mfderiv I I C p) =
      ContinuousLinearMap.id ℝ E :=
    hc.symm.trans (he.trans (mfderiv_id (I := I)))
  have hnorm := congrArg (fun (η : E [⋀^Fin 2]→L[ℝ] ℝ) ↦
    η.compContinuousLinearMap (mfderiv I I C p)) h
  refine Eq.trans ?_ hnorm
  ext u
  change ch29VertexGlobalForm hD hF p u = ch29VertexGlobalForm hD hF (C.symm (C p))
    (fun i ↦ mfderiv I I C.symm (C p) (mfderiv I I C p (u i)))
  have hv : (fun i ↦ mfderiv I I C.symm (C p) (mfderiv I I C p (u i))) = u :=
    funext fun i ↦ congrArg (fun L : E →L[ℝ] E ↦ L (u i)) hround
  exact (congrArg₂ (fun z : M ↦ fun w : Fin 2 → E ↦ ch29VertexGlobalForm hD hF z w)
    (C.left_inv hp) hv).symm

/-- Pullback by any actual residual group element fixes the globally
assembled quotient form. -/
theorem ch29ResidualOnClasses_preserves_globalForm
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (ht : Function.Surjective (torusProjection v)) (t : Fin n → Circle) :
    letI := ch29VertexChartedSpace hD hF
    Form.pullback (ch29ResidualOnClasses v bounds ht t) (ch29VertexGlobalForm hD hF) =
      ch29VertexGlobalForm hD hF := by
  letI := ch29TorusChartedSpace n
  letI := ch29VertexChartedSpace hD hF
  let _ := ch29VertexIsManifold hD hF
  let E := Fin n → ℂ
  let M := ch29KernelOrbitQuotient v bounds
  let I := 𝓘(ℝ,E)
  let J := 𝓘(ℝ,ch29TorusModel n)
  let A := ch29ResidualOnClasses v bounds ht t
  have hA : ContMDiff I I ∞ A := by
    have hh : ContMDiff I (J.prod I) ∞ (fun p : M ↦ (t,p)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (ch29ResidualOnClasses_jointlySmooth hD hF ht).comp hh
  funext p
  have hm : chartAt E p ∈ atlas E M := chart_mem_atlas E p
  obtain ⟨c,hc⟩ := hm
  let C := ch29VertexPartialHomeomorph c
  let L := ch29UnitDiagonal (ch29ResidualChartCharacter c.basis t)
  have hp : p ∈ C.source := by
    change p ∈ (ch29VertexPartialHomeomorph c).source
    rw [hc]
    exact mem_chart_source E p
  have hApatch : A p ∈ C.source := (ch29ResidualPartialChart_apply c ht t p hp).1
  have hG : C ∘ A =ᶠ[𝓝 p] L ∘ C :=
    Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hp) fun z hz ↦
      (ch29ResidualPartialChart_apply c ht t z hz).2
  have hma : C ∈ atlas E M := ⟨c,rfl⟩
  have hM : C ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.subset_maximalAtlas (I := I) hma
  have hc₁ : ContMDiffAt I I ∞ C p := contMDiffAt_of_mem_maximalAtlas hM hp
  have hc₂ : ContMDiffAt I I ∞ C (A p) := contMDiffAt_of_mem_maximalAtlas hM hApatch
  have h₁ := mfderiv_comp p (hc₂.mdifferentiableAt (by simp))
    ((hA p).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp p L.differentiableAt.mdifferentiableAt
    (hc₁.mdifferentiableAt (by simp))
  have hf : (mfderiv I I L (C p) : E →L[ℝ] E) = L := by
    rw [mfderiv_eq_fderiv, L.fderiv] <;> rfl
  have h₂' : (mfderiv I I (L ∘ C) p : E →L[ℝ] E) = L.comp (mfderiv I I C p) :=
    h₂.trans (congrArg (fun K : E →L[ℝ] E ↦ K.comp (mfderiv I I C p)) hf)
  have he := hG.mfderiv_eq (I := I) (I' := I)
  change (mfderiv I I (C ∘ A) p : E →L[ℝ] E) =
    (mfderiv I I (L ∘ C) p : E →L[ℝ] E) at he
  have hchain : (mfderiv I I C (A p)).comp (mfderiv I I A p) =
      L.comp (mfderiv I I C p) := h₁.symm.trans (he.trans h₂')
  have hsrc := ch29VertexGlobalForm_eq_forwardChart hD hF c p hp
  have htgt := ch29VertexGlobalForm_eq_forwardChart hD hF c (A p) hApatch
  change (ch29VertexGlobalForm hD hF (A p)).compContinuousLinearMap (mfderiv I I A p) =
    ch29VertexGlobalForm hD hF p
  rw [htgt, hsrc]
  calc
    _ = (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
        ((mfderiv I I C (A p)).comp (mfderiv I I A p)) := by ext w; rfl
    _ = (delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
        (L.comp (mfderiv I I C p)) := by rw [hchain]
    _ = _ := by
      have hw := ch29UnitDiagonal_preserves_stdForm (ch29ResidualChartCharacter c.basis t)
      exact (congrArg (fun (η : E [⋀^Fin 2]→L[ℝ] ℝ) ↦
        η.compContinuousLinearMap (mfderiv I I C p)) hw)

/-- The actual residual action is symplectic in the project's bundled API. -/
theorem ch29ResidualSmoothAction_isSymplectic
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (ht : Function.Surjective (torusProjection v)) :
    letI := ch29TorusChartedSpace n
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexIsManifold hD hF
    (ch29ResidualSmoothAction hD hF ht).IsSymplectic (ch29VertexSymplecticForm hD hF) := by
  intro t
  exact ch29ResidualOnClasses_preserves_globalForm hD hF ht t

#print axioms ch29UnitDiagonal_preserves_stdForm
#print axioms ch29VertexGlobalForm_eq_forwardChart
#print axioms ch29ResidualOnClasses_preserves_globalForm
#print axioms ch29ResidualSmoothAction_isSymplectic

end CannasHarness.Delzant
