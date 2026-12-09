import CannasHarness.CodexAIGCUnnumbered04CotangentChartOverlap
import CannasHarness.CodexAIGCUnnumbered15ChartNaturality
import Mathlib.Analysis.Normed.Module.HahnBanach

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch02Cotangent

open Ch15ChartNaturality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "V" => CotangentModel E
local notation "T" => CotangentBundle E M

theorem cotangent_manifold : IsManifold 𝓘(ℝ,V) ∞ T := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,E)) (F := E →L[ℝ] ℝ)
    (E := CotangentFiber E M)

theorem tautologicalForm_isSmooth : Form.IsSmooth (tautologicalForm (E := E) (M := M)) := by
  intro p
  exact (generatingCoordinateTheta E).contDiff.contDiffOn.congr
    (fun _ hz ↦ tautologicalForm_inCotangentChart p hz)

theorem canonicalCotangentForm_isSmooth : Form.IsSmooth
    (canonicalCotangentForm (E := E) (M := M)) := by
  intro p
  exact contDiffOn_const.congr (fun _ hz ↦ canonicalCotangentForm_inCotangentChart p hz)

theorem canonicalCotangentForm_isClosed : Form.IsClosed
    (canonicalCotangentForm (E := E) (M := M)) := by
  intro p z hz
  rw [extDerivWithin_congr' (fun _ hy ↦ canonicalCotangentForm_inCotangentChart p hy) hz]
  ext v
  simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem coordinateOmega_nondegenerate (u : V)
    (h : ∀ v : V, generatingCoordinateOmega E ![u,v] = 0) : u = 0 := by
  have hu : u.1 = 0 := by
    by_contra hn
    obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ u.1 (norm_ne_zero_iff.mpr hn)
    have hz : L u.1 = 0 := by simpa [generatingCoordinateOmega_eval] using h (0,L)
    exact (norm_ne_zero_iff.mpr hn) (by simpa [hz] using hL.symm)
  have hv : u.2 = 0 := by
    ext v
    have hv := h (v,0)
    simpa [generatingCoordinateOmega_eval] using hv
  exact Prod.ext hu hv

theorem canonicalCotangentForm_isNondegenerate : Form.IsNondegenerate
    (canonicalCotangentForm (E := E) (M := M)) := by
  letI := cotangent_manifold (E := E) (M := M)
  intro p u hu
  let C := chartAt V p
  let A := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) C p
  have hh : Function.Injective A := by
    have h := chartInverse_forwardDeriv p p (mem_chart_source V p)
    intro v w hvw
    have ha (t : V) :
        mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) C.symm (C p) (A t) = t :=
      congrArg (fun L : V →L[ℝ] V ↦ L t) h
    rw [← ha v, ← ha w, hvw]
  have hAu : A u = 0 := by
    apply coordinateOmega_nondegenerate
    intro v
    have hv := canonicalCotangentForm_inCotangentChart p (C.map_source (mem_chart_source V p))
    have h := congrArg (fun θ : V [⋀^Fin 2]→L[ℝ] ℝ ↦ θ ![A u,v]) hv
    rw [← h]
    change canonicalCotangentForm (C.symm (C p))
      (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) C.symm (C p) (![A u,v] i)) = 0
    have hp := C.left_inv (mem_chart_source V p)
    have hround := chartInverse_forwardDeriv p p (mem_chart_source V p)
    have hA : mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) C.symm (C p) (A u) = u :=
      congrArg (fun L : V →L[ℝ] V ↦ L u) hround
    have hvect : (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) C.symm (C p) (![A u,v] i)) =
        ![u, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) C.symm (C p) v] := by
      funext i
      fin_cases i <;> simp [hA]
    rw [hvect]
    change (fun q : T ↦ fun vs : Fin 2 → V ↦ canonicalCotangentForm q vs)
      (C.symm (C p)) _ = 0
    rw [hp]
    exact hu _
  exact hh (hAu.trans (A.map_zero).symm)

theorem canonicalCotangentForm_isSymplectic : Form.IsSymplectic
    (canonicalCotangentForm (E := E) (M := M)) :=
  ⟨canonicalCotangentForm_isSmooth, canonicalCotangentForm_isClosed,
    canonicalCotangentForm_isNondegenerate⟩

#print axioms tautologicalForm_isSmooth
#print axioms canonicalCotangentForm_isSmooth
#print axioms canonicalCotangentForm_isClosed
#print axioms coordinateOmega_nondegenerate
#print axioms canonicalCotangentForm_isNondegenerate
#print axioms canonicalCotangentForm_isSymplectic

end CannasHarness.Smooth.Ch02Cotangent
