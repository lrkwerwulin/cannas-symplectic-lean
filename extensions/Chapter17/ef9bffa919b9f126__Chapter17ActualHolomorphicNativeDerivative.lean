import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Literal analytic maps and scalar restriction in the same native atlas.
The actual real manifold derivative, not a chosen local linear map,
is the scalar restriction of the actual complex manifold derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualAnalyticPullback

section Analytic

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace M] [ChartedSpace E M]

local notation "FC" => 𝓘(ℂ,F)
local notation "EC" => 𝓘(ℂ,E)

def analyticMapReadout (i : N → M) (a : N) (b : M) : F → E :=
  chartAt E b ∘ i ∘ (chartAt F a).symm

theorem analyticMap_actual_chart_analyticAt {i : N → M}
    (hi : ContMDiff FC EC ω i) (p : N) :
    AnalyticAt ℂ (analyticMapReadout (E:=E) (F:=F) i p (i p)) ((chartAt F p) p) := by
  have hc := (contMDiffAt_iff.mp (hi p)).2
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hc
  exact hc.analyticAt

theorem analyticMap_actual_other_chart_analyticAt
    [IsManifold FC ω N] [IsManifold EC ω M] {i : N → M}
    (hi : ContMDiff FC EC ω i) (a p : N) (b : M)
    (hp : p ∈ (chartAt F a).source) (hb : i p ∈ (chartAt E b).source) :
    AnalyticAt ℂ (analyticMapReadout (E:=E) (F:=F) i a b) ((chartAt F a) p) := by
  have hc := ((contMDiffAt_iff_of_mem_source (I:=FC) (I':=EC) hp hb).mp (hi p)).2
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hc
  exact hc.analyticAt

end Analytic

section RealComparison

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace M] [ChartedSpace E M]

local notation "FC" => 𝓘(ℂ,F)
local notation "EC" => 𝓘(ℂ,E)
local notation "FR" => 𝓘(ℝ,F)
local notation "ER" => 𝓘(ℝ,E)

theorem analyticMap_native_real_smooth {i : N → M} (hi : ContMDiff FC EC ω i) :
    ContMDiff FR ER ∞ i := by
  intro p
  refine contMDiffAt_iff.mpr ⟨(hi p).continuousAt,?_⟩
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  have h : AnalyticAt ℝ (analyticMapReadout (E:=E) (F:=F) i p (i p)) ((chartAt F p) p) :=
    (analyticMap_actual_chart_analyticAt hi p).restrictScalars
  exact h.contDiffAt

theorem analyticMap_native_mfderiv_real_exact {i : N → M} (hi : ContMDiff FC EC ω i) (p : N) :
    ∀ u : F, (mfderiv FR ER i p : F →L[ℝ] E) u = (mfderiv FC EC i p : F →L[ℂ] E) u := by
  have hP := analyticMap_actual_chart_analyticAt hi p
  have hR : MDifferentiableAt FR ER i p :=
    ((analyticMap_native_real_smooth hi) p).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt FC EC i p := (hi p).mdifferentiableAt (by simp)
  have hRe : (mfderiv FR ER i p : F →L[ℝ] E) =
      fderiv ℝ (analyticMapReadout (E:=E) (F:=F) i p (i p)) ((chartAt F p) p) := by
    rw [mfderiv,if_pos hR,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  have hCe : (mfderiv FC EC i p : F →L[ℂ] E) =
      fderiv ℂ (analyticMapReadout (E:=E) (F:=F) i p (i p)) ((chartAt F p) p) := by
    rw [mfderiv,if_pos hC,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  intro u
  have h := hP.differentiableAt.fderiv_restrictScalars ℝ
  have hpoint := congrArg (fun D : F →L[ℝ] E => D u) h
  let DR : F →L[ℝ] E := mfderiv FR ER i p
  let DC : F →L[ℂ] E := mfderiv FC EC i p
  change DR u = DC u
  rw [show DR = _ from hRe,show DC = _ from hCe]
  exact hpoint

theorem analyticMap_native_mfderiv_preserves_complex_scalars {i : N → M}
    (hi : ContMDiff FC EC ω i) (p : N) (q : ℂ) (u : F) :
    let D : F →L[ℝ] E := mfderiv FR ER i p
    D (q • u) = q • D u := by
  let D : F →L[ℝ] E := mfderiv FR ER i p
  let C : F →L[ℂ] E := mfderiv FC EC i p
  have h (w : F) : D w = C w := analyticMap_native_mfderiv_real_exact hi p w
  change D (q • u) = q • D u
  rw [h,h]
  exact C.map_smul q u

theorem analyticImmersion_native_real_injective {i : N → M}
    (hi : ContMDiff FC EC ω i) (p : N)
    (hinj : Injective (mfderiv FC EC i p : F →L[ℂ] E)) :
    Injective (mfderiv FR ER i p : F →L[ℝ] E) := by
  intro x y h
  exact hinj ((analyticMap_native_mfderiv_real_exact hi p x).symm.trans
    (h.trans (analyticMap_native_mfderiv_real_exact hi p y)))

end RealComparison

#print axioms analyticMap_actual_chart_analyticAt
#print axioms analyticMap_actual_other_chart_analyticAt
#print axioms analyticMap_native_real_smooth
#print axioms analyticMap_native_mfderiv_real_exact
#print axioms analyticMap_native_mfderiv_preserves_complex_scalars
#print axioms analyticImmersion_native_real_injective

end CannasHarness.Ch17ActualAnalyticPullback
