import CannasHarness.Chapter17ActualHolomorphicNativeDerivative
import CannasHarness.Chapter17ActualKahlerNativeProductForm

/-! Genuine two-slot manifold pullback and its comparison in the actual
source and ambient charts. Analytic integrability and positivity are
separate facts from this native real chain rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualAnalyticPullback

open CannasHarness.Ch17ActualKahlerProduct

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace M] [ChartedSpace E M]

local notation "FR" => 𝓘(ℝ,F)
local notation "ER" => 𝓘(ℝ,E)

def nativeImmersionPullback (i : N → M) (A : NativePairing E M) : NativePairing F N := fun p =>
  let D : F →L[ℝ] E := mfderiv FR ER i p
  let B : RealPairing E := A (i p)
  show RealPairing F from B.bilinearComp D D

theorem nativeImmersionPullback_eval (i : N → M) (A : NativePairing E M) (p : N)
    (u v : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER i p
    nativeImmersionPullback i A p u v = A (i p) (D u) (D v) := rfl

variable [IsManifold 𝓘(ℝ,F) ∞ N] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem realChartMap_contDiffAt {i : N → M} (hi : ContMDiff FR ER ∞ i)
    (a : N) (b : M) (z : F) (hz : z ∈ (chartAt F a).target)
    (hb : i ((chartAt F a).symm z) ∈ (chartAt E b).source) :
    ContDiffAt ℝ ∞ (analyticMapReadout (E:=E) (F:=F) i a b) z := by
  let c := chartAt F a
  let p := c.symm z
  have hp : p ∈ c.source := c.map_target hz
  have hc := ((contMDiffAt_iff_of_mem_source (I:=FR) (I':=ER) hp hb).mp (hi p)).2
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hc
  change ContDiffAt ℝ ∞ (analyticMapReadout (E:=E) (F:=F) i a b) (c p) at hc
  rwa [c.right_inv hz] at hc

/-- This jet identity uses the real manifold differential of the original
map and both actual atlas charts; the target inverse chart undoes the
target chart differential at the precise image point. -/
theorem nativeImmersion_chart_jets {i : N → M} (hi : ContMDiff FR ER ∞ i)
    (a : N) (b : M) (z : F) (hz : z ∈ (chartAt F a).target)
    (hb : i ((chartAt F a).symm z) ∈ (chartAt E b).source) :
    let c := chartAt F a
    let d := chartAt E b
    let T := analyticMapReadout (E:=E) (F:=F) i a b
    let p := c.symm z
    let D₀ : F →L[ℝ] F := mfderiv FR FR c.symm z
    let D₁ : F →L[ℝ] E := mfderiv FR ER i p
    let D₂ : E →L[ℝ] E := mfderiv ER ER d.symm (T z)
    d.symm (T z) = i p ∧ D₂.comp (fderiv ℝ T z) = D₁.comp D₀ := by
  let c := chartAt F a
  let d := chartAt E b
  let p := c.symm z
  let q := i p
  let T := analyticMapReadout (E:=E) (F:=F) i a b
  let D₀ : F →L[ℝ] F := mfderiv FR FR c.symm z
  let D₁ : F →L[ℝ] E := mfderiv FR ER i p
  let C : E →L[ℝ] E := mfderiv ER ER d q
  let D₂ : E →L[ℝ] E := mfderiv ER ER d.symm (T z)
  have hc : MDifferentiableAt FR FR c.symm z :=
    (mdifferentiable_chart (I:=FR) a).mdifferentiableAt_symm hz
  have hp : MDifferentiableAt FR ER i p := (hi p).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt ER ER d q :=
    (mdifferentiable_chart (I:=ER) b).mdifferentiableAt hb
  have hinner : MDifferentiableAt FR ER (i ∘ c.symm) z := hp.comp z hc
  have h₁ : (mfderiv FR ER (i ∘ c.symm) z : F →L[ℝ] E) = D₁.comp D₀ :=
    mfderiv_comp z hp hc
  have h₂ : (mfderiv FR ER T z : F →L[ℝ] E) =
      C.comp (mfderiv FR ER (i ∘ c.symm) z : F →L[ℝ] E) :=
    mfderiv_comp z hd hinner
  have hf : fderiv ℝ T z = C.comp (D₁.comp D₀) := by
    rw [mfderiv_eq_fderiv,h₁] at h₂
    exact h₂
  have hdId : D₂.comp C = ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I:=ER) b).symm_comp_deriv hb
  change d.symm (T z) = q ∧ D₂.comp (fderiv ℝ T z) = D₁.comp D₀
  refine ⟨d.left_inv hb,?_⟩
  rw [hf,← ContinuousLinearMap.comp_assoc,hdId,ContinuousLinearMap.id_comp]

theorem nativeImmersion_chart_pairing_exact {i : N → M} (hi : ContMDiff FR ER ∞ i)
    (A : NativePairing E M) (a : N) (b : M) (z : F) (hz : z ∈ (chartAt F a).target)
    (hb : i ((chartAt F a).symm z) ∈ (chartAt E b).source) :
    let T := analyticMapReadout (E:=E) (F:=F) i a b
    let D := fderiv ℝ T z
    nativeChartPairing (nativeImmersionPullback i A) a z =
      (nativeChartPairing A b (T z)).bilinearComp D D := by
  let c := chartAt F a
  let d := chartAt E b
  let p := c.symm z
  let T := analyticMapReadout (E:=E) (F:=F) i a b
  let D := fderiv ℝ T z
  let D₀ : F →L[ℝ] F := mfderiv FR FR c.symm z
  let D₁ : F →L[ℝ] E := mfderiv FR ER i p
  let D₂ : E →L[ℝ] E := mfderiv ER ER d.symm (T z)
  have h : d.symm (T z) = i p ∧ D₂.comp D = D₁.comp D₀ :=
    nativeImmersion_chart_jets hi a b z hz hb
  have hD (u : F) : D₂ (D u) = D₁ (D₀ u) :=
    congrArg (fun L : F →L[ℝ] E => L u) h.2
  change nativeChartPairing (nativeImmersionPullback i A) a z =
      (nativeChartPairing A b (T z)).bilinearComp D D
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change A (i p) (D₁ (D₀ u)) (D₁ (D₀ v)) =
    A (d.symm (T z)) (D₂ (D u)) (D₂ (D v))
  rw [hD,hD,h.1]

#print axioms nativeImmersionPullback_eval
#print axioms realChartMap_contDiffAt
#print axioms nativeImmersion_chart_jets
#print axioms nativeImmersion_chart_pairing_exact

end CannasHarness.Ch17ActualAnalyticPullback
