import CannasHarness.CodexAIGCChapter06CompactSuspension
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Native compact-time cutoff for the true Gray suspension

A globally smooth extension of the original time-dependent field
can be multiplied by an exact smooth compact clock cutoff. The
result stays a genuine native vector-bundle section, agrees with
the original field on its designated time interval, and can be
integrated by the compact-support result once the actual local
germs of that same field are constructed.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold Bundle

namespace CannasHarness.Smooth.Ch06GrayTimeCutoff

open Ch06CompactFlowUniformization Ch06SuspendedFlowReadout Ch06CompactSuspension

def clockCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (t+2) * Real.smoothTransition (3-t)

private theorem clockCutoff_contDiff : ContDiff ℝ ∞ clockCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem clockCutoff_eq_one {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) : clockCutoff t = 1 := by
  unfold clockCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [ht.2]),one_mul]

private theorem clockCutoff_eq_zero {t : ℝ} (ht : t ∉ Icc (-2 : ℝ) 3) : clockCutoff t = 0 := by
  unfold clockCutoff
  by_cases h : t < -2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),zero_mul]
  · have h' : 3 < t := lt_of_not_ge (fun hz ↦ ht ⟨le_of_not_gt h,hz⟩)
    have hz : 3-t ≤ 0 := by linarith only [h']
    rw [Real.smoothTransition.zero_of_nonpos hz,mul_zero]

private theorem clockCutoff_native :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent 1
      (fun t ↦ (⟨t,clockCutoff t⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) := by
  change ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent 1
    ((tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,ℝ) (1 : ℕ∞)).symm ∘ fun t : ℝ ↦ (t,clockCutoff t))
  apply (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,ℝ) (1 : ℕ∞)).symm.contMDiff.comp
  rw [← modelWithCornersSelf_prod]
  exact (contDiff_id.prodMk (clockCutoff_contDiff.of_le (by simp))).contMDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ × E)

local instance chartedProd : ChartedSpace (ℝ × E) (ℝ × M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × M)
  infer_instance

local instance productManifold : IsManifold 𝓘(ℝ,ℝ × E) ∞ (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

/-- Positive-time cutoff of the actual smooth globally extended
space-time section can be guaranteed without any ODE premise. -/
def cutoffField (W : ℝ → (x : M) → TangentSpace IE x) (t : ℝ) (x : M) : TangentSpace IE x :=
  clockCutoff t • W t x

omit [T2Space M] [CompactSpace M] in
theorem cutoffSuspension_smooth
    (W : ℝ → (x : M) → TangentSpace IE x)
    (hW : ContMDiff IP 𝓘(ℝ,ℝ × E).tangent ∞
      (fun z ↦ (⟨z,suspended (fun _ ↦ 1) W z⟩ : TangentBundle IP (ℝ × M)))) :
    ContMDiff IP 𝓘(ℝ,ℝ × E).tangent ∞
      (fun z ↦ (⟨z,suspended clockCutoff (cutoffField W) z⟩ : TangentBundle IP (ℝ × M))) := by
  have hFst : ContMDiff IP IR ∞ (@Prod.fst ℝ M) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hCut : ContMDiff IP IR ∞ (fun z : ℝ × M ↦ clockCutoff z.1) :=
    clockCutoff_contDiff.contMDiff.comp hFst
  have h := hCut.smul_section hW
  have hEq : (fun z : ℝ × M ↦
      (⟨z,suspended clockCutoff (cutoffField W) z⟩ : TangentBundle IP (ℝ × M))) =
      fun z : ℝ × M ↦
        ⟨z,clockCutoff z.1 • suspended (fun _ ↦ 1) W z⟩ := by
    funext z
    apply congrArg (fun y : ℝ × E ↦ (⟨z,y⟩ : TangentBundle IP (ℝ × M)))
    change (clockCutoff z.1,(show E from cutoffField W z.1 z.2)) =
      (clockCutoff z.1 * 1,(show E from clockCutoff z.1 • W z.1 z.2))
    rw [mul_one]
    rfl
  rw [hEq]
  exact h

/-- A genuine integrating isotopy for the unmodified extended field
throughout an interval containing the original closed unit times.
The local flow germs are required only for the actual cut-off
autonomous suspension. No compactness of the product is assumed. -/
theorem timeDependentIsotopy_of_extendedSectionAndGerms
    (W : ℝ → (x : M) → TangentSpace IE x)
    (hW : ContMDiff IP 𝓘(ℝ,ℝ × E).tangent ∞
      (fun z ↦ (⟨z,suspended (fun _ ↦ 1) W z⟩ : TangentBundle IP (ℝ × M))))
    (hlocal : ∀ z : ℝ × M,
      Nonempty (LocalFlowGerm (E := ℝ × E)
        (suspended clockCutoff (cutoffField W)) z)) :
    ∃ ρ : Isotopy E M, ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x : M,
      mfderiv IR IE (fun s : ℝ ↦ ρ.atTime s x) t (1 : ℝ) = W t (ρ.atTime t x) := by
  obtain ⟨ρ,hρ⟩ := timeDependentIsotopy_of_compactSuspendedGerms clockCutoff (cutoffField W)
    clockCutoff_native (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 from ⟨by norm_num,by norm_num⟩)
    (fun _ ht ↦ clockCutoff_eq_one ht) (-2) 3
    (fun _ ht ↦ clockCutoff_eq_zero ht)
    (fun t ht x ↦ by simp only [cutoffField,clockCutoff_eq_zero ht,zero_smul])
    ((cutoffSuspension_smooth W hW).of_le (by simp)) hlocal
  refine ⟨ρ,fun t ht x ↦ (hρ t ht x).trans ?_⟩
  simp only [cutoffField,clockCutoff_eq_one ht,one_smul]

end CannasHarness.Smooth.Ch06GrayTimeCutoff
