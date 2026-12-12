import CannasHarness.CodexAIGCChapter01Manifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Smooth

variable {E F G M N P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
local notation "Iᴾ" => 𝓘(ℝ,G)

/-- The actual differential of the literal open-subtype inclusion,
from the exact inherited charts rather than a chosen identification. -/
theorem actualNativeOpenSubtype_mfderiv (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv Iᴹ Iᴹ (Subtype.val : U→M) x=ContinuousLinearMap.id ℝ E := by
  have hD : MDifferentiableAt Iᴹ Iᴹ (Subtype.val : U→M) x :=
    (contMDiff_subtype_val (n:=∞) (I:=Iᴹ) x).mdifferentiableAt (by simp)
  have hE : (chartAt E (x:M)).symm =ᶠ[𝓝 (chartAt E (x:M) x)]
      Subtype.val ∘ (chartAt E x).symm := U.chartAt_subtype_val_symm_eventuallyEq
  have hC : (chartAt E (x:M)) ∘ Subtype.val ∘ (chartAt E x).symm
      =ᶠ[𝓝 (chartAt E (x:M) x)] id :=
    (hE.symm.fun_comp (chartAt E (x:M))).trans
      ((chartAt E (x:M)).eventually_right_inverse (mem_chart_target E (x:M)))
  simp only [mfderiv,hD,if_true,mfld_simps]
  rw [fderivWithin_univ]
  change fderiv ℝ _ (chartAt E (x:M) x) = _
  rw [hC.fderiv_eq,fderiv_id]

theorem actualNativeForm_openSubtype_pullback {k : ℕ} (U : TopologicalSpace.Opens M) (x : U)
    (Ω : Form E M k) :
    Form.pullback (Subtype.val : U→M) Ω x=Ω (x:M) := by
  unfold Form.pullback
  rw [actualNativeOpenSubtype_mfderiv U x]
  apply ContinuousAlternatingMap.ext
  intro w
  rfl

theorem actualNativeForm_pullback_comp_at {k : ℕ} (f : M→N) (g : N→P) (Ω : Form G P k)
    (x : M) (hf : MDifferentiableAt Iᴹ Iᴺ f x) (hg : MDifferentiableAt Iᴺ Iᴾ g (f x)) :
    Form.pullback (E:=E) (F:=G) (g∘f) Ω x=
      Form.pullback (E:=E) (F:=F) f (Form.pullback (E:=F) (F:=G) g Ω) x := by
  unfold Form.pullback
  rw [mfderiv_comp x hg hf]
  apply ContinuousAlternatingMap.ext
  intro w
  rfl
end CannasHarness.Chapter28ActualNativeLocalFormTransport
