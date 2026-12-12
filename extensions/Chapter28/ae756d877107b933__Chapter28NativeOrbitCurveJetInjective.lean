import CannasHarness.Chapter28NativeTargetDifferentialConstancy
import Mathlib.Geometry.Manifold.Algebra.LieGroup
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28NativeOrbitCurveJetInjective
open CannasHarness.Chapter28NativeTargetDifferentialConstancy

variable {B E L M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group L] [TopologicalSpace L] [ChartedSpace B L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction L M]
local notation "Iᴮ" => 𝓘(ℝ,B)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
variable (p : M)
local notation "o" => (fun l : L↦l•p)
local notation "J" => (show B→L[ℝ]E from mfderiv Iᴮ Iᴹ o (1:L))

/-- A zero infinitesimal direction of a true one-parameter orbit
is zero along that entire orbit. Differentiate translated orbit
curves using the actual group law. No ODE uniqueness hypothesis. -/
theorem actualNativeOrbitCurve_constant_of_zero_velocity
    (hAct : ContMDiff (Iᴮ.prod Iᴹ) Iᴹ ∞ (fun q : L×M↦q.1•q.2))
    (γ : ℝ→L) (hγ : ContMDiff Iᴿ Iᴮ ∞ γ)
    (h0 : γ 0=1) (hadd : ∀ t s : ℝ,γ (t+s)=γ t*γ s)
    (v : B) (hV : HasMFDerivAt Iᴿ Iᴮ γ 0 (ContinuousLinearMap.toSpanSingleton ℝ v))
    (hK : (J) v=0) : ∀ t : ℝ,γ t•p=p := by
  let c : ℝ→M := o ∘ γ
  have ho : ContMDiff Iᴮ Iᴹ ∞ o := hAct.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : ContMDiff Iᴿ Iᴹ ∞ c := ho.comp hγ
  have ho0 := (ho.mdifferentiableAt (x:=γ 0) (by simp)).hasMFDerivAt
  have hcz₀ := ho0.comp (0:ℝ) hV
  have hzc : (mfderiv Iᴿ Iᴹ c 0 : ℝ→L[ℝ]E)=0 := by
    have he := hcz₀.mfderiv
    change (mfderiv Iᴿ Iᴹ c 0 : ℝ→L[ℝ]E)=
      (mfderiv Iᴮ Iᴹ o (γ 0) : B→L[ℝ]E).comp (ContinuousLinearMap.toSpanSingleton ℝ v) at he
    refine he.trans ?_
    apply ContinuousLinearMap.ext
    intro r
    change (mfderiv Iᴮ Iᴹ o (γ 0) : B→L[ℝ]E) (r•v)=0
    have hJet : (mfderiv Iᴮ Iᴹ o (γ 0) : B→L[ℝ]E)=(J) := h0.symm ▸ rfl
    have hm : ((J):B→L[ℝ]E) (r•v)=r•((J):B→L[ℝ]E) v := map_smul (J) r v
    calc
      _ = (J) (r•v) := congrArg (fun d : B→L[ℝ]E↦d (r•v)) hJet
      _ = r•(J) v := hm
      _ = 0 := (congrArg (fun z : E↦r•z) hK).trans (smul_zero r)
  have hd (t : ℝ) : (mfderiv Iᴿ Iᴹ c t : ℝ→L[ℝ]E)=0 := by
    let a : ℝ→ℝ := fun s↦t+s
    let g : M→M := fun x↦γ t•x
    have hEq : c ∘ a=g ∘ c := funext fun s↦by
      change γ (t+s)•p=γ t•(γ s•p)
      rw [hadd,mul_smul]
    have ha : HasMFDerivAt Iᴿ Iᴿ a 0 (ContinuousLinearMap.id ℝ ℝ) := by
      have he : ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ)=ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro r
        simp [smul_eq_mul]
      have hh := ((hasDerivAt_id (0:ℝ)).const_add t).hasFDerivAt.hasMFDerivAt
      rwa [he] at hh
    have hg : ContMDiff Iᴹ Iᴹ ∞ g := hAct.comp (contMDiff_const.prodMk contMDiff_id)
    have hl := ((hc.mdifferentiableAt (x:=a 0) (by simp)).hasMFDerivAt).comp (0:ℝ) ha
    have hcr : HasMFDerivAt Iᴿ Iᴹ c 0 (0:ℝ→L[ℝ]E) := by
      have hh := (hc.mdifferentiableAt (x:=0) (by simp)).hasMFDerivAt
      rwa [hzc] at hh
    have hr := ((hg.mdifferentiableAt (x:=c 0) (by simp)).hasMFDerivAt).comp (0:ℝ) hcr
    have hh : (mfderiv Iᴿ Iᴹ (c ∘ a) 0 : ℝ→L[ℝ]E)=0 := by
      rw [hEq]
      exact hr.mfderiv.trans (ContinuousLinearMap.comp_zero _)
    have he := hl.mfderiv.symm.trans hh
    change (mfderiv Iᴿ Iᴹ c (t+0) : ℝ→L[ℝ]E).comp (ContinuousLinearMap.id ℝ ℝ)=0 at he
    rwa [add_zero,ContinuousLinearMap.comp_id] at he
  have hLC := actualNativeMapLocallyConstant_of_mfderiv_zero c
    (hc.of_le (by simp : (1:ℕ∞ω)≤∞)) hd
  intro t
  exact (hLC.apply_eq_of_preconnectedSpace t 0).trans (by change γ 0•p=p; rw [h0,one_smul])

/-- If the true orbit map is injective and each original tangent
direction is realized by an actual smooth one-parameter subgroup,
its native differential is injective. The velocity-covering input
will be proved for the literal stock product torus separately. -/
theorem actualNativeOrbitJet_injective_of_oneParameters
    (hAct : ContMDiff (Iᴮ.prod Iᴹ) Iᴹ ∞ (fun q : L×M↦q.1•q.2))
    (hInj : Injective o)
    (hCover : ∀ v : B,∃ γ : ℝ→L,ContMDiff Iᴿ Iᴮ ∞ γ ∧ γ 0=1 ∧
      (∀ t s : ℝ,γ (t+s)=γ t*γ s) ∧
      HasMFDerivAt Iᴿ Iᴮ γ 0 (ContinuousLinearMap.toSpanSingleton ℝ v)) :
    Injective (J) := by
  refine LinearMap.ker_eq_bot.mp ?_
  refine bot_unique ?_
  intro v hv
  rw [Submodule.mem_bot]
  have hK : (J) v=0 := hv
  obtain ⟨γ,hγ,h0,hadd,hv⟩ := hCover v
  have hc := actualNativeOrbitCurve_constant_of_zero_velocity p hAct γ hγ h0 hadd v hv hK
  have hh : γ=fun _ : ℝ↦(1:L) := funext fun t↦hInj ((hc t).trans (one_smul L p).symm)
  have h0' : (mfderiv Iᴿ Iᴮ γ 0 : ℝ→L[ℝ]B)=0 := by rw [hh,mfderiv_const]
  have he := hv.mfderiv.symm.trans h0'
  have hf := congrArg (fun d : ℝ→L[ℝ]B↦d 1) he
  change (1:ℝ)•v=0 at hf
  exact (one_smul ℝ v).symm.trans hf

end CannasHarness.Chapter28NativeOrbitCurveJetInjective
