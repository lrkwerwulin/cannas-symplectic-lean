import CannasHarness.Chapter09NativeChartShift
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ChartShiftZeroDerivative
open Ch09ChartCutoffTangentCoefficient Ch09NativeChartShift
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Actual zero-fiber/base-point joint derivative of one cutoff chart
shift. The vertical term is rho(p) id and the moving-point term is id.
No derivative or local-addition identity is supplied as a premise. -/
theorem shift_zero_joint_hasMFDerivAt (c : M) (ρ : M→ℝ)
    (hs : tsupport ρ⊆(chartAt E c).source) (p : M) :
    HasMFDerivAt ((IE).prod IE) IE
      (fun z : E×M=>shift c ρ ((⟨p,z.1⟩ : TangentBundle IE M),z.2)) (0,p)
      (ρ p • ContinuousLinearMap.fst ℝ E E+ContinuousLinearMap.snd ℝ E E) := by
  let e := trivializationAt E (TangentSpace IE) c
  by_cases hp : p∈(chartAt E c).source
  · let L : E→L[ℝ]E := e.continuousLinearMapAt ℝ p
    let B : E→L[ℝ]E := e.symmL ℝ p
    let A := fiberOperator (E := E) c ρ p
    have hb : p∈e.baseSet := by
      simpa only [e,TangentBundle.trivializationAt_baseSet] using hp
    have hL : L=(show E→L[ℝ]E from mfderiv IE IE (chartAt E c) p) := by
      simpa only [L,e,extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
        using (TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) hp)
    have hB : B=(show E→L[ℝ]E from
        mfderiv IE IE (chartAt E c).symm ((chartAt E c) p)) := by
      simpa only [B,e,extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,
        Function.id_comp,Function.comp_id]
        using (TangentBundle.symmL_trivializationAt (I := IE) hp)
    have hBL (v : E) : B (L v)=v := e.symmL_continuousLinearMapAt hb v
    have hA : A=ρ p • L := by simp only [A,fiberOperator,if_pos hp,L,e]
    have hchart : HasMFDerivAt IE IE (chartAt E c) p L := by
      rw [hL]
      exact ((contMDiffAt_of_mem_maximalAtlas (n := ∞)
        (IsManifold.chart_mem_maximalAtlas c) hp).mdifferentiableAt (by simp)).hasMFDerivAt
    have hinverse : HasMFDerivAt IE IE (chartAt E c).symm ((chartAt E c) p) B := by
      rw [hB]
      exact ((contMDiffAt_symm_of_mem_maximalAtlas (n := ∞)
        (IsManifold.chart_mem_maximalAtlas c) ((chartAt E c).map_source hp)).mdifferentiableAt
          (by simp)).hasMFDerivAt
    have hq : HasMFDerivAt ((IE).prod IE) IE
        (fun z : E×M=>(chartAt E c) z.2) (0,p)
        (L.comp (ContinuousLinearMap.snd ℝ E E)) :=
      hchart.comp (0,p) (hasMFDerivAt_snd (0,p))
    have hv : HasMFDerivAt ((IE).prod IE) IE
        (fun z : E×M=>A z.1) (0,p)
        (A.comp (ContinuousLinearMap.fst ℝ E E)) :=
      A.hasFDerivAt.hasMFDerivAt.comp (0,p) (hasMFDerivAt_fst (0,p))
    have hinner := hq.add hv
    have hout : HasMFDerivAt IE IE (chartAt E c).symm
        ((chartAt E c) p+A (0:E)) B := by
      have hzeroA : A (0:E)=0 := A.map_zero
      rw [hzeroA,add_zero]
      exact hinverse
    have hcomp := hout.comp (0,p) hinner
    have hder : B.comp (L.comp (ContinuousLinearMap.snd ℝ E E)+
        A.comp (ContinuousLinearMap.fst ℝ E E))=
        ρ p • ContinuousLinearMap.fst ℝ E E+ContinuousLinearMap.snd ℝ E E := by
      apply ContinuousLinearMap.ext
      intro z
      change B (L z.2+A z.1)=ρ p • z.1+z.2
      rw [B.map_add,hBL,hA]
      change z.2+B (ρ p • L z.1)=ρ p • z.1+z.2
      rw [B.map_smul,hBL]
      exact add_comm _ _
    have heq : (fun z : E×M=>shift c ρ ((⟨p,z.1⟩ : TangentBundle IE M),z.2))
        =ᶠ[𝓝 (0,p)] ((chartAt E c).symm ∘
          (fun z : E×M=>(chartAt E c) z.2+A z.1)) := by
      have hn : ∀ᶠ z : E×M in 𝓝 (0,p),z.2∈(chartAt E c).source :=
        continuous_snd.continuousAt ((chartAt E c).open_source.mem_nhds hp)
      exact hn.mono (fun z hz=>by
        simp only [shift,if_pos hz,coefficient_fiber,Function.comp_apply,A])
    exact (hcomp.congr_of_eventuallyEq heq).congr_mfderiv hder
  · have hρ : ρ p=0 := by
      by_contra hn
      exact hp (hs (subset_closure hn))
    have heq : (fun z : E×M=>shift c ρ ((⟨p,z.1⟩ : TangentBundle IE M),z.2))=Prod.snd := by
      funext z
      apply shift_of_zero_coefficient c ρ
      simp only [coefficient,if_neg hp]
    rw [heq,hρ,zero_smul,zero_add]
    exact hasMFDerivAt_snd (0,p)

#print axioms shift_zero_joint_hasMFDerivAt
end CannasHarness.Smooth.Ch09ChartShiftZeroDerivative
